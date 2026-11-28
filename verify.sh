#!/usr/bin/env bash
# verify.sh -- one-command, from-scratch check of the Lean 4 development for Paper A.
#
#   1. checks the SHA-256 of the Lean sources and the toolchain file (SHA256SUMS);
#   2. compiles ClosedFormFull.lean, then RedTeamListDecoding.lean (which imports it);
#   3. checks every `#print axioms` line: only propext, Classical.choice, Quot.sound are allowed,
#      and the build log must contain no error, warning or `sorry`;
#   4. replays both modules with leanchecker, then replays Init and every import with
#      `leanchecker --fresh`.
#
# Requirements: elan (https://github.com/leanprover/elan). The toolchain is pinned in ./lean-toolchain
# and installed on first use. No Mathlib, no Lake project, no network access needed after installation.
# Exit code 0 means every step passed.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

TIMEFORMAT='   wall time: %R s'

run() { elan run --install "$TOOLCHAIN" "$@" < /dev/null; }

fail() { echo "VERIFY: FAIL -- $*" >&2; exit 1; }

check_log() {
  # $1 = build log, $2 = expected number of `#print axioms` reports
  local log="$1" expected="$2" source
  source="$(basename "$log" .log).lean"
  awk -v expected="$expected" '
    FNR == NR {
      sub(/\r$/, "")
      if ($1 == "#print" && $2 == "axioms") names[++count] = $3
      next
    }
    {
      sub(/\r$/, "")
      if (tolower($0) ~ /error|warning|sorry/) { print; bad = 1 }
      if ($0 !~ /depends on axioms|does not depend on any axioms/) next
      name = sprintf("%c%s%c ", 39, names[++reports], 39)
      msg = substr($0, length(name) + 1)
      if (index($0, name) != 1 || (msg != "does not depend on any axioms" &&
          msg !~ /^depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/)) {
        print; bad = 1
      }
    }
    END { if (bad || count != expected || reports != expected) exit 1 }
  ' "$source" "$log" || fail "$log: diagnostics, malformed report, unexpected theorem/axiom, or missing report"
  echo "   $expected/$expected named axiom reports checked"
}

echo "== [0/4] source hashes (SHA256SUMS)"
awk '
  length($1) != 64 || $1 ~ /[^0-9a-f]/ ||
    $0 != $1 "  " $2 || $2 !~ /^(ClosedFormFull\.lean|RedTeamListDecoding\.lean|lean-toolchain)$/ || seen[$2]++ { bad = 1 }
  END { if (bad || NR != 3) exit 1 }
' SHA256SUMS || fail "incomplete or malformed SHA256SUMS"
if command -v sha256sum > /dev/null 2>&1; then
  sha256sum -c SHA256SUMS || fail "hash mismatch"
else
  shasum -a 256 -c SHA256SUMS || fail "hash mismatch"
fi

TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
echo "== toolchain: $TOOLCHAIN"
run lean --version

[[ ! -L build ]] || fail "build is a symlink"
mkdir -p build
shopt -s nullglob dotglob
for file in build/*; do
  [[ -f "$file" && ! -L "$file" ]] || fail "unexpected entry: $file"
  case "$file" in
    build/ClosedFormFull.olean|build/RedTeamListDecoding.olean|build/ClosedFormFull.log|build/RedTeamListDecoding.log) ;;
    *) fail "unexpected entry: $file";;
  esac
done
for file in build/*; do rm -- "$file"; done
export LEAN_PATH=build

echo "== [1/4] compile ClosedFormFull.lean (2312 lines)"
time run lean -o build/ClosedFormFull.olean ClosedFormFull.lean 2>&1 | tee build/ClosedFormFull.log
check_log build/ClosedFormFull.log 12

echo "== [2/4] compile RedTeamListDecoding.lean (independent operational restatement)"
time run lean -o build/RedTeamListDecoding.olean RedTeamListDecoding.lean 2>&1 | tee build/RedTeamListDecoding.log
check_log build/RedTeamListDecoding.log 12

echo "== [3/4] leanchecker: replay both modules into a fresh kernel"
time run leanchecker -v ClosedFormFull RedTeamListDecoding

echo "== [4/4] leanchecker --fresh: re-check Init, ClosedFormFull and RedTeamListDecoding from scratch"
time run leanchecker -v --fresh RedTeamListDecoding

echo "VERIFY: PASS"
