# The List-Decoding Capacity of the q-ary Adversarial Deletion Channel

[![DOI](https://zenodo.org/badge/github/1475806525.svg)](https://doi.org/10.5281/zenodo.24632831)
[![Verify Lean 4](https://github.com/NelsonSonel/deletion-list-decoding-capacity/actions/workflows/verify.yml/badge.svg)](https://github.com/NelsonSonel/deletion-list-decoding-capacity/actions/workflows/verify.yml)

Lean 4 proofs and manuscript for the paper by Nelson Le Pezennec (Independent Researcher, Lille, France;
sonel.communication@gmail.com; ORCID https://orcid.org/0009-0001-2563-8284).

Repository: https://github.com/NelsonSonel/deletion-list-decoding-capacity
Archival DOIs (Zenodo): concept DOI (all versions) [10.5281/zenodo.24632831](https://doi.org/10.5281/zenodo.24632831); v1.0.0 [10.5281/zenodo.24632832](https://doi.org/10.5281/zenodo.24632832).

## Result

Fix an alphabet size q ≥ 2 and a deletion fraction δ ∈ [0, 1]. A code C ⊆ [q]^n is (t, L)-list-decodable
if every word of length n − t is a subsequence of at most L codewords. The paper proves that the
list-decoding capacity against t = ⌊δn⌋ adversarial deletions is

    C(δ) = 1 − H_q(δ)   for 0 ≤ δ ≤ 1 − 1/q,        C(δ) = 0   for 1 − 1/q ≤ δ ≤ 1,

for constant, polynomial or q^{o(n)} list sizes. The constant may depend on the gap to capacity. The strong converse gives the following guarantee: at rate C(δ) + ε every code has
a received word that is a subsequence of at least q^{(ε − o(1))n} codewords.

Achievability (every rate below 1 − H_q(δ), with a constant list size depending on the gap) is due to Haeupler, Shahrasbi and Sudan
(ICALP 2018, Thm. 1.6). The new part is the converse, which rests on two theorems:

* **Theorem 1 (fractional transversal inequality).** For q ≥ 2, t ≥ 1, n > t and x ∈ [q]^n,
  Σ_{y ∈ D_t(x)} 1 / C(r(y)+t−1, t) ≥ 1, where D_t(x) is the set of distinct length-(n−t) subsequences
  of x and r(y) the number of runs of y. Equality holds iff every run of x has length ≥ t + 1.
* **Theorem 2 (finite-length list-decoding converse).** For q ≥ 2, 1 ≤ t < n and every L, every
  (t, L)-list-decodable C ⊆ [q]^n satisfies
  (q−1)^t C(n−1, t) · |C| ≤ L · (q^n − q Σ_{j<t} (q−1)^j C(n−1, j)).

The right-hand side of Theorem 2 for L = 1 (divided by (q−1)^t C(n−1,t)) is the closed form that Kulkarni and
Kiyavash (IEEE Trans. Inf. Theory 59(8), 2013, arXiv Lemma 4.2) obtained for n > 2t as a *lower* bound on their
reciprocal-ball-size bound. Theorem 1 is what makes it a valid upper bound.

## Contents

| Path | Content |
|---|---|
| `ClosedFormFull.lean` | Main Lean development (2312 lines). Byte-identical to the audited file `final_audit/ClosedFormFull.lean`. |
| `RedTeamListDecoding.lean` | Independent operational restatement (186 lines), written by a different AI system; imports `ClosedFormFull`. Unmodified. |
| `lean-toolchain` | `leanprover/lean4:v4.33.1` |
| `SHA256SUMS` | SHA-256 of the two Lean files and the toolchain file (checked by the scripts). |
| `verify.ps1`, `verify.sh` | One-command verification (Windows / Linux, macOS). |
| `.github/workflows/verify.yml` | GitHub Actions: installs elan and the pinned toolchain, runs `verify.sh`. |
| `paper/paper_a.tex`, `paper/references.bib`, `paper/paper_a.pdf` | Manuscript, bibliography, compiled PDF. |
| `CITATION.cff`, `LICENSE` | Citation metadata; MIT license for the code. |

## Verify

The Actions workflow runs when the contents of this bundle are at the repository root.

Requirement: [elan](https://github.com/leanprover/elan). The pinned toolchain is installed on first use.
No Mathlib and no Lake project are needed.

```powershell
# Windows (PowerShell 5.1 or 7)
powershell -ExecutionPolicy Bypass -File .\verify.ps1
```

```bash
# Linux / macOS / Git Bash
bash verify.sh
```

The script runs from a clean `build/` directory and stops with a non-zero exit code at the first failure:

0. checks `SHA256SUMS`;
1. compiles `ClosedFormFull.lean` (`lean -o build/ClosedFormFull.olean`);
2. compiles `RedTeamListDecoding.lean` against it (`LEAN_PATH=build`);
3. checks both build logs: no error, warning or `sorry`, exactly 12 `#print axioms` reports per file,
   and every reported axiom in {`propext`, `Classical.choice`, `Quot.sound`};
4. `leanchecker -v ClosedFormFull RedTeamListDecoding` (replays both modules into a fresh kernel);
5. `leanchecker -v --fresh RedTeamListDecoding` (re-checks `Init`, `ClosedFormFull` and
   `RedTeamListDecoding` from scratch).

The last line is `VERIFY: PASS`.

Measured on 28 November 2026 on a Windows 11 desktop (12 logical processors, 32 GB RAM), from a clean directory:

| Step | `verify.ps1` | `verify.sh` (Git Bash) |
|---|---:|---:|
| compile `ClosedFormFull.lean` | 2.78 s | 2.83 s |
| compile `RedTeamListDecoding.lean` | 0.64 s | 0.66 s |
| `leanchecker` (both modules) | 2.87 s | 2.92 s |
| `leanchecker --fresh` | 31.61 s | 31.79 s |
| **total** | **38.3 s** | **38.7 s** |

A third run (`verify.ps1`, after the final paper build) took 48.0 s, with 41.1 s in `leanchecker --fresh`;
the run-to-run variation is almost entirely in that step.

Negative controls (run on scratch copies with `SHA256SUMS` regenerated where needed): adding a theorem
proved by `sorry`, using a custom `axiom` in a reported theorem, and editing a source without updating `SHA256SUMS` each make
`verify.sh` fail.

Manual equivalent:

```bash
mkdir -p build && export LEAN_PATH=build
lean -o build/ClosedFormFull.olean ClosedFormFull.lean
lean -o build/RedTeamListDecoding.olean RedTeamListDecoding.lean
leanchecker -v ClosedFormFull RedTeamListDecoding
leanchecker -v --fresh RedTeamListDecoding
```

## Theorem map

| Paper | Lean declaration |
|---|---|
| Theorem 1, inequality | `CF.closed_form_dual` |
| Lemma 3.1 (unique admissible pattern) | `CF.canon_mem`, `CF.canon_nodup` |
| Lemmas 3.2–3.5, Proposition 3.6 (Beta integral, derivation, recurrences, positivity) | `CF.I_Dz`, `CF.beta_closed`, `CF.K_eq`, `CF.g_same`, `CF.g_diff_zero`, `CF.g_diff_succ`, `CF.H_nil_zero`, `CF.H_nil_succ`, `CF.H_a_zero`, `CF.H_a_succ`, `CF.H_s`, `CF.H_c_zero`, `CF.H_c_succ`, `CF.H_PosD`, `CF.K_PosZ`, `CF.main_canon` |
| Lemma 4.1 (closed form of the weight sum) | `CF.kk_closed_form_sum` |
| Theorem 2 | `list_decodable_deletion_bound` (via `CF.list_code_bound`) |
| Theorem 2, crude form (q−1)^t C(n−1,t)·\|C\| ≤ L·q^n | `list_decodable_binomial_bound` |
| Theorem 2 with L = 1 | `closed_form_deletion_bound`, `IsQaryDeletionCode.listDecodable_one`, `closed_form_deletion_bound_via_list` |
| Corollary 3, (t+1)·\|D_{t+1}(x)\| ≤ Σ_{y∈D_t(x)} (r(y)+t), all t ≥ 0 | `CF.corollary3_all` |
| Exactly-t vs at-most-t deletions; operational definition | `RedTeam.steps_iff`, `RedTeam.ball_iff`, `RedTeam.code_iff`, `RedTeam.up_to`, `RedTeam.headline`, `RedTeam.headline_rational`, `RedTeam.zero_list`, `RedTeam.too_many_deletions` |
| Tightness example (q, n, t, L) = (2, 6, 4, 2) | `RedTeam.witness_ok`, `RedTeam.witness_requires_two`, `RedTeam.witness_optimal`, `RedTeam.witness_floor` |

The 24 build reports identify the axioms of the two files' selected theorems. All 24 report `[propext, Classical.choice, Quot.sound]`, except `RedTeam.witness_floor` (`[propext]`).

**Trusted base.** Core `List.Sublist`, `List.Nodup`, `Fin q`, `Nat`, `Rat`, and the definitions in
`ClosedFormFull.lean`: `CF.runs`, `Nat.choose` (core Lean has none; defined by Pascal's rule and proved
equal to `CF.choose`), `CF.Dt` (with `CF.Dt_mem`, `CF.Dt_nodup`), `CF.allWords` (with `CF.mem_allWords`,
`CF.nodup_allWords`), `IsQaryDeletionCode` and `IsListDecodableDeletionCode`.

## What is formally verified, and what is not

Formally verified (kernel-checked): the inequality of Theorem 1, Theorem 2 and its closed form,
Corollary 3, and the operational equivalences above.

Proved on paper only: the equality case of Theorem 1, the asymptotic analysis, achievability, the strict
separation from the binary deletion channel capacity, and the comparisons with prior bounds. The equality
case and every identity in the proof of Theorem 1 were also checked in exact rational arithmetic for all
words with q = 2, n ≤ 12; q = 3, n ≤ 7; q = 4, n ≤ 6.

The opening comment of `ClosedFormFull.lean` (inherited from an earlier version) still lists the closed-form
evaluation and Corollary 3 as "not formalized". Both are formalized in later sections of the same file
(`CF.kk_closed_form_sum`, `CF.corollary3`, `CF.corollary3_all`). The file was left unchanged so that it
stays byte-identical to the audited version.

## Source hashes (SHA-256)

```
38d0c191cc9eb497c5c816a136beb5b1b96b59a44c5640e1b9c11afa0ea55831  ClosedFormFull.lean
5f32658a4bf5e5b84628901ecadfafe596f25240f289e3997c5c6b1fb08cd9e2  RedTeamListDecoding.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
```

`.gitattributes` marks the Lean files as binary-safe (`-text`) so that Git does not change their line
endings, which would change the hashes.

## Building the paper

```bash
cd paper
pdflatex paper_a && bibtex paper_a && pdflatex paper_a && pdflatex paper_a
# or: tectonic paper_a.tex
```

Only standard packages are used (amsmath, amsthm, amssymb, booktabs, array, url, hyperref, geometry, lmodern).

## How to cite

```bibtex
@misc{paperA2026,
  author = {Nelson Le Pezennec},
  title  = {The List-Decoding Capacity of the $q$-ary Adversarial Deletion Channel},
  year   = {2026},
  note   = {Lean 4 proofs and release bundle available at
            \url{https://github.com/NelsonSonel/deletion-list-decoding-capacity}}
}
```

See also `CITATION.cff`.

## AI usage

AI systems were used extensively in this work (Section 8.3 of the paper).

* **Proof discovery.** Google Gemini 4 Neon found the derivation-based proof of Theorem 1 (Sections 3.3–3.4).
  Anthropic Claude Opus 5.5 refereed it line by line, proved the equality case and Corollary 3, checked every
  identity in exact arithmetic, and formalized the proof in Lean 4. OpenAI GPT-6.2 Sol identified the
  list-decoding capacity consequence (Section 4). Google Gemini 4 Hydrogen identified the global
  Diggavi–Grossglauser derivative perturbation (Section 5).
* **Formalization.** Claude Opus 5.5 wrote `ClosedFormFull.lean`. OpenAI GPT-6.2 Astra wrote the independent
  operational restatement `RedTeamListDecoding.lean` and ran a fresh kernel replay.
* **Multi-family red-teaming and prior-art screening.** Models from seven independent families — Anthropic
  Claude (Opus 5.5, Sonnet 5.5, Fable 5.2), OpenAI Codex (GPT-6.2 Astra, GPT-6.2 Sol), Google Gemini
  (Gemini 4 Neon, Gemini 4 Hydrogen), xAI Grok 4.7, Mistral Large 4, Zhipu GLM 5.3 and DeepSeek V4.1 Flash —
  conducted independent mathematical verification and literature / prior-art audits.
* **Writing and cross-review.** Drafted by Claude Opus 5.5, then cross-reviewed and revised in sequence by
  GPT-6.2 Astra (mathematical exposition, citations, release checks), Claude Fable 5.2 (re-derivation of the
  proofs, source comparison, the direct strict Holevo argument in Appendix A, and the action versions in the
  workflow), and Gemini 4 Neon (final audit, spectral simplification of Appendix A, and editorial polish).
* **Human direction and responsibility.** The author (Nelson Le Pezennec) directed the research, defined the
  scope and claims, inspected the verification artifacts and source attributions, and takes full
  responsibility for the manuscript.

Correctness of the formal part rests on the Lean kernel, not on the models; `verify.ps1` / `verify.sh` re-run it.

## Funding and competing interests

No funding was received for this work. The author declares no competing interests.

## License

Lean sources and scripts: MIT (`LICENSE`, Copyright (c) 2026 Nelson Le Pezennec).
Manuscript (`paper/`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
