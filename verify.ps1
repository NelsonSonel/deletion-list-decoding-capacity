# verify.ps1 -- one-command, from-scratch check of the Lean 4 development for Paper A (Windows).
#
#   1. checks the SHA-256 of the Lean sources and the toolchain file (SHA256SUMS);
#   2. compiles ClosedFormFull.lean, then RedTeamListDecoding.lean (which imports it);
#   3. checks every `#print axioms` line: only propext, Classical.choice, Quot.sound are allowed,
#      and the build log must contain no error, warning or `sorry`;
#   4. replays both modules with leanchecker, then replays Init and every import with
#      `leanchecker --fresh`.
#
# Requirements: elan (https://github.com/leanprover/elan). The toolchain is pinned in .\lean-toolchain
# and installed on first use. Usage:  powershell -ExecutionPolicy Bypass -File .\verify.ps1
# Exit code 0 means every step passed. Works in Windows PowerShell 5.1 and PowerShell 7.

$ErrorActionPreference = 'Stop'
Set-Location -LiteralPath $PSScriptRoot

$allowed = @('propext', 'Classical.choice', 'Quot.sound')

function Fail([string]$msg) {
    Write-Host "VERIFY: FAIL -- $msg"
    exit 1
}

function Invoke-Toolchain([string]$label, [string[]]$arguments, [string]$log) {
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    # PowerShell 5.1 wraps redirected native stderr in ErrorRecord objects.
    $ErrorActionPreference = 'Continue'
    $outputLines = @($null | & $elan run --install $toolchain @arguments 2>&1 | ForEach-Object { "$_" })
    $rc = $LASTEXITCODE
    $ErrorActionPreference = 'Stop'
    $outputLines | ForEach-Object { Write-Host $_ }
    if ($log) { Set-Content -LiteralPath $log -Value $outputLines -Encoding UTF8 }
    $sw.Stop()
    Write-Host ([string]::Format([Globalization.CultureInfo]::InvariantCulture, '   wall time: {0:F2} s', $sw.Elapsed.TotalSeconds))
    if ($rc -ne 0) { Fail "$label exited with code $rc" }
}

function Test-BuildLog([string]$log, [int]$expected) {
    $lines = Get-Content -LiteralPath $log
    $badLines = $lines | Where-Object { $_ -match '(?i)error|warning|sorry' }
    if ($badLines) { $badLines | ForEach-Object { Write-Host $_ }; Fail "$log contains an error, a warning or sorry" }
    $reports = @($lines | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
    if ($reports.Count -ne $expected) { Fail "$log has $($reports.Count) axiom reports, expected $expected" }
    $source = [IO.Path]::GetFileNameWithoutExtension($log) + '.lean'
    $names = @(Get-Content -LiteralPath $source | ForEach-Object {
        if ($_ -cmatch '^#print axioms ([\w.]+)$') { $Matches[1] }
    })
    if ($names.Count -ne $expected) { Fail "$source has $($names.Count) axiom directives, expected $expected" }
    for ($i = 0; $i -lt $reports.Count; $i++) {
        $r = $reports[$i]
        if ($r -cnotmatch "^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$") {
            Fail "$log has an unreadable axiom report: $r"
        }
        if ($Matches[1] -cne $names[$i]) { Fail "$log : unexpected theorem in: $r" }
        if ($Matches[2]) {
            foreach ($ax in ($Matches[2] -split ', ')) {
                if ($allowed -cnotcontains $ax) { Fail "$log : unexpected axiom '$ax' in: $r" }
            }
        }
    }
    Write-Host "   $($reports.Count)/$expected axiom reports, all within {propext, Classical.choice, Quot.sound}"
}

Write-Host '== [0/4] source hashes (SHA256SUMS)'
$requiredFiles = @('ClosedFormFull.lean', 'RedTeamListDecoding.lean', 'lean-toolchain')
$checked = @()
$sha = [Security.Cryptography.SHA256]::Create()
foreach ($line in Get-Content -LiteralPath 'SHA256SUMS') {
    if ($line -cnotmatch '^([0-9a-f]{64})  (.+)$') { Fail "malformed SHA256SUMS entry" }
    $want = $Matches[1]
    $file = $Matches[2]
    if ($requiredFiles -cnotcontains $file -or $checked -ccontains $file) {
        Fail "unexpected or duplicate SHA256SUMS entry: $file"
    }
    $bytes = [IO.File]::ReadAllBytes((Join-Path $PSScriptRoot $file))
    $digest = [BitConverter]::ToString($sha.ComputeHash($bytes)).Replace('-', '')
    if ($digest -ne $want) { Fail "hash mismatch for $file" }
    $checked += $file
    Write-Host "$($file): OK"
}
$sha.Dispose()
if ($checked.Count -ne $requiredFiles.Count) { Fail 'incomplete SHA256SUMS' }
$toolchain = (Get-Content -LiteralPath 'lean-toolchain' -Raw).Trim()
$elan = (Get-Command elan -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
Write-Host "== toolchain: $toolchain"
Invoke-Toolchain 'lean --version' @('lean', '--version') $null

$buildPath = Join-Path $PSScriptRoot 'build'
if (Test-Path -LiteralPath $buildPath) {
    $existing = Get-Item -LiteralPath $buildPath -Force
    if (!$existing.PSIsContainer -or ($existing.Attributes -band [IO.FileAttributes]::ReparsePoint)) { Fail 'invalid build directory' }
    $outputs = @('ClosedFormFull.olean','ClosedFormFull.log','RedTeamListDecoding.olean','RedTeamListDecoding.log')
    $files = @(Get-ChildItem -LiteralPath $buildPath -Force)
    foreach ($f in $files) {
        if ($outputs -cnotcontains $f.Name -or $f.PSIsContainer -or ($f.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            Fail "unexpected entry in build: $($f.Name)"
        }
    }
    foreach ($f in $files) { Remove-Item -LiteralPath $f.FullName -Force }
} else { New-Item -ItemType Directory -Path $buildPath | Out-Null }
$env:LEAN_PATH = 'build'

Write-Host '== [1/4] compile ClosedFormFull.lean (2312 lines)'
Invoke-Toolchain 'lean ClosedFormFull.lean' @('lean', '-o', 'build/ClosedFormFull.olean', 'ClosedFormFull.lean') 'build/ClosedFormFull.log'
Test-BuildLog 'build/ClosedFormFull.log' 12

Write-Host '== [2/4] compile RedTeamListDecoding.lean (independent operational restatement)'
Invoke-Toolchain 'lean RedTeamListDecoding.lean' @('lean', '-o', 'build/RedTeamListDecoding.olean', 'RedTeamListDecoding.lean') 'build/RedTeamListDecoding.log'
Test-BuildLog 'build/RedTeamListDecoding.log' 12

Write-Host '== [3/4] leanchecker: replay both modules into a fresh kernel'
Invoke-Toolchain 'leanchecker' @('leanchecker', '-v', 'ClosedFormFull', 'RedTeamListDecoding') $null

Write-Host '== [4/4] leanchecker --fresh: re-check Init, ClosedFormFull and RedTeamListDecoding from scratch'
Invoke-Toolchain 'leanchecker --fresh' @('leanchecker', '-v', '--fresh', 'RedTeamListDecoding') $null

Write-Host 'VERIFY: PASS'
exit 0
