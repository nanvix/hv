# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds the probe and runs it for -Minutes in QEMU, on the machine that xtask gives its SVM
# scenarios (xtask/src/qemu.rs): WHPX's nested SVM on an AMD host (-cpu host), or TCG's (-cpu
# max,+svm,+npt), with QEMU found as xtask finds it ($HV_QEMU_DIR, else tools/versions.toml's pin).
# Each run gets a directory under the clone's target\wrong-reads, with COM1's log (serial.log) and
# QEMU's command line. The probe looks for the failure that docs/testing.md's "Wrong reads under
# nested WHPX" describes. -Inject has it show what it reports: a transient mismatch, an exception,
# and an L2 exit. -L1Only runs no L2, which tells whether the wrong reads need nested SVM.
# Usage: .\run.ps1 [-Accel whpx|tcg] [-Minutes <n>] [-Inject] [-L1Only] [-NoBuild]
[CmdletBinding()]
param(
    [ValidateSet('whpx', 'tcg')] [string]$Accel = 'whpx',
    [double]$Minutes = 60,
    [switch]$Inject,
    [switch]$L1Only,
    [switch]$NoBuild
)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '..\..\..')).Path
$qemuDir = $env:HV_QEMU_DIR
if (-not $qemuDir) {
    Import-Module (Join-Path $repo 'tools\HvTools.psm1') -Force
    $qemuDir = Get-HvToolDir qemu
}
$qemu = Join-Path $qemuDir 'qemu-system-x86_64.exe'
if (-not $NoBuild) {
    Push-Location $PSScriptRoot
    try {
        cargo build --release --target x86_64-unknown-none
        if ($LASTEXITCODE -ne 0) { throw "cargo build failed ($LASTEXITCODE)" }
    } finally { Pop-Location }
}
$elf = Join-Path $PSScriptRoot 'target\x86_64-unknown-none\release\whpx-wrong-reads'
$run = Join-Path $repo ('target\wrong-reads\' + (Get-Date -Format 'yyyyMMdd-HHmmss') + "-$Accel")
New-Item -ItemType Directory -Force $run | Out-Null
$seconds = [int][math]::Ceiling($Minutes * 60)
$cmdline = "seconds=$seconds cpus=4" + $(if ($Inject) { ' inject' }) + $(if ($L1Only) { ' l1-only' })
$cpu = if ($Accel -eq 'whpx') { 'host' } else { 'max,+svm,+npt' }
# xtask's machine for an SVM scenario of 4 CPUs and 4 GiB, with the probe as its kernel and COM2 unused.
$qemuArgs = @(
    '-accel', $Accel, '-machine', 'q35', '-cpu', $cpu, '-smp', '4', '-m', '4096M',
    '-device', 'intel-iommu,intremap=off', '-kernel', $elf, '-append', $cmdline,
    '-nic', 'none', '-serial', 'file:serial.log', '-serial', 'file:com2.log',
    '-device', 'isa-debug-exit,iobase=0xf4,iosize=0x04', '-display', 'none', '-monitor', 'none',
    '-no-reboot'
)
Set-Content -Encoding utf8 (Join-Path $run 'cmdline.txt') ("$qemu " + ($qemuArgs -join ' '))
# Start-Process joins its arguments with spaces, so quote any that hold one, such as a path.
$argLine = ($qemuArgs | ForEach-Object { if ($_ -match '\s') { '"' + $_ + '"' } else { $_ } }) -join ' '
$proc = Start-Process -FilePath $qemu -ArgumentList $argLine -WorkingDirectory $run -PassThru `
    -NoNewWindow -RedirectStandardError (Join-Path $run 'qemu-stderr.txt')
$null = $proc.Handle
# The probe ends the run itself; a QEMU that outlives its time by a tenth and 2 minutes is stopped.
if ($proc.WaitForExit([int]($seconds * 1.1 + 120) * 1000)) { $code = $proc.ExitCode } else {
    Stop-Process -Id $proc.Id -Force
    $code = 'stopped'
}
$serial = Join-Path $run 'serial.log'
# A QEMU that fails before it opens its serial ports leaves no log, and its exit code says why.
$lines = @(Select-String -Path $serial -Pattern '^wrr: (?!beat)' -ErrorAction SilentlyContinue | ForEach-Object Line)
$lines
# 33, with its done line: every CPU checked to the end, nothing read wrong, and no exception came. 35: not so, as
# the log says. Anything else is no verdict, such as 0, when the guest reset, as on a triple fault.
$verdict = if ($code -eq 33 -and $lines -match '^wrr: done ') { 'clean' } elseif ($code -eq 35) { 'not clean' } else { 'no verdict' }
$status = switch ($verdict) { 'clean' { 0 } 'not clean' { 1 } default { 2 } }
if ($Inject) {
    # The self-test is complete if the log has the reports that it's there to show, not only the probe's word. Its
    # run is never clean, so it passes if it's complete and ended with 35.
    $at = $lines -match '^wrr: inject cpu=1: .* at 0x' -replace '^.* at (0x[0-9a-f]+).*$', '$1'
    $wanted = @("^wrr: mismatch .* at=$at .* wrong=copy ", '^wrr: exception cpu=1 vector=6 ', '^wrr: inject cpu=1: done$')
    if (-not $L1Only) { $wanted += '^wrr: l2-exit cpu=2 code=0x46 ', '^wrr: inject cpu=2: done$' }
    $missing = @($wanted | Where-Object { -not ($lines -match $_) })
    'self-test: ' + $(if ($missing) { "incomplete: no line in the log like $($missing -join ', or like ')" } else { 'complete' })
    if ($missing) { $status = [math]::Max($status, 1) } elseif ($code -eq 35) { $status = 0 }
}
"run=$run exit=$code verdict: $verdict"
exit $status
