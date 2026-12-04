# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds the throwaway svm-probe and runs it under QEMU TCG with nested SVM, on the QEMU that
# tools/versions.toml pins (docs/nested-svm-probe.md). Usage: .\run.ps1 [-Cpu <model,flags>] [-NoBuild]
# [-QemuDir <dir>]
[CmdletBinding()]
param(
    [string]$Cpu = 'max,+svm,+npt',
    [string]$Mem = '256M',
    [int]$TimeoutSec = 120,
    [string]$QemuDir = '',
    [switch]$NoBuild
)
$ErrorActionPreference = 'Stop'
if (-not $QemuDir) {
    Import-Module (Join-Path $PSScriptRoot '..\..\..\tools\HvTools.psm1') -Force
    $QemuDir = Get-HvToolDir qemu
}
$qemu = Join-Path $QemuDir 'qemu-system-x86_64.exe'
$target = Join-Path $PSScriptRoot 'target'

if (-not $NoBuild) {
    Push-Location $PSScriptRoot
    try {
        cargo build --target x86_64-unknown-none
        if ($LASTEXITCODE -ne 0) { throw "cargo build failed ($LASTEXITCODE)" }
    } finally { Pop-Location }
}

$run = Join-Path $target ('runs\' + (Get-Date -Format 'yyyyMMdd-HHmmss'))
New-Item -ItemType Directory -Force $run | Out-Null
$serial = Join-Path $run 'serial.log'
$qemuArgs = @(
    '-accel', 'tcg', '-machine', 'q35', '-cpu', $Cpu, '-smp', '1', '-m', $Mem,
    '-kernel', (Join-Path $target 'x86_64-unknown-none\debug\svm-probe'),
    '-serial', "file:$serial", '-device', 'isa-debug-exit,iobase=0xf4,iosize=0x04',
    '-display', 'none', '-monitor', 'none', '-nic', 'none', '-no-reboot'
)
Set-Content -Encoding utf8 (Join-Path $run 'cmdline.txt') ("$qemu " + ($qemuArgs -join ' '))
# Start-Process joins its arguments with spaces, so quote any that hold one, such as a path.
$argLine = ($qemuArgs | ForEach-Object { if ($_ -match '\s') { '"' + $_ + '"' } else { $_ } }) -join ' '
$started = Get-Date
$proc = Start-Process -FilePath $qemu -ArgumentList $argLine -PassThru -NoNewWindow `
    -RedirectStandardError (Join-Path $run 'qemu-stderr.txt')
if ($proc.WaitForExit($TimeoutSec * 1000)) { $code = $proc.ExitCode } else {
    Stop-Process -Id $proc.Id -Force
    $code = 'timeout'
}
$seconds = [math]::Round(((Get-Date) - $started).TotalSeconds, 1)
Get-Content $serial
"run=$run exit=$code seconds=$seconds (33: every check passed, 35: some failed)"
