# Builds the vmx-probe UEFI app and runs it under QEMU/WHPX (docs/PLAN.md section 7.4 flags).
# Usage: .\run.ps1 [-Cpu host,-vmx|max,-vmx|host] [-Accel whpx[,...]] [-Mode all|bsp|iommu|reset-*] [-Reboot]
#                 [-QemuDir <dir>] [-Name <run>]
[CmdletBinding()]
param(
    [string]$QemuDir = (Join-Path $env:LOCALAPPDATA 'hv\tools\qemu\11.1.0'),
    [string]$Cpu = 'host',
    [string]$Accel = 'whpx',
    [string]$VarsTemplate = '',
    [int]$Smp = 4,
    [string]$Mem = '2G',
    [string]$Mode = 'all',
    [switch]$Reboot,
    [switch]$NoBuild,
    [switch]$NoIommu,
    [int]$TimeoutSec = 300,
    [string]$Name = '',
    [string[]]$Extra = @()
)
$ErrorActionPreference = 'Stop'
$probe = $PSScriptRoot
$target = Join-Path $probe 'target'

if (-not $NoBuild) {
    Push-Location $probe
    try {
        cargo +1.100.0 build --release -j 8
        if ($LASTEXITCODE -ne 0) { throw "cargo build failed ($LASTEXITCODE)" }
    } finally { Pop-Location }
}

if (-not $Name) { $Name = "$Cpu-$Mode-" + (Get-Date -Format 'yyyyMMdd-HHmmss') }
$run = Join-Path $target "runs\$Name"
$esp = Join-Path $run 'esp'
New-Item -ItemType Directory -Force (Join-Path $esp 'EFI\BOOT') | Out-Null
Copy-Item (Join-Path $target 'x86_64-unknown-uefi\release\vmx-probe.efi') (Join-Path $esp 'EFI\BOOT\BOOTX64.EFI')
Set-Content -NoNewline -Encoding ascii (Join-Path $esp 'vmx-probe.cfg') $Mode
$vars = Join-Path $run 'ovmf-vars.fd'
if (-not $VarsTemplate) { $VarsTemplate = Join-Path $QemuDir 'share\edk2-i386-vars.fd' }
Copy-Item $VarsTemplate $vars
$serial = Join-Path $run 'serial.log'

$qemuArgs = @(
    '-accel', $Accel, '-machine', 'q35', '-cpu', $Cpu, '-smp', "$Smp", '-m', $Mem,
    '-drive', "if=pflash,format=raw,readonly=on,file=$(Join-Path $QemuDir 'share\edk2-x86_64-code.fd')",
    '-drive', "if=pflash,format=raw,file=$vars"
)
if (-not $NoIommu) { $qemuArgs += @('-device', 'intel-iommu,intremap=off', '-device', 'edu,dma_mask=0xffffffffffffffff') }
$qemuArgs += @(
    '-drive', "if=none,id=esp,format=raw,readonly=on,file=fat:$esp",
    '-device', 'nvme,serial=hvesp,drive=esp',
    '-nic', 'none',
    '-serial', "file:$serial",
    '-device', 'isa-debug-exit,iobase=0xf4,iosize=0x04',
    '-display', 'none'
)
if (-not $Reboot) { $qemuArgs += '-no-reboot' }
$qemuArgs += $Extra

$exe = Join-Path $QemuDir 'qemu-system-x86_64.exe'
Set-Content -Encoding utf8 (Join-Path $run 'cmdline.txt') ("$exe " + ($qemuArgs -join ' '))
$argLine = ($qemuArgs | ForEach-Object { if ($_ -match '\s') { '"' + $_ + '"' } else { $_ } }) -join ' '
$started = Get-Date
$proc = Start-Process -FilePath $exe -ArgumentList $argLine -PassThru -NoNewWindow `
    -RedirectStandardError (Join-Path $run 'qemu-stderr.txt') -RedirectStandardOutput (Join-Path $run 'qemu-stdout.txt')
if (-not $proc.WaitForExit($TimeoutSec * 1000)) {
    Stop-Process -Id $proc.Id -Force
    $code = 'timeout'
} else {
    $code = $proc.ExitCode
}
$secs = [int]((Get-Date) - $started).TotalSeconds
"run=$run exit=$code seconds=$secs (isa-debug-exit: 33 = probe finished, 35 = probe aborted)"
