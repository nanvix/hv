#Requires -Version 5.1
<#
.SYNOPSIS
Sets up or checks the hv development environment on Windows (docs/dev-setup.md).

.DESCRIPTION
Without -Check, installs whatever is missing (the Rust toolchain and targets, Verus and verusfmt,
and QEMU) and then runs the checks. With -Check, only runs the checks. Either way it prints a table
of the checks and exits non-zero if any of them fails. Nothing here needs admin rights; a failing
check names the action to take.

.EXAMPLE
tools\setup-windows.ps1 -Check
#>
[CmdletBinding()]
param(
    [switch] $Check,
    [string] $ToolsRoot = (Join-Path $env:LOCALAPPDATA 'hv\tools'),
    [string] $DownloadDir = (Join-Path $env:LOCALAPPDATA 'hv\downloads')
)

$ErrorActionPreference = 'Stop'
Import-Module (Join-Path $PSScriptRoot 'HvTools.psm1') -Force
$versions = Read-HvVersions
$repo = Split-Path -Parent $PSScriptRoot
$work = Join-Path $repo 'target\setup-check'
$rust = Get-HvPin rust toolchain -Versions $versions
# rust-toolchain.toml lists the components and targets that the toolchain needs.
$toolchainFile = Get-Content -Raw -LiteralPath (Join-Path $repo 'rust-toolchain.toml')
function Get-ToolchainList([string] $Key) {
    $list = [regex]::Match($toolchainFile, "(?m)^$Key\s*=\s*\[([^\]]*)\]")
    if (-not $list.Success) {
        throw "rust-toolchain.toml has no $Key list"
    }
    [regex]::Matches($list.Groups[1].Value, '"([^"]+)"') | ForEach-Object { $_.Groups[1].Value }
}
$components = Get-ToolchainList components
$targets = Get-ToolchainList targets

function Invoke-Native([string] $Exe, [string[]] $Arguments) {
    # Native stderr must not turn into terminating errors, which Windows PowerShell 5.1 does with
    # $ErrorActionPreference = 'Stop'.
    $ErrorActionPreference = 'Continue'
    $output = & $Exe @Arguments 2>&1 | ForEach-Object { "$_" } | Out-String
    [pscustomobject]@{ ExitCode = $LASTEXITCODE; Output = $output.Trim() }
}

function Get-ToolExe([string] $Tool, [string] $RelativePath) {
    $exe = Join-Path (Get-HvToolDir $Tool -ToolsRoot $ToolsRoot -Versions $versions) $RelativePath
    if (-not (Test-Path -LiteralPath $exe)) {
        throw "$exe is missing; run tools\setup-windows.ps1 to install it"
    }
    $exe
}

function Test-Whp {
    if (-not ('HvSetup.WinHv' -as [type])) {
        Add-Type -Namespace HvSetup -Name WinHv -MemberDefinition @'
[DllImport("WinHvPlatform.dll")]
public static extern int WHvGetCapability(uint code, byte[] buffer, uint size, out uint written);
'@
    }
    $enable = 'enable it from an elevated prompt and reboot: DISM /Online /Enable-Feature /FeatureName:HypervisorPlatform /All'
    $buffer = New-Object byte[] 24
    $written = [uint32] 0
    try {
        $hr = [HvSetup.WinHv]::WHvGetCapability(0, $buffer, 4, [ref] $written)
    } catch {
        throw "WinHvPlatform.dll can't be used ($($_.Exception.GetBaseException().Message)); $enable"
    }
    if ($hr -ne 0 -or [BitConverter]::ToUInt32($buffer, 0) -ne 1) {
        throw "WHvGetCapability(HypervisorPresent) reports no hypervisor (0x$($hr.ToString('X8'))); $enable"
    }
    # WHV_PROCESSOR_FEATURES_BANKS: BanksCount, then Bank0 at offset 8 and Bank1 at offset 16.
    $buffer = New-Object byte[] 24
    $buffer[0] = 2
    $hr = [HvSetup.WinHv]::WHvGetCapability(0x1006, $buffer, 24, [ref] $written)
    if ($hr -ne 0 -or ([BitConverter]::ToUInt64($buffer, 16) -band 0x40) -eq 0) {
        throw "WHvGetCapability(ProcessorFeaturesBanks) doesn't report NestedVirtSupport (0x$($hr.ToString('X8')))"
    }
    'hypervisor present, NestedVirtSupport = 1'
}

function Get-RustToolchain {
    # The host's $rust toolchain, with its installed targets and components, or $null if it's
    # missing. Only the exact, host-qualified name keeps rustup from installing a toolchain on demand.
    $hostTriple = [regex]::Match((Invoke-Native rustup 'show').Output, '(?m)^Default host: (\S+)').Groups[1].Value
    if (-not $hostTriple) {
        throw "rustup show doesn't name the default host"
    }
    $name = "$rust-$hostTriple"
    if ((Invoke-Native rustup 'toolchain', 'list').Output -notmatch "(?m)^$([regex]::Escape($name))(\s|$)") {
        return $null
    }
    $installed = { param($kind) (Invoke-Native rustup $kind, 'list', '--installed', '--toolchain', $name).Output -split '\r?\n' }
    [pscustomobject]@{
        Name = $name
        Targets = & $installed target
        # Host components carry the host's triple, as in clippy-x86_64-pc-windows-msvc.
        Components = (& $installed component) -replace "-$([regex]::Escape($hostTriple))$", ''
    }
}

function Get-MissingRust($Toolchain) {
    [pscustomobject]@{
        Targets = @($targets | Where-Object { $Toolchain.Targets -notcontains $_ })
        Components = @($components | Where-Object { $Toolchain.Components -notcontains $_ })
    }
}

function Test-Rust {
    $toolchain = Get-RustToolchain
    if ($null -eq $toolchain) {
        throw "rustup has no $rust toolchain for this host; run tools\setup-windows.ps1 to install it"
    }
    $missing = Get-MissingRust $toolchain
    if ($missing.Targets -or $missing.Components) {
        throw "the $($toolchain.Name) toolchain lacks $(($missing.Components + $missing.Targets) -join ', '); run tools\setup-windows.ps1 to add them"
    }
    "$($toolchain.Name); components $($components -join ', '); targets $($targets -join ', ')"
}

function Test-Verus {
    $exe = Get-ToolExe verus 'verus-x86-win\verus.exe'
    $version = Get-HvPin verus version -Versions $versions
    if ((Invoke-Native $exe '--version').Output -notmatch "Version: $([regex]::Escape($version))\s") {
        throw "verus --version doesn't report $version"
    }
    $z3 = Get-HvPin verus z3 -Versions $versions
    if ((Invoke-Native (Get-ToolExe verus 'verus-x86-win\z3.exe') '--version').Output -notmatch "Z3 version $([regex]::Escape($z3))\s") {
        throw "the bundled z3 --version doesn't report $z3"
    }
    $result = Invoke-Native $exe (Join-Path $work 'hello.rs')
    if ($result.ExitCode -ne 0 -or $result.Output -notmatch 'verification results:: (\d+) verified, 0 errors') {
        throw "the hello-world proof doesn't verify: $($result.Output)"
    }
    "$version with Z3 $z3; the hello-world proof verifies"
}

function Test-Verusfmt {
    $exe = Get-ToolExe verusfmt 'verusfmt.exe'
    $version = Get-HvPin verusfmt version -Versions $versions
    if ((Invoke-Native $exe '--version').Output -ne "verusfmt $version") {
        throw "verusfmt --version doesn't report $version"
    }
    $result = Invoke-Native $exe '--check', (Join-Path $work 'hello.rs')
    if ($result.ExitCode -ne 0) {
        throw "verusfmt --check rejects the hello-world proof: $($result.Output)"
    }
    "$version; accepts the hello-world proof"
}

function Test-Qemu {
    $exe = Get-ToolExe qemu 'qemu-system-x86_64.exe'
    $expected = "version $(Get-HvPin qemu version -Versions $versions) ($(Get-HvPin qemu build -Versions $versions))"
    if (-not (Invoke-Native $exe '--version').Output.Contains($expected)) {
        throw "qemu-system-x86_64 --version doesn't report $expected"
    }
    $accelerators = (Invoke-Native $exe '-accel', 'help').Output -split '\r?\n' | ForEach-Object { $_.Trim() }
    $missing = 'whpx', 'tcg' | Where-Object { $accelerators -notcontains $_ }
    if ($missing) {
        throw "-accel help doesn't list $($missing -join ', ')"
    }
    "$expected; -accel help lists whpx and tcg"
}

function Test-Ovmf {
    $exe = Get-ToolExe qemu 'qemu-system-x86_64.exe'
    $share = Join-Path (Split-Path -Parent $exe) 'share'
    $vars = Join-Path $work 'ovmf-vars.fd'
    $serial = Join-Path $work 'ovmf-serial.log'
    $stderr = Join-Path $work 'ovmf-stderr.log'
    Copy-Item -Force -LiteralPath (Join-Path $share 'edk2-i386-vars.fd') -Destination $vars
    Remove-Item -Force -LiteralPath $serial -ErrorAction SilentlyContinue
    # QEMU splits -drive values at commas, so commas in the paths are doubled.
    $code = (Join-Path $share 'edk2-x86_64-code.fd') -replace ',', ',,'
    $arguments = '-accel', 'whpx', '-machine', 'q35', '-m', '512', '-nic', 'none', '-display', 'none',
        '-monitor', 'none', '-no-reboot', '-serial', "file:$serial",
        '-drive', "if=pflash,format=raw,readonly=on,file=$code",
        '-drive', "if=pflash,format=raw,file=$($vars -replace ',', ',,')"
    $quoted = ($arguments | ForEach-Object { if ($_ -match '\s') { "`"$_`"" } else { $_ } }) -join ' '
    $qemu = Start-Process -FilePath $exe -ArgumentList $quoted -PassThru -NoNewWindow -RedirectStandardError $stderr
    # Reading the handle now keeps ExitCode available after the process exits.
    $null = $qemu.Handle
    $timer = [Diagnostics.Stopwatch]::StartNew()
    try {
        while ($timer.Elapsed.TotalSeconds -lt 120 -and -not $qemu.HasExited) {
            if ((Test-Path -LiteralPath $serial) -and (Get-Content -Raw -LiteralPath $serial) -match 'Shell>') {
                return "OVMF reaches the UEFI shell under WHPX in $([int] $timer.Elapsed.TotalSeconds) s"
            }
            Start-Sleep -Milliseconds 500
        }
        $why = if ($qemu.HasExited) { "QEMU exited with code $($qemu.ExitCode)" } else { 'no shell prompt in 120 s' }
    } finally {
        if (-not $qemu.HasExited) {
            Stop-Process -Id $qemu.Id -Force
        }
        $qemu.WaitForExit()
    }
    throw "OVMF didn't reach the UEFI shell under WHPX ($why): $((Get-Content -Raw -LiteralPath $stderr) -replace '\s+', ' ')"
}

function Install-Missing {
    $toolchain = Get-RustToolchain
    if ($null -eq $toolchain) {
        # Without arguments, rustup installs the toolchain that rust-toolchain.toml names, with its
        # components and targets.
        Push-Location -LiteralPath $repo
        & rustup toolchain install --no-self-update
        Pop-Location
        if ($LASTEXITCODE -ne 0) {
            throw "rustup couldn't install the $rust toolchain"
        }
    } else {
        $missing = Get-MissingRust $toolchain
        foreach ($kind in 'target', 'component') {
            $names = if ($kind -eq 'target') { $missing.Targets } else { $missing.Components }
            if ($names) {
                & rustup $kind add --toolchain $toolchain.Name @names
                if ($LASTEXITCODE -ne 0) {
                    throw "rustup couldn't add the ${kind}s $($names -join ', ') to $($toolchain.Name)"
                }
            }
        }
    }
    & (Join-Path $PSScriptRoot 'install-verus.ps1') -ToolsRoot $ToolsRoot -DownloadDir $DownloadDir
    & (Join-Path $PSScriptRoot 'install-qemu.ps1') -ToolsRoot $ToolsRoot -DownloadDir $DownloadDir
}

if (-not $Check) {
    Install-Missing
}

New-Item -ItemType Directory -Force -Path $work | Out-Null
# The proof gets LF line endings, as verusfmt writes them; this script's own are CRLF.
$hello = @'
use vstd::prelude::*;

verus! {

fn max(a: u64, b: u64) -> (r: u64)
    ensures
        r >= a && r >= b,
        r == a || r == b,
{
    if a >= b {
        a
    } else {
        b
    }
}

fn main() {
    let m = max(1, 2);
    assert(m == 2);
}

} // verus!
'@ -replace "`r`n", "`n"
[IO.File]::WriteAllText((Join-Path $work 'hello.rs'), "$hello`n")

$checks = [ordered]@{
    'Windows Hypervisor Platform' = ${function:Test-Whp}
    'Rust toolchain' = ${function:Test-Rust}
    'Verus' = ${function:Test-Verus}
    'verusfmt' = ${function:Test-Verusfmt}
    'QEMU' = ${function:Test-Qemu}
    'OVMF boot (WHPX)' = ${function:Test-Ovmf}
}
$failed = 0
foreach ($name in $checks.Keys) {
    try {
        $detail = & $checks[$name]
        $status, $color = 'ok', 'Green'
    } catch {
        $detail = $_.Exception.Message
        $status, $color = 'FAIL', 'Red'
        $failed++
    }
    Write-Host ('{0,-28} ' -f $name) -NoNewline
    Write-Host ('{0,-5}' -f $status) -ForegroundColor $color -NoNewline
    Write-Host " $detail"
}
if ($failed) {
    Write-Host "$failed check(s) failed." -ForegroundColor Red
    exit 1
}
