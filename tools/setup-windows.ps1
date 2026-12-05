#Requires -Version 5.1
<#
.SYNOPSIS
Sets up or checks the hv development environment on Windows (docs/dev-setup.md).

.DESCRIPTION
Without -Check, installs whatever is missing (the Rust toolchain and targets, Verus and verusfmt,
actionlint, QEMU, the pinned Docker images, and the clone's git line-ending config) and then runs the
checks.
With -Check, only runs the checks. Either way it prints a table of the checks and exits non-zero if
any of them fails. Nothing here needs admin rights; a failing check names the action to take.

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
$buildImage = "$(Get-HvPin azurelinux build-image -Versions $versions)@$(Get-HvPin azurelinux build-image-digest -Versions $versions)"
# cargo xtask images runs the Image Customizer by its pinned digest, which its tag may no longer name.
$customizer = "$(Get-HvPin azurelinux image-customizer -Versions $versions)@$(Get-HvPin azurelinux image-customizer-digest -Versions $versions)"
$images = $buildImage, $customizer

function Get-ProbeOutput([string] $Exe, [string[]] $Arguments) {
    # The trimmed output of a tool that must start and succeed; otherwise the check fails with
    # Invoke-HvProbe's reason, which carries the exit code and the output.
    $probe = Invoke-HvProbe $Exe $Arguments
    if ($probe.Problem) {
        throw $probe.Problem
    }
    $probe.Output.Trim()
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
    $hostTriple = [regex]::Match((Get-ProbeOutput rustup 'show'), '(?m)^Default host: (\S+)').Groups[1].Value
    if (-not $hostTriple) {
        throw "rustup show doesn't name the default host"
    }
    $name = "$rust-$hostTriple"
    if ((Get-ProbeOutput rustup 'toolchain', 'list') -notmatch "(?m)^$([regex]::Escape($name))(\s|$)") {
        return $null
    }
    $installed = { param($kind) (Get-ProbeOutput rustup $kind, 'list', '--installed', '--toolchain', $name) -split '\r?\n' }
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
    $output = Get-ProbeOutput $exe '--version'
    if ($output -notmatch "Version: $([regex]::Escape($version))\s") {
        throw "verus --version doesn't report $($version): $output"
    }
    $z3 = Get-HvPin verus z3 -Versions $versions
    $output = Get-ProbeOutput (Get-ToolExe verus 'verus-x86-win\z3.exe') '--version'
    if ($output -notmatch "Z3 version $([regex]::Escape($z3))\s") {
        throw "the bundled z3 --version doesn't report $($z3): $output"
    }
    $result = Invoke-HvProbe $exe (Join-Path $work 'hello.rs')
    if ($result.Problem -or $result.Output -notmatch 'verification results:: (\d+) verified, 0 errors') {
        throw "the hello-world proof doesn't verify: $(if ($result.Problem) { $result.Problem } else { $result.Output.Trim() })"
    }
    "$version with Z3 $z3; the hello-world proof verifies"
}

function Test-Verusfmt {
    $exe = Get-ToolExe verusfmt 'verusfmt.exe'
    $version = Get-HvPin verusfmt version -Versions $versions
    $output = Get-ProbeOutput $exe '--version'
    if ($output -ne "verusfmt $version") {
        throw "verusfmt --version doesn't report $($version): $output"
    }
    $result = Invoke-HvProbe $exe '--check', (Join-Path $work 'hello.rs')
    if ($result.Problem) {
        throw "verusfmt --check rejects the hello-world proof: $($result.Problem)"
    }
    "$version; accepts the hello-world proof"
}

function Test-Actionlint {
    $exe = Get-ToolExe actionlint 'actionlint.exe'
    $version = Get-HvPin actionlint version -Versions $versions
    # --version's first line is the bare version.
    $output = Get-ProbeOutput $exe '--version'
    if (($output -split '\r?\n')[0] -ne $version) {
        throw "actionlint --version doesn't report $($version): $output"
    }
    $version
}

function Test-Qemu {
    $exe = Get-ToolExe qemu 'qemu-system-x86_64.exe'
    $expected = "version $(Get-HvPin qemu version -Versions $versions) ($(Get-HvPin qemu build -Versions $versions))"
    $output = Get-ProbeOutput $exe '--version'
    if (-not $output.Contains($expected)) {
        throw "qemu-system-x86_64 --version doesn't report $($expected): $output"
    }
    $accelerators = (Get-ProbeOutput $exe '-accel', 'help') -split '\r?\n' | ForEach-Object { $_.Trim() }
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
    # hv needs a guest with VMX: with +vmx,enforce, QEMU exits at once if WHPX can't expose it. QEMU
    # splits -drive values at commas, so commas in the paths are doubled.
    $code = (Join-Path $share 'edk2-x86_64-code.fd') -replace ',', ',,'
    $arguments = '-accel', 'whpx', '-machine', 'q35', '-cpu', 'host,+vmx,enforce', '-m', '512', '-nic', 'none',
        '-display', 'none', '-monitor', 'none', '-no-reboot', '-serial', "file:$serial",
        '-drive', "if=pflash,format=raw,readonly=on,file=$code",
        '-drive', "if=pflash,format=raw,file=$($vars -replace ',', ',,')"
    $quoted = ($arguments | ForEach-Object { if ($_ -match '\s') { "`"$_`"" } else { $_ } }) -join ' '
    $qemu = Start-Process -FilePath $exe -ArgumentList $quoted -PassThru -NoNewWindow -RedirectStandardError $stderr
    # Reading the handle now keeps ExitCode available after the process exits.
    $null = $qemu.Handle
    $timer = [Diagnostics.Stopwatch]::StartNew()
    try {
        while ($timer.Elapsed.TotalSeconds -lt 120 -and -not $qemu.HasExited) {
            # OVMF builds without the UEFI shell stop in the boot manager when nothing is bootable.
            if ((Test-Path -LiteralPath $serial) -and (Get-Content -Raw -LiteralPath $serial) -match 'Shell>|BdsDxe: No bootable option') {
                return "OVMF reaches its boot manager under WHPX with -cpu host and VMX, in $([int] $timer.Elapsed.TotalSeconds) s"
            }
            Start-Sleep -Milliseconds 500
        }
        $why = if ($qemu.HasExited) { "QEMU exited with $(Format-HvExitCode $qemu.ExitCode)" } else { 'no boot manager in 120 s' }
    } finally {
        if (-not $qemu.HasExited) {
            Stop-Process -Id $qemu.Id -Force
        }
        $qemu.WaitForExit()
    }
    throw "OVMF didn't reach its boot manager under WHPX with -cpu host,+vmx,enforce ($why): $((Get-Content -Raw -LiteralPath $stderr) -replace '\s+', ' ')"
}

function Test-Docker {
    $result = Invoke-HvProbe docker 'version', '--format', '{{.Server.Os}} {{.Server.Version}}'
    if ($result.Problem) {
        throw "the Docker engine doesn't respond; start Docker Desktop: $($result.Problem)"
    }
    $engine = $result.Output.Trim()
    if ($engine -notmatch '^linux ') {
        throw "Docker runs the $engine engine; switch Docker Desktop to Linux containers"
    }
    "Linux engine $($engine -replace '^linux ', '')"
}

function Test-DockerImages {
    $missing = $images | Where-Object { (Invoke-HvProbe docker 'image', 'inspect', $_).ExitCode -ne 0 }
    if ($missing) {
        throw "not pulled: $($missing -join ', '); run tools\setup-windows.ps1 to pull them"
    }
    "pulled $(($images -replace '@.*$', ' (by digest)') -join ' and ')"
}

function Test-LoopDevice {
    # The build image has no losetup, so the throwaway container installs it first. Exit code 3 means
    # that install failed; dnf5's errors stay on stderr.
    $script = 'dnf5 install -y -q --setopt=install_weak_deps=False util-linux-core >/dev/null || exit 3; ' +
        'truncate -s 16M /tmp/loop.img && dev=$(losetup --find --show /tmp/loop.img) && losetup --detach $dev && echo $dev'
    $result = Invoke-HvProbe docker 'run', '--rm', '--privileged', '--name', "hv-setup-check-$PID", $buildImage, 'sh', '-c', $script
    $output = $result.Output.Trim()
    if ($result.ExitCode -eq 3) {
        throw "the container couldn't install losetup (util-linux-core) with dnf5: $output"
    }
    $device = [regex]::Match($output, '/dev/loop\d+')
    if ($result.Problem -or -not $device.Success) {
        throw "a privileged container can't attach a loop device; allow privileged containers in Docker Desktop: $(if ($result.Problem) { $result.Problem } else { $output })"
    }
    "a privileged $($buildImage -replace '@.*$', '') container attached and detached $($device.Value)"
}

function Test-GitConfig {
    # git config --get exits with 1 when the key isn't set.
    $result = Invoke-HvProbe git '-C', $repo, 'config', '--local', '--get', 'core.autocrlf'
    if ($result.ExitCode -eq 1) {
        throw "core.autocrlf isn't set in the clone's config, so the global one applies; run tools\setup-windows.ps1 to set it to false"
    }
    if ($result.Problem) {
        throw $result.Problem
    }
    $value = $result.Output.Trim()
    if ($value -ne 'false') {
        throw "core.autocrlf is '$value' in the clone's config; run tools\setup-windows.ps1 to set it to false"
    }
    'core.autocrlf = false in the clone, so .gitattributes alone decides line endings'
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
    & (Join-Path $PSScriptRoot 'install-actionlint.ps1') -ToolsRoot $ToolsRoot -DownloadDir $DownloadDir
    & (Join-Path $PSScriptRoot 'install-qemu.ps1') -ToolsRoot $ToolsRoot -DownloadDir $DownloadDir
    # Pulls stream their progress to the console, so they don't go through Invoke-HvProbe, which
    # captures output; without a redirection, stderr doesn't become an error in Windows PowerShell.
    foreach ($image in $images) {
        if ((Invoke-HvProbe docker 'image', 'inspect', $image).ExitCode -ne 0) {
            & docker pull $image
            if ($LASTEXITCODE -ne 0) {
                Write-Warning "docker pull $image failed; the checks below say why"
            }
        }
    }
    $result = Invoke-HvProbe git '-C', $repo, 'config', '--local', 'core.autocrlf', 'false'
    if ($result.Problem) {
        Write-Warning "git couldn't set core.autocrlf in the clone: $($result.Problem)"
    }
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
    'actionlint' = ${function:Test-Actionlint}
    'QEMU' = ${function:Test-Qemu}
    'OVMF boot (WHPX)' = ${function:Test-Ovmf}
    'Docker engine' = ${function:Test-Docker}
    'Docker images' = ${function:Test-DockerImages}
    'Privileged loop device' = ${function:Test-LoopDevice}
    'Git line endings' = ${function:Test-GitConfig}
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
