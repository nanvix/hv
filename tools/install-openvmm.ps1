#Requires -Version 5.1
<#
.SYNOPSIS
Builds the pinned OpenVMM fork for Windows, and installs it with mu_msvm's firmware, without admin rights.

.DESCRIPTION
A Windows child's image is installed with OpenVMM on the Windows Hypervisor Platform (WHP), from the VMM and
the firmware that the child gets under hv (docs/architecture/windows-child.md). This script builds openvmm.exe
from the third_party/openvmm submodule, which must be at [openvmm] commit in tools/versions.toml, with
OpenVMM's own toolchain ([openvmm] rust-toolchain) and the pinned protoc ([protoc]). It installs it beside
mu_msvm's MSVM.fd, from the pinned release ([openvmm] mu-msvm). The layout under the tools root is:

    protoc\<version>\     bin\protoc.exe, include\
    openvmm\<commit>\     openvmm.exe, openvmm.pdb, MSVM.fd, build.json

build.json records the commit, the toolchain, mu_msvm's release, and the SHA-256 of openvmm.exe and MSVM.fd.
An install is valid while its files have those hashes and openvmm.exe reports the pinned commit.

The build needs the submodule (git submodule update --init --depth 1 third_party/openvmm), and Visual
Studio's C++ build tools, as hv's own host tools do. Cargo's build directory is -TargetDir, outside the
repository, so rebuilds after a pin bump reuse it. A first build takes about as long as OpenVMM's Linux build;
-Jobs caps Cargo's jobs.

An existing install that passes validation is left untouched. An invalid one is an error unless -Force is
given, which rebuilds it. Downloads are cached in -DownloadDir.

-Check only checks the install, as tools\new-windows-image.ps1 does before each run: it builds nothing, fails if
the install is missing or invalid, and returns its directory and build.json's record.

.EXAMPLE
tools\install-openvmm.ps1 -Jobs 8
#>
[CmdletBinding()]
param(
    [string] $ToolsRoot = (Join-Path $env:LOCALAPPDATA 'hv\tools'),
    [string] $DownloadDir = (Join-Path $env:LOCALAPPDATA 'hv\downloads'),
    [string] $TargetDir = (Join-Path $env:LOCALAPPDATA 'hv\build\openvmm'),
    [int] $Jobs = $(if ($env:HV_JOBS) { [int] $env:HV_JOBS } else { 8 }),
    [switch] $Force,
    [switch] $Check
)

$ErrorActionPreference = 'Stop'
Import-Module (Join-Path $PSScriptRoot 'HvTools.psm1') -Force
# The build runs in the submodule's directory, and cargo and protoc in processes of their own, so every directory
# is made absolute, against PowerShell's location, first.
$ToolsRoot, $DownloadDir, $TargetDir = $ToolsRoot, $DownloadDir, $TargetDir | ForEach-Object {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($_)
}
$versions = Read-HvVersions
$commit = Get-HvPin openvmm commit -Versions $versions
$toolchain = Get-HvPin openvmm rust-toolchain -Versions $versions
$msvm = Get-HvPin openvmm mu-msvm -Versions $versions
$msvmAsset = Get-HvPin openvmm mu-msvm-asset -Versions $versions
$protocVersion = Get-HvPin protoc version -Versions $versions
$source = Join-Path (Split-Path -Parent $PSScriptRoot) 'third_party\openvmm'

function Get-ProtocProblem([string] $Dir) {
    $probe = Invoke-HvProbe (Join-Path $Dir 'bin\protoc.exe') '--version'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    if ($probe.Output.Trim() -ne "libprotoc $protocVersion") {
        return "protoc --version doesn't report $protocVersion`: $($probe.Output.Trim())"
    }
    $null
}

function Get-Sha256([string] $Path) {
    (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Get-OpenvmmProblem([string] $Dir) {
    $record = Join-Path $Dir 'build.json'
    if (-not (Test-Path -LiteralPath $record)) {
        return "missing $record"
    }
    # A record that doesn't parse is a problem like any other, which -Force replaces.
    try {
        $build = Get-Content -Raw -LiteralPath $record | ConvertFrom-Json
    } catch {
        return "build.json doesn't parse: $($_.Exception.Message)"
    }
    $pinned = @{ 'commit' = $commit; 'rust-toolchain' = $toolchain; 'mu-msvm' = $msvm }
    foreach ($key in $pinned.Keys) {
        if ($build.$key -ne $pinned[$key]) {
            return "build.json's $key is $($build.$key), not the pinned $($pinned[$key])"
        }
    }
    foreach ($file in 'openvmm.exe', 'MSVM.fd') {
        $path = Join-Path $Dir $file
        if (-not (Test-Path -LiteralPath $path)) {
            return "missing $path"
        }
        if ((Get-Sha256 $path) -ne $build.sha256.$file) {
            return "$file's SHA-256 isn't the one that build.json records"
        }
    }
    $probe = Invoke-HvProbe (Join-Path $Dir 'openvmm.exe') '--version'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    # The version names the commit that the binary was built from.
    if ($probe.Output -notmatch "(?m)^commit:\s+$commit\s*$") {
        return "openvmm.exe --version doesn't report commit $commit`: $($probe.Output.Trim())"
    }
    $null
}

if ($Check) {
    $dir = Get-HvToolDir openvmm -ToolsRoot $ToolsRoot -Versions $versions -Version $commit
    if (-not (Test-Path -LiteralPath $dir)) {
        throw "No OpenVMM install of the pinned commit at ${dir}: run tools\install-openvmm.ps1"
    }
    $problem = Get-OpenvmmProblem $dir
    if ($null -ne $problem) {
        throw "$dir isn't a valid OpenVMM install ($problem): rerun tools\install-openvmm.ps1 -Force"
    }
    return [pscustomobject]@{
        Dir = $dir
        Build = Get-Content -Raw -LiteralPath (Join-Path $dir 'build.json') | ConvertFrom-Json
    }
}

$protocAsset = Get-HvPin protoc asset -Versions $versions
$protoc = Install-HvTool protoc -ToolsRoot $ToolsRoot -Versions $versions -Force:$Force `
    -GetProblem ${function:Get-ProtocProblem} -Populate {
        param($staging)
        $zip = Save-HvDownload -FileName $protocAsset -Algorithm SHA256 `
            -Url "https://github.com/protocolbuffers/protobuf/releases/download/v$protocVersion/$protocAsset" `
            -Hash (Get-HvPin protoc sha256 -Versions $versions) -DownloadDir $DownloadDir
        Expand-Archive -LiteralPath $zip -DestinationPath $staging
    }

$populate = {
    param($staging)
    if (-not (Test-Path -LiteralPath (Join-Path $source 'Cargo.toml'))) {
        throw "$source is empty: run git submodule update --init --depth 1 third_party/openvmm"
    }
    $head = (& git -C $source rev-parse HEAD).Trim()
    if ($head -ne $commit) {
        throw ("third_party/openvmm is at $head, but tools/versions.toml pins ${commit}: run git submodule update " +
            '--init --depth 1 third_party/openvmm')
    }
    if (& git -C $source status --porcelain --untracked-files=no) {
        throw "third_party/openvmm has local changes, so the build wouldn't be the pinned commit's"
    }
    & rustup run $toolchain cargo --version | Out-Null
    if ($LASTEXITCODE -ne 0) {
        & rustup toolchain install $toolchain --profile minimal --no-self-update
        if ($LASTEXITCODE -ne 0) { throw "rustup couldn't install the $toolchain toolchain" }
    }
    # OpenVMM's cargo configuration points PROTOC at its own package cache, which only its flowey fills;
    # the environment wins over it. The caller's shell gets its own values back, so that a later cargo build there
    # doesn't build into OpenVMM's directory.
    $saved = @{ PROTOC = $env:PROTOC; CARGO_TARGET_DIR = $env:CARGO_TARGET_DIR }
    $env:PROTOC = Join-Path $protoc 'bin\protoc.exe'
    $env:CARGO_TARGET_DIR = $TargetDir
    Push-Location $source
    try {
        & cargo "+$toolchain" build --locked --release -j $Jobs --target x86_64-pc-windows-msvc -p openvmm
        if ($LASTEXITCODE -ne 0) { throw "OpenVMM's build failed (cargo exited with $LASTEXITCODE)" }
    } finally {
        Pop-Location
        foreach ($name in $saved.Keys) {
            if ($null -eq $saved[$name]) {
                Remove-Item -LiteralPath "env:$name" -ErrorAction SilentlyContinue
            } else {
                Set-Item -LiteralPath "env:$name" -Value $saved[$name]
            }
        }
    }
    $release = Join-Path $TargetDir 'x86_64-pc-windows-msvc\release'
    Copy-Item -LiteralPath (Join-Path $release 'openvmm.exe'), (Join-Path $release 'openvmm.pdb') -Destination $staging

    $archive = Save-HvDownload -FileName "mu_msvm-$msvm-$msvmAsset" -Algorithm SHA256 `
        -Url "https://github.com/microsoft/mu_msvm/releases/download/v$msvm/$msvmAsset" `
        -Hash (Get-HvPin openvmm mu-msvm-sha256 -Versions $versions) -DownloadDir $DownloadDir
    $unpack = Join-Path $staging 'mu_msvm'
    New-Item -ItemType Directory -Path $unpack | Out-Null
    & tar.exe -xzf $archive -C $unpack FV/MSVM.fd
    if ($LASTEXITCODE -ne 0) { throw "tar couldn't take FV/MSVM.fd from $archive" }
    Move-Item -LiteralPath (Join-Path $unpack 'FV\MSVM.fd') -Destination $staging
    Remove-Item -Recurse -Force -LiteralPath $unpack

    [ordered]@{
        'commit' = $commit
        'rust-toolchain' = $toolchain
        'mu-msvm' = $msvm
        'sha256' = [ordered]@{
            'openvmm.exe' = Get-Sha256 (Join-Path $staging 'openvmm.exe')
            'MSVM.fd' = Get-Sha256 (Join-Path $staging 'MSVM.fd')
        }
    } | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $staging 'build.json') -Encoding ascii
}
$dir = Install-HvTool openvmm -Version $commit -GetProblem ${function:Get-OpenvmmProblem} -Populate $populate `
    -ToolsRoot $ToolsRoot -Versions $versions -Force:$Force
Get-Content -Raw -LiteralPath (Join-Path $dir 'build.json')
