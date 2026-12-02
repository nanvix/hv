#Requires -Version 5.1
<#
.SYNOPSIS
Installs the pinned Verus release (with its bundled Z3) and verusfmt.

.DESCRIPTION
The versions and checksums come from tools/versions.toml. The layout under the tools root is:

    verus\<version>\verus-x86-win\   verus.exe, cargo-verus.exe, z3.exe, vstd
    verusfmt\<version>\              verusfmt.exe

An existing install that passes validation is left untouched. An invalid one is an error unless
-Force is given, which reinstalls it. Downloads are cached in -DownloadDir.

.EXAMPLE
tools\install-verus.ps1 -ToolsRoot C:\scratch\tools
#>
[CmdletBinding()]
param(
    [string] $ToolsRoot = (Join-Path $env:LOCALAPPDATA 'hv\tools'),
    [string] $DownloadDir = (Join-Path $env:LOCALAPPDATA 'hv\downloads'),
    [switch] $Force
)

$ErrorActionPreference = 'Stop'
Import-Module (Join-Path $PSScriptRoot 'HvTools.psm1') -Force
$versions = Read-HvVersions

function Get-VersionProblem([string] $Exe, [string] $Pattern, [string] $Expected) {
    if (-not (Test-Path -LiteralPath $Exe)) {
        return "missing $Exe"
    }
    $probe = Invoke-HvProbe $Exe '--version'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    if ($probe.Output -notmatch $Pattern) {
        return "$(Split-Path -Leaf $Exe) --version doesn't report $Expected`: $($probe.Output.Trim())"
    }
    $null
}

function Get-VerusProblem([string] $Dir) {
    $bin = Join-Path $Dir 'verus-x86-win'
    foreach ($file in 'cargo-verus.exe', 'rust_verify.exe', 'vstd.vir') {
        if (-not (Test-Path -LiteralPath (Join-Path $bin $file))) {
            return "missing $file"
        }
    }
    $version = Get-HvPin verus version -Versions $versions
    $problem = Get-VersionProblem (Join-Path $bin 'verus.exe') "Version: $([regex]::Escape($version))\s" $version
    if ($null -ne $problem) {
        return "$problem (Verus needs the Rust $(Get-HvPin verus rust-toolchain -Versions $versions) toolchain)"
    }
    $z3 = Get-HvPin verus z3 -Versions $versions
    Get-VersionProblem (Join-Path $bin 'z3.exe') "Z3 version $([regex]::Escape($z3))\s" "Z3 $z3"
}

function Get-VerusfmtProblem([string] $Dir) {
    $version = Get-HvPin verusfmt version -Versions $versions
    Get-VersionProblem (Join-Path $Dir 'verusfmt.exe') "^verusfmt $([regex]::Escape($version))\s*$" $version
}

function Install-ZipTool([string] $Tool, [string] $Url, [string] $FileName, [scriptblock] $GetProblem) {
    $populate = {
        param($staging)
        $zip = Save-HvDownload -Url $Url -FileName $FileName -Algorithm SHA256 -DownloadDir $DownloadDir `
            -Hash (Get-HvPin $Tool windows-sha256 -Versions $versions)
        Expand-Archive -LiteralPath $zip -DestinationPath $staging
    }
    Install-HvTool $Tool -GetProblem $GetProblem -Populate $populate -ToolsRoot $ToolsRoot -Versions $versions `
        -Force:$Force | Out-Null
}

$verus = $versions['verus']
Install-ZipTool verus `
    "https://github.com/verus-lang/verus/releases/download/$($verus['release-tag'])/$($verus['windows-asset'])" `
    $verus['windows-asset'] ${function:Get-VerusProblem}

# The verusfmt asset name has no version, so the cached copy gets one.
$fmt = $versions['verusfmt']
Install-ZipTool verusfmt `
    "https://github.com/verus-lang/verusfmt/releases/download/v$($fmt['version'])/$($fmt['windows-asset'])" `
    ($fmt['windows-asset'] -replace '^verusfmt-', "verusfmt-$($fmt['version'])-") ${function:Get-VerusfmtProblem}
