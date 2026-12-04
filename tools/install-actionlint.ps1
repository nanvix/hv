#Requires -Version 5.1
<#
.SYNOPSIS
Installs the pinned actionlint release, which `cargo xtask lint` runs on the workflows.

.DESCRIPTION
The version and checksum come from tools/versions.toml. The layout under the tools root is:

    actionlint\<version>\   actionlint.exe

An existing install that passes validation is left untouched. An invalid one is an error unless
-Force is given, which reinstalls it. Downloads are cached in -DownloadDir.

.EXAMPLE
tools\install-actionlint.ps1 -ToolsRoot C:\scratch\tools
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
$version = Get-HvPin actionlint version -Versions $versions
$asset = Get-HvPin actionlint windows-asset -Versions $versions

function Get-ActionlintProblem([string] $Dir) {
    $exe = Join-Path $Dir 'actionlint.exe'
    if (-not (Test-Path -LiteralPath $exe)) {
        return "missing $exe"
    }
    $probe = Invoke-HvProbe $exe '--version'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    # --version's first line is the bare version.
    if (($probe.Output.Trim() -split '\r?\n')[0] -ne $version) {
        return "actionlint --version doesn't report $version`: $($probe.Output.Trim())"
    }
    $null
}

$populate = {
    param($staging)
    $zip = Save-HvDownload -Url "https://github.com/rhysd/actionlint/releases/download/v$version/$asset" `
        -FileName $asset -Algorithm SHA256 -DownloadDir $DownloadDir `
        -Hash (Get-HvPin actionlint windows-sha256 -Versions $versions)
    Expand-Archive -LiteralPath $zip -DestinationPath $staging
}
Install-HvTool actionlint -GetProblem ${function:Get-ActionlintProblem} -Populate $populate -ToolsRoot $ToolsRoot `
    -Versions $versions -Force:$Force | Out-Null
