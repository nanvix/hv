#Requires -Version 5.1
<#
.SYNOPSIS
Installs the pinned QEMU for Windows build without admin rights.

.DESCRIPTION
The QEMU installer is an NSIS package that requires elevation, so this script unpacks it with 7-Zip
instead of running it. The versions and checksums come from tools/versions.toml. The layout under
the tools root is:

    7zip\<version>\   7z.exe, 7z.dll
    qemu\<version>\   qemu-system-x86_64.exe, qemu-img.exe, share\edk2-x86_64-code.fd, ...

When [qemu] pins a fallback-version, the script installs that build too, as qemu\<fallback-version>\,
and copies the pinned fallback-files from it into the pinned build, whose installer lacks them.

An existing install that passes validation is left untouched. An invalid one is an error unless
-Force is given, which reinstalls it. Downloads are cached in -DownloadDir.

.EXAMPLE
tools\install-qemu.ps1 -ToolsRoot C:\scratch\tools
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
$sevenZip = $versions['7zip']
$qemu = $versions['qemu']

function Get-MissingFile([string] $Dir, [string[]] $Files) {
    foreach ($file in $Files) {
        if (-not (Test-Path -LiteralPath (Join-Path $Dir $file))) {
            return "missing $file"
        }
    }
    $null
}

function Get-SevenZipProblem([string] $Dir) {
    $problem = Get-MissingFile $Dir '7z.exe', '7z.dll'
    if ($null -ne $problem) {
        return $problem
    }
    $probe = Invoke-HvProbe (Join-Path $Dir '7z.exe') 'i'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    if ($probe.Output -notmatch "7-Zip $([regex]::Escape($sevenZip['version'])) ") {
        return "7z.exe isn't version $($sevenZip['version']): $(($probe.Output.Trim() -split "`r?`n")[0])"
    }
    # 7z.dll provides the formats that `7z i` lists, NSIS among them.
    if ($probe.Output -notmatch '\sNsis\s') {
        return "7z.exe i lists no NSIS format, so 7z.dll is damaged"
    }
    $null
}

function Get-QemuProblem([string] $Dir) {
    $problem = Get-MissingFile $Dir 'qemu-system-x86_64.exe', 'qemu-img.exe', 'share\edk2-x86_64-code.fd', 'share\edk2-i386-vars.fd'
    if ($null -ne $problem) {
        return $problem
    }
    # $Pins is the build that Install-Qemu is installing.
    $expected = "version $($Pins['version']) ($($Pins['build']))"
    $probe = Invoke-HvProbe (Join-Path $Dir 'qemu-system-x86_64.exe') '--version'
    if ($null -ne $probe.Problem) {
        return $probe.Problem
    }
    if (-not $probe.Output.Contains($expected)) {
        return "qemu-system-x86_64 --version doesn't report $expected`: $($probe.Output.Trim())"
    }
    $null
}

# The 7-Zip installer is a 7z archive, which the standalone 7zr.exe can unpack. The full 7z.exe and
# 7z.dll inside it also read NSIS installers.
$populateSevenZip = {
    param($staging)
    $release = "https://github.com/ip7z/7zip/releases/download/$($sevenZip['version'])"
    $sevenZr = Save-HvDownload -Url "$release/7zr.exe" -FileName "7zr-$($sevenZip['version']).exe" `
        -Algorithm SHA256 -Hash $sevenZip['7zr-sha256'] -DownloadDir $DownloadDir
    $setup = Save-HvDownload -Url "$release/$($sevenZip['installer'])" -FileName $sevenZip['installer'] `
        -Algorithm SHA256 -Hash $sevenZip['installer-sha256'] -DownloadDir $DownloadDir
    & $sevenZr x -y -bso0 -bsp0 "-o$staging" $setup 7z.exe 7z.dll License.txt
    if ($LASTEXITCODE -ne 0) {
        throw "7zr.exe failed to unpack $setup"
    }
}
$sevenZipDir = Install-HvTool 7zip -GetProblem ${function:Get-SevenZipProblem} -Populate $populateSevenZip `
    -ToolsRoot $ToolsRoot -Versions $versions -Force:$Force

# Installs the QEMU build that Pins describes (version, installer, installer-sha512, build) and, when
# FilesFrom is given, copies the pinned fallback-files from that install into it. The Wayback Machine
# mirrors the installers, for when qemu.weilnetz.de is unreachable. The NSIS plugins and the
# uninstaller only make sense for a real install, so they're skipped.
function Install-Qemu([hashtable] $Pins, [string] $FilesFrom) {
    $populate = {
        param($staging)
        $year = $Pins['installer'] -replace '^qemu-w64-setup-(\d{4}).*$', '$1'
        $url = "https://qemu.weilnetz.de/w64/$year/$($Pins['installer'])"
        $installer = Save-HvDownload -Url $url, "https://web.archive.org/web/${year}id_/$url" `
            -FileName $Pins['installer'] -Algorithm SHA512 -Hash $Pins['installer-sha512'] -DownloadDir $DownloadDir
        & (Join-Path $sevenZipDir '7z.exe') x -tNsis -y -bso0 -bsp0 "-o$staging" '-x!$PLUGINSDIR' '-x!qemu-uninstall.exe' $installer
        if ($LASTEXITCODE -ne 0) {
            throw "7-Zip failed to unpack $installer"
        }
        if ($FilesFrom) {
            foreach ($file in $Pins['fallback-files'] -split ' ') {
                Copy-Item -Force -LiteralPath (Join-Path $FilesFrom $file) -Destination (Join-Path $staging $file)
            }
        }
    }
    Install-HvTool qemu -GetProblem ${function:Get-QemuProblem} -Populate $populate -ToolsRoot $ToolsRoot `
        -Versions @{ qemu = $Pins } -Force:$Force
}

$fallbackDir = $null
if ($qemu.ContainsKey('fallback-version')) {
    $fallback = @{
        'version' = $qemu['fallback-version']
        'installer' = $qemu['fallback-installer']
        'installer-sha512' = $qemu['fallback-installer-sha512']
        'build' = $qemu['fallback-build']
    }
    $fallbackDir = Install-Qemu $fallback
}
Install-Qemu $qemu $fallbackDir | Out-Null
