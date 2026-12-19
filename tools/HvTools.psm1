# Shared helpers for the hv Windows setup scripts: the tools/versions.toml reader, the tools-root
# layout (%LOCALAPPDATA%\hv\tools\<tool>\<version>\), hash-pinned downloads, and validated installs.

Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

function Get-HvRoot {
    # tools\ holds the installed tools and downloads\ caches what they were installed from.
    Join-Path $env:LOCALAPPDATA 'hv'
}

function Read-HvVersions {
    # Parses the TOML subset that tools/versions.toml uses: [section] headers, key = "value" pairs,
    # comments, and blank lines. Anything else is an error, so the file can't drift out of the subset.
    param([string] $Path = (Join-Path $PSScriptRoot 'versions.toml'))
    $versions = @{}
    $section = $null
    $number = 0
    foreach ($line in Get-Content -LiteralPath $Path) {
        $number++
        if ($line -match '^\s*(#.*)?$') {
            continue
        }
        if ($line -match '^\s*\[([A-Za-z0-9_-]+)\]\s*(#.*)?$') {
            $section = $Matches[1]
            if ($versions.ContainsKey($section)) {
                throw "${Path}:${number}: duplicate section [$section]"
            }
            $versions[$section] = @{}
        } elseif ($line -match '^\s*([A-Za-z0-9_-]+)\s*=\s*"([^"\\]*)"\s*(#.*)?$') {
            if ($null -eq $section) {
                throw "${Path}:${number}: key outside a section"
            }
            if ($versions[$section].ContainsKey($Matches[1])) {
                throw "${Path}:${number}: duplicate key $($Matches[1])"
            }
            $versions[$section][$Matches[1]] = $Matches[2]
        } else {
            throw "${Path}:${number}: unsupported syntax (only [section] and key = `"value`"): $line"
        }
    }
    $versions
}

function Get-HvPin {
    # Returns [Section] Key from tools/versions.toml and fails loudly if it's missing.
    param(
        [Parameter(Mandatory)] [string] $Section,
        [Parameter(Mandatory)] [string] $Key,
        [hashtable] $Versions = (Read-HvVersions)
    )
    if (-not $Versions.ContainsKey($Section) -or -not $Versions[$Section].ContainsKey($Key)) {
        throw "tools/versions.toml has no [$Section] $Key"
    }
    $Versions[$Section][$Key]
}

function Get-HvToolDir {
    # <ToolsRoot>\<Tool>\<version>, where <version> is [<Tool>] version in tools/versions.toml, unless
    # -Version names it: OpenVMM's is its pinned commit.
    param(
        [Parameter(Mandatory)] [string] $Tool,
        [string] $ToolsRoot = (Join-Path (Get-HvRoot) 'tools'),
        [hashtable] $Versions = (Read-HvVersions),
        [string] $Version
    )
    if (-not $Version) {
        $Version = Get-HvPin $Tool 'version' -Versions $Versions
    }
    Join-Path (Join-Path $ToolsRoot $Tool) $Version
}

function Save-HvDownload {
    # Returns the cached copy of FileName if it has the pinned hash. Otherwise downloads it from the
    # first URL that yields the pinned hash; the other URLs are mirrors of the same file.
    param(
        [Parameter(Mandatory)] [string[]] $Url,
        [Parameter(Mandatory)] [string] $FileName,
        [Parameter(Mandatory)] [ValidateSet('SHA256', 'SHA512')] [string] $Algorithm,
        [Parameter(Mandatory)] [string] $Hash,
        [string] $DownloadDir = (Join-Path (Get-HvRoot) 'downloads')
    )
    $path = Join-Path $DownloadDir $FileName
    if ((Test-Path -LiteralPath $path) -and (Get-FileHash -LiteralPath $path -Algorithm $Algorithm).Hash -eq $Hash) {
        return $path
    }
    New-Item -ItemType Directory -Force -Path $DownloadDir | Out-Null
    $partial = "$path.partial"
    foreach ($source in $Url) {
        Write-Host "Downloading $source"
        & curl.exe --fail --location --silent --show-error --retry 2 --connect-timeout 30 --output $partial $source
        if ($LASTEXITCODE -ne 0) {
            Write-Warning "Download failed: $source"
            continue
        }
        $actual = (Get-FileHash -LiteralPath $partial -Algorithm $Algorithm).Hash
        if ($actual -eq $Hash) {
            Move-Item -Force -LiteralPath $partial -Destination $path
            return $path
        }
        Write-Warning "$Algorithm mismatch for ${source}: expected $Hash, got $actual"
    }
    Remove-Item -Force -LiteralPath $partial -ErrorAction SilentlyContinue
    $message = "Could not download $FileName with the pinned $Algorithm from: $($Url -join ', '). " +
        "Fetch it another way, check that its $Algorithm is $Hash, and save it as $path " +
        '(docs/dev-setup.md, "Troubleshooting")'
    throw $message
}

function Format-HvExitCode {
    # A process exit code for a message. Negative codes are NTSTATUS values, shown in hex and, for
    # the ones that a broken install causes, with their meaning.
    param([Parameter(Mandatory)] [int] $Code)
    if ($Code -ge 0) {
        return "$Code"
    }
    $hex = '0x{0:X8}' -f $Code
    $meaning = @{
        '0xC0000005' = 'an access violation'
        '0xC0000135' = 'a DLL is missing'
        '0xC0000139' = 'a DLL lacks an entry point'
        '0xC0000142' = "a DLL couldn't initialize"
    }[$hex]
    if ($meaning) { "$hex ($meaning)" } else { $hex }
}

function Invoke-HvProbe {
    # Runs a tool to check an install. Returns its exit code ($null if it can't start), its output
    # (stdout and stderr, as text), and a Problem, which is $null unless the tool can't start or exits
    # with an error. Checks report the problem instead of throwing, so -Force can still reinstall a
    # broken tool. Windows PowerShell 5.1 turns each stderr line into an error, which 'Stop' would make
    # terminating.
    param(
        [Parameter(Mandatory)] [string] $Exe,
        [string[]] $Arguments = @()
    )
    $ErrorActionPreference = 'Continue'
    $command = (@(Split-Path -Leaf $Exe) + $Arguments) -join ' '
    try {
        $output = & $Exe @Arguments 2>&1 | ForEach-Object { "$_" } | Out-String
    } catch {
        # The launch error itself, without PowerShell's position information.
        $reason = if ($_.Exception.InnerException) { $_.Exception.InnerException.Message } else { $_.Exception.Message }
        return [pscustomobject]@{ ExitCode = $null; Output = ''; Problem = "$command can't run: $reason" }
    }
    $code = $LASTEXITCODE
    $problem = $null
    if ($code -ne 0) {
        $problem = "$command exits with $(Format-HvExitCode $code): $($output.Trim())"
    }
    [pscustomobject]@{ ExitCode = $code; Output = $output; Problem = $problem }
}

function Install-HvTool {
    # Installs <ToolsRoot>\<Tool>\<version> unless it's already valid, and returns that directory.
    # GetProblem returns $null for a valid install directory, or else why it's invalid. Populate fills
    # a staging directory, which gets the final name only once it's valid, so a half-finished install
    # never appears there. An existing invalid install is replaced only with -Force.
    param(
        [Parameter(Mandatory)] [string] $Tool,
        [Parameter(Mandatory)] [scriptblock] $GetProblem,
        [Parameter(Mandatory)] [scriptblock] $Populate,
        [string] $ToolsRoot = (Join-Path (Get-HvRoot) 'tools'),
        [hashtable] $Versions = (Read-HvVersions),
        [string] $Version,
        [switch] $Force
    )
    $dir = Get-HvToolDir $Tool -ToolsRoot $ToolsRoot -Versions $Versions -Version $Version
    if (Test-Path -LiteralPath $dir) {
        $problem = & $GetProblem $dir
        if ($null -eq $problem) {
            Write-Host "$Tool is already installed at $dir"
            return $dir
        }
        if (-not $Force) {
            throw "$dir is not a valid $Tool install ($problem). Rerun with -Force to reinstall it."
        }
        Remove-Item -Recurse -Force -LiteralPath $dir
    }
    $staging = "$dir.staging"
    if (Test-Path -LiteralPath $staging) {
        Remove-Item -Recurse -Force -LiteralPath $staging
    }
    New-Item -ItemType Directory -Force -Path $staging | Out-Null
    try {
        & $Populate $staging | Out-Null
        $problem = & $GetProblem $staging
        if ($null -ne $problem) {
            throw "The new $Tool install is invalid: $problem"
        }
    } catch {
        Remove-Item -Recurse -Force -LiteralPath $staging -ErrorAction SilentlyContinue
        throw
    }
    # Antivirus scans of the new files can block the rename for a while.
    for ($attempt = 1; ; $attempt++) {
        try {
            Rename-Item -LiteralPath $staging -NewName (Split-Path -Leaf $dir)
            break
        } catch {
            if ($attempt -ge 60) {
                throw
            }
            Start-Sleep -Seconds 2
        }
    }
    Write-Host "Installed $Tool at $dir"
    $dir
}

Export-ModuleMember -Function Get-HvRoot, Read-HvVersions, Get-HvPin, Get-HvToolDir, Save-HvDownload, Format-HvExitCode, Invoke-HvProbe, Install-HvTool
