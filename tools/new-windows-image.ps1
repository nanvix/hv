#Requires -Version 5.1
<#
.SYNOPSIS
Installs the Windows Server 2025 child's image with OpenVMM on WHP, unattended, as a standard user.

.DESCRIPTION
docs/windows-images.md describes the steps. This script:
1. checks the owner's evaluation ISO against the SHA-256 pinned at its first use;
2. reads the Server Core image's index from the ISO's install.wim;
3. builds the answer-file ISO;
4. runs OpenVMM, from tools\install-openvmm.ps1's install, on WHP, headless, with the firmware's console on COM1.
   It answers the DVD's "Press any key" once, and logs COM1 until the guest shuts down at the end of the install.

The image is a fixed VHD, windows.vhd, in the image's directory, with image.json beside it. Each run's logs go to
logs\<time>\: COM1's output, OpenVMM's log, and its standard error. A run that fails leaves windows.vhd as it was.

.EXAMPLE
tools\new-windows-image.ps1
#>
[CmdletBinding()]
param(
    [string] $Iso,
    [switch] $RepinIso,
    [ValidateSet('Standard', 'Datacenter')] [string] $Edition = 'Standard',
    # Skips reading install.wim, for an ISO whose image list is known.
    [int] $ImageIndex,
    [int] $DiskGB = 40,
    [int] $MemoryGB = 4,
    [int] $Processors = 2,
    [int] $TimeoutMinutes = 180,
    [string] $ImageDir,
    [string] $ToolsRoot = (Join-Path $env:LOCALAPPDATA 'hv\tools'),
    [switch] $Force
)

$ErrorActionPreference = 'Stop'
Import-Module (Join-Path $PSScriptRoot 'HvTools.psm1') -Force
Import-Module (Join-Path $PSScriptRoot 'WindowsImage.psm1') -Force
if (-not $ImageDir) {
    $ImageDir = Get-HvWindowsImageDir
}
# OpenVMM resolves a relative path against the process's directory, which needn't be PowerShell's location.
$ImageDir = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($ImageDir)
$versions = Read-HvVersions
$commit = Get-HvPin openvmm commit -Versions $versions
$repo = Split-Path -Parent $PSScriptRoot

function Get-Sha256([string] $Path) {
    (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

# OpenVMM and mu_msvm, as tools\install-openvmm.ps1 installed them.
$openvmmDir = Get-HvToolDir openvmm -ToolsRoot $ToolsRoot -Versions $versions -Version $commit
$openvmm = Join-Path $openvmmDir 'openvmm.exe'
$firmware = Join-Path $openvmmDir 'MSVM.fd'
$probe = Invoke-HvProbe $openvmm '--version'
$installed = $null -eq $probe.Problem -and $probe.Output -match "(?m)^commit:\s+$commit\s*$"
if (-not $installed -or -not (Test-Path -LiteralPath $firmware)) {
    throw "No OpenVMM install of the pinned commit at ${openvmmDir}: run tools\install-openvmm.ps1 first"
}

$target = Join-Path $ImageDir 'windows.vhd'
if ((Test-Path -LiteralPath $target) -and -not $Force) {
    throw "$target exists: rerun with -Force to install a new image in its place"
}
$source = Get-HvWindowsIso -Path $Iso -ImageDir $ImageDir -RepinIso:$RepinIso
$image = if ($ImageIndex) {
    [pscustomobject]@{ Index = $ImageIndex; Name = $null; Edition = $null; InstallationType = $null }
} else {
    Find-HvServerCoreImage -Iso $source.Path -Edition $Edition
}
$what = "$($image.Name) ($($image.Edition), $($image.InstallationType))"
Write-Host "Installing image $($image.Index) of $($source.Name): $what"

$logs = Join-Path $ImageDir ('logs\' + (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ'))
New-Item -ItemType Directory -Force -Path $logs | Out-Null
$answer = New-HvAnswerIso -Path (Join-Path $ImageDir 'answer.iso') -ImageIndex $image.Index
# The extension is OpenVMM's cue: a .vhd that it creates is a fixed VHD, which QEMU and OpenVMM's Linux build read too.
$disk = Join-Path $ImageDir 'windows.installing.vhd'
foreach ($path in $disk, $source.Path, $answer, $firmware) {
    if ($path -match '[,;\[\]]') {
        throw "OpenVMM's options can't hold a path with , ; [ or ]: $path"
    }
}
# A failed run's disk goes first. OpenVMM allocates a fixed VHD's whole size when it creates it.
Remove-Item -LiteralPath $disk -Force -ErrorAction SilentlyContinue
$root = [IO.Path]::GetPathRoot($disk)
$free = (Get-PSDrive -PSProvider FileSystem | Where-Object { $_.Root -eq $root }).Free
if ($null -ne $free -and $free -lt ([int64] $DiskGB + 1) * 1GB) {
    throw "The new disk needs $DiskGB GB on $root, which has $([Math]::Floor($free / 1GB)) GB free"
}

# Free local ports for COM1, the firmware's console and then EMS's, which this script reads and answers, and COM2,
# where the first-logon script says that the install is done.
$ports = foreach ($com in 1, 2) {
    $listener = [Net.Sockets.TcpListener]::new([Net.IPAddress]::Loopback, 0)
    $listener.Start()
    $listener.LocalEndpoint.Port
    $listener.Stop()
}
$arguments = @(
    '--hypervisor', 'whp', '--processors', "$Processors", '--memory', "${MemoryGB}G",
    '--uefi', "firmware=$firmware,console=com1,disable_frontpage",
    '--vmbus-scsi', 'id=scsi0',
    '--disk', "file:$disk;create=${DiskGB}G,on=scsi0,lun=0",
    '--disk', "file:$($source.Path),dvd,on=scsi0,lun=1",
    '--disk', "file:$answer,dvd,on=scsi0,lun=2",
    '--net', 'consomme',
    '--com1', "listen=tcp:127.0.0.1:$($ports[0])",
    '--com2', "listen=tcp:127.0.0.1:$($ports[1])",
    '--guest-shutdown-action', 'exit',
    # A triple fault ends the run at once, rather than halting the VM until the timeout. Setup's reboots are resets,
    # which OpenVMM does in place.
    '--guest-crash-action', 'exit:4',
    '--log-file', (Join-Path $logs 'openvmm.log'))
$start = [Diagnostics.ProcessStartInfo]::new($openvmm)
$start.Arguments = ($arguments | ForEach-Object { '"' + $_ + '"' }) -join ' '
$start.UseShellExecute = $false
# OpenVMM's console stops the VM when its standard input ends, so that stays an open pipe.
$start.RedirectStandardInput = $true
$start.RedirectStandardOutput = $true
$start.RedirectStandardError = $true
Write-Host "Running OpenVMM; COM1's and COM2's output go to $logs"
$process = [Diagnostics.Process]::Start($start)
$stdout = $process.StandardOutput.ReadToEndAsync()
$stderr = $process.StandardError.ReadToEndAsync()

$coms = @()
$pressed = $false
$sac = $false
$done = $false
try {
    foreach ($index in 0, 1) {
        $deadline = (Get-Date).AddSeconds(30)
        $client = $null
        while (-not $client) {
            try {
                $client = [Net.Sockets.TcpClient]::new('127.0.0.1', $ports[$index])
            } catch {
                if ($process.HasExited -or (Get-Date) -gt $deadline) {
                    throw "OpenVMM's COM$($index + 1) didn't take a connection on port $($ports[$index])"
                }
                Start-Sleep -Milliseconds 200
            }
        }
        $coms += [pscustomobject]@{
            Client = $client
            Stream = $client.GetStream()
            Log = [IO.File]::Create((Join-Path $logs "com$($index + 1).log"))
            Tail = ''
        }
    }
    $buffer = [byte[]]::new(4096)
    $end = (Get-Date).AddMinutes($TimeoutMinutes)
    while (-not $process.HasExited) {
        if ((Get-Date) -gt $end) {
            throw "The install didn't end within $TimeoutMinutes minutes"
        }
        $idle = $true
        foreach ($com in $coms) {
            if (-not $com.Stream.DataAvailable) {
                continue
            }
            $idle = $false
            $count = $com.Stream.Read($buffer, 0, $buffer.Length)
            $com.Log.Write($buffer, 0, $count)
            $com.Log.Flush()
            $tail = $com.Tail + [Text.Encoding]::ASCII.GetString($buffer, 0, $count)
            $com.Tail = $tail.Substring([Math]::Max(0, $tail.Length - 512))
        }
        $console = $coms[0]
        # The DVD's boot loader waits a few seconds for a key, and boots the next device without one. Only the first
        # boot needs the DVD: Setup's own boot entry comes first after that.
        if (-not $pressed -and $console.Tail -match 'Press any key') {
            $console.Stream.Write([byte[]](13, 13, 13), 0, 3)
            $pressed = $true
            Write-Host 'Answered the DVD boot loader''s prompt'
        }
        # SAC's banner: EMS works on the installed system.
        if (-not $sac -and $console.Tail -match 'SAC>|SAC started') {
            $sac = $true
            Write-Host 'SAC is up on COM1'
        }
        if (-not $done -and $coms[1].Tail -match 'hv-image: installed') {
            $done = $true
            Write-Host 'The first-logon script is done; the guest shuts down'
        }
        if ($idle) {
            Start-Sleep -Milliseconds 100
        }
    }
    $process.WaitForExit()
} finally {
    if (-not $process.HasExited) {
        # The VM runs in a child process of OpenVMM's, so the whole tree goes.
        & taskkill.exe /PID $process.Id /T /F | Out-Null
    }
    foreach ($com in $coms) {
        $com.Log.Dispose()
        $com.Client.Dispose()
    }
    Set-Content -LiteralPath (Join-Path $logs 'openvmm.stderr.log') -Value $stderr.Result
    Set-Content -LiteralPath (Join-Path $logs 'openvmm.stdout.log') -Value $stdout.Result
}

if ($process.ExitCode -eq 4) {
    throw "OpenVMM exited with 4, its crash action: the guest triple-faulted; see $logs"
}
if ($process.ExitCode -ne 0) {
    throw "OpenVMM exited with $(Format-HvExitCode $process.ExitCode); see $logs"
}
if (-not $done) {
    throw "The guest shut down before the first-logon script said on COM2 that it was done; see $logs"
}
if (-not $sac) {
    Write-Warning "SAC never came up on COM1 during the install, so EMS is unconfirmed; see $logs"
}
Move-Item -Force -LiteralPath $disk -Destination $target
$build = Get-Content -Raw -LiteralPath (Join-Path $openvmmDir 'build.json') | ConvertFrom-Json
[ordered]@{
    'format' = 1
    'created' = (Get-Date).ToUniversalTime().ToString('yyyy-MM-ddTHH:mm:ssZ')
    'iso' = [ordered]@{ 'name' = $source.Name; 'sha256' = $source.Sha256 }
    'image' = [ordered]@{ 'index' = $image.Index; 'name' = $image.Name; 'edition' = $image.Edition }
    'openvmm' = [ordered]@{ 'commit' = $commit; 'sha256' = $build.sha256.'openvmm.exe' }
    'mu-msvm' = [ordered]@{ 'release' = $build.'mu-msvm'; 'sha256' = $build.sha256.'MSVM.fd' }
    'answer-file' = Get-Sha256 (Join-Path $repo 'images\windows-server\autounattend.xml')
    'first-logon' = Get-Sha256 (Join-Path $repo 'images\windows-server\hv-first-logon.ps1')
    'disk-gb' = $DiskGB
    'logs' = Split-Path -Leaf $logs
} | ConvertTo-Json | Set-Content -LiteralPath (Join-Path $ImageDir 'image.json') -Encoding ascii
Write-Host "Installed $target"
