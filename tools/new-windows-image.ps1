#Requires -Version 5.1
<#
.SYNOPSIS
Installs the Windows Server 2025 child's image with OpenVMM on WHP, unattended, as a standard user.

.DESCRIPTION
docs/windows-images.md describes the steps. This script:
1. checks the owner's evaluation ISO against the SHA-256 pinned at its first use;
2. reads the Server Core image's index from the ISO's install.wim;
3. builds the answer-file ISO, from copies of the answer file and the first-logon script that stay with the run's
   logs;
4. runs OpenVMM, from tools\install-openvmm.ps1's install, which it checks first, on WHP, headless, with the
   firmware's console on COM1. It answers the DVD's "Press any key" once, and logs COM1 and COM2 until the guest
   shuts down at the end of the install.

The image is a fixed VHD, windows.vhd, in the image's directory, with image.json beside it. Each run's logs go to
logs\<time>\: COM1's and COM2's output, OpenVMM's log, and its standard error. One run at a time installs in an
image directory, and a run that fails leaves windows.vhd and image.json as they were.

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
$ImageDir, $ToolsRoot = $ImageDir, $ToolsRoot | ForEach-Object {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($_)
}
$repo = Split-Path -Parent $PSScriptRoot

function Get-Sha256([string] $Path) {
    (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Receive-HvCom($Com, [byte[]] $Buffer) {
    # Reads whatever a serial port's connection holds into its log and its tail, without waiting. Returns $false once
    # OpenVMM has closed the connection.
    try {
        while ($Com.Client.Client.Poll(0, [Net.Sockets.SelectMode]::SelectRead)) {
            $count = $Com.Stream.Read($Buffer, 0, $Buffer.Length)
            if ($count -eq 0) {
                return $false
            }
            $Com.Log.Write($Buffer, 0, $count)
            $Com.Log.Flush()
            $tail = $Com.Tail + [Text.Encoding]::ASCII.GetString($Buffer, 0, $count)
            $Com.Tail = $tail.Substring([Math]::Max(0, $tail.Length - 512))
        }
    } catch [IO.IOException], [Net.Sockets.SocketException] {
        return $false
    }
    $true
}

# OpenVMM and mu_msvm, as tools\install-openvmm.ps1 installed them, checked against the pins and build.json's hashes.
$install = & (Join-Path $PSScriptRoot 'install-openvmm.ps1') -Check -ToolsRoot $ToolsRoot
$openvmm = Join-Path $install.Dir 'openvmm.exe'
$firmware = Join-Path $install.Dir 'MSVM.fd'

# One install at a time in an image directory, whose answer ISO and disk a run uses: the lock is a file that the run
# holds open, unshared, until it ends.
New-Item -ItemType Directory -Force -Path $ImageDir | Out-Null
try {
    $lock = [IO.File]::Open((Join-Path $ImageDir 'install.lock'), 'OpenOrCreate', 'ReadWrite', 'None')
} catch [IO.IOException] {
    throw "Another install runs in $ImageDir"
}
try {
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
    # The answer file and the first-logon script that the run uses stay with its logs: the answer ISO is built from
    # these copies, whose hashes image.json records.
    $inputs = Join-Path $logs 'answer'
    New-Item -ItemType Directory -Force -Path $inputs | Out-Null
    $hashes = @{}
    foreach ($file in 'autounattend.xml', 'hv-first-logon.ps1') {
        Copy-Item -LiteralPath (Join-Path $repo "images\windows-server\$file") -Destination $inputs
        $hashes[$file] = Get-Sha256 (Join-Path $inputs $file)
    }
    $answer = New-HvAnswerIso -Path (Join-Path $ImageDir 'answer.iso') -ImageIndex $image.Index -ImageDir $inputs
    # The extension is OpenVMM's cue: a .vhd that it creates is a fixed VHD, which QEMU and OpenVMM's Linux build
    # read too.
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

    # Free local ports for COM1, the firmware's console and then EMS's, which this script reads and answers, and
    # COM2, where the first-logon script says that the install is done.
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
        # A triple fault ends the run at once, rather than halting the VM until the timeout. Setup's reboots are
        # resets, which OpenVMM does in place.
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
    $refused = $null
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
        $open = @($true, $true)
        $drained = $null
        # Until OpenVMM exits, and then until it has closed both ports, for up to 5 s, so that what the guest wrote
        # last, such as COM2's line, is read too.
        while (-not $process.HasExited -or $open -contains $true) {
            if (-not $process.HasExited) {
                if ((Get-Date) -gt $end) {
                    throw "The install didn't end within $TimeoutMinutes minutes"
                }
            } elseif ($null -eq $drained) {
                $drained = (Get-Date).AddSeconds(5)
            } elseif ((Get-Date) -gt $drained) {
                break
            }
            foreach ($index in 0, 1) {
                if ($open[$index]) {
                    $open[$index] = Receive-HvCom $coms[$index] $buffer
                }
            }
            $console = $coms[0]
            # The DVD's boot loader waits a few seconds for a key, and boots the next device without one. Only the
            # first boot needs the DVD: Setup's own boot entry comes first after that.
            if (-not $pressed -and $open[0] -and $console.Tail -match 'Press any key') {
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
            # The steps that the image needs, which the first-logon script names on COM2 when they fail.
            if (-not $refused -and $coms[1].Tail -match 'hv-image: failed: ([^\r\n]+)\r?\n') {
                $refused = $Matches[1]
                Write-Host "The first-logon script's steps failed: $refused"
            }
            Start-Sleep -Milliseconds 100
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
    if ($refused) {
        throw ("The first-logon script's steps failed ($refused), so the image isn't kept: see its log, " +
            "C:\hv\first-logon.txt, in windows.installing.vhd, and $logs")
    }
    if (-not $done) {
        throw "The guest shut down before the first-logon script said on COM2 that it was done; see $logs"
    }
    if (-not $sac) {
        Write-Warning "SAC never came up on COM1 during the install, so EMS is unconfirmed; see $logs"
    }

    # The record is whole before the image is published. The old image and its record step aside until the new ones
    # are in place, and come back if they can't be, so a run that fails leaves them as they were.
    $json = Join-Path $ImageDir 'image.json'
    $build = $install.Build
    $record = [ordered]@{
        'format' = 1
        'created' = (Get-Date).ToUniversalTime().ToString('yyyy-MM-ddTHH:mm:ssZ')
        'iso' = [ordered]@{ 'name' = $source.Name; 'sha256' = $source.Sha256 }
        'image' = [ordered]@{ 'index' = $image.Index; 'name' = $image.Name; 'edition' = $image.Edition }
        'openvmm' = [ordered]@{ 'commit' = $build.commit; 'sha256' = $build.sha256.'openvmm.exe' }
        'mu-msvm' = [ordered]@{ 'release' = $build.'mu-msvm'; 'sha256' = $build.sha256.'MSVM.fd' }
        'answer-file' = $hashes['autounattend.xml']
        'first-logon' = $hashes['hv-first-logon.ps1']
        'disk-gb' = $DiskGB
        'logs' = Split-Path -Leaf $logs
    }
    # UTF-8 without a BOM, so that the ISO's and the image's names survive as they are.
    [IO.File]::WriteAllText("$json.new", ($record | ConvertTo-Json), [Text.UTF8Encoding]::new($false))
    $aside = @()
    $moved = $false
    try {
        foreach ($path in $target, $json) {
            if (Test-Path -LiteralPath $path) {
                Move-Item -Force -LiteralPath $path -Destination "$path.old"
                $aside += $path
            }
        }
        Move-Item -LiteralPath $disk -Destination $target
        $moved = $true
        Move-Item -LiteralPath "$json.new" -Destination $json
    } catch {
        if ($moved) {
            Move-Item -Force -LiteralPath $target -Destination $disk
        }
        foreach ($path in $aside) {
            Move-Item -Force -LiteralPath "$path.old" -Destination $path
        }
        throw
    }
    foreach ($path in $aside) {
        Remove-Item -Force -LiteralPath "$path.old"
    }
    Write-Host "Installed $target"
} finally {
    $lock.Dispose()
}
