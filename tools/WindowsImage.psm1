# Helpers for the Windows Server 2025 child's image (docs/windows-images.md): the image's directory, the local
# administrator password, the answer file from images/windows-server/autounattend.xml, and the answer-file ISO,
# which Windows' own image-mastering API (IMAPI2) builds, without the ADK or admin rights.

Set-StrictMode -Version 3.0
$ErrorActionPreference = 'Stop'

function Get-HvWindowsImageDir {
    # Where the image and everything made for it live: the owner's ISO, the answer-file ISO, the installed
    # disk, and the install's logs. Nothing here goes into the repository.
    param([string] $Root = (Join-Path $env:LOCALAPPDATA 'hv\images'))
    Join-Path $Root 'windows-server-2025'
}

function Get-HvWindowsPassword {
    # The image's administrator password: a local secret, made on first use and reused, so that every image
    # shares it and it never reaches the repository or a log.
    param([string] $Path = (Join-Path $env:LOCALAPPDATA 'hv\secrets\windows-administrator.txt'))
    if (-not (Test-Path -LiteralPath $Path)) {
        # 24 characters, at least one from each of four classes, which meets Windows' complexity rule.
        $classes = 'ABCDEFGHJKLMNPQRSTUVWXYZ', 'abcdefghijkmnopqrstuvwxyz', '23456789', '-_.+=!'
        $rng = [System.Security.Cryptography.RandomNumberGenerator]::Create()
        $below = {
            param([int] $Bound)
            $bytes = [byte[]]::new(4)
            $rng.GetBytes($bytes)
            [int]([BitConverter]::ToUInt32($bytes, 0) % $Bound)
        }
        $all = $classes -join ''
        $chars = [char[]]@(foreach ($set in $classes) { $set[(& $below $set.Length)] }) +
            [char[]]@(1..20 | ForEach-Object { $all[(& $below $all.Length)] })
        # A Fisher-Yates shuffle, so that the classes' characters don't sit at fixed places.
        for ($i = $chars.Count - 1; $i -gt 0; $i--) {
            $j = & $below ($i + 1)
            $chars[$i], $chars[$j] = $chars[$j], $chars[$i]
        }
        $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
        New-Item -ItemType Directory -Force -Path (Split-Path -Parent $full) | Out-Null
        # Written whole under a name of its own, then renamed, which fails if another caller's password got there
        # first: every caller then reads the one password that's on disk.
        $draft = "$full.$PID.$([IO.Path]::GetRandomFileName())"
        [IO.File]::WriteAllText($draft, (-join $chars), [Text.Encoding]::ASCII)
        try {
            [IO.File]::Move($draft, $full)
        } catch [IO.IOException] {
            if (-not (Test-Path -LiteralPath $full)) {
                throw
            }
        } finally {
            Remove-Item -LiteralPath $draft -Force -ErrorAction SilentlyContinue
        }
    }
    $password = (Get-Content -Raw -LiteralPath $Path).Trim()
    if ($password.Length -lt 14) {
        throw "$Path holds a password shorter than 14 characters; delete it to make a new one"
    }
    $password
}

function ConvertTo-HvUnattendPassword {
    # An answer file's encoded password (PlainText false): base64 of the UTF-16 password followed by the name
    # of the element that holds it, as Windows System Image Manager writes it. It hides the password from a
    # casual reader, and nothing more.
    param([Parameter(Mandatory)] [string] $Password, [Parameter(Mandatory)] [string] $Element)
    [Convert]::ToBase64String([Text.Encoding]::Unicode.GetBytes($Password + $Element))
}

function New-HvAnswerFile {
    # Fills the answer file's placeholders and writes it as Autounattend.xml, the name that Setup looks for at the
    # root of removable media.
    param(
        [Parameter(Mandatory)] [string] $OutDir,
        [Parameter(Mandatory)] [int] $ImageIndex,
        [string] $Template = (Join-Path (Split-Path -Parent $PSScriptRoot) 'images\windows-server\autounattend.xml'),
        [string] $Password = (Get-HvWindowsPassword)
    )
    $values = @{
        '@IMAGE_INDEX@' = "$ImageIndex"
        '@ADMINISTRATOR_PASSWORD@' = ConvertTo-HvUnattendPassword $Password 'AdministratorPassword'
        '@AUTOLOGON_PASSWORD@' = ConvertTo-HvUnattendPassword $Password 'Password'
    }
    $text = Get-Content -Raw -LiteralPath $Template
    foreach ($key in $values.Keys) {
        if (-not $text.Contains($key)) {
            throw "$Template has no $key"
        }
        $text = $text.Replace($key, $values[$key])
    }
    if ($text -match '@[A-Z_]+@') {
        throw "$Template has a placeholder that nothing fills: $($Matches[0])"
    }
    [void][xml] $text
    $OutDir = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutDir)
    New-Item -ItemType Directory -Force -Path $OutDir | Out-Null
    $path = Join-Path $OutDir 'Autounattend.xml'
    [IO.File]::WriteAllText($path, $text, [Text.UTF8Encoding]::new($false))
    $path
}

function New-HvDataIso {
    # Builds a data ISO (ISO 9660, Joliet, and UDF) from a directory, with IMAPI2.
    param(
        [Parameter(Mandatory)] [string] $SourceDir,
        [Parameter(Mandatory)] [string] $Path,
        [string] $Label = 'HVDATA'
    )
    if (-not ('HvIsoWriter' -as [type])) {
        Add-Type -TypeDefinition @'
using System.Runtime.InteropServices;
using System.Runtime.InteropServices.ComTypes;
public static class HvIsoWriter {
    // Copies IMAPI2's result stream, block by block, into a file.
    public static void Write(string path, object stream, int blockSize, int totalBlocks) {
        var source = (IStream)stream;
        var buffer = new byte[blockSize];
        var read = Marshal.AllocHGlobal(4);
        try {
            using (var file = System.IO.File.Create(path)) {
                for (int n = 0; n < totalBlocks; n++) {
                    source.Read(buffer, blockSize, read);
                    file.Write(buffer, 0, Marshal.ReadInt32(read));
                }
            }
        } finally {
            Marshal.FreeHGlobal(read);
        }
    }
}
'@
    }
    $image = New-Object -ComObject IMAPI2FS.MsftFileSystemImage
    # FsiFileSystemISO9660, Joliet, and UDF.
    $image.FileSystemsToCreate = 7
    $image.VolumeName = $Label
    $image.Root.AddTree((Resolve-Path -LiteralPath $SourceDir).Path, $false)
    $result = $image.CreateResultImage()
    $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
    [HvIsoWriter]::Write($full, $result.ImageStream, $result.BlockSize, $result.TotalBlocks)
    $full
}

function New-HvAnswerIso {
    # The answer-file ISO for an install: Autounattend.xml and the first-logon script, at its root.
    param(
        [Parameter(Mandatory)] [string] $Path,
        [Parameter(Mandatory)] [int] $ImageIndex,
        [string] $Password = (Get-HvWindowsPassword),
        [string] $ImageDir = (Join-Path (Split-Path -Parent $PSScriptRoot) 'images\windows-server')
    )
    $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
    # A staging directory of this call's own, so that overlapping builds don't share one.
    $staging = Join-Path (Split-Path -Parent $full) "answer.staging.$([IO.Path]::GetRandomFileName())"
    try {
        New-HvAnswerFile -OutDir $staging -ImageIndex $ImageIndex -Password $Password `
            -Template (Join-Path $ImageDir 'autounattend.xml') | Out-Null
        Copy-Item -LiteralPath (Join-Path $ImageDir 'hv-first-logon.ps1') -Destination $staging
        New-HvDataIso -SourceDir $staging -Path $full -Label 'HVANSWER'
    } finally {
        Remove-Item -Recurse -Force -LiteralPath $staging -ErrorAction SilentlyContinue
    }
}

function Get-HvWindowsIso {
    # The owner's evaluation ISO: -Path, or the only .iso in the image directory's iso\. Its SHA-256 is pinned at first
    # use in iso.sha256 beside it, and every later use checks it, so that a changed ISO never goes unnoticed;
    # -RepinIso takes a new one. Returns the ISO's path and hash.
    param([string] $Path, [string] $ImageDir = (Get-HvWindowsImageDir), [switch] $RepinIso)
    if (-not $Path) {
        $isoDir = Join-Path $ImageDir 'iso'
        $found = @(Get-ChildItem -LiteralPath $isoDir -Filter *.iso -File -ErrorAction SilentlyContinue)
        if ($found.Count -ne 1) {
            throw ("Put the Windows Server 2025 evaluation ISO, the only .iso, in $isoDir, or name it with -Iso " +
                "($($found.Count) found)")
        }
        $Path = $found[0].FullName
    }
    $Path = (Resolve-Path -LiteralPath $Path).Path
    Write-Host "Hashing $Path"
    $hash = (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
    $pin = Join-Path $ImageDir 'iso.sha256'
    $name = Split-Path -Leaf $Path
    if ((Test-Path -LiteralPath $pin) -and -not $RepinIso) {
        $pinned = ((Get-Content -Raw -LiteralPath $pin).Trim() -split '\s+')[0]
        if ($pinned -ne $hash) {
            throw "$name's SHA-256 is $hash, but $pin pins $pinned; check the ISO, and rerun with -RepinIso to take it"
        }
    } else {
        New-Item -ItemType Directory -Force -Path $ImageDir | Out-Null
        # UTF-8 without a BOM, so that the ISO's name survives as it is.
        $full = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($pin)
        [IO.File]::WriteAllText($full, "$hash  $name`n", [Text.UTF8Encoding]::new($false))
        Write-Host "Pinned $name's SHA-256, $hash, in $pin"
    }
    [pscustomobject]@{ Path = $Path; Name = $name; Sha256 = $hash }
}

function Get-HvWimImages {
    # The images in a WIM (install.wim or install.esd), from the XML that its header points to: index, name, edition,
    # and installation type ("Server Core" or "Server"). The XML is stored uncompressed, as UTF-16.
    param([Parameter(Mandatory)] [string] $Path)
    $file = [IO.File]::OpenRead((Resolve-Path -LiteralPath $Path).Path)
    try {
        $reader = [IO.BinaryReader]::new($file)
        if ([Text.Encoding]::ASCII.GetString($reader.ReadBytes(8)) -ne "MSWIM`0`0`0") {
            throw "$Path isn't a WIM: its header's tag is wrong"
        }
        # The XML resource's header: its size in the WIM (the low 7 bytes; the eighth holds flags), and its offset.
        $file.Position = 72
        $size = $reader.ReadUInt64() -band [uint64] 0x00FFFFFFFFFFFFFF
        $offset = $reader.ReadUInt64()
        if ($size -lt 2 -or $size -gt 16MB -or $offset + $size -gt [uint64] $file.Length) {
            throw "$Path's XML resource ($size bytes at $offset) doesn't fit the file"
        }
        $file.Position = [long] $offset
        $bytes = $reader.ReadBytes([int] $size)
    } finally {
        $file.Dispose()
    }
    $xml = [xml] [Text.Encoding]::Unicode.GetString($bytes).TrimStart([char] 0xFEFF)
    foreach ($image in @($xml.WIM.IMAGE)) {
        $windows = $image.SelectSingleNode('WINDOWS')
        [pscustomobject]@{
            Index = [int] $image.INDEX
            Name = $image.SelectSingleNode('NAME').InnerText
            Edition = if ($windows) { $windows.SelectSingleNode('EDITIONID').InnerText } else { $null }
            InstallationType = if ($windows) { $windows.SelectSingleNode('INSTALLATIONTYPE').InnerText } else { $null }
        }
    }
}

function Find-HvServerCoreImage {
    # The ISO's Server Core image of an edition, read from its install.wim through a read-only mount, which needs no
    # admin rights. An ISO that's mounted already, as Explorer mounts one that's opened, is read through that mount,
    # which stays.
    param([Parameter(Mandatory)] [string] $Iso, [string] $Edition = 'Standard')
    $Iso = (Resolve-Path -LiteralPath $Iso).Path
    $existing = Get-DiskImage -ImagePath $Iso
    $ours = -not $existing.Attached
    $mounted = if ($ours) { Mount-DiskImage -ImagePath $Iso -Access ReadOnly -PassThru } else { $existing }
    try {
        $letter = ($mounted | Get-Volume).DriveLetter
        if (-not $letter) {
            throw ("Windows gave the mount of $Iso no drive letter (are they all taken, or is automount off?); " +
                '-ImageIndex skips reading its image list')
        }
        $wim = @('install.wim', 'install.esd' | ForEach-Object { "${letter}:\sources\$_" } |
            Where-Object { Test-Path -LiteralPath $_ })
        if (-not $wim) {
            throw "$Iso has no sources\install.wim or install.esd: is it Windows Server's ISO?"
        }
        $images = @(Get-HvWimImages $wim[0])
    } finally {
        if ($ours) {
            Dismount-DiskImage -ImagePath $Iso | Out-Null
        }
    }
    $picked = @($images | Where-Object { $_.Edition -like "Server$Edition*" -and $_.InstallationType -eq 'Server Core' })
    if ($picked.Count -ne 1) {
        $list = ($images | ForEach-Object { "$($_.Index): $($_.Name) ($($_.Edition), $($_.InstallationType))" })
        throw "$Iso has $($picked.Count) Server Core images of edition $Edition, not 1: $($list -join '; ')"
    }
    $picked[0]
}

Export-ModuleMember -Function Get-HvWindowsImageDir, Get-HvWindowsPassword, ConvertTo-HvUnattendPassword,
    New-HvAnswerFile, New-HvDataIso, New-HvAnswerIso, Get-HvWindowsIso, Get-HvWimImages, Find-HvServerCoreImage
