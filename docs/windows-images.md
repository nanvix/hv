# Windows images

The Windows Server 2025 child's image is installed with OpenVMM on a Windows development host's Windows Hypervisor
Platform (WHP), unattended, as a standard user, and then booted under hv
([Windows children](architecture/windows-child.md#making-the-image); provisional decisions of 2026-12-06). The
owner supplies the evaluation ISO (PLAN §8.3). This page describes the pieces as they land: the answer file, its ISO,
and the install now, then the hand-off to hv's scenarios.

> **Deferred to v2** (owner, 2026-12-18): "Defer the Windows installation work to v2." The pieces below stay as
> they landed, and no install runs before v2 (#2069).

## Where it lives

Nothing of the image goes into the repository. Under `%LOCALAPPDATA%\hv\`:

```text
images\windows-server-2025\    the image's directory (tools\WindowsImage.psm1's Get-HvWindowsImageDir)
├── iso\<name>.iso             the owner's evaluation ISO
├── iso.sha256                 its SHA-256, pinned at its first use
├── answer.iso                 the answer-file ISO, rebuilt for each install
├── windows.vhd                the installed image: a fixed VHD, 40 GB by default
├── image.json                 what the image was installed from
├── install.lock               held open by the install that runs, if any
└── logs\<time>\               each install's logs: COM1's and COM2's output, OpenVMM's, and the answer file and
                               first-logon script that it used
secrets\windows-administrator.txt   the image's administrator password
```

All of it takes about 50 GB.

The password is made on first use, 24 random characters from four classes, and reused, so that every image shares
it. It stays in that file: the answer file holds it only in the encoded form below, and no log prints it. Delete
the file to make a new one, which the next image gets.

## The answer file

[`images/windows-server/autounattend.xml`](../images/windows-server/autounattend.xml) drives Setup through its
passes:
- **windowsPE:** English locales; the only disk wiped and laid out for UEFI (a 260 MB ESP, the MSR, and Windows on
  the rest); the install image picked by its index in `install.wim`; the license accepted; no product key, which the
  evaluation doesn't need; and no dynamic update, so that installs repeat.
- **specialize:** the computer's name and UTC, and EMS with SAC on COM1 at 115200 baud, through `bcdedit`, for the
  boot manager and Windows from the next boot on.
- **oobeSystem:** the administrator's password, and one automatic logon, which runs
  [`hv-first-logon.ps1`](../images/windows-server/hv-first-logon.ps1) from the answer-file ISO. Windows starts every
  first-logon command at once, so that one script runs the steps in order, logging to `C:\hv\first-logon.txt`: it
  starts OpenSSH's server, which Server 2025 installs but doesn't start, with its firewall rule; turns automatic
  updates off, since they reboot and change the image; tries the evaluation's online activation, whose output stays
  in `C:\hv\activation.txt`; ends the automatic logons, since Windows adds one to the answer file's `LogonCount`, and
  deletes the autologon's stored password and Setup's cached answer files, so that the image keeps no copy of the
  password; says on COM2 whether those steps succeeded, the activation aside, which only logs; and shuts down last,
  which ends the install's run.

Its placeholders are filled when the ISO is built: `@IMAGE_INDEX@`, and the password, as `@ADMINISTRATOR_PASSWORD@`
and `@AUTOLOGON_PASSWORD@`. Those take the answer file's encoded form (`PlainText` false), base64 of the UTF-16
password followed by the element's name, as Windows System Image Manager writes it. That keeps the password from a
casual reader, and nothing more.

## The answer-file ISO

Setup reads `Autounattend.xml` from the root of any removable medium, so the install attaches a second, small ISO
that holds it and the first-logon script. Windows' own image-mastering API (IMAPI2) builds it, with ISO 9660, Joliet,
and UDF, without the ADK or admin rights:

```powershell
Import-Module .\tools\WindowsImage.psm1
New-HvAnswerIso -Path (Join-Path (Get-HvWindowsImageDir) 'answer.iso') -ImageIndex 1
```

`New-HvAnswerIso` fills the placeholders, checks that none is left and that the result is well-formed XML, and
writes the ISO, labeled `HVANSWER`. `New-HvDataIso` builds such an ISO from any directory.

## Installing the image

Once [`tools\install-openvmm.ps1`](dev-setup.md#where-the-tools-live) has built OpenVMM and the owner's ISO is in
`iso\`, as the only `.iso` there:

```powershell
tools\new-windows-image.ps1
```

It takes about as long as installing Windows Server on hardware, since WHP runs Setup at near-native speed. One
install runs at a time in an image directory, whose answer ISO and disk it uses: a second one stops at once. It:
1. **checks the ISO** against the SHA-256 that `iso.sha256` pinned at its first use, and refuses a changed one;
   `-RepinIso` takes it;
2. **picks the Server Core image** of the edition (`-Edition`, `Standard` by default) from the ISO's
   `sources\install.wim`, through a read-only mount of the ISO, which needs no admin rights, and the index in the
   WIM's own image list; `-ImageIndex` names one instead;
3. **builds the answer-file ISO**, from copies of the answer file and the first-logon script, which stay with the
   run's logs, in `logs\<time>\answer\`;
4. **runs OpenVMM** on WHP, once `install-openvmm.ps1 -Check` has found its install whole: at the pinned commit,
   toolchain, and mu_msvm release, with the hashes that `build.json` records. OpenVMM gets 2 processors and 4 GB
   (`-Processors`, `-MemoryGB`), mu_msvm with its console on COM1, and VMBus's SCSI controller with three devices: a
   new fixed VHD, `windows.installing.vhd` (`-DiskGB`, 40), whose whole size OpenVMM allocates at once, so the
   script first checks that its drive has room for it, and the two ISOs as DVDs. consomme's NAT gives Setup and the
   activation the host's network. COM1 and COM2 are local TCP ports that the script reads, and logs, until OpenVMM
   has exited and closed them:
   - On COM1, the DVD's boot loader asks for a key before it boots, once: the script answers it, and Setup's later
     boots skip the DVD. From the boot after Setup's specialize pass, COM1 is EMS's, and SAC's banner there shows
     that EMS works.
   - On COM2, the first-logon script writes `hv-image: installed` before it shuts the guest down, or, if a step
     that the image needs failed, `hv-image: failed: <steps>`, which makes the script refuse the image. OpenVMM then
     exits.

   Setup's reboots are resets, which OpenVMM does in place, within the run. A triple fault ends the run at once,
   with OpenVMM's status 4.
5. **keeps the image** only if OpenVMM exited with 0 and COM2 had that line, within `-TimeoutMinutes` (180): it
   renames the VHD to `windows.vhd`, and writes `image.json`, with the ISO's name and hash, the image's index and
   name, OpenVMM's commit and binary hash, mu_msvm's release and hash, and the hashes of the answer file and
   first-logon script that it used. Both are written whole before either replaces an image that's there, which
   `-Force` allows. A run that fails leaves `windows.vhd` and `image.json` as they were, and
   `windows.installing.vhd` as the install left it, which the next run creates anew.

Setup's own screens go unseen; an install that fails leaves COM1's and OpenVMM's logs. To watch one, run OpenVMM by
hand with the same disks and `--gfx`, whose VNC server listens on `127.0.0.1:5900`: WHP allows device regions,
unlike hv.
