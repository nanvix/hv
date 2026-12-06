# Windows images

The Windows Server 2025 child's image is installed with OpenVMM on a Windows development host's Windows Hypervisor
Platform (WHP), unattended, as a standard user, and then booted under hv
([Windows children](architecture/windows-child.md#making-the-image); provisional decisions of 2026-12-06). The
owner supplies the evaluation ISO (PLAN §8.3). This page describes the pieces as they land: the answer file and its
ISO now, then the install and the hand-off to hv's scenarios.

## Where it lives

Nothing of the image goes into the repository. Under `%LOCALAPPDATA%\hv\`:

```text
images\windows-server-2025\    the image's directory (tools\WindowsImage.psm1's Get-HvWindowsImageDir)
├── answer.iso                 the answer-file ISO, rebuilt for each install
└── ...                        the evaluation ISO, the installed disk, and the install's logs, with the install
secrets\windows-administrator.txt   the image's administrator password
```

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
  password; and shuts down last, which ends the install's run.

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
