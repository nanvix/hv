# Windows development setup

hv is developed natively on Windows 11 ([PLAN.md](PLAN.md) §7.1): Rust, Verus, and QEMU for Windows
with the WHPX accelerator run on the host, and the Linux-side artifacts build in Docker (§7.3). One
script installs and checks all of it, without admin rights.

## Prerequisites

- Windows 11 with Hyper-V, on an Intel CPU with VT-x: WHPX exposes nested VT-x to QEMU guests.
- [rustup](https://rustup.rs) for the MSVC host. The script installs the pinned toolchain and its
  targets from `rust-toolchain.toml`.
- [Docker Desktop](https://www.docker.com/products/docker-desktop/) with the Linux (WSL 2) engine.
- git, and PowerShell 7 or Windows PowerShell 5.1. `curl.exe` ships with Windows.

## One-time steps that need admin rights

The owner does these once, from an elevated prompt:

1. Enable the Windows Hypervisor Platform, then reboot:

   ```powershell
   DISM /Online /Enable-Feature /FeatureName:HypervisorPlatform /All
   ```

   The setup check asks the platform API itself (`WHvGetCapability`), because the optional-feature list
   can report the feature as disabled while it works.
2. Keep Docker Desktop on the Linux engine and allow privileged containers: the Azure Linux Image
   Customizer needs them. They're allowed by default; Docker Desktop's Enhanced Container Isolation
   blocks them.

## Set up and check

From the repository root, in a normal PowerShell:

```powershell
tools\setup-windows.ps1          # install what's missing, then run the checks
tools\setup-windows.ps1 -Check   # only run the checks
```

Setup installs only what's missing, so it's safe to rerun; it runs rustup only when the pinned
toolchain or one of its targets is missing. It never changes system settings: it installs into the
tools root (below), pulls the pinned Docker images, and sets `core.autocrlf=false` in the clone's git
config, so `.gitattributes` alone decides line endings.

The checks print one green or red row each, and the script exits non-zero if any of them fails:

| Check | Passes when |
|---|---|
| Windows Hypervisor Platform | `WHvGetCapability` reports the hypervisor present and `NestedVirtSupport` |
| Rust toolchain | `rustup target list --installed --toolchain <[rust] toolchain>` lists `x86_64-unknown-none` and `x86_64-unknown-uefi` |
| Verus | `verus --version` and the bundled `z3 --version` match the pins, and a hello-world proof verifies |
| verusfmt | `verusfmt --version` matches the pin, and it accepts the hello-world proof |
| actionlint | `actionlint --version` matches the pin |
| QEMU | `qemu-system-x86_64 --version` reports the pinned build, and `-accel help` lists `whpx` and `tcg` |
| OVMF boot (WHPX) | QEMU's bundled OVMF reaches its boot manager under `-accel whpx -cpu host,+vmx,enforce`, so the guest CPU has VMX |
| Docker engine | Docker answers, on the Linux engine |
| Docker images | The pinned build image and Image Customizer image are pulled, each by its pinned digest, as `cargo xtask` runs them |
| Privileged loop device | A privileged container of the build image attaches and detaches a loop device |
| Git line endings | The clone has `core.autocrlf=false` |

The checks keep their scratch files (the hello-world proof, OVMF's variable store, QEMU's serial log)
in `<repo>\target\setup-check\`.

## Where the tools live

Every external tool is pinned in [tools/versions.toml](../tools/versions.toml) and installed under
`%LOCALAPPDATA%\hv\`:

```text
%LOCALAPPDATA%\hv\
├── tools\
│   ├── verus\<version>\verus-x86-win\   verus.exe, cargo-verus.exe, z3.exe, vstd
│   ├── verusfmt\<version>\              verusfmt.exe
│   ├── actionlint\<version>\            actionlint.exe
│   ├── qemu\<version>\                  qemu-system-x86_64.exe, qemu-img.exe,
│   │                                    share\edk2-x86_64-code.fd, share\edk2-i386-vars.fd
│   ├── 7zip\<version>\                  7z.exe (unpacks the QEMU installer)
│   ├── protoc\<version>\                bin\protoc.exe (OpenVMM's Windows build)
│   └── openvmm\<commit>\                openvmm.exe, openvmm.pdb, MSVM.fd, build.json (Windows children's images)
├── build\openvmm\                       Cargo's build directory for OpenVMM's Windows build
└── downloads\                           installers and archives, checked against their pinned hashes
```

`<version>` is always the `version` key of the tool's section in `tools/versions.toml`, so a pin bump
installs side by side with the old version; OpenVMM's is its pinned `commit`. Scripts and `cargo xtask` find a
tool by reading that key and building the path; nothing goes on `PATH`. In PowerShell, `tools/HvTools.psm1` does it:

```powershell
Import-Module .\tools\HvTools.psm1
Join-Path (Get-HvToolDir qemu) 'qemu-system-x86_64.exe'
```

The installers also run on their own: `tools\install-verus.ps1` (Verus and verusfmt),
`tools\install-actionlint.ps1`, and `tools\install-qemu.ps1` (7-Zip and QEMU). They take `-ToolsRoot` and
`-DownloadDir`, to install into another directory, and `-Force`, to replace an invalid install. A valid install is
never touched.

`tools\install-openvmm.ps1` isn't part of `setup-windows.ps1`: only the Windows children's images need it
([Windows children](architecture/windows-child.md#making-the-image)). It builds `openvmm.exe` for Windows from the
`third_party/openvmm` submodule at the pinned commit (`git submodule update --init --depth 1 third_party/openvmm`),
with OpenVMM's own toolchain and the pinned `protoc`, and puts it beside mu_msvm's `MSVM.fd`, from the pinned
release. `build.json` records the commit, the toolchain, and the SHA-256 of `openvmm.exe` and `MSVM.fd`, and an
install is valid only while they match and `openvmm.exe --version` reports the commit. The build takes Visual
Studio's C++ build tools, as hv's host tools do, and about as long as OpenVMM's Linux build; `-Jobs` caps Cargo's
jobs (`HV_JOBS`, or 8). The first build also needs github.com and a few hundred MB of Cargo's git cache: Cargo
resolves OpenVMM's whole workspace, whose `libhv` dependency is a git checkout of this repository, with its own
OpenVMM submodule. The script sets `PROTOC` and `CARGO_TARGET_DIR` for the build only, and gives the caller's
shell its own values back.

Another tools root has to be named everywhere: `setup-windows.ps1 -ToolsRoot <root>`, and
`Get-HvToolDir <tool> -ToolsRoot <root>`. `cargo xtask` doesn't take a root, but a directory per
tool: `HV_VERUS_DIR` (`<root>\verus\<version>\verus-x86-win`), `HV_VERUSFMT_DIR`
(`<root>\verusfmt\<version>`), `HV_ACTIONLINT_DIR` (`<root>\actionlint\<version>`), and `HV_QEMU_DIR`
(`<root>\qemu\<version>`).

QEMU is pinned to 11.2.0-rc0 (installer `20261201`, version 11.1.90), because 11.1.0 can't give a
guest VMX under WHPX. That installer lacks a few files: `SDL2.dll` (its replacement needs a missing
`SDL3.dll`), the OpenSSL 3 DLLs, and `share\edk2-i386-vars.fd`. So `install-qemu.ps1` also installs
11.1.0 (`[qemu] fallback-version`) and copies those files (`fallback-files`) from it. The 11.2.0-rc0
OVMF has no UEFI shell, so with nothing to boot it stops in its boot manager. Once a complete 11.2
installer ships, pinning it drops the fallback.

## Troubleshooting

- **`... is not a valid ... install`:** an install directory exists but fails validation (a missing
  file or a wrong version). Rerun the installer with `-Force`. A `<version>.staging` directory is an
  unfinished install, which the next run replaces.
- **A download fails:** QEMU's installer comes from `qemu.weilnetz.de`, with the Wayback Machine's
  copy as a fallback; Verus, verusfmt, actionlint, and 7-Zip come from GitHub releases. Every file must match its
  pinned hash, whichever source it came from. If every source fails, fetch the file another way, check its hash,
  and save it under `%LOCALAPPDATA%\hv\downloads\` (or `-DownloadDir`) with its pinned name: the installers use a
  file there whose hash matches, and the error message names the path and the hash. The pinned hash, not the
  download's TLS, is what the file is trusted for, so a copy that came over a connection whose certificate
  couldn't be checked is fine once its hash matches. On 2026-12-03, for example, `qemu.weilnetz.de` served an
  expired certificate, and the Wayback Machine had no copy of the `20261201` installer. From the repository root:

  ```powershell
  Import-Module .\tools\HvTools.psm1
  $file = "$env:LOCALAPPDATA\hv\downloads\$(Get-HvPin qemu installer)"
  curl.exe --insecure --fail --location --output $file "https://qemu.weilnetz.de/w64/2026/$(Get-HvPin qemu installer)"
  (Get-FileHash -Algorithm SHA512 $file).Hash -eq (Get-HvPin qemu installer-sha512)   # must print True
  ```

  Delete the file if it prints False. Never change a pinned hash to match a download.
- **The install's final rename is denied:** antivirus scans can hold the new files open; the
  installers retry for up to two minutes.
- **Verus fails to start:** it needs the Rust toolchain of its release (`[verus] rust-toolchain`).
- **OVMF doesn't reach its boot manager:** read `<repo>\target\setup-check\ovmf-stderr.log` and
  `ovmf-serial.log`. If QEMU reports that the host doesn't support `vmx`, WHPX can't expose nested
  VT-x: check the Windows Hypervisor Platform row. On an AMD CPU, WHPX gives QEMU guests nested SVM rather than
  VT-x, so this check always fails there; everything but hv's VT-x scenarios still works. `-accel tcg` works
  without WHPX, but can't run VT-x guests. Under WHPX, QEMU's warning about "interrupt vector 0" is harmless.
- **Docker checks fail:** start Docker Desktop, switch it to Linux containers, and allow privileged
  containers. The loop-device check installs `util-linux-core` in its throwaway container, so it
  needs network access.
- **QEMU 11.1.0:** with `-cpu host`, OVMF hangs under WHPX: 11.1.0 has it write
  IA32_FEATURE_CONTROL, which Hyper-V has already locked ([nested-probe.md](nested-probe.md),
  finding 1). Only `-cpu host,-vmx` boots, and it hides VMX from the guest's CPUID, which is why the
  pin is 11.2.0-rc0.
