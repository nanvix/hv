# Linux images

hv's root partition runs Azure Linux 4, and its Linux children run Azure Linux 4 or a minimal
direct-boot kernel. This page describes how those artifacts are built; `docker/README.md` has the
exact container commands. Every external input is pinned in `tools/versions.toml`.

## Pipeline

```mermaid
flowchart LR
    pins["tools/versions.toml"] --> image["Build image<br/>(docker/)"]
    srpm["Azure Linux kernel<br/>source RPM"] --> rpms
    image --> rpms["rpms: kernel-hv, hvdrv-kmod, hv-tools, openvmm-hv<br/>(packaging/rpm/)"]
    openvmm["third_party/openvmm,<br/>mu_msvm release"] --> rpms
    rpms --> repo["Local RPM repo"]
    base["minimal-os base image<br/>(OCI artifact)"] --> stage["images stage"]
    stage --> ic["Image Customizer<br/>(privileged container)"]
    repo --> ic
    ic --> finish["images finish"]
    srpm --> finish
    finish --> out["target/images"]
```

1. **Build image.** One container image, derived from a digest-pinned Azure Linux 4 core image,
   builds everything. It carries the kernel's Rust toolchain from the Azure Linux repositories
   (rustc, `rust-src`, bindgen, clang/LLVM), version-locked because the kernel and out-of-tree Rust
   modules must use identical compilers, and hv's own toolchain through rustup.
2. **`kernel-hv`.** The pinned Azure Linux kernel source RPM, rebuilt with its own spec and a
   config overlay (`packaging/rpm/kernel-hv/kernel-hv.config`) that enables Rust-for-Linux, pins
   the QEMU devices on, and adds bare-metal client drivers. The packages are renamed `kernel-hv`,
   and their release gains `.hv<n>`, `kernel-hv`'s own release (as in `6.18.64-1.1.hv1.azl4`), so
   stock kernel updates never replace them and `uname -r` stays distinct from the stock kernel's.
   The kernel also gets the one source patch that the owner allowed, which keeps the root's locked
   x2APIC usable without interrupt remapping ("kernel-hv's patches" below).
   `kernel-hv-devel` also carries the Rust artifacts (`rust/*.rmeta`, the proc-macro libraries,
   and the generated bindings) that `hvdrv` compiles against. **`hvdrv-kmod`** then builds
   `hvdrv` for that kernel ([hvdrv](hvdrv.md)), with its user-space test in `hvdrv-kmod-tests`, and **`hv-tools`**
   packages `hvctl` and `hv-testvmm` ([hvctl](hvctl.md)), with the `child-payload` scenario, and the bare-metal
   stick's runner and probe, in `hv-tools-tests`.
   **`openvmm-hv`** packages OpenVMM from the `third_party/openvmm` submodule, with hv's backend,
   and mu_msvm's UEFI firmware for UEFI children ([OpenVMM integration](openvmm-integration.md)).
3. **Images.** The Azure Linux Image Customizer turns the pinned `minimal-os` base image into the
   root disk and the Azure Linux child disk (`images/azurelinux/`). It runs in its own privileged
   container, between two build-container steps that stage its inputs and then extract and check
   its outputs; `cargo xtask images` runs all three. Besides `kernel-hv`, `hvdrv-kmod`, and
   `hv-tools`, the root disk gets `openvmm-hv`, `util-linux`, whose `coresched` the scenarios with SMT
   on read core-scheduling cookies with ([hvctl](hvctl.md#core-scheduling)), and the Intel Wi-Fi
   firmware and regulatory database that the bare-metal client drivers need. For the bare-metal
   stick, it also gets a persistent journal, `curl`, the OpenSSH clients, `dosfstools`, `tar`,
   `ethtool`, `hv-stick.service`, which mounts the stick's results volume, and `hv-bm.service`, its
   runner, which starts only on the stick's command lines ([bare metal](bare-metal.md#the-usb-image)).
4. **Minimal child.** A small kernel from the same kernel source (`x86_64_defconfig` plus
   `images/minimal/kernel.config`) and a busybox initramfs, built in the build container.

## Artifacts

| Artifact | Used by |
|---|---|
| `rpms/`: `kernel-hv`, `kernel-hv-devel`, `hvdrv-kmod`, `hv-tools`, `openvmm-hv`, … as a local repository | The images; `hvdrv` builds |
| `root.raw`: GPT disk with an ESP (shim and GRUB) and an ext4 root | The root partition's disk |
| `root-boot/`: `vmlinuz`, `initramfs.img`, `cmdline`, `config`, `release` | The hv ESP: hvloader boots the root kernel directly |
| `child.raw` | Azure Linux children (UEFI and VMBus under OpenVMM) |
| `minimal/`: `vmlinuz`, `initramfs.img` | Minimal direct-boot children for fast tests |
| `ssh/`: an SSH key pair | Logging in to the root and the Azure Linux child |

`cargo xtask image usb` then makes the bare-metal USB image, `usb.raw`, from `root.raw`,
`root-boot/`, `child.raw` and `minimal/` ([bare metal](bare-metal.md)). It's `root.raw` with an ESP
that boots hv in place of the disk's own, then two partitions: `HVCHILD`, which holds `child.raw`,
and `HVRESULTS`, an empty FAT32 volume for unattended runs' results. That ESP holds hvloader (as the
removable-media loader `\EFI\BOOT\BOOTX64.EFI`, and as `\EFI\hv\hvloader.efi` for a firmware boot
entry), `hv.elf`, the root's kernel and initramfs, the minimal child's, and an `hv.toml` that boots
the root's with the disk's command line and without development-only settings. The disk's
partitions keep their GUIDs, since the command line names the root partition by it and
`/etc/fstab` the ESP. QEMU scenarios with `[usb]` boot the same layout
(`tests/scenarios/README.md`). Two options, for test labs only, change the image's root partition
in the build container: `--autologin-tty1` logs root in on the display's console too, and
`--ssh-key <file>` authorizes more SSH keys for root (`docker/README.md`).

## Boot paths

The root disk boots two ways, with the same kernel, initramfs, and command line:

- **Under hv:** hvloader loads `root-boot/vmlinuz` and `root-boot/initramfs.img` from the hv ESP
  and passes `root-boot/cmdline`, which names the root filesystem by `root=PARTUUID=…`.
- **Without hv:** the disk's own ESP boots through shim and GRUB, for recovery and for testing the
  image on its own.

The root's console is COM2 (`console=ttyS1,115200`), because hv owns COM1; root is logged in
automatically on it. SSH accepts the `ssh/` key for root: Azure Linux disables root logins over
SSH, and the images re-enable them for keys only. The command line also carries
`nmi_watchdog=0` and `mem_sleep_default=s2idle`.

The Azure Linux child boots through UEFI, as OpenVMM boots it with mu_msvm, `--hv`, its disk on
VMBus SCSI (storvsc), and a VMBus NIC (netvsc). Its console is COM1 (`console=ttyS0`), where root
is logged in automatically. Once the boot has finished, a unit of the image,
`hv-child-ready.service`, prints `HV_CHILD_READY: <state>` there through the kernel log:
`running`, or `degraded` after a `hv-child: failed unit: <unit>` line for each failed unit.

The minimal child has no disk: a VMM boots its `vmlinuz` and `initramfs.img` directly, with
`console=ttyS0 earlycon=uart8250,io,0x3f8` on the command line. Its init prints
`hv-minimal: kernel <release>, cpus <online CPUs>` on the console, then `HV_MINIMAL_SHELL_READY`,
and then starts a shell. Seven words on the command line change that:

- `hv_minimal.cpus=N`: the marker needs N CPUs online. Otherwise init prints
  `HV_MINIMAL_FAIL: <reason>` instead, on one line.
- `hv_minimal.hotplug`: before the marker, and before the checks below, init takes each CPU but CPU
  0 offline and online again, so that each one takes an INIT and SIPIs after it ran, and not only at
  boot, where it waits for them from the start. Until its INIT, an offline CPU halts with its
  interrupts off. For each CPU, init prints three `hv-minimal: hotplug:` lines: `taking cpu1
  offline`, `cpu1 is offline`, and `cpu1 is back online`. If a CPU stays online, or doesn't report
  within Linux's 10 s that it's alive, or if the child has only CPU 0, init prints
  `HV_MINIMAL_FAIL: hotplug: <reason>` in place of the marker. Linux waits for the rest without a
  limit: if a CPU hangs there, init does too, and its last line names the step.
- `hv_minimal.hv1`, for a child with the HV#1 interface (OpenVMM's `--hv`): before the marker,
  init reports, as `hv-minimal: hv1:` lines, what the child sees of the interface, and checks it:
  - each CPU's VP index (`HV_X64_MSR_VP_INDEX`, through the msr driver), which must be the CPU's
    number;
  - that the TSC's frequency (`HV_X64_MSR_TSC_FREQUENCY`) isn't 0; init never prints the frequency;
  - the clocksources;
  - the clockevent device, which must be the synthetic timers' (`Hyper-V clockevent`), so that the
    sleeps below wake on them;
  - a sleep of 5 s with the TSC as the clocksource, and one with the reference TSC page, each after
    init reads the current clocksource back, since the kernel keeps its clocksource when it can't
    switch, and each as the uptime and the reference counter (`HV_X64_MSR_TIME_REF_COUNT`) measure
    it, which must agree to within 2%, and within the counter's uncertainty: init reads the uptime
    between two reads of the counter, whose gap a loaded host can widen;
  - the synthetic timers' interrupts during the sleeps, which mustn't be 0;
  - what a read of the reference counter, of the VP index, and of the SynIC's `SCONTROL`, which the
    VMM answers, costs, in nanoseconds, over 100 reads each, with the other CPUs taken offline, so
    that no read waits for an IPI to CPU 0. More reads would take minutes on the KVM lane's slowest
    runners;
  - the kernel's lines about Hyper-V and its clocksource, but none that gives a frequency;
  - and, over the whole run, no kernel line about an unstable or skewed clock.

  The first check that fails prints `HV_MINIMAL_FAIL: hv1: <reason>` in place of the marker.
- `hv_minimal.stageb`, for a child that runs in stage B, where hv keeps its CPUs' local APICs
  ([OpenVMM on hv](architecture/openvmm.md#interrupts)): before the marker, init checks that
  - each CPU has the TSC-deadline timer (`tsc_deadline_timer` in `/proc/cpuinfo`), which
    OpenVMM's CPUID reports only to a stage B partition;
  - each online CPU's clockevent device is the local APIC's in TSC-deadline mode
    (`lapic-deadline`), which Linux prefers to the timer's other modes
    ([vLAPIC](architecture/vlapic.md)). With `hv_minimal.hv1`, Linux ticks on the HV#1 interface's
    synthetic timers instead, so init checks only the CPUID flag;
  - and each CPU's APIC is in the mode that Linux picks, which init reads from `IA32_APIC_BASE`
    through the msr driver: x2APIC mode with `hv_minimal.hv1`, since the HV#1 interface vouches for
    it without interrupt remapping, and xAPIC mode without it. hv serves the first through the
    APIC's MSRs and the second through its page, so a child that a new kernel or VMM moved to the
    other mode would no longer test the path that it's there for.

  It reports what it found, with the kernel's lines about the TSC-deadline timer, on
  `hv-minimal: stageb:` lines, and prints `HV_MINIMAL_FAIL: stageb: <reason>` in place of the
  marker if a check fails.
- `hv_minimal.timer=oneshot` or `hv_minimal.timer=periodic`, beside `hv_minimal.stageb`, for a child
  whose kernel leaves TSC-deadline mode alone (`lapic=notscdeadline`), and so hides its flag from
  `/proc/cpuinfo`: no CPU may have the flag, and each online CPU's clockevent device must be the
  local APIC's in its other modes (`lapic`) and tick in the mode that the word names, by
  `/proc/timer_list`. Linux ticks in one-shot mode, or, with `nohz=off highres=off`, in periodic
  mode (`child-linux-apic-timer`). Init waits until the console has sent what it printed, since
  those bytes cost CPU 0 its ticks on a slow host. It then keeps every CPU busy for 2 s, and each
  one's timer must give it the interrupts that Linux programmed for that time, by `LOC` in
  `/proc/interrupts`: at least a seventh of them, since a slow host merges ticks, and at most half
  as many again, for the error in Linux's measure of the timer's rate. In one-shot mode, it may be
  three times as many, since a tick that such an error makes early costs a second interrupt. Every
  other CPU's timer must give at least half of what CPU 0's gives. No CPU may take the PIT's ticks
  instead: with a dead APIC timer, Linux still comes up on those, and its clockevent devices can
  still be called `lapic`. The timer's rate must be about the 200 MHz of OpenVMM's APICs, from two
  thirds of that to half as much again. Linux measures it as it boots, and programs its ticks by
  that, so their number says nothing about the rate. With `apic=verbose`, it logs how far the timer
  and the TSC counted in the same time, and init takes the rate from the two and from the TSC's own
  (`tsc_early_khz`). So it's right even where Linux's measure isn't: on a very slow host, Linux
  takes longer than the 4.7 s after which its PM timer wraps, and gets both numbers too high by the
  same factor. Linux then programs fewer ticks by that factor, and init expects as many. This word
  needs `apic=verbose` and `tsc_early_khz`. With `hv_minimal.hold`, init also judges that wait, in
  which the CPUs are idle and only their timers wake them. In one-shot mode, it may take twice as
  long as Linux programmed at most, by the child's own clock. In periodic mode, it may take any
  time, since on a very slow host, a tick can cost more than its period, and leave the processes no
  time for many seconds. But a quarter of the ticks must come meanwhile.
- `hv_minimal.hold=S`: init waits S seconds before the marker, or the failure, and prints
  `hv-minimal: hold: sleeping S s` right before the wait and `hv-minimal: hold: slept T s` right
  after it, with T by the child's own clock. So children started one after another all run at once,
  however fast they boot (`children-4x`), and a scenario can time the wait on the root's clock,
  since only the child's clockevent ends it (`child-linux`). The first line comes once the console
  has sent what init printed before, which would delay it on a slow host. With `hv_minimal.timer`,
  the wait then starts once the console has sent that line too.
- `hv_minimal.poweroff`: init powers the machine off (S5) after the marker or the failure,
  instead of starting a shell, so that the VMM exits. It closes the console first, which waits
  until the UART has sent everything: `poweroff -f` doesn't wait, and a fast child lost its marker
  that way.

Its kernel has Hyper-V's clock and timers (`CONFIG_HYPERV`), which stay idle without Hyper-V's
CPUID leaves. It boots under OpenVMM's Linux direct boot without `--hv`, on the PIT and the PM
timer, and with it, on Hyper-V's reference TSC page. It ticks at 100 Hz (`CONFIG_HZ_100`), as the
root does, rather than x86_64_defconfig's 1000 Hz: each tick costs the child exits to its VMM,
slow under nested virtualization, and until its TSC clocksource takes over at boot, its time moves
only with the ticks that come. OpenVMM exits when the child powers off if
it runs with `--guest-shutdown-action exit`. With `panic=-1` on the child's command line, a panic
resets the child, and `--guest-reset-action exit:<code>` then ends OpenVMM with that code.

Under hv, the child scenarios also put `no_timer_check` on the minimal child's command line.
Without `--hv`, Linux checks at boot that the PIT's ticks reach it through the I/O APIC
(`timer_irq_works`): enough of them must arrive within a time that it measures on the TSC, before
it knows the TSC's frequency. Each tick costs the child several exits, slow under nested
virtualization, so late ticks fail the check and the kernel panics with "IO-APIC + timer doesn't
work!", though the route works. Linux skips the check itself on Hyper-V.

The scenarios also keep the child's boot to few exits, since each one is slow under nested
virtualization; in the KVM lane (docs/ci.md), without the following, the child wasn't up after
300 s:

- `loglevel=6`, before `earlycon=`, which shows what the kernel logged before it: the console gets
  the kernel's notices and worse, among them its command line. OpenVMM's direct boot puts `debug`
  first on the command line, which sends every line there, and each byte on the serial port costs
  the child exits.
- `tsc_early_khz=<kHz> tsc=reliable`: Linux takes the TSC's rate rather than calibrate the TSC.
  Nothing tells it to the child, which has no HPET, so Linux calibrates against the PIT and the PM
  timer, each read an exit, which fails. Linux then marks the TSC unstable, keeps time in timer
  ticks, which come late, and calibrates its delay loop on them. `tsc=reliable` keeps the
  clocksource watchdog from reading the PM timer, whose slow reads would mark the TSC unstable
  again. The scenarios' driver takes the rate from hvdrv's line about hv (`TSC at <Hz> Hz`), and
  fails without it.

The initramfs images are generic (dracut `hostonly="no"`): Azure Linux defaults to host-only
images, which would carry only the drivers of the machine that built them.

## Image Customizer notes

Image Customizer 1.7.0 needs three workarounds for Azure Linux 4 inputs:

- It treats Azure Linux 4.0 as a preview distro version, so the configurations enable the
  `preview-distro-version` preview feature.
- Its bootloader reset reads `/etc/selinux/config`, which `minimal-os` lacks (it has no SELinux),
  so the configurations add one with `SELINUX=disabled`.
- Its bootloader reset writes `root=` as the build-time loop device (`root=/dev/loop2p2`) or as
  the filesystem UUID, adds `console=ttyS0 earlyprintk=ttyS0`, leaves runs of spaces in the
  command line, and keeps the boot entries of kernels that the configuration removed. A
  post-customization script points every `root=` at the root partition's `PARTUUID` (as
  `/etc/fstab` already does), removes stale entries, squeezes the spaces, and, for the root disk,
  drops the `ttyS0` defaults.

It also indexes the `--rpm-source` directory in place, so the directory must be writable, and the
build runs it with `--disable-telemetry`. `cargo xtask images --rpms <dir>` takes a downloaded
`linux-artifacts` `rpms/` folder as-is, `repodata/` included: the build copies the folder's RPMs
into a repository of its own in the build cache and leaves the folder untouched, since Docker
Desktop's Windows bind mounts can't rewrite an existing `repodata/`.

The `minimal-os` artifact is an ORAS-style OCI artifact: an index whose linux/amd64 manifest (the
pinned digest) has three layers, the disk (`image.vhdx.xz`), its SPDX SBOM, and the SBOM's
signature. The build fetches the disk with plain registry requests and checks each digest;
`oras pull --platform linux/amd64 <reference>` fetches the same files.

## Booting the images in QEMU

Without hv, the images boot in QEMU for Windows (`tools/versions.toml`'s `[qemu]`; with 11.1.0,
use `-cpu host,-vmx`). The root disk boots through its own ESP with OVMF and a copy of the
firmware's variable store, and its console is the second serial port:

```powershell
$q = "$env:LOCALAPPDATA\hv\tools\qemu\<version>"
Copy-Item $q\share\edk2-i386-vars.fd target\images\vars.fd
& $q\qemu-system-x86_64.exe -accel whpx -machine q35 -cpu host -smp 2 -m 2G `
  -drive "if=pflash,format=raw,readonly=on,file=$q\share\edk2-x86_64-code.fd" `
  -drive if=pflash,format=raw,file=target\images\vars.fd `
  -drive if=none,id=root,format=raw,file=target\images\root.raw,snapshot=on `
  -device nvme,serial=hvroot,drive=root `
  -netdev user,id=net0,hostfwd=tcp:127.0.0.1:2222-:22 -device e1000e,netdev=net0 `
  -serial null -serial stdio -display none
# From another terminal, once the root is up:
ssh -i target\images\ssh\id_ed25519 -p 2222 root@127.0.0.1
```

hv's path boots the same disk without firmware: replace the two `pflash` drives with
`-kernel target\images\root-boot\vmlinuz -initrd target\images\root-boot\initramfs.img -append
(Get-Content target\images\root-boot\cmdline)`. The minimal child needs no disk:
`-kernel target\images\minimal\vmlinuz -initrd target\images\minimal\initramfs.img -append
console=ttyS0 -serial stdio`. With `hv_minimal.poweroff` also on its command line, QEMU exits once
the child has printed its marker.

## kernel-hv's patches

`packaging/rpm/kernel-hv/patches/` holds `kernel-hv`'s source patches. The owner allowed one, the one below,
as the only exception to a configuration-only `kernel-hv` (2026-12-02). Each patch is in `git format-patch`
form, made against the pinned source RPM's kernel, and bound for upstream Linux; drop it once the pinned
kernel carries it. The patches change Linux, so they're under its license, GPL-2.0-only. `build.sh` applies
every `*.patch` there, in name order, through the spec's hook for local patches (`linux-kernel-test.patch`),
and the build stops if one doesn't apply. A new or changed patch bumps `release` in `build.sh`.

| Patch | Why | Upstream |
|---|---|---|
| `0001-x86-apic-Keep-a-locked-x2APIC-usable-without-interru.patch` | hv's root has a locked x2APIC, no interrupt remapping, and no hypervisor bit in CPUID, so Linux hits the `BUG_ON()` in `setup_IO_APIC()` | Not sent yet |

The owner sends each patch upstream: apply it to a mainline tree with `git am`, add a `Signed-off-by`,
check it with `scripts/checkpatch.pl`, and send it to the addresses that `scripts/get_maintainer.pl` lists.
Notes about the patches belong here rather than in `packaging/rpm/kernel-hv/`, every file of which feeds
`kernel-hv`'s rebuild hashes.

## Updating the pins

Azure Linux publishes a kernel about monthly. To move `kernel-hv` to it, update
`azurelinux.kernel-srpm` (and usually `base-image` with its digest), then run `cargo xtask rpms`.
The kernel's config check reports any newly visible option that the overlay must decide, and the
build stops if a patch no longer applies ("kernel-hv's patches"). When a change to
`packaging/rpm/kernel-hv/` changes the built kernel without a new source RPM, bump `release` in its
`build.sh`.
