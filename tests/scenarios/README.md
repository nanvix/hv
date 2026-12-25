# QEMU scenarios

`cargo xtask qemu <name> [--release] [--accel whpx|tcg]` boots the scenario `<name>.toml` in QEMU and
checks its outcome (docs/PLAN.md sections 7.4 and 8.2). A scenario passes when the guest writes its
success value to isa-debug-exit (port 0xf4) before the timeout, or, for a `shutdown` scenario, when the
guest ends QEMU itself, and when the serial logs hold the scenario's markers; anything else exits
non-zero. A scenario whose `[local-disk]` image isn't there is skipped.

Each run writes its files to `target/qemu/<name>/`: the ESP image (or, with `[usb]`, the USB disk)
and a fresh copy of the OVMF variables (unless the scenario boots a kernel directly), and the serial
logs `hv.log` (COM1, hv's console) and `root.log` (COM2, the root's console).

| Key | Meaning |
|---|---|
| `timeout-secs` | Required. Runs that take longer are killed and fail |
| `kvm-timeout-secs` | The timeout of a run under KVM (`--accel kvm`), longer than `timeout-secs`, which the other accelerators keep. Under the KVM lane's nesting, each exit of a child that goes to the root costs milliseconds (docs/ci.md, "The KVM lane"), so a scenario that boots a Linux child takes minutes longer there |
| `debug-exit` | The value (0x01 to 0x7f) that the guest writes to isa-debug-exit when it passes. QEMU then exits with `(value << 1) \| 1`. QEMU ends the VM asynchronously, so the guest should halt after the write. A scenario has either `debug-exit` or `shutdown = true` |
| `shutdown` | Whether the guest passes by ending QEMU itself, with status 0, instead of writing isa-debug-exit (default `false`): it powers off, or it resets, which ends QEMU because xtask passes `-no-reboot`. Such a scenario needs serial markers, one of them not empty and not in `[serial] kvm-skip`: they tell the power-off from the reset (Linux logs `reboot: Power down` or `reboot: Restarting system`), and either from a guest that died early |
| `vmx` | Whether the guest needs VT-x (default `false`). These scenarios run on WHPX with QEMU 11.2 or later, or on KVM where the host's KVM nests VT-x. On WHPX, guests get `-cpu host`, except under QEMU 11.1, which hides VMX (`-cpu host,-vmx`) because OVMF faults when it's exposed; on TCG, they get `-cpu max` with the flags below; on KVM, `-cpu host` |
| `svm` | Whether the guest needs AMD-V (SVM) with nested paging (default `false`; not with `vmx`). On TCG, these scenarios get `-cpu max,+svm,+npt` with the flags below: TCG runs SVM with nested paging, but not next-RIP saving, decode assists, flush-by-ASID, or virtual NMIs (docs/PLAN.md section 7.6). On WHPX, they get `-cpu host`, which exposes nested SVM on an AMD host, and on KVM too, where the host's KVM nests SVM. hv picks SVM by the CPU's vendor, so these scenarios build hv as the others do; TCG's `max` model is AMD's with SVM even without the flags, so hv picks SVM in every TCG scenario |
| `iommu` | QEMU's IOMMU, which comes before the other PCI devices, with `intremap=off`, since hv remaps no interrupts: `"intel"` (the default) for `intel-iommu`, whose DMAR hv's VT-d takes, or `"amd"` for `amd-iommu`, whose IVRS hv's AMD-Vi takes (docs/architecture/boot.md, "AMD-Vi first") |
| `persistent-variables` | Whether the scenario needs UEFI variables that persist from one of its boots to the next (default `false`), such as the persistent log region's address, by which a later boot finds the previous boot's log. KVM runs keep OVMF's variables read-only, so they refuse these scenarios (docs/ci.md, "KVM"). Single boots don't need it: hvloader's one-shot is a file on the ESP |
| `kvm-cpu-flags` | QEMU CPU flags that a KVM run adds to `-cpu host` (default none), each one of `-cpu`'s comma-separated properties, such as `"-spec-ctrl"`, so that hv runs on a CPU without what they hide, or with what they set, such as `"phys-bits=52"`. Only KVM runs take them, so the other accelerators refuse the scenario rather than run it on another CPU. A flag's name can be its vendor's, as Intel's `-spec-ctrl` is: such a scenario needs `vmx` or `svm` to keep it on that vendor's CPUs |
| `kvm-only` | Whether only KVM runs take the scenario (default `false`), for what the other accelerators don't do, such as delivering a machine check from QEMU's monitor to a guest that runs nested. The others refuse it |
| `smp`, `memory-mib` | vCPUs and memory (default 1 and 512) |
| `hv-features` | Cargo features to build hv with (default none), such as a test hook: `["test-ud"]` |
| `qemu-args` | More QEMU arguments, appended last, so they can override xtask's: for example, `["-action", "reboot=reset"]` makes a reset reboot the guest, where xtask's `-no-reboot` would end QEMU |
| `[esp] boot` | The bare-metal package that boots as `\EFI\BOOT\BOOTX64.EFI` (default `hvloader`). hv is always `\EFI\hv\hv.elf` |
| `[esp.files]` | More ESP files, each an ESP path and a source path relative to the repository root, for example `'EFI/hv/hv.toml' = "tests/scenarios/boot-smoke/hv.toml"` |
| `[esp.kvm-files]` | ESP files that runs under KVM take instead of `[esp.files]`' at the same ESP paths, spelled as there, so each path must be one of `[esp.files]`', for what hv or the scenario does differently under KVM's nesting: for example, the root payloads' hv.toml says `nested=kvm` there, since KVM forces no MWAIT or MONITOR exit, so hv leaves MONITOR's leaf to the root; and the child scenarios' `hv-test/timeouts.sh` gives their children longer to be up |
| `[esp.kernels]` | Linux boot-protocol kernels on the ESP, each an ESP path and a bare-metal package, for example `'EFI/hv/vmlinuz' = "payloads"`. The package's flat image goes there as a bzImage: its ELF's loadable segments at their physical addresses, as `llvm-objcopy -O binary` lays them out. hvloader boots it as the root's kernel, or a driver has OpenVMM boot it as a child's, as `child-events`' does |
| `[esp.payloads]` | Flat test payloads on the ESP, for the partitions that a driver in the root runs, each an ESP path and a bare-metal package, for example `'hv-test/child-payload.bin' = "child-payload"`. The package's flat image goes there, as in `[esp.kernels]` |
| `[esp.apps]` | UEFI applications on the ESP, each an ESP path and a bare-metal package for `x86_64-unknown-uefi`, whose image goes there as it is, for example `'EFI/hv/vmlinuz' = "efi-stub"`, the stand-in for a kernel's EFI stub that the native scenario starts in hvloader's native mode |
| `[esp] results` | The files that HVRESULTS must hold after the run, by their relative paths in it, for example `["boot/0000/hvloader.log"]`. With the key, the ESP's disk is a GPT disk with the ESP and then an empty HVRESULTS of 64 MiB, as on the bare-metal USB image, where hvloader finds it under `[ladder]`; once QEMU ends, whether the run passed or not, xtask copies its files to `target/qemu/<name>/HVRESULTS/`. A `[usb]` scenario's disk has HVRESULTS already. A `bootinfo.bin` among the files must be a record that hvloader could have written: it has the memory map's section; CPUID's leaves 0 and 80000000H, no leaf past the last of its range nor twice, and leaves 1 and 7 where leaf 0 reaches them; a DMAR, if any, that parses, and a VT-d unit's registers and queue for each of its DRHDs, in its order, or none without it, and neither VT-d section where hv refuses a DRHD's register base; the VMX, lock, and MTRR readings, each in a space of its section's and none twice, with the host bridge's 64 configuration doublewords, and exactly the MSRs that hvloader-core's `record` module reads for the processor and the host bridge that the record describes, IA32_MTRRCAP read alike in both sections; the TCO's TCO1_STS, TCO2_STS, TCO1_CNT, and GCS as hvloader found them, then its TCO1_CNT, TCO_TMR, and GCS as hvloader armed it, with the timer running and NO_REBOOT clear, which q35's ICH9 always gives, with SECOND_TO_STS set where the boot's `hvloader.log` says that the watchdog ran out a second time, and only there; on a boot of hv, this build's BootInfo, with the header that hv takes, which locates a map of that size and the command line's section, and a map of as many descriptors as hv's `BootInfo` line on COM1 reports for the boot; and the end marker. Each one must be a boot of hv's unless `[esp] native-records` lists it |
| `[esp] native-records` | The `bootinfo.bin` files among `[esp] results` that native boots wrote, which hold the memory map alone, without BootInfo or the command line |
| `[kernel] package` | A bare-metal package that QEMU boots directly with `-kernel`, through its Xen PVH note, under QEMU's own firmware (SeaBIOS) instead of OVMF and an ESP. Such a scenario can't have an `[esp]` |
| `[kernel] image` | Instead of `package`: a Linux kernel image, relative to the repository root, such as the minimal child's `target/images/minimal/vmlinuz` from `cargo xtask images`, which QEMU boots the same way through the Linux boot protocol |
| `[kernel] manifest` | Instead of `package`: a bare-metal crate that is a workspace of its own, such as the SVM probe's `tests/probes/svm-probe/Cargo.toml`, relative to the repository root. xtask builds it for `x86_64-unknown-none`, with its own lock file, and QEMU boots its ELF as a package's |
| `[kernel] cmdline` | The command line that QEMU passes to that package, image, or crate (`-append`) |
| `[kernel] initrd` | A bare-metal package whose flat image (as in `[esp.kernels]`) QEMU passes as the initrd (`-initrd`): the PVH start info's first module |
| `[kernel] initrd-image` | Instead of `initrd`: an initrd, relative to the repository root, such as `target/images/minimal/initramfs.img` |
| `[root] disk` | A root disk image, such as `target/images/root.raw` from `cargo xtask images`, which QEMU attaches as an NVMe disk with `snapshot=on`, so the run's writes are discarded |
| `[root] boot` | The directory with that disk's `vmlinuz`, `initramfs.img`, and `cmdline`, such as `target/images/root-boot`. The ESP gets the kernel and the initramfs, and an hv.toml that boots them with the disk's command line, then `no_timer_check` |
| `[root] cmdline` | Arguments that hv.toml adds after those |
| `[root] partitions` | The partition cap that hv.toml sets (`partitions` under `[hv]`), the root's included, from 1 to 16384, such as children-4x's 5, which admits four children; hv's default, 256, without it |
| `[root] smt` | Whether hv.toml turns SMT on (`smt = true` under `[hv]`), so that every hardware thread runs a root vCPU, the SMT siblings included, as in children-smt-on; off, hv's default, without it |
| `[local-disk] image` | A disk image that a tool makes outside the repository, such as the Windows Server child's (docs/windows-images.md), by its path in the local images' directory: `HV_IMAGES_DIR`, else `%LOCALAPPDATA%\hv\images`. QEMU attaches it to the root as an NVMe disk after `[root] disk`, with `snapshot=on`, so the run's writes are discarded and the image stays as the tool made it. Without the image, xtask skips the scenario before it builds anything: it says why, and exits with 0, so such a scenario stays out of CI's lists, where a skip would read as a pass. Needs `[root]`, and no `[usb]` |
| `[local-disk] format` | The image's format, as QEMU names it: `"raw"`, or `"vpc"` for a VHD, such as the fixed VHD that OpenVMM creates |
| `[local-disk] serial` | The NVMe disk's serial number, 1 to 20 letters and digits, by which the root finds it, as `/dev/disk/by-id/nvme-QEMU_NVMe_Ctrl_<serial>`. Each scenario picks its own, such as `hvchild` for a child's disk, which `child-azurelinux`'s `qemu-args` give `child.raw` too, but not `hvesp`, `hvroot`, or `hvusb`, which xtask's own disks have |
| `[local-disk] made-by` | What makes the image, which the message that skips the scenario names |
| `[usb] bus` | Boots one disk laid out as the bare-metal USB image (`cargo xtask image usb`) instead: the `[root] disk`, with the scenario's ESP in place of its own, then the `HVCHILD` and `HVRESULTS` partitions, which the run copies to `usb.raw`. QEMU attaches it as a USB stick on an xHCI controller (`"usb"`, the default) or as an NVMe disk (`"nvme"`). On a USB stick, the root's command line also gets the USB image's own arguments, which keep internal disks (NVMe, SATA, and others) down, between the disk's and `no_timer_check`. Needs `[root]` |
| `[usb] child` | The disk image that `HVCHILD` holds, relative to the repository root, such as `target/images/child.raw`. Without it, the disk has no `HVCHILD` |
| `[usb] results-mib` | The size of `HVRESULTS`, an empty FAT32 volume, in MiB: 64 (the default) to 65536 |
| `[usb] ladder` | A plan.toml, relative to the repository root, that makes the disk the unattended ladder's stick, as `cargo xtask image usb --ladder` builds it (docs/bare-metal.md, "Unattended runs"): the stick's own ESP, with its hv.toml, variants, and default plan, in place of the scenario's, from `[root] boot` and the minimal child in `target/images/minimal`. The run reboots through the plan's steps as on the test machine (xtask leaves out `-no-reboot` and isa-debug-exit, so hv's fatal errors show the panic screen and reset), and passes once the stick powers itself off: it needs `shutdown = true`, and takes no `[esp]`, `hv-features`, `[screen]`, `[monitor]`, `[root] cmdline`, `partitions`, or `smt`, or `bus = "nvme"`, since the stick boots from USB with its own command line, which keeps NVMe disks down. xtask then copies HVRESULTS out, as for `[esp] results`, and checks that the run ended, that its bundle matches its `.sha256`, and that `cargo xtask bare-metal report` reads the bundle without a problem. It unpacks the bundle with the report's own reader, which takes only files and directories inside the run's directory, within the HVRESULTS volume's size, to `target/qemu/<name>/bundle/`, and writes the report to `target/qemu/<name>/report/`. Under `--accel tcg`, the stick's root command lines triple systemd's device and start timeouts, and a run that fails after systemd timed out runs once more, since a loaded host slows TCG's guest down |
| `[ladder] end` | How the ladder's run must end, as its `state.json` says, such as `"plan-done"`. Needs `[usb] ladder` |
| `[ladder] steps` | The results that the run's steps must have, by their names, such as `{ probe = "passed" }` |
| `[serial] com1`, `com2` | Text that `hv.log` and `root.log` must contain, in this order, for the run to pass |
| `[serial] kvm-skip` | Markers of `com1`'s or `com2`'s, each spelled as there, that runs under KVM (`--accel kvm`) don't check, for what KVM's nesting can't show, while the other accelerators check them all; xtask names each one that it skips. For example, root-smoke's CR0.CD marker: KVM's nested VMX loads L1's whole CR0 from the host-state area at each VM exit that it emulates, so CR0.CD doesn't stay set as hv set it (docs/ci.md, "The KVM lane") |
| `[screen] after` | A check of the display: once `hv.log` contains this text, xtask has QEMU dump the screen to `screen.ppm` through its monitor, which then connects to xtask (otherwise, and without `[monitor]`, the monitor is off). The dump stays in `target/qemu/<name>/`. The run fails if QEMU ends before the text or the dump |
| `[screen] color`, `at-least` | The check passes when at least the share `at-least` (above 0, at most 1) of the dump's pixels are exactly `color`, a 24-bit RGB value such as `0xa00000`. QEMU writes the dump in RGB, whatever the framebuffer's pixel format |
| `[monitor] after`, `command` | Something that happens to the machine during the run, such as a machine check: a second after `hv.log` or `root.log` contains the text `after`, xtask gives QEMU's monitor the line `command`, once. What the monitor says goes to `monitor.log` in `target/qemu/<name>/`. The run fails if QEMU ends before the command. Not with `[screen]`, which uses the monitor itself |

QEMU's DMAR lists its devices explicitly and has no catch-all VT-d unit (INCLUDE_PCI_ALL), so hv
refuses to start under QEMU unless hv.toml sets the development-only `unsafe_vtd_without_catch_all =
true` under `[hv]` (docs/architecture/boot.md, "VT-d first"). Nor does QEMU's q35 host bridge have the lock bits
that hv checks, so hv also refuses unless hv.toml sets `unsafe_unlocked_platform = true`. Every scenario's hv.toml
must set both.
The shared ones (boot-smoke, smp-smoke, and vmx-root-payloads) do, and so do crash-reboot's, watchdog-hang's,
child-machine-check's, which its SVM twin shares, oneshot's two (the default one, which oneshot-fallback and
oneshot-fresh share, and its variant's), native's, ladder's, watchdog-reset's, vtd-unsafe-quiet's (which logs errors
only, to check that hv still warns about each setting), and the hv.toml that `[root] boot` generates. Only
vtd-catch-all leaves out the first, and platform-locks the second, to check each refusal. A `[usb] ladder` stick has
its own hv.toml, which sets neither, so hv refuses, as on a machine that it doesn't know.

hv also refuses to start on a CPU that's known to lack a fix against speculation that it needs, unless hv.toml sets the
development-only `unsafe_missing_microcode = true` (docs/architecture/boot.md, "Starting hv's CPUs"). A scenario's
hv.toml sets it only where the scenario takes the fixes away itself: missing-microcode-allowed's, which vendor-refusal
shares, and vmx-root-payloads-no-spec-ctrl's. Where the host hides them, xtask sets it in each hv.toml on the ESP, and
says so: under KVM where the host's CPUID lists no IBPB, as on most hosted runners, and under WHPX on an AMD host.
Either way, hv warns of the setting, and of what each CPU lacks. Two scenarios leave it out to check the refusal:
missing-microcode, on TCG's plain `max`, and missing-microcode-cpu1, whose CPU 1 alone lacks a fix. xtask leaves a
`[usb] ladder` stick's hv.toml as it is.

A failed run prints the last lines of both serial logs.

Under TCG, a scenario that boots hv gets a CPU whose CPUID also lists the fixes against speculation that hv looks for
on AMD's processors, the vendor of TCG's CPU: IBRS, IBPB, an LFENCE that always serializes, and that SRSO spares it.
Plain `max` lists none of them. TCG never speculates, so it has nothing to fix, and it drops the MSR writes that they
announce, but hv then runs its mitigations as on a current processor. A `-cpu` in `qemu-args` replaces xtask's CPU,
these flags included, while `["-global", "max-x86_64-cpu.<property>=<value>"]` changes one property of it, under every
accelerator. Under TCG, a feature that a scenario turns on this way stays listed even where TCG doesn't emulate it.

A `[root]` scenario's root skips Linux's boot-time check that the PIT's ticks reach it through the I/O APIC
(`no_timer_check`): under nested virtualization on a loaded host, QEMU's ticks can come too late for the check,
and the root then panics although the route works. The bare-metal image (`cargo xtask image usb`) keeps the check.

The SVM scenarios that run under WHPX on an AMD host can fail on the platform itself when the host's CPUs are
saturated: the platform below hv can show hv a page's contents as other bytes for a moment, so hv may stop with an
unsupported root exit whose logged bytes aren't the root's instruction, or take an exception at code that can't
raise it; where it hits hv's own code or data, hv's behavior isn't defined. Such a stop is the platform's only with a
transient read, the same bytes read twice a moment apart through the same translation, once wrong and once right;
without one, or with a refusal that the fetch port logs, or with a guest write that could explain the bytes, it's
unclassified, run again on a quieter host, and investigated as a possible bug in hv (docs/testing.md, "Wrong reads
under nested WHPX"; [#2551](https://github.com/nanvix/hv/issues/2551)). `svm-child-azurelinux` beside a Verus job
hit it.

## Drivers in the root

A `[root]` scenario can run a test driver in the root without a new root image: its `[root] cmdline` has systemd
run the driver from hv's ESP, which the root mounts by-id (`/dev/disk/by-id/nvme-QEMU_NVMe_Ctrl_hvesp`) at
`/run/hv-esp`, and `[esp.files]` puts the driver and its data there (`child-linux.toml` shows how), and
`[esp.payloads]` the flat payloads that it runs in partitions, built from this tree. The driver ends
the run through isa-debug-exit. `lib/hv-test.sh` holds the drivers' helpers, which keep to what the root image has
(it has no awk). A scenario puts the file on the ESP as `hv-test/lib/hv-test.sh`, and the driver sources it from
there. It offers:
- `say` and `fail`, which log through the kernel log, cut to what `/dev/kmsg` takes, and `finish`, which ends
  the run;
- `root_booted`, and `need_hv`, which waits for hvdrv's `/dev/hv`;
- for a partition: `status` and `output`, from `hvctl list` and its service's journal; for an OpenVMM partition,
  `journal`, which reads its journal's records in JSON, `joined`, its output with its child's lines whole (`rejoin`),
  and `relay`, which relays its console to the root's, a line at a time, after its name, with its child's lines whole
  too; `type_at`, which types a command at OpenVMM's console; and `halted`, OpenVMM's lines when it stops a child;
- `oops`: the root's kernel oops, if any.

`lib/snapshot.sh`, which goes beside it, is for the drivers that have OpenVMM save children and restore them:
`run_child` runs a child whose memory is in a file, or a snapshot of one, and `save` has a child's OpenVMM save it.

A child's lines reach the root's console, and so `root.log`, through `relay`, as `<name>: <line>`, where
`[serial] com2`'s markers match them as text, within a line of the child's. OpenVMM writes the child's serial output and
its own log lines to its service's output, from more than one process, and the journal can end a record in the middle of
a child's line, with OpenVMM's lines between the pieces. `relay` and `joined` read the journal's records in JSON
(`journal`), and `rejoin` makes such a line whole again. journald ends a record without a newline only where it must:
when another process writes to the output, such as OpenVMM's VM worker, or when the line is longer than it takes. It
marks such a record with `_LINE_BREAK=pid-change` or `line-max`. So a marked record is a piece, which waits for the next
record of the same process, at most until nothing comes for 2 s, and every other record is a whole line. OpenVMM's lines
between the pieces reach the root's console first. journald also drops the carriage return that ends each of the child's
serial lines, so a line's end shows only in the marks. `child-linux`'s driver checks, before it starts its children,
that `rejoin` makes such a split line whole and keeps whole lines apart, and it looks for each child's up line in
`joined`. `children-4x`'s check that its children ran at once times their lines with `rejoin stamped`, which starts
each line with when its first record reached the journal.

The bare-metal stick runs some of these drivers as its child tests, with `HV_BM_STAGE` set, through
`root/hv-bm/child-test.sh` (docs/bare-metal.md, "Tests"). Then `say` also prints each line, `finish` exits with the
test's status instead of writing port 0xF4, and `clean` destroys every installed partition when the driver starts
and when it exits. The `child-tests-stick` scenario runs two of them that way.

QEMU comes from `%LOCALAPPDATA%\hv\tools\qemu\<version>`, with the version pinned in
`tools/versions.toml`, or from `HV_QEMU_DIR`.
