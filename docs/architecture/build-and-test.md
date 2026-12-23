# Build and test

Plan: §7 and §8, with details from the `xtask-build-test`, `nested-vmx-probe`, `ci-pipeline`, `azurelinux-images`,
`linux-child`, `child-tests`, `perf-hardening` (fuzzing), and `baremetal-laptop` entries in §9.4.
Setup steps are in `docs/dev-setup.md`, CI details in `docs/ci.md`, and the test inventory in [testing.md](../testing.md).

hv is developed on Windows 11. Everything that targets Windows or bare metal builds natively there, and everything
that targets Linux builds in a pinned Azure Linux 4 container. One tool, `cargo xtask`, drives both.

## Build topology

```mermaid
flowchart LR
    subgraph WIN["Windows 11 development host"]
        XT["cargo xtask"]
        RV["Rust and Verus:<br/>hv, hvloader, xtask"]
        Q["QEMU with WHPX"]
        subgraph DOCKER["Docker Desktop, Linux engine"]
            BC["Pinned Azure Linux 4<br/>build container"]
            IC["Image Customizer<br/>(privileged container)"]
        end
    end
    XT --> RV
    XT --> BC
    XT --> IC
    XT --> Q
    BC -- "RPMs: kernel-hv, hvdrv-kmod,<br/>hv-tools, openvmm-hv" --> IC
    IC -- "root disk, child images" --> Q
    RV -- "hvloader, hv, ESP image" --> Q
```

- **Native builds:** hv, hvloader, and xtask build with Rust 1.100.0, the toolchain of the pinned Verus release,
  which also runs natively. Bare-metal targets link with `rust-lld`.
- **Container builds:** `kernel-hv`, `hvdrv`, the root tools, OpenVMM, and all Linux images build only inside the
  pinned container, locally and in CI alike. Sources are mounted read-only, build trees stay in named Docker
  volumes, and only the outputs cross over to Windows, because bind mounts from NTFS are slow.
- **Image builds:** the Image Customizer runs in a privileged container of its own, because it attaches loop
  devices, and it sees only the build cache. Steps in the build container stage its inputs (the digest-checked
  base image, the image definitions, and the local RPM repository), then check its outputs and extract the root's
  kernel, initramfs, and command line for the hv boot medium.
- **Pins:** every external version is pinned in one place.

## Nesting levels

```mermaid
flowchart TB
    subgraph L0["L0: Windows 11 with Hyper-V"]
        subgraph L1["L1: a QEMU/WHPX VM: q35, OVMF, intel-iommu, NVMe disks, two serial ports"]
            HV["hv"]
            subgraph L2["L2: partitions"]
                R["The root: Azure Linux 4"]
                C["Children"]
            end
        end
    end
    HV --> R
    HV --> C
```

- hv runs at L1 and reads the VMX capabilities that Hyper-V exposes, not QEMU's. The root and the children both run
  at L2. WHPX gives its VMs nested VT-x only on an Intel host. On an AMD host, it gives them nested SVM instead, so
  the scenarios that need VT-x can't run there, while builds, proofs, tests, and the scenarios that don't need it
  can.
- The `nested-vmx-probe` gate passed: M2 is a go, with no need for a bare-metal Linux KVM host
  ([nested-probe.md](../nested-probe.md)). Nested VMX offers EPT, VPID, unrestricted guest, MSR and I/O bitmaps, and
  `intel-iommu` DMA remapping. It has no VMX preemption timer, no wait-for-SIPI (and drops INITs sent to CPUs that
  run a partition), and no APICv, VMCS shadowing, PML, or WBINVD exiting, and it forces HLT, MWAIT, and MONITOR
  exiting. It advertises the HLT activity state, but every VM entry in it fails. hv parks APs and intercepts the
  x2APIC ICR on every platform anyway, so the fallbacks that nesting forces are no preemption timer, no APICv, and
  no halted state, under which the root's idle loop spins through HLT exits.
- An hv triple fault hangs QEMU/WHPX instead of resetting it, so hv's panic path resets the platform explicitly,
  and xtask keeps its timeouts.
- Nested VMX needs QEMU 11.2. QEMU 11.1.0 can't boot OVMF while CPUID shows VMX, and runs only with
  `-cpu host,-vmx`, which hides VMX from hv. QEMU is pinned to 11.2.0-rc0, whose Windows installer lacks a few files
  that come from 11.1.0, until the first complete 11.2 installer ships and replaces the pin.
- Nesting needs QEMU's in-kernel APIC, the default under WHPX, so there's no split irqchip, and with it no
  interrupt remapping: `intel-iommu` does DMA remapping only.
- QEMU's DMAR lists explicit device scopes, with no INCLUDE_PCI_ALL unit, so QEMU runs set hv's development-only
  override of the catch-all check ([boot](boot.md#vt-d-first)); and its VT-d keeps a single fault record, so hv's
  polling of several records runs only in hv-iommu's host tests, on a simulated unit. Real hardware may differ in
  both.
- QEMU's instruction emulator can't handle MMX, SSE, or AVX accesses to MMIO, so hv and its test payloads use
  scalar MMIO accesses.
- QEMU's software emulator (TCG) can't emulate VT-x, so scenarios that need VT-x run under WHPX. Scenarios that
  don't, such as `boot-smoke`, also run under TCG, which is how CI runs them. TCG does emulate SVM with nested
  paging, but without next-RIP saving, decode assists, flushes by ASID, or virtual NMIs, so the SVM backend (M8) does
  without them, and CI can run its scenarios under TCG; a manual run on an AMD host checks its TLB handling (owner
  decision, 2026-12-03).

## The scenario framework

```mermaid
flowchart LR
    DEF["Scenario definition: QEMU arguments,<br/>expected serial markers, timeout, exit code"]
    X["cargo xtask qemu"]
    ESP["ESP image"]
    IMG["Root disk image"]
    QEMU["QEMU: WHPX locally,<br/>TCG in CI, KVM in the lane"]
    LOGS["Serial logs:<br/>hv on COM1, the root on COM2"]
    EXIT["Exit code from<br/>the isa-debug-exit device"]
    V["Pass or fail"]
    DEF --> X
    X -- "builds" --> ESP
    X -- "runs" --> QEMU
    ESP --> QEMU
    IMG --> QEMU
    QEMU --> LOGS --> V
    QEMU --> EXIT --> V
    X -- "timeout" --> V
```

A scenario passes when its markers appear in the serial logs and QEMU exits with the expected code before the
timeout. A test ends a run by writing a value to the exit device's I/O port, and QEMU then exits with
`(value << 1) | 1`. xtask builds the ESP image itself, and attaches the root disk built in the container. The same
definition runs under WHPX on the development host, under TCG when the scenario doesn't need VT-x, or under KVM
(`--accel kvm`), as in the KVM lane ([CI](../ci.md#the-kvm-lane)), where its `kvm-timeout-secs`,
`[esp.kvm-files]`, and `[serial] kvm-skip` apply.

## Disk layouts and images

```mermaid
flowchart LR
    subgraph OUT["Build outputs"]
        HVB["hvloader and hv"]
        RB["The root's kernel,<br/>initramfs, and command line"]
        RD["Root disk: Azure Linux 4,<br/>with its own ESP"]
        CD["Azure Linux child disk"]
        MC["Minimal child:<br/>kernel and initramfs"]
    end
    subgraph RL["QEMU, root layout"]
        ESP["hv's ESP, built per run:<br/>hv, the root's boot files, hv.toml,<br/>and the scenario's own files"]
        RDQ["The root disk, as a snapshot"]
        CDQ["A child's disk, as a snapshot"]
    end
    USB["USB image: the root disk,<br/>with hv's ESP in place of its own"]
    QU["QEMU's usb-boot: a disk with the<br/>same layout, as a USB stick"]
    BM["A USB stick for the<br/>bare-metal test machine"]
    HVB --> ESP
    RB --> ESP
    MC --> ESP
    RD --> RDQ
    CD --> CDQ
    HVB --> USB
    RB --> USB
    RD --> USB
    USB -. "same layout,<br/>QEMU's hv.toml" .- QU
    USB --> BM
```

- **The root layout,** which most scenarios use: xtask builds hv's ESP for each run, with hvloader, hv, the root's
  kernel and initramfs, an `hv.toml` that boots them with the root disk's own command line, and the files that the
  scenario adds. QEMU attaches the root disk as a snapshot, so a run's writes are discarded. The root can read hv's
  ESP, which is how a scenario hands files to the root, such as a child and the script that drives it.
- **The USB layout** is the bare-metal medium. `cargo xtask image usb` makes one disk: the root disk, with an ESP that
  boots hv in place of its own. That ESP holds hvloader, both as the loader that firmware starts from removable media
  and for a firmware boot entry, hv, the root's kernel and initramfs, the minimal child, and an `hv.toml` with no
  development-only setting. Two partitions follow: the Azure Linux child's disk, and an empty FAT32 volume for
  unattended runs' results. The root disk's partitions keep their GUIDs, because the root's command line and file
  systems name them. The `usb-boot` scenario checks the layout before a stick is written: it builds a disk laid out
  the same way, from the root disk and the scenario's ESP with QEMU's `hv.toml`, and boots it as a USB stick in QEMU
  ([bare metal](../bare-metal.md)).
- **Children:** the minimal child is a kernel and initramfs that a VMM boots directly, for fast tests, and the Azure
  Linux child is a disk that boots through UEFI and VMBus, with the UEFI firmware from the `openvmm-hv` package
  ([root-side software](root-software.md#deployment)). The `image-minimal` scenario boots the minimal child under
  plain QEMU, without hv.
- **Child scenarios** (`linux-child`): `child-linux`, `child-linux-smp`, `child-azurelinux`, and
  `child-linux-concurrent`, which runs three minimal children at once, need VT-x: they run under WHPX on an Intel
  development host, and all but `child-azurelinux` in the KVM lane's image list ([CI](../ci.md#the-kvm-lane)).
  So does `children-4x` (`child-tests`), whose four minimal children each power off on their own while all four run.
  `child-linux-hv1`, the minimal child with OpenVMM's HV#1 interface (`hyperv-enlightenments`), runs under WHPX too,
  and in the KVM lane when a dispatch names it.
  Its stage B scenarios (`vlapic-hv`), `child-linux-hv1-stageb` on one VP and `child-linux-smp-hv1-stageb` on two, run
  `child-linux-hv1`'s child with hv keeping its local APICs. They fail at once on an hv that doesn't report stage B,
  which hv reports since S15f (#2638). On the KVM lane's image list, the second, non-blocking, stands for
  `child-linux-hv1` too, whose child runs in stage B as well, OpenVMM's default (#2052). `svm-child-linux-hv1-stageb`
  and `svm-child-linux-smp-hv1-stageb` run the two children with the root under SVM.
  `child-azurelinux-stageb` runs the Azure Linux child in stage B, and `svm-child-azurelinux-stageb` runs it
  with the root under SVM. The three under SVM run on the KVM lane's AMD jobs too, non-blocking, and
  `child-azurelinux-stageb`, like `child-azurelinux`, only when a dispatch names it.
  `child-linux-stageb` runs `child-linux`'s child in stage B without the HV#1 interface, so that Linux reaches its
  APIC through the xAPIC page, which hv serves, and ticks on the APIC's own timer. `child-linux-smp-stageb` does the
  same with `child-linux-smp`'s child, whose two CPUs also start and signal each other through the page.
  `svm-child-linux-stageb` and `svm-child-linux-smp-stageb` run these two children with the root under SVM. The KVM
  lane's AMD jobs run the SVM scenarios, non-blocking, and its Intel jobs the VT-x ones only when a dispatch names them
  (S20h, #2688).
  `child-linux-smp-stagea` and `child-linux-hv1-stagea` run `child-linux-smp`'s and `child-linux-hv1`'s children in
  stage A, with OpenVMM keeping their local APICs, whatever its default is, so that stage A keeps scenarios of its own
  (#2052). `svm-child-linux-smp-stagea` and `svm-child-linux-hv1-stagea` run them with the root under SVM. The KVM
  lane's AMD jobs run these two, non-blocking. Its Intel jobs run `child-linux-smp-stagea`, non-blocking too, and
  `child-linux-hv1-stagea` only when a dispatch names it.
  `child-azurelinux-stagea` and `svm-child-azurelinux-stagea` keep the Azure Linux child in stage A in the same way,
  and run where `child-azurelinux` and `svm-child-azurelinux` do. The stage B child of `child-azurelinux-stageb` and
  its SVM twin has two VPs, so that a VP waits for its SIPI in x2APIC mode too.
  `svm-child-linux` and `svm-child-linux-hv1` run `child-linux`'s and `child-linux-hv1`'s children with the root under
  SVM instead, and `svm-child-azurelinux` the Azure Linux child, under WHPX on an AMD host, and the last also on the KVM
  lane's AMD jobs, non-blocking. The root's command line starts the
  scenario's script as a service, which checks for `/dev/hv` and OpenVMM, then creates and starts each child through
  `hvctl`, whose service for the partition runs OpenVMM
  ([partitions as services](root-software.md#partitions-as-services)). The script relays each child's console to the
  root's, after the partition's name, and ends the run through the exit device: after the children's markers, or with
  a line that says what failed. The minimal child comes from hv's ESP; the Azure Linux child's disk is attached as one
  more disk, which the root's OpenVMM gives the child as a VMBus SCSI disk. The run's memory must hold the root and
  its children.
- **Children's isolation scenarios** (`child-tests`) are starting, with those that need no Linux child: churning
  through partitions' lifecycles without leaking a frame, refusing cross-partition probes, malformed calls, and
  invalid VP state while hv stays healthy, and restarting a partition whose guest resets, up to its manifest's limit
  (`child-restart`, [partitions as services](root-software.md#partitions-as-services)).
- **What a VMM sends its child,** NMIs and level-triggered interrupts (`child-tests`): `child-events` runs two children
  at once under OpenVMM, one in each stage of the child's local APIC ([vLAPIC](vlapic.md#the-contract-with-the-vmm)),
  and `svm-child-events` does so with the root under SVM. OpenVMM boots both from the root test payloads' image, which
  waits exactly as each check needs, where a Linux child has work of its own. The payload asks for each event on its
  console, and the scenario's script types the command that sends it at OpenVMM's console. Both are on the KVM lane's
  image lists, non-blocking.

## CI topology

```mermaid
flowchart LR
    PR["Pull request,<br/>or push to main"]
    CHG["Changes to the container, packaging,<br/>image definitions, or version pins"]
    NIGHT["Nightly schedule"]
    subgraph HOSTED["GitHub-hosted Linux runners"]
        subgraph PRW["PR workflow: one cargo xtask command per check"]
            subgraph CHK["checks: one job, whose steps<br/>keep going after a failure"]
                TR["trust-report"]
                LINT["lint: rustfmt,<br/>clippy per target, verusfmt,<br/>actionlint"]
                B["build: hv and hvloader"]
                UT["test: host tests"]
                BS["boot-smoke, the SVM scenarios,<br/>and hvloader's: QEMU under TCG"]
            end
            VER["verify: Verus,<br/>a job of its own"]
        end
        LA["Linux artifacts: RPMs and<br/>images in the pinned container"]
        LANE["KVM lane: the Linux images, then six jobs<br/>under KVM, the VT-x lists on Intel<br/>runners, the SVM lists on AMD ones"]
        STAB["Verification stability:<br/>Verus with other Z3 seeds"]
    end
    subgraph LOCAL["A development host"]
        SC["Scenarios under WHPX: VT-x on an Intel<br/>host, nested SVM on an AMD one, or TCG"]
    end
    PR --> PRW
    CHG --> LA
    NIGHT --> LA
    NIGHT --> STAB
    NIGHT --> LANE
    LA -. "RPMs and<br/>minimal child" .-> LANE
    PR -. "dispatched from<br/>its branch" .-> LANE
    PR -. "dispatched from<br/>its branch" .-> STAB
    SC -. "results reported<br/>in the PR body" .-> PR
    LANE -. "runs cited<br/>in the PR body" .-> PR
```

- The PR workflow runs on every pull request, whatever its base branch, on every push to `main`, and on demand.
  Draft pull requests skip its jobs, and marking one ready for review runs them. It has two jobs: `checks`, whose
  steps are the trust report, lint, the build, the host tests, and the scenarios that need no VT-x and no Linux
  image (`boot-smoke`, the SVM scenarios, and hvloader's), and `verify`, which runs Verus.
  Each check runs one `cargo xtask` command, so CI and the development host share their entry points. A step of
  `checks` runs even after another fails, so every run shows each check's result. A pull request that changes only
  documentation skips the work of every check but the trust report, which reads TRUSTED.md. Lint also runs
  actionlint on the workflows whenever `.github/` changes, so an invalid workflow fails its pull request rather than
  every later push.
- The trust-report gate fails if the trusted base changes without a matching TRUSTED.md entry.
- `main` is protected: it requires resolved review conversations, and both jobs of the PR workflow to pass.
- Linux-side artifacts have their own workflow. They build in the pinned container when their inputs change, and
  nightly.
- Nightly, the verification-stability workflow verifies every crate again, with other Z3 seeds and with one solver
  instance per function, so that a proof that passes by luck shows up, and fails for a query above 80% of its crate's
  budget, so that one with little to spare does too. It also lists the proofs whose margins swing between those runs.
  Dispatched on a pull request's branch, it makes one table of the proofs' margins there and at the branch's base
  ([CI](../ci.md#a-branchs-proof-margins)).
- Nightly, the fuzz workflow runs the targets in `fuzz/`, 20 minutes in all, or a minute each past 20 targets
  ([fuzzing](#fuzzing)). No pull request runs them.
- The PR workflow runs the scenarios above under TCG, which need neither VT-x nor a Linux image. Those that need VT-x
  run in the KVM lane (`kvm-lane.yml`, [CI](../ci.md#the-kvm-lane)): hosted runners' KVM nests VT-x on Intel CPUs and
  SVM on AMD ones, and OVMF boots reliably under it with its variables read-only. Each of the lane's six jobs runs
  its runner's vendor's list, so about one job in four lands on Intel, and a run with none is dispatched again. It
  runs nightly and on demand, not on pull requests: a PR that needs VT-x results dispatches it on its branch and
  cites the run under "How verified". The lane can't run a scenario whose UEFI variables must persist from one boot
  to the next, since its variables are read-only: such a scenario runs under TCG, in CI or on a development host, or
  under WHPX, and PRs report those runs there too.
- CI's QEMU and OVMF are the one exception to the pins: they come from the runners' Ubuntu packages, and every run
  prints their versions. The runner image itself is pinned (`ubuntu-26.04`).

## Fuzzing

Verus proves the verified crates against their specifications, but a proof covers only what it states, under what
it assumes. It assumes that the trusted code it calls, such as hv's ports and glue, keeps its specification. It
assumes that the hardware models are right. And it says nothing past the specification. Fuzzing complements the
proofs where input comes from outside hv: the firmware's tables, the guests' page tables, and the root's calls. A
target runs real code on libFuzzer's inputs, with overflow checks and AddressSanitizer on, so a run checks it end
to end, trusted code included. Where verified code calls a port, the target's double asserts the preconditions
that the port's specification gives that code, so a call outside them is a finding too. hv-spec's predicates have
no executable form, so a target checks the outcomes that the documentation states, not the whole specification.

- `fuzz/` holds the targets, as a workspace of its own: outside the production crates, and out of the build, the
  verification, and the trust report. `cargo xtask fuzz <target>` builds one with the nightly that `[fuzz]` pins,
  and runs it in the build container on any host. `cargo xtask lint` and `test` check `fuzz/` with the stable
  toolchain when it changes, or when a crate that it fuzzes does.
- Each target's corpus starts from the seeds in `fuzz/corpus/<target>/`, derived from the crate's tests, and the
  nightly runs on `main` keep growing it in their cache.
- A target may also start from files elsewhere in the repository (`[package.metadata.seeds]` in `fuzz/Cargo.toml`):
  the ACPI parsers' targets start from the QEMU fixtures' tables, which hv-acpi's tests read where they are.
- The targets on main fuzz each ACPI table parser, the guest page-table walker, the partition table's partition,
  memory, and pool calls, as the root's VMCALLs reach them, the dispatcher that decodes those VMCALLs from their
  registers and input pages, the root's policies, against what the root may see and do, and hv-vp's handler of the
  root's exits, against the SDM's instructions. hv-ctl's targets run the root's accesses to its configuration space
  and to BAR0's MSI-X table and PBA, at every width and offset, and hv's raises and flushes of the table's entries,
  against the device's contract: [its configuration space](hv-ctl.md#its-configuration-space),
  [its registers](hv-ctl.md#its-registers), and [its delivery](hv-ctl.md#delivery). Another runs the device as hv
  routes the root's accesses to it, against [how they reach it](hv-ctl.md#how-the-roots-accesses-reach-the-emulation):
  hv refuses the sizes and alignments that each range doesn't take, and an access that nothing decodes reads all ones
  and changes nothing. The vLAPIC's target drives a vLAPIC as a guest, hv, and the VMM would, in each of its modes,
  and restores `SetVpState`'s `APIC` states, from the state that the vLAPIC reports with bits flipped, against
  [the state's rules](../abi.md#stage-b-hvs-apic-for-children): a state that it takes reports back bit for bit, one
  that it refuses changes nothing, and the state that it reports after each step restores. The partition table's
  targets run over hv-partition's own doubles of the table's ports, which its host tests use too, so a port change
  that updates them keeps both building, and the exits' target runs on hv-virt's mock backend, as hv-vp's tests do.
  The doubles fail on demand where the real ports can (a split that finds no table, a drain that times out), and
  assert the preconditions that each port's specification gives the verified code. hv-iommu's target takes the
  IVRS as hv does at boot, and checks the SysMgt that its device entries give each DeviceID, of which only the bound
  is verified, against a model of Linux's parse ([AMD-Vi first](boot.md#amd-vi-first)). The MOV decoder's target
  compares hv's decoder, which is proven to match hv-hwspec's model of MOV, with iced-x86, a disassembler that
  shares nothing with it: hv finds the same MOV, or refuses the bytes for one of the readings in which the model is
  stricter than a processor. Its tests compare the two after every pair of prefixes and every REX prefix, on every
  form of the memory operand, so `cargo xtask test` does too when hv-guest or hv-hwspec changes.

## Bare-metal runs

The test machine runs hv with no one at it: a USB stick boots it many times in a row, through a plan's steps, and
each boot leaves its evidence on the stick ([bare metal](../bare-metal.md#unattended-runs)). Nothing boots real
hardware until the owner approves an iteration ([safety rules](../bare-metal.md#safety-rules)).

```mermaid
flowchart LR
    subgraph HOST["The development host"]
        IMG["cargo xtask image usb --ladder"]
        REP["cargo xtask bare-metal report"]
    end
    subgraph STICK["The stick"]
        ESP["ESP: hvloader, hv's variants,<br/>the root's boot files, the plan"]
        RES["HVRESULTS: the run's state,<br/>a directory per boot, the bundles"]
    end
    subgraph TM["The test machine, on each boot"]
        HL["hvloader: the one-shot's stage,<br/>or the ladder's default"]
        HV["hv"]
        LX["Linux, as the root or natively:<br/>the runner, the probe, the tests"]
    end
    IMG --> ESP
    ESP --> HL
    HL -- "hv's stage" --> HV
    HV --> LX
    HL -- "the native stage" --> LX
    HL -- "its record of the boot" --> RES
    LX -- "results" --> RES
    LX -- "the next boot's one-shot" --> ESP
    RES -- "a bundle, copied or uploaded" --> REP
```

- **hvloader** boots each step's stage: hv, with one of the stick's variants, or the root's kernel natively. Before
  it hands over, it records the boot: what hv gets, and the persistent log region as it found it, which holds the
  last boot of hv's log. It arms the platform's watchdog too, so that a machine that stops resets.
- **The runner** (`hv-bm`), in the root or in native Linux, follows the plan: it runs each step's tests, records the
  results, writes the next boot's one-shot on the ESP, and reboots. At the run's end, it packs the run into a bundle,
  uploads it where the plan asks for that and the stick has an upload URL, and powers the machine off. A stick with
  an update key can take the next iteration's plan and variants from a signed manifest instead, once its run has
  ended.
- **The probe** (`hv-bm-probe`), a test of a native boot, records the machine and predicts hv's refusals through
  hv's own verified checks, from `hv-acpi`, `hv-boot`, `hv-smp`, and `hv-vp`, over what the machine shows, so a
  prediction is hv's own line. **The replay** (`hv-bm-replay`) runs hv's boot checks over a boot's record instead,
  through `hv-boot`, `hv-iommu`, `hv-mm`, `hv-partition`, and `hv-vmx`.
- **The report** turns a bundle into `report.md` and `facts.json`: each step's result, each boot of hv's stop, which
  hv's fatal-report marker names, against the probe's predictions, and the logs around each failure. It drops the
  machine's identifiers, and stays in private storage.
- **`hv-bm-format`** holds the formats that hvloader writes and the runner, the replay, and the report read: the
  boot's record (`bootinfo.bin`) and the log region's copy (`prevlog.bin`).

Still being built: hvloader's record of what hv gets, its arming of the watchdog, which leaves a machine that hangs
before Linux starts without a reset until it lands, and the report's later parts. The rest is on main.

## Design rationale

- **Windows-native QEMU with WHPX** (PLAN.md §2.2), rather than WSL2 with KVM: the development host runs Windows 11,
  and Hyper-V provides nested VT-x to QEMU on Intel hosts.
- **A pinned container for Linux builds,** rather than artifacts built only in CI: the same image produces the same
  artifacts locally and in CI.
- **Hosted runners only:** every PR gets builds, proofs, tests, and the image-free scenarios that need no VT-x, under
  TCG. The scenarios that need VT-x run under the hosted runners' KVM in the KVM lane, nightly and on demand,
  rather than on a self-hosted runner: KVM was unreliable for OVMF until its variables went read-only, and only about
  a quarter of the runners are Intel, too few for a per-PR check.
- **The Rust checks in one job:** CI and the Copilot reviews share GitHub Free's 20 concurrent hosted jobs, so a job
  waits for a runner far longer than it runs. The checks that build Rust queue once, in one job, and share one setup
  and one compile cache. Verus, the slowest check, keeps a job of its own.

## Open points

- Moving to the first complete QEMU 11.2 release once its Windows installer ships (`dev-env-setup`).
- Whether `smp-smoke`, the other scenario that doesn't need VT-x, also runs in CI under TCG (`smp-bringup`).
- The test machine's first iterations, once the owner provides it ([bare metal](../bare-metal.md)).

Related: [verification](verification.md), [root-side software](root-software.md), [testing](../testing.md).
