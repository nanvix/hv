# OpenVMM on hv

Plan: §4.6 and §4.9, with details from the `openvmm-backend-spike`, `openvmm-virt-hv`, and `libhv-hvctl` entries in
§9.4.

Each child has one OpenVMM process, its VMM, which drives the child through `virt_hv`: a backend for OpenVMM's
virtualization interface, built on `libhv` and modeled on OpenVMM's KVM and MSHV backends. This page describes what
the backend does, from creating a child to running its VPs. [OpenVMM integration](../openvmm-integration.md) pins
the contracts down at the ABI level, and [root-side software](root-software.md) places the VMM among the root's
other components.

The backend lands in steps, and the sections below describe the design. On the fork's `hv/main`, it's built:
- **Partitions and VPs:** OpenVMM selects the backend, which creates partitions and their VPs, with their CPUID,
  reaches VP state, maps guest memory, runs VPs with their kicks, completes plain port I/O, emulates string port I/O
  and MMIO, and answers MSR exits.
- **hv's APICs, in stage B,** the default where hv offers it: the backend creates the partition in stage B, sends hv
  the interrupts of the devices and of the Hyper-V interface, and has hv hold each AP until its SIPI
  ([below](#interrupts)).
- **OpenVMM's APIC, in stage A:** the backend injects the APIC's events through the run page, halts a VP in the VMM
  until its APIC has an event for it, starts APs with INIT and SIPI, and answers the APIC's registers through MMIO and
  MSRs. Starting an AP relies on hv to rewrite a VP's register page whenever a call changes the VP's state, and to take
  the VP's pending debug exceptions in its register calls, which INIT clears.
- **The Hyper-V interface,** which OpenVMM gives a child with its `--hv` option: its CPUID leaves and synthetic
  MSRs, the SynIC, the hypercalls that VMBus uses, and the reference TSC page ([below](#the-hyper-v-interface)).

The root image builds the fork at the commit that hv pins ([below](#components)), which can lag behind `hv/main`.

## Components

```mermaid
flowchart LR
    subgraph VMMP["OpenVMM process, for one child"]
        VPT["VP threads, one per VP:<br/>run loops in virt_hv"]
        DEV["Device models and VMBus"]
        APIC["User-mode APIC, in stage A"]
        EMU["Instruction emulator"]
        HV1["hv1: the Hyper-V interface"]
        GM["Guest memory: the VMM's<br/>own mappings of child RAM"]
    end
    LIB["libhv"]
    DRV["hvdrv"]
    HV["hv"]
    RAM[("Child RAM: root memory,<br/>pinned and mapped into the child")]
    VPT -- "partition, memory, VP state,<br/>and runs" --> LIB
    LIB -- "/dev/hv" --> DRV --> HV
    VPT -- "plain port I/O" --> DEV
    VPT -- "string port I/O, MMIO" --> EMU --> DEV
    VPT -- "MSRs, VMCALLs" --> HV1
    DEV -- "interrupts" --> APIC
    APIC -- "events to inject" --> VPT
    DEV --> GM
    GM --- RAM
    HV -- "the child's EPT" --> RAM
```

- **Threads:** each VP has its own VMM thread, which runs the VP's run loop and handles its exits inline. Linux may
  move the thread to another CPU between runs. Other threads reach a VP through its APIC and a kick
  ([below](#kicks)).
- **Where it lives:** `virt_hv` is a new crate on the public fork `nanvix/openvmm`, whose `hv/main` branch is
  upstream OpenVMM plus hv's commits, which land there through reviewed pull requests. Outside `virt_hv`, hv's work
  registers the backend, and changes some of OpenVMM's shared code: its user-mode APIC (`virt_support_apic`), the HV#1
  interface's SynIC (`hv1_emulator`), the saved state (`virt`), and the partitions' memory map (`virt`, and `membacking`,
  which uses it), with a few lines in the other backends. Syncs with upstream are merges, and may conflict there. hv
  pins the fork as a submodule. The fork takes `libhv`, and its in-memory fake of `hvdrv` and hv, from hv's repository
  at a reviewed commit. The spike's skeleton stays on the fork's
  `hv/virt-hv-spike` branch, as a reference.
- **Selecting it:** OpenVMM picks the backend with `--hypervisor hv`, or finds it by opening `/dev/hv`. Its probe
  comes first among Linux's, since hv's root has `/dev/hv` but neither KVM's device nor MSHV's. A build feature
  outside OpenVMM's defaults registers the backend, and the `openvmm-hv` package builds with it.
- **Checks:** GitHub runs neither upstream's workflows nor the fork's own for pull requests to `hv/main`. So hv's
  on-demand `virt-hv` workflow checks a fork commit: OpenVMM's formatting and house rules on what the commit
  changes, then lints, documentation, and `virt_hv`'s tests, which run against `libhv`'s fake, without hv. A second
  job checks that `openvmm` still builds for Windows, for the Windows children's images. Each fork pull request links
  its run. The workflow runs the fork's code, so it saves no cache, and it's dispatched only on commits that the
  fleet wrote and read.
- **Build:** the root's build makes OpenVMM from hv's submodule of the fork, after it checks that the submodule is at
  its pinned commit, with OpenVMM's default features plus `virt_hv`. It builds in the pinned Azure Linux 4 container
  with its own toolchain, the distribution's `protoc`, and the system OpenSSL, and like `kernel-hv`, it's cached by
  its pins. It ships as the `openvmm-hv` package: the VMM that `hvctl` runs, and the UEFI firmware that it gives
  children (`mu_msvm`), pinned by digest. Its run-time libraries beyond glibc, OpenSSL 3 and `libgcc_s`, come from the
  root image as the package's dependencies.

## Setting up a child

```mermaid
sequenceDiagram
    participant W as OpenVMM
    participant B as virt_hv
    participant D as libhv and hvdrv
    participant H as hv
    W->>B: a new partition, with its VPs and settings
    B->>D: discovery: the VP limit and the CPUID that hv supports
    B->>D: create the partition
    loop each VP
        B->>D: create the VP, then set its CPUID before anything else
    end
    B->>D: finalize the partition
    W->>B: map guest RAM, range by range
    D->>H: hvdrv pins each range, and hv maps it at its guest-physical address
    W->>B: set the BSP's registers, and every VP's MTRRs and PAT
    B->>D: hv's register and VP-state calls
    W->>B: run each VP, on its own thread
```

- **The partition:** `virt_hv` refuses what hv doesn't offer, such as isolation, VTL2, or more VPs than hv allows a
  partition, then creates the partition and each VP. A VP's CPUID comes first, because hv checks a VP's registers
  against its CPUID.
- **CPUID:** the backend starts from the root's CPUID at the leaves that a child gets, without the root's hypervisor
  bit or hv's own leaves, and keeps only what hv reports that it can virtualize: features, the XSAVE layout, and
  address widths. On AMD's processors, it adds the plain facts of leaf 8000_0021h, which hv leaves to the VMM
  ([SVM backend](svm-backend.md#leaf-8000_0021h-in-a-child)). Over that, it merges the VMM's own leaves, which can
  hide features but not add them, and the topology.
  It gives each VP its APIC ID, and hides x2APIC when the topology has none; where the topology enables
  x2APIC at reset, each APIC starts in x2APIC mode. In stage B the APIC is hv's, which powers up in xAPIC mode, so
  the backend sets each VP's `ApicBase` to the topology's reset value during setup, after the VP's CPUID, which hv
  checks it against, as it would the guest's `WRMSR` (#2686). In stage A, it hides the TSC-deadline timer, which the
  user-mode APIC lacks; in stage B, it reports it ([vLAPIC](vlapic.md#the-contract-with-the-vmm)). In stage A, where
  the root's leaf 15h gives the TSC's ratio to the core crystal clock and the crystal's rate, the child's leaf 15h
  gives the user-mode APIC's timer, 200 MHz, as the crystal, with the closest ratio to it that keeps the TSC's rate
  that hv reports; where the root's gives the ratio alone, the child's is zeros, so that Linux measures its APIC
  timer rather than take the root's crystal as the timer's rate (nanvix/openvmm#210, #2884). The leaves from
  `0x4000_0000` belong to the VMM, for the Hyper-V interface.
- **Guest memory:** OpenVMM's memory manager maps child RAM through the backend. For each range of the VMM's own
  memory, `hvdrv` pins the whole range and has hv map it at its guest-physical address with the guest's rights:
  always readable, and writable or executable as asked. A range that the guest may not write is RAM that the chipset
  makes read-only, such as the PC's shadow of its firmware below 1 MiB, since OpenVMM's ROMs are device regions,
  which `virt_hv` refuses (below). `virt_hv` first has hv map such a range in place, which works when `hvdrv` can
  pin it for reading alone, as it can OpenVMM's RAM ([memory](memory.md#child-ram-pinning-and-mapping)), and no
  other mapping already holds its frames. If that map fails, for any reason, it maps a writable snapshot copy
  instead, read-only for the guest, and reports an error if it can't make or map the copy. The VMM can't tell which it
  got, so the source of every read-only range must stay unchanged while it's mapped.
  Device models and the emulator then reach guest memory through the VMM's mappings, without hv. Child RAM stays in
  the root's VT-d domain in v0, so root devices can DMA into the child's writable RAM too, and I/O to it can be
  zero-copy.
- **What can be guest memory:** so that `hvdrv` can pin it long-term for writing, the VMM allocates child RAM as
  anonymous, memfd, or hugetlbfs memory, shared or not, but never as a shared mapping of a regular file, which Linux
  doesn't pin that way. `hvdrv` pins a snapshot of the pages, so in v0 the VMM unmaps a range from the child before
  it changes or releases the range's mapping in its own address space, and `virt_hv` refuses OpenVMM's device
  regions, such as a framebuffer, ROM or VFIO BARs, and virtio shared memory, whose mappings change while they're
  mapped (owner decision, 2026-12-03).
- **Large pages:** OpenVMM's guest RAM is a memfd that it advises for huge pages, at addresses that agree with the
  guest-physical ones modulo 2 MiB, and the root's tools let shared memory take huge pages. `hvdrv` maps each 2 MiB
  of guest RAM that the root backs with one huge page as one large page, rather than 512 small ones. Huge pages are
  the kernel's best effort, so a range that fragmentation leaves on small pages maps as 4 KiB pages.
- **VP state:** registers go through hv's register calls, by the names that the Hyper-V interface gives them; a
  write of one VP's TSC sets the partition's TSC offset, which its VPs share, as in Hyper-V. The XSAVE state goes
  through hv's VP-state calls, in the compacted format, at the size that hv reports. CET reads as zero, since hv
  hides it from children. In stage A, a VP's activity (halted, or waiting for a SIPI) and its APIC are the VMM's
  own state; in stage B they're hv's, which the backend reaches through hv's APIC state type and register names.
  There's no nested state, since hv offers no nested virtualization.

## The run loop

```mermaid
flowchart TB
    Y{"Asked to yield,<br/>or to stop?"}
    S["Scan: in stage A, the APIC picks<br/>the event to inject, or the VP waits"]
    D["Run: libhv, then hvdrv's<br/>run loop, which runs the VP on hv"]
    X["Handle the exit, and complete<br/>it through the register page"]
    T["Halt the VP: OpenVMM<br/>resets or stops the child"]
    F["Fatal error"]
    O["Back to OpenVMM"]
    Y -- "no" --> S --> D
    Y -- "yes" --> O
    D -- "an exit for the VMM,<br/>its message in the run page" --> X
    D -- "cancelled: a kick" --> Y
    X -- "completed" --> Y
    X -- "a triple fault" --> T
    X -- "an invalid VP state,<br/>or an unknown message" --> F
```

- **Running a VP:** each VP's run page, which the VMM maps, carries hv's exit message, the VP's registers, the event
  to inject, and the window requests. A run returns at an exit for the VMM, or cancelled, at a kick. Interruptions
  that carry nothing for the VMM, such as a physical interrupt, loop inside `hvdrv`
  ([run loop](partitions-and-world-switch.md#the-run-loop)).
- **Exits:** the backend decodes hv's exit messages, which use the Hyper-V layouts that OpenVMM already reads:
  - plain port I/O completes in the backend, without the emulator: the devices get the access, and an `IN`'s data
    goes into RAX;
  - string port I/O, and MMIO, either to an unmapped address or without the access right, go to the instruction
    emulator, which reaches the devices or the APIC. It walks the child's page tables in user mode, starting from
    the translation in hv's message when it has one, and it raises the exceptions that it finds through hv's
    pending-event register. For an operand that it finds in guest RAM, it holds the guest-memory map from that check
    to its access there, so no map or unmap, from another VP or a device, comes between them. It lets go before it
    calls a device, which may change the mappings itself, and its page-table walks and instruction fetches don't
    consult the map;
  - MSRs: hv answers those that the VMM's MSR policy covers, without an exit, and forwards the rest
    ([exit routing](exits-and-interrupts.md#exit-routing)). Of those, the backend answers the MSRs that Linux reads
    at boot, as OpenVMM answers its guests elsewhere. The MTRRs go to hv's MTRR registers, where hv doesn't take them
    itself ([fast path 5](#the-hyper-v-interface)), and the others, such as the feature-control and machine-check
    MSRs, read as a processor without VMX or machine-check banks would. On AMD's and Hygon's processors, the backend
    also answers the AMD MSRs that guests read there whatever CPUID offers, as OpenVMM's WHP backend does: they read
    as zero, but HWCR has TscFreqSel set, and writes to them go nowhere, since the registers are the host's, except
    that SYSCFG's and the OS-visible workarounds' raise #GP. LS_CFG isn't among them, so that Linux doesn't take it
    for its control of speculative store bypass. In stage A, the user-mode APIC answers `IA32_APIC_BASE` and the
    x2APIC MSRs, which hv keeps in stage B. With `--hv`, it answers the APIC timer's frequency in either stage, while
    `hv1` answers the other synthetic MSRs. Every other forwarded MSR gets #GP, raised through hv's pending-event
    register, with RIP left on the instruction;
  - with `--hv`, hypercalls from the child's kernel (VMCALL, or VMMCALL on AMD's and Hygon's processors) go to
    `hv1`'s hypercall dispatcher once the guest has enabled the hypercall page. As the TLFS has it, and as hv does
    for the calls that it handles itself, one outside protected mode, from user mode, while the page is disabled, or
    without `--hv` gets #UD ([below](#the-hyper-v-interface));
  - HLT, which hv has already completed, parks the VP in the VMM until its APIC has work, unless hv has an event for
    the VP's next entry ([below](#interrupts)). In stage B, halts stay in `hvdrv`, and no HLT reaches the VMM;
  - an interrupt or NMI window lets the VMM inject the event that waited for it ([below](#interrupts));
  - a triple fault halts the VP, and an invalid VP state or a message that ABI v0 doesn't define is a fatal error.
- **Completion:** the VMM changes registers in the run page and marks them dirty. hv takes them at the next run, or
  first in a call that sets the VP's registers or state, below the values that the call names; a call that reads
  them sees the dirty values. RIP moves past an instruction only once the instruction completes, which also ends an
  STI or MOV SS interrupt shadow; a fault or a `REP` that stops early leaves RIP on the instruction.

## Kicks

A kick ends a VP's current run soon, or makes its next run return without running the VP, from any thread and at
any time. Every wakeup of a VP's task kicks it: an interrupt for it, a timer, or a request to stop or to reach its
state. The protocol is OpenVMM's KVM backend's:
- The kicker first sets what the VP's loop checks, the yield request or the APIC's pending interrupts, and then
  sends a signal to the VP's thread, unless it is that thread.
- On the VP's thread, the signal handler records the kick if the thread isn't running the VP, and the next run then
  returns at once. If the thread is about to run it, the handler sets the run page's `immediate_exit`, and `hvdrv`
  returns without running the VP. If the VP runs, the signal itself ends the run: Linux interrupts the CPU, which
  forces the child to exit, and `hvdrv` returns, cancelled
  ([run cancellation](exits-and-interrupts.md#run-cancellation)).
- The thread clears `immediate_exit` before each run, and a kick lost to that clear is still seen through what the
  kicker set first. The thread also unblocks the kick's signal while it runs the loop, and restores its mask
  afterwards, since a thread may inherit a mask that blocks it and would then hold every kick pending. So no kick is
  lost, and hv needs no kick call: only `hvdrv` reads the flag.

## Interrupts

**Stage A, first** ([stage A](exits-and-interrupts.md#child-interrupts-stage-a)): the VMM emulates the APIC, the
IOAPIC, the PIC, the PIT, and the RTC, and hv keeps no APIC state for children.
- Devices set the target APIC's pending interrupts and wake its VP, which kicks it.
- Before each run, the VP's thread scans its APIC. If the VP can take the event, which the VMM tells from the
  register page, the VMM writes it to the run page, one event per run, and asks hv for an interrupt or NMI window
  for each event that it leaves pending. hv checks the event again against the VP's live state when it enters the
  VP.
- A fixed interrupt that only RFLAGS.IF or the interrupt shadow holds back, as it does a synthetic-timer tick that
  comes due in the guest's interrupt path, goes in the run page too (nanvix/openvmm#193, for #2374, with tests in
  nanvix/openvmm#200). hv holds it and injects it once the VP can take it, so the tick costs no interrupt window's
  round trip to the VMM. The VMM posts only while nothing is in service, CR8 is below the vector's class, no other
  post is held, and the VP isn't halted. In stage A, hv also holds a fixed interrupt back while the VP's CR8 is at or
  above its class, which the guest may have raised since the VMM posted it (#2701), so a higher interrupt can go in
  first. An exit with interrupts on, no shadow, and CR8 below the class ends the post, as the guest's EOI, an INIT, or
  a restore does, after which interrupts nest as usual. A posted interrupt keeps an `STI; HLT` from halting the VP if
  CR8 is below its class (nanvix/openvmm#204).
- hv says which events it holds for a VP (#2700), and the VMM acts on them (nanvix/openvmm#213): INIT and a restore
  drop them, a save gives them back to the VMM's APIC, as pending there, and a HLT asks whether one wakes the VP.
- A debug exception that hv delivers at the VP's next entry, such as the single step over a `HLT`, keeps the `HLT` from
  halting the VP too (nanvix/openvmm#211).
- A timer that comes due again during the scan, as a timer shorter than a scan does, doesn't keep the VP from
  running: the VP runs, with a wakeup set 1 ms later that kicks it back to a scan. So the timer's work, the APIC
  timer's or a synthetic timer's, runs within about 1 ms, even for a child that runs without exits.
- hv injects external interrupts only from vector 16 on, so the VMM drops a PIC interrupt whose vector the guest
  put below 16, as a real-mode BIOS does, and ends it on its PIC, as the guest's EOI would. The VMM holds the
  PICs from the interrupt's acknowledgment until it has ended it, so no other VP's access to them comes between.
- EOIs, the APIC page, which isn't mapped in the child, and the x2APIC MSRs reach the APIC as exits. The APIC's task
  priority is the VP's CR8, which hv keeps, since hv handles a child's CR8 accesses itself: the VMM reads and sets it
  through hv's register calls, so its priority class is all that the TPR holds.
- INIT and SIPI are APIC work too: on INIT, the VMM resets the VP's registers and keeps it from running; on SIPI, it
  starts the VP in real mode at the start-up page.
- A VP's APIC timer goes on after a save and a restore: the saved state holds its current count, and the restored
  timer counts on from there (nanvix/openvmm#206, for #2869). A count of 0 with a nonzero initial count means that a
  one-shot timer had expired, or that an older OpenVMM saved the snapshot, since it always wrote 0. A one-shot timer
  then expires as soon as the VP runs, at worst for one interrupt too many, and a periodic one starts a new period.
- A snapshot keeps what waits for a VP in the VMM, too (nanvix/openvmm#209, for #2806). Before a save, the VP takes
  the INIT, the SIPI, and the NMI that its APIC holds for its next scan, so its saved state has their effect. The
  PIC's interrupt has no place in that state, so a restored VP 0 asks the PIC for it, if its LINT0 takes the PIC's.

**Stage B** ([stage B](exits-and-interrupts.md#child-interrupts-stage-b), [vLAPIC](vlapic.md)): the verified
`hv-vlapic` moves the APIC into hv. `virt_hv` picks stage B for each partition that it creates, whenever hv's discovery
leaves offer it (#2052), unless the backend's option, `Hv::set_keep_stage_a`, keeps stage A: `--hypervisor hv:stage=a`,
which a manifest's `args` can pass ([hvctl](../hvctl.md#the-vmms-command-lines)), for comparisons, and for guests that
need [what stage B lacks](#what-stage-b-lacks). Once it has created a partition, the backend logs its stage, as "the
partition runs in <stage>", with why a partition runs stage A where it does: the option keeps it, hv doesn't offer stage
B, or `hvdrv` refused stage B's flag. For a stage B partition:
- **What leaves the backend:**
  - the user-mode APIC and its scan;
  - the APIC's MMIO and MSR exits;
  - halts and waiting for a SIPI, which happen in `hvdrv`, and INIT and SIPI, which hv applies;
  - the APIC's timer.
- **What stays:**
  - the IOAPIC's routes and MSIs, which the backend asserts through hv's destination-based call;
  - the PIC, through the interrupt window: when the PIC raises an interrupt, the backend kicks the VP's thread, which
    asks for the window before its next dispatch;
  - the PIT and the RTC, and the other devices;
  - hv1's SynIC and synthetic timers, whose interrupts go through `AssertInterrupt`. Their wakes still kick the VP's
    thread, whose sleep in `hvdrv` the signal ends, so the backend's scan runs before the next dispatch.
- **What the fork changes** (nanvix/openvmm#175 to #177, nanvix/openvmm#198, nanvix/openvmm#199,
  nanvix/openvmm#201 to nanvix/openvmm#203, nanvix/openvmm#207, nanvix/openvmm#208, and nanvix/openvmm#214):
  - the stage B flag at partition creation;
  - stage B by default, the stage per VM, `--hypervisor hv:stage=a|b`, and the line that names each partition's stage;
  - each VP's `ApicBase` during setup, in x2APIC mode where the topology enables it at reset;
  - each AP's internal activity state during setup, startup suspend, so that hv holds the AP until its SIPI, since hv
    creates every VP active (#2692);
  - the routes of MSIs and LINT pulses into hv;
  - EOIs from hv's `X64_APIC_EOI` messages, as the MSHV backend handles them;
  - the xAPIC page's accesses that hv leaves to the VMM, rather than send them to the idle APIC or a device: a read
    within a register's 4 bytes, such as the firmware's `AND` of the SVR, gets hv's value, which the instruction
    emulator reads from hv's APIC state, as a save does (nanvix/openvmm#208, #2883); the emulator drops every other
    access, a write or a read that goes past a register's 4 bytes, with zeros for a read and a rate-limited warning;
  - the APIC and activity states through hv's calls, with the MSHV backend's conversion, but for the errors that no
    ESR write has latched yet, which a restore sets to 0 rather than to the ESR;
  - in a VP's saved activity, the INIT and the SIPI that wait for it in hv (below);
  - CPUID with TSC-deadline mode and, on AMD's hosts, without the extended APIC space;
  - no synthetic APIC MSRs or lazy EOI recommended to the guest, until hv takes them;
  - a check, before a VP's state is restored, that its own stage saved it (below).
- **Saving a VP.** `virt_hv` refuses to save a VP's activity while an event is in flight, failing with
  `NotSupported`, and refuses to restore pending events, so a saved stage B VP never owes a PIC delivery yet. Once
  it saves such events, it must save hv's PIC origin (`PENDING_INTERRUPTION_ORIGIN`) beside the pending interruption,
  and restore the pending interruption first, then the origin, in one `SetVpRegisters` or two
  ([ABI](../abi.md#stage-b-hvs-apic-for-children)): the origin takes 1 only over a pending external interrupt, and a
  write of the pending interruption clears it. A delivery restored without its origin is the vLAPIC's, which an exit
  that displaces it puts in the IRR. The saved activity has the INIT and the SIPI that hv holds for the VP's next
  dispatch, from hv's own register for them, `LATCHED_INIT_SIPI` (nanvix/openvmm#214, for #2806). An older hv or
  `hvdrv` doesn't have it, so there a save still loses the two, without a warning.
- **Restoring a VP.** A VP's state restores only in the stage that saved it (nanvix/openvmm#203, for #2804): the
  guest keeps using the APIC timer's modes that it found when it booted, TSC-deadline mode in stage B, and one-shot
  and periodic mode in stage A. A saved state has a TSC deadline only if stage B saved it, which tells the stage. In
  the other stage, the restore fails before it sets anything, and its error names the option that restores the state,
  `--hypervisor hv:stage=a` or `hv:stage=b`. The INIT and the SIPI that waited go back last: hv clears them when the
  VP's activity or its APIC state is written, so `virt_hv` writes them after the activity, and again after each write of
  the APIC state. Without that register, a state in which neither waited still restores. `virt_hv` refuses the others
  there, since a CPU that the guest was just starting could be missing without them.

### What stage B lacks

hv's APIC does less than OpenVMM's. **If a guest hangs in stage B, try stage A,** with `--hypervisor hv:stage=a`
([hvctl](../hvctl.md#the-vmms-command-lines)). It's for guests that need one of these:
- **The APIC timer's one-shot and periodic modes.** In stage B, a guest that uses its APIC timer in either mode gets no
  timer interrupts, until the backend sets the partition's frequency for them, `APIC_FREQUENCY`
  ([#2803](https://github.com/nanvix/hv/issues/2803)): without one, the timer's clock stands still. CPUID reports the
  timer's third mode, TSC-deadline mode, to every stage B guest. Linux uses that mode, or the synthetic timers where it
  has the HV#1 interface. Without the interface, it gives the mode up on some older Intel processors
  ([vLAPIC](vlapic.md#the-contract-with-the-vmm)). mu_msvm uses the synthetic timers. Which timer Windows uses isn't
  known ([Windows children](windows-child.md)).
- **Writes to the xAPIC page other than aligned 4-byte MOVs, and reads that go past a register's 4 bytes.** The
  backend's emulator drops them, with zeros for a read, and logs a rate-limited warning. Other reads that hv leaves to
  the VMM get hv's values (nanvix/openvmm#208, [#2883](https://github.com/nanvix/hv/issues/2883)), such as mu_msvm's
  two in each boot, `AND`s of the spurious-interrupt vector register and of LINT1's LVT entry, which a UEFI guest's
  firmware makes unless its APICs start in x2APIC mode, as `hvctl`'s do.
- **Auto-EOI for a SINT,** which the HV#1 interface tells guests not to use. The guest gets the interrupt without it,
  and OpenVMM logs a warning.
- **MSIs that deliver an INIT, a SIPI, or an ExtINT.** hv refuses them, and OpenVMM logs a warning.
- **An INIT that restarts the BSP.** In stage A, the BSP then starts at the reset vector, as a processor's does. In stage
  B, it waits for a SIPI ([ABI](../abi.md#stage-b-hvs-apic-for-children)), and nothing warns of it. No guest is known to
  need it.

What stage B gains is in [performance](../perf.md#results).

## The Hyper-V interface

With OpenVMM's `--hv` option, the HV#1 interface's synthetic MSRs are hv's or `hv1`'s, the emulator's, by the
[fast paths](enlightenments.md#step-2-verified-fast-paths) that hv's discovery reports: OpenVMM opts the child into
each of fast paths 0, 1, 3, and 4 that hv has, in its MSR and hypercall policies at setup, and `hv1` handles
whatever hv forwards, through exits. Every child, with `--hv` or without, also gets fast path 5, the MTRRs, where hv
has it, since the MTRRs aren't the interface's; the backend answers them elsewhere. Either way the guest sees the same
values. The MSR policy that OpenVMM sets holds every MSR that hv can handle but the fast paths' MSRs, plus those of
the fast paths that the child gets, so an hv without one of them still takes it.

| MSRs | Where hv reports the fast path | Elsewhere |
|---|---|---|
| `GUEST_OS_ID` and `HYPERCALL`, with the hypercall page | hv (fast path 0) | `hv1` |
| `VP_INDEX` and `TSC_FREQUENCY` | hv (fast path 3) | `hv1` |
| `TIME_REF_COUNT` and `REFERENCE_TSC`, with the reference TSC page | hv (fast path 4, where the TSC runs faster than 10 MHz) | `hv1` |
| The MTRRs, `IA32_MTRRCAP`, and `SYSCFG`, for every child | hv (fast path 5) | The backend, with the MTRRs in hv's registers |
| The SynIC's and the synthetic timers', and the invariant-TSC control | — | `hv1` |
| `APIC_FREQUENCY` | — | The user-mode APIC |

- **The SynIC:** its message and event flags pages, and its synthetic timers in direct mode. Their interrupts go to
  the VP's APIC, the VMM's or hv's by the stage. A VP's queue holds at most 4096 messages for each SINT, so a child
  that never takes its messages can't grow the VMM's memory without bound; a message to a full queue, to a VP that
  doesn't exist, or to a SINT past the last is dropped, with a warning. The SynIC's state isn't saved yet, so saving a
  child with `--hv` fails with an error.
- **Hypercalls:** the two that VMBus uses, `HvPostMessage` and `HvSignalEvent`; others fail with
  `HV_STATUS_INVALID_HYPERCALL_CODE`. Where hv has fast path 1, with fast path 0, hv serves the remote flush's four
  hypercalls itself, and the interface recommends them (leaf 4000_0004h's EAX bits 2 and 11); elsewhere it doesn't,
  and they fail as the others do. In v0, `virt_hv` offers no monitor pages, so VMBus turns its monitored
  notifications off, and a child signals a channel with `HvSignalEvent` instead.
- **Reference time:** hv reports the TSC frequency and applies one TSC offset per partition, which the VMM sets as a
  partition property or by writing any of its VPs' TSC registers, as in Hyper-V. Reference time is the child's TSC,
  in 100 ns units: hv's counter and page compute it, where hv has fast path 4, as `hv1` does elsewhere, from the
  same TSC, offset, and frequency, and so do the synthetic timers' due times, which `hv1` keeps. The child reads it
  from the page without an exit.
- **One VP index:** the VMM creates each of hv's VPs at its own VP index, not at its APIC ID, so the index that the
  guest reads, from hv or from `hv1`, names the same VP to the VMM's SynIC and to VMBus.
- **Saving and restoring:** the hypercall page's two MSRs and the reference TSC page's MSR are the partition's
  state in hv once it has their fast paths. The VMM reads and writes them as registers through the BSP, which must be
  stopped, and fails rather than wait while it isn't. Reference time is the child's TSC: saving it reads the clock,
  and restoring each VP's TSC, after the partition's state, carries it. The emulator's copies of the MSRs that hv
  owns stay at their reset values, and nothing reads them.
- **A floor on periodic timers:** periodic synthetic timers fire at the guest's own period. OpenVMM's
  `--hypervisor hv:stimer_floor_ms=<n>` holds them to at least `n` ms, and a partition's manifest can pass it
  ([hvctl](../hvctl.md#the-vmms-command-lines)). One-shot timers, which Linux uses, keep their deadlines. The
  backend's default of 50 ms (2026-12-04) retired on 2026-12-05, once the Azure Linux child booted without a floor,
  under nested virtualization too, so there is no floor by default.
- **No remedy for a slow host:** where a child's exits make a tick outlast a short period, a UEFI child's ticks nest
  in its firmware until its DXE stack overflows. A floor only makes the nesting less likely: on a nested Intel host,
  the Azure Linux child's firmware still overflowed its stack with a floor of 50 ms, and with one of 1000 ms the child
  still failed later in DXE, its exception unlogged, so no value is known to be enough (#2108). The cause is the
  firmware's timer path. mu_msvm acknowledges a tick before it handles it, and turns interrupts back on while it runs
  the tick's timer events, without nested-interrupt protection like OVMF's NestedInterruptTplLib; and a tick's path
  is stack-heavy, with one frame of about 20 KiB. The overflow is the same under SVM (#2372). Fast path 5, hv's
  answers to the firmware's MTRR reads, halves the firmware's time on the AMD development host, but leaves the
  nesting, which is the firmware's ([enlightenments](enlightenments.md#the-mtrrs)).

The rest of the interface's fast paths come later ([enlightenments](enlightenments.md)).

## Design rationale

- **Borrowing from OpenVMM's own backends:** the kick protocol is the KVM backend's, and the exit messages and the
  register page use the Hyper-V layouts, which the MSHV backend already decodes. The MSHV backend has no
  `immediate_exit`, so it can lose a kick that comes just before it runs a VP; hv's run page has the flag.
- **Completing plain port I/O in the backend,** as the MSHV backend does: hv's message describes the access in full,
  so the commonest exit skips the emulator.
- **Stage A first** reuses OpenVMM's APIC, so children run early. Stage B then moves the hot paths into hv, with
  proofs.
- **The fork as upstream plus hv's commits,** in a new crate where they can be: syncs stay merges, with few places to
  conflict, and the fork stays a candidate for upstreaming, which will be decided later.
- **Debugging:** OpenVMM's debugger needs debug exits, which ABI v0 doesn't have, so `virt_hv` reports it as
  unsupported.

## Open points

- Guest memory whose mapping changes while it's mapped, such as OpenVMM's device regions, which v0 refuses: either
  `virt_hv` unmaps a range in hv whenever OpenVMM changes it, or `hvdrv` follows the VMM's address space itself, as
  an MMU notifier would, which would change `hvdrv`'s design and is the owner's call (`openvmm-virt-hv`, later).

Related: [root-side software](root-software.md), [exits and interrupts](exits-and-interrupts.md), [vLAPIC](vlapic.md),
[partitions and the world switch](partitions-and-world-switch.md), [hypercall interface](hypercall-interface.md).
