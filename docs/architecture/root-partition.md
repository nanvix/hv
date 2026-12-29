# The root partition

Plan: §4.3, with details from the `smp-bringup` and `root-vmx` entries in §9.4.

The root partition is Azure Linux 4. It runs on every CPU in VMX non-root mode and drives the hardware natively.
This page describes the contracts it runs under; how hv builds it is on the [boot](boot.md) page.

## Trust

- The root is in its children's trusted base, as in Hyper-V and Xen's dom0. It allocates their memory, runs their
  VMMs, and owns the devices behind their virtual devices.
- The root is **confined** by hv. It can never reach hv's memory, from the CPU (EPT) or by device DMA (VT-d), and
  every hypercall it makes is checked against the ABI (T2, T3, T7, T9). hv refuses to start unless firmware closed
  the host bridge's registers that could remap memory or move the IOMMU's registers, so the root can't reprogram the
  platform around hv. It checks them on the Intel Core lines that its table of host bridges lists, and refuses every
  other host bridge ([boot](boot.md#vt-d-first)). On AMD platforms, where it has no such table yet and starts only
  with `unsafe_unlocked_platform`, hv hides each IOMMU's PCI function from the root, so that the root can't
  reprogram an IOMMU through its configuration space ([boot](boot.md#amd-vi-first)).
- A root failure is a platform failure. When the root triple-faults, or touches memory that its identity EPT leaves
  out, hv's frames or the IOMMU's registers, hv panics and resets the platform explicitly (owner decision,
  2026-12-02; [rationale](#design-rationale)). The reset is explicit because under QEMU/WHPX, a triple fault of hv
  itself would hang the VM.

## What the root sees

```mermaid
flowchart LR
    R["Root vCPU i, always on CPU i"]
    EPT["Identity EPT"]
    RAM["All RAM except hv's frames"]
    MMIO["Device MMIO, except the IOMMU registers"]
    LAPIC["Physical LAPIC in x2APIC mode,<br/>direct except the ICR, and the TPR's<br/>writes under nested SVM but KVM's"]
    HV["hv exit handlers"]
    DEV["Root's devices"]
    DOM["VT-d root identity domain"]
    R -- "memory accesses" --> EPT
    EPT --> RAM
    EPT --> MMIO
    R -- "APIC accesses" --> LAPIC
    R -- "intercepted instructions, MSRs, ports" --> HV
    DEV -- "DMA" --> DOM
    DOM --> RAM
```

**Identity EPT.** Guest-physical equals host-physical over all RAM except hv-owned frames (`Hv` and `HvPool` in the
[frame ownership table](memory.md)). MMIO is passed through, except the IOMMU registers, and on AMD platforms the
virtualized IOMMU's MMIO regions that firmware enabled, which hv keeps like the registers
([boot](boot.md#amd-vi-first)). Child RAM is
root memory, so it stays mapped in the root while a child uses it. On AMD platforms whose IVRS lists IOMMUs, the
identity NPT also leaves out each IOMMU's PCI function's ECAM page, which hv keeps like the registers, and maps a
read-only page of all ones at its address instead, so that the root reads no function there
([boot](boot.md#amd-vi-first)). That's the
root's only mapping that isn't identity, and the root space's model names it as a class of its own: one frame, which
every such page shares, a reserved frame of the root's rather than hv's, so that T2 is unchanged. The root's memory
map reserves it, and hv's frame table never counts it as the root's RAM, so that it's never deposited and the root's
fetch port never reads it. The NPT maps it nowhere else, and the identity domain leaves it out, so that neither the
root nor its devices can rewrite it. The identity EPT changes rarely, only for deposits,
withdrawals, and MTRR updates, and those changes are batched. Every CPU invalidates the old translations before it
runs the root again: a deposit or an MTRR update kicks the CPUs that run the root, and the others flush when they
return to it ([the NMI policy](#the-nmi-policy-mailboxes-and-kicks)). A withdrawal only adds translations, so it
needs none.
Unlike a child's EPT, the identity EPT keeps its large pages on CPUs affected by iTLB multihit
([memory](memory.md#child-ram-pinning-and-mapping)), since the root is trusted for availability.

## The LAPIC contract

The root uses the physical LAPIC directly, in x2APIC mode: hv switches every LAPIC to x2APIC before it starts the
root. External-interrupt exiting is off while the root runs, so interrupts reach its IDT natively; on a processor
that forces it on, hv runs no root, since an interrupt that exits would exit again at each entry. Under another
hypervisor, whose nested VMX may hold such an interrupt until the vCPU next exits, the root also exits on PAUSE, on
which Linux's busy loops spin, so that a busy root vCPU still gets its interrupts ([nested
probe](../nested-probe.md), fallback 9).
- The root stays in x2APIC mode. hv presents each x2APIC as locked, as firmware may on recent Intel CPUs
  (`IA32_ARCH_CAPABILITIES` bit 21 and `IA32_XAPIC_DISABLE_STATUS` bit 0), so an `IA32_APIC_BASE` write that would
  leave x2APIC mode gets the architectural #GP. Under SVM it does the same: AMD's processors have no
  `IA32_ARCH_CAPABILITIES`, so the root reads one with bit 21 alone, as KVM gives AMD guests (virt-arch, 2026-12-05). Linux checks that lock, and keeps x2APIC mode even though it has no
  interrupt remapping: hv owns VT-d, remaps no interrupts in v0, and leaves the DMAR out of the root's ACPI view.
  Without the lock, Linux would switch back to xAPIC mode during boot, where hv would have to trap the APIC's MMIO
  page to intercept the ICR. Writes that would relocate the APIC are refused. Physical APIC IDs are exposed as-is.
- **Physical destination mode, and IDs below 255.** Without interrupt remapping, a device interrupt (an MSI or an
  I/O APIC entry) carries only 8 destination bits. In Linux's default cluster mode it couldn't reach a CPU whose
  x2APIC ID is 8 or more, so the root uses physical destination mode, and every root CPU's x2APIC ID must be below
  255, since in physical mode the destination 255 is the broadcast. hv refuses to start on a platform where an ID is
  255 or more. The cost is one intercepted ICR write per destination CPU of a multicast IPI, rather than one per
  cluster of up to 16.
- **The root kernel's one patch.** Linux 6.18 adapts to x2APIC without remapping that way, with physical mode and
  APIC IDs of at most 255, only under a hypervisor that it recognizes, and the root sees none: its hypervisor bit is
  hidden, so that it behaves as on bare metal ([CPUID policy](#cpuid-policy)). With a locked x2APIC, Linux then takes
  neither that path nor xAPIC mode, and crashes while it sets up the I/O APIC. So `kernel-hv` carries one small
  patch, bound for upstream: a locked x2APIC without remapping falls back to physical mode with APIC IDs of at most
  255 ([root-side software](root-software.md)). hv also appends `x2apic_phys` to the command line that it builds for
  the root ([boot](boot.md#the-linux-boot-protocol-contract)). `kernel-hv` carries the patch from its `.hv1` build
  on; an older build boots only with `noapic`, which costs the I/O APIC's pins above 15. Showing the root a
  hypervisor that Linux recognizes, and giving it a virtual interrupt-remapping unit, were rejected; the second may
  come later.
- hv intercepts only the x2APIC ICR; there's no xAPIC MMIO trapping. An ICR write with reserved bits set gets #GP, as
  the processor's own checks would: on AMD's processors, also bit 12, the delivery status, which Intel's ignore in
  x2APIC mode. One with a reserved delivery mode is dropped, and so is an SMI, for which the firmware's handler might
  take the root's last command for a new one while a CPU runs hv ([below](#commands-to-the-firmwares-smi-handler)). INIT
  and SIPI become hv's own signals to the root vCPUs they address ([boot](boot.md#ap-start-the-initsipi-state-machine)).
  hv re-sends a fixed IPI or an NMI as one physical-mode IPI per addressed root vCPU, so a shorthand, the broadcast
  destination, or an x2APIC cluster destination expands over the root's vCPUs only, and never reaches a parked sibling.
  The ICR emulation decodes both destination modes, logical destinations by the logical IDs that x2APIC mode derives
  from the x2APIC IDs. Both manuals state that derivation (SDM Vol. 3A §13.12.10.2, APM Vol. 2 §16.14), but an emulated
  APIC may not follow it: QEMU's derives it otherwise for x2APIC IDs of 16 and up. So each root CPU checks at boot that
  its LDR reads its own. Where one doesn't, hv gives every IPI to logical IDs #GP, as for reserved bits; the root uses
  physical mode, so it sends none. The forwarding is verified: an IPI reaches exactly the root vCPUs it addresses, once
  each, and never as INIT, SIPI, or an SMI.
- Under SVM and another hypervisor but KVM, the root's TPR writes exit too, and hv makes each of them on the same
  CPU, since WHPX's nested SVM never completes the root's own ([intercepts](#intercepts)). The TPR stays the root's.
- hv keeps one table of the root's CPUs, by CPU index: each root vCPU's x2APIC ID, or none for a parked sibling or
  for a root CPU that doesn't run guests (one whose capabilities aren't the bootstrap
  processor's). The ICR emulation and the root's CPUID view both use it, so the IPIs that the root can address and
  the processors that its CPUID reports always agree. An INIT or SIPI to a CPU without a root vCPU starts nothing, so
  hv never kicks a CPU that can't acknowledge. hv refuses to start if a CPU didn't come online at boot (#2540, #3107),
  so every CPU that the root's MADT lists came online. In v0, the MADT still lists a root CPU that came online but
  doesn't run guests, so Linux waits out its start-up timeout for it.
- The root owns the physical LAPIC timer, the LVTs, and the TPR.
- Children never touch the physical LAPIC: their APIC is virtual, with a TPR shadow or CR8 exiting. So the root's
  LAPIC state survives child execution.

## The NMI policy: mailboxes and kicks

hv's cross-CPU requests use **generation-numbered mailboxes with acks and retries**. The **kick** is an NMI, sent
only to CPUs that must act *now*:
- for a child unmap, or a narrowing of a child page's rights, the CPUs currently running that child;
- for a deposit, which removes pages from the root's EPT, the CPUs that run the root; a CPU that runs a child
  flushes the root's EPT when it returns to the root, because the root's EPT generation moved;
- for a partition deletion, every CPU, in one mailbox round that flushes the child before the call returns, so the
  tags of its cached translations can be reused at once ([memory](memory.md#unmap-and-tlb-shootdown));
- for an MTRR update, which retypes the root's EPT, the CPUs that run the root, twice, as for a deposit
  ([below](#memory-types-and-mtrr-virtualization));
- for an INIT or SIPI to a root vCPU, that vCPU's CPU ([boot](boot.md#ap-start-the-initsipi-state-machine));
- for what comes to a child's VP that runs, such as an interrupt, an IPI, or a TLB flush, the CPU that runs it
  ([kicks](vlapic.md#ipis-and-kicks));
- for an access of the root's to the SMI command port, every other CPU that runs hv, which then waits, and at last the
  CPU itself, which makes it ([below](#commands-to-the-firmwares-smi-handler));
- for hv's stop after a fatal error, every other CPU that runs hv, and for its watchdog, a CPU that stays in hv too long
  ([crash diagnostics](crash-diagnostics.md)).

But for what comes to a child's VP, these events are rare, and the invalidations among them are batched. Every other
invalidation is lazy: each CPU compares EPT generations at dispatch.

```mermaid
sequenceDiagram
    participant S as Requesting CPU, in hv
    participant M as Target's mailbox
    participant T as Target CPU
    S->>M: post the request with generation g
    S->>T: set T's kick flag, and NMI kick if it was clear
    Note over T: NMI exit if a partition is running,<br/>otherwise hv's NMI handler
    Note over T: consume the kick flag
    T->>M: take every pending request up to g
    Note over T: act on them, for example INVEPT
    T->>M: ack g
    Note over T: resume the interrupted context
    loop until the ack reaches g
        S->>M: check the ack
        opt timeout
            S->>T: kick again, if the flag is clear
        end
    end
```

NMIs carry no vector and can merge, so a target always drains every pending request, and senders retry. The
mailbox alone can't tell a kick from another NMI: a kick whose request an earlier round already took finds
nothing pending. So each CPU has a **kick flag**. A sender sets it before it kicks, and sends the NMI only if the
flag was clear, so at most one kick is in flight to a CPU. The target consumes the flag when it takes an NMI. An
NMI that finds the flag clear belongs to the root, or to the platform, and is re-injected into the root as a
virtual NMI; a parked CPU drops it, as a processor in the wait-for-SIPI state does. Each flag that a sender sets
is consumed by one NMI, so hv never passes on more NMIs than the root and the platform sent. The root runs with
`nmi_watchdog=0` at first. A root NMI that merges with a kick is lost, at most one per kick; that's a documented
limitation.

## Commands to the firmware's SMI handler

A write to the SMI command port raises an SMI on every processor, and the firmware's handler runs above hv. It may take
a command's parameters from the registers of any processor, whichever one wrote, and leave its answer there. Linux's
code suggests that some handlers take CPU 0's. It has its ACPI work done there: "On some machines, a software-initiated
SMI causes corruption unless the SMI runs on CPU 0" (`drivers/acpi/osl.c`). Dell's driver writes its commands there, too
(`drivers/platform/x86/dell/dcdbas.c`). So a root that wrote to the port on CPU 1 while CPU 0 ran hv could have the
handler change hv's registers (T2, #3123).

So hv makes the root's accesses to that port itself, one at a time, and reads too, since a firmware can trap them:
1. The CPU whose root vCPU makes the access marks every other CPU that runs hv, the parked ones too, and kicks it.
2. Each of them waits in its NMI handler, with its registers on its stack, and all but RSP cleared. So the handler finds
   nothing of hv's to take for a parameter, and what it changes there is lost.
3. The first CPU then kicks itself, and makes the access in its own NMI handler, with its registers on its stack too.
   An SMI may come some instructions after the access, so the CPU stays there for at least 100 µs. In its run loop, an
   NMI could come in between, and the SMI would find the registers of hv's NMI handler.
4. It lets the others go on.

An NMI reaches a CPU whatever lock it holds or waits for, and the first CPU takes no other lock until it has let the
others go, so none of them waits in a circle. One case needs care. A CPU that kicks another one first sets that CPU's
flag, and then sends the NMI. If it were held in between, the first CPU would find the flag set, send no NMI itself, and
wait for one that never comes. So a CPU sends that NMI first, and waits after that. If a CPU doesn't come within 1.5 s
(7.5 s under a hypervisor), hv stops, and names it. Once hv is stopping, for whatever reason, it makes no access.

An exception may come to a CPU that waits in its NMI handler, or to the one that makes the access: a machine check, or on
AMD's processors an INIT, which hv takes as #SX. hv's handler for it would run with hv's registers, and stop hv, which
lets the other CPUs go on, though an SMI may still come. So the exception's entry first waits until the access is over.
hv then reports the exception, or, if it stopped meanwhile because a CPU didn't come, that alone.

The root can't put a command's SMI off until hv's CPUs go on: hv starts only where the firmware locked the chipset's
switch for SMIs ([boot](boot.md#vt-d-first)).

The root can raise SMIs in other ways, too, such as by a timer in the chipset, and then no CPU is held. hv assumes that
the handler uses no processor's registers for those ([threat model](../threat-model.md#assumptions)). It drops the
root's SMI IPIs, since the port still has the last command then, and a handler might take that for a new one.

On the CPU that makes the access, the handler finds the root's registers, all but RSP, as it would without hv, and in
the other CPUs' it finds 0. The root gets what the handler leaves in its registers, and CF. So a driver of the root's
that passes parameters in registers works, such as Dell's. At a port other than B2h, hv uses the instruction that takes
the port from DX, so the handler finds the port there, whichever instruction the root used.

## Memory types and MTRR virtualization

- hv builds a normalized **host physical-type map** from the fixed, variable, and default MTRRs plus firmware
  resources. RAM is WB and MMIO is UC, unless the MTRRs say otherwise.
- The identity EPT carries these types with IPAT = 0, so the root's PAT still applies. For example, EPT UC
  combined with PAT WC gives WC, so write-combining framebuffers work.
- The root's MTRR reads and writes go to one copy for the whole root, not one per vCPU, because Linux programs the
  same MTRRs on every CPU and the identity EPT has one set of memory types. The partition table keeps it with the
  root's EPT, under hv's lock. The root has the processor's variable ranges: hv refuses to start on a processor with
  more than 16, the most that the copy holds. Each write retypes the root's memory in two steps
  ([memory](memory.md#the-roots-ept)), each followed by an acknowledged invalidation of the root's translations, as
  for a deposit ([NMI policy](#the-nmi-policy-mailboxes-and-kicks)): first the large pages that the new types cut are
  split, then the types change (orchestrator, 2026-12-02). Every write takes both invalidations, even one that
  changes nothing, as hv-spec's step for it does. An invalid write gets #GP, and so does one for which hv's memory
  can't hold the split tables; no type changes then:

```mermaid
sequenceDiagram
    participant R as Root vCPU writing an MTRR
    participant H as hv on that CPU
    participant O as Other CPUs that run the root
    R->>H: MTRR write exit
    Note over H: take hv's lock
    Note over H: split the large pages that the new types cut,<br/>keeping every frame's type
    H->>O: new root EPT generation, NMI kick
    O-->>H: INVEPT, ack
    Note over H: give the frames their new types
    H->>O: new root EPT generation, NMI kick
    O-->>H: INVEPT, ack
    Note over H: release the lock
    H->>R: resume after the write, or #GP
```

- No CPU may hold a large translation and a smaller one of another memory type for the same frame where it uses
  them: the SDM leaves that undefined, and on CPUs affected by iTLB multihit it raises a machine check
  (CVE-2018-12207). So hv splits first, keeping the types, and every CPU that runs the root drops the large
  translations before any type changes. A CPU that runs a child may still hold them, under the root's EPT root,
  which it doesn't use there, and it flushes the root's EPT before it runs the root again, since the root's EPT
  generation moved. If hv lacks the tables for a split, no type changes, and the write gets #GP.
- This needs no rendezvous that holds every CPU in hv: hv's acknowledged invalidation is enough, and Linux writes
  MTRRs rarely, inside a rendezvous of its own CPUs.

## CPUID policy

- Native, minus what hv owns or can't support for the root:
  - VMX and SMX: hv owns VMX, and GETSEC raises #UD;
  - the debug store (BTS and PEBS records go to a linear address that stays in effect while hv runs), SGX (the root
    has no EPC), Processor Trace (its output addresses are physical, so EPT wouldn't confine them), PCONFIG, and
    FRED (hv's VMX model assumes that FRED transitions are off);
  - instructions that need a VM-execution control the backend doesn't enable, since they'd raise #UD, such as total
    storage encryption's PBNDKB, whose MSR (9F1H) the root's MSR policy denies too; and, under nested VMX, MONITOR and
    MWAIT, because HLT, MWAIT, and MONITOR exiting are forced there. The bit that shows MWAIT even without MONITOR,
    CPUID.(EAX=07H,ECX=1):EDX[23], goes with them;
  - the features that work only through MSRs that the root's MSR policy denies: silicon debug, DCA, HDC, fast
    `IA32_HWP_REQUEST` access, HFI and Thread Director, RDT and asymmetric RDT, MPX, bus-lock detection, ENQCMD, user
    interrupts (and the reserved CPUID.(EAX=07H,ECX=1):EDX[13], to which the SDM's Vol. 4, Table 2-2, ties their
    MSRs), user-mode MSR accesses (URDMSR and UWRMSR), TSX force-abort, architectural LBRs, HRESET, PPIN, static
    lockstep, `IA32_SOC_CAPABILITIES`, and Key Locker's IWKey backup. hv clears their feature bits and fields, and
    only their dedicated leaves read as zero (DCA's 09H, RDT's 0FH and 10H, the architectural LBRs' 1CH, HRESET's
    20H, and asymmetric RDT's 27H and 28H, as do SGX's 12H, Processor Trace's 14H, and PCONFIG's 1BH): the leaves they
    share with other features keep the rest of their enumeration;
  - performance monitoring past what the root's MSR policy serves (#2893). Leaf 0AH shows at most version 5, 8 general
    counters, and fixed counters 0 to 3, and a processor with less keeps its own. The counters that it lists keep
    working through their old MSRs on later versions too. Leaf 23H reads as zero, and CPUID.(EAX=07H,ECX=1):EAX[8],
    which enumerates it, as clear: that leaf lists the counters past those, and tells software that counters also
    have MSRs from 1900H on, which hv denies. Some of these turn on architectural PEBS, whose records go to a
    physical address. On the hybrid processors from Meteor Lake on, which hv doesn't start on yet, leaf 23H alone
    lists the performance cores' fourth fixed counter. hv serves that counter's old MSR (30CH), so the change that
    adds them should filter the leaf instead of hiding it. For version 6, it first has to settle whether the old MSR
    is there, since the SDM contradicts itself (Vol. 3B, 22.2.6.1, and Vol. 4, Table 2-2);
  - MSRLIST and the immediate forms of RDMSR and WRMSR, whose exits hv doesn't model;
  - AMD's (M8):
    - SVM and SKINIT, as VMX and SMX, with SVM's leaf 8000_000AH;
    - MONITORX, INVLPGB and TLBSYNC, and RDPRU, which no control block of hv's lets a guest run;
    - memory encryption (leaves 8000_001FH, 8000_0023H, and 8000_0025H), which v0 doesn't give guests;
    - the AMD features that work only through MSRs, or MSR bits, that the root's MSR policy denies: OSVW, IBS (with
      its leaf 8000_001BH), the watchdog timer, LWP (with its leaf 8000_001CH), NodeId, the data-fabric, LLC, and
      memory-controller counters (with the controllers' mask in leaf 8000_0022H), the breakpoint address masks,
      PerfTsc, hardware asserts, the MCA query MSRs, ProcFeedbackInterface and ProcPowerReporting, IRPERF, QoS's
      bandwidth enforcement (with QoS's leaf 8000_0020H), PPIN, SSBD through `VIRT_SPEC_CTRL`, branch sampling and
      the LBR stack, the prefetch control, CPUID faulting, the FP512 downgrade, and the report of one FP width for
      every core (`HWCR` bits), workload classification, the thread's patch level, and the SRSO fix (a `BP_CFG`
      bit);
    - those that only `IA32_EFER` bits turn on, which hv doesn't let the root set ([below](#intercepts)): MCOMMIT,
      interruptible WBINVD, and Upper Address Ignore, in both its versions.

    Intel's processors leave all of these bits clear, and lack these leaves, so the view hides them whatever the
    vendor. So it is with the limits on performance monitoring, and with asymmetric RDT, PBNDKB, user-mode MSR
    accesses, static lockstep, `IA32_SOC_CAPABILITIES`, and the reserved bit above: AMD's processors reserve leaf 0AH
    and those bits of leaf 07H, and have no leaf 23H, 27H, or 28H.

    Two AMD features stay visible, though hv denies the root their controls (#2848). Core Performance Boost
    is one: Linux's `amd-pstate` turns boost on and off through CPPC, which hv allows, but only where the CPU lists
    the feature. An `HWCR` bit turns it off too, but hv drops `HWCR`'s writes. So `acpi-cpufreq`, which has only
    that bit, changes nothing: its `boost` file reads 0 after a write of 0, while the CPU still boosts. The other is
    data-segment limits in 64-bit mode, which Zen 2 has: a CPU without them says so with a CPUID bit, and the view
    sets no such bit. A root that sets EFER.LMSLE gets #GP, a v0 deviation that Linux doesn't meet, since only its
    KVM uses the bit;
  - CET, its bits in leaf 07H's subleaves 0 and 1 with its `IA32_XSS` states, where the backend doesn't switch CET's
    state: under SVM in v0 (M8, 2026-12-05);
  - the TSC-deadline timer and `IA32_TSC_ADJUST`, under SVM, whose MSR table denies `IA32_TSC_DEADLINE` and
    `IA32_TSC_ADJUST`. AMD's processors have no such timer, and have `IA32_TSC_ADJUST` only from Zen 5 on. Another
    hypervisor's virtual CPU may still report both, as KVM's does, and a root that armed a timer through the denied
    MSR would never get its interrupt (#2144);
  - physical-address bits past the 48 that the root's NPT maps (leaf 8000_0008H, EAX[7:0]), under SVM, so that Linux
    puts nothing there: SVM's nested walk may take such an address for the one that its low 48 bits name ([nested
    paging](svm-events-and-paging.md#nested-paging)). Under VMX, such an address faults, and the root sees the CPU's
    width;
  - RDSEED, on AMD's Zen 5 and on Zen 2's model 47h, where it may report success for a number that isn't random (hv-vp's
    verified `Enumerated::rdseed_broken`, #2839). On Zen 5, the 16-bit and 32-bit forms return 0 too often until the
    microcode has AMD's fix (AMD-SB-7055, CVE-2025-62626). hv has no table of microcode revisions, so it hides RDSEED
    there with the fix too. Linux knows both, but hides RDSEED from its user space through an MSR that the root's MSR
    policy denies. RDRAND stays.
- XSAVE states come from an allowlist (owner decision, 2026-12-02), because hv's model of XSETBV's checks goes only
  up to AMX. XCR0 offers x87, SSE, AVX, AVX-512, PKRU, and AMX; `IA32_XSS` offers the CET states, user and
  supervisor, where CET is visible, and HWP, and only when XSAVES is enabled. Every other state is hidden, and its
  CPUID subleaf reads as zero: Processor Trace, whose output EPT wouldn't confine; MPX, PASID, user interrupts,
  architectural LBRs, and HDC, whose MSRs the MSR policy denies; and any later one, such as APX, whose feature bit
  is hidden too.
- `IA32_ARCH_CAPABILITIES` is always enumerated, because hv emulates its reads to report the x2APIC as locked.
- Two capability MSRs leave out the bits that enumerate MSRs that hv denies the root: `IA32_ARCH_CAPABILITIES` those
  of the microcode controls (9, 16, and 22), the package controls (10 and 11), the overclocking status (23), the
  prediction barrier's option (32), which Intel asks hypervisors not to show their guests, and the virtual MSRs by
  which a hypervisor and its guest agree on mitigations (63), which only a hypervisor below hv would set; and
  `IA32_CORE_CAPABILITIES` those of QoS for the second-level TLB (0) and the snoop filter (6), of Remote Action
  Requests (1), and of the integrity capabilities, with in-field scan (2). Intel's white paper 341431 defines bit 1,
  which the SDM leaves reserved, and its MSRs hold physical addresses that the processor reads and writes.
- `IA32_PERF_CAPABILITIES` reads as the processor has it, though hv denies one thing that it lists: PEBS, which needs
  CPUID's DS flag (SDM, Vol. 3B, 20.4.9), which the view hides. The freeze of the counters in SMM (bit 12) is an
  `IA32_DEBUGCTL` bit, which the root may set where every CPU takes it (see Intercepts).
- The uncore's performance counters, which count what the cores share, have no CPUID bit that the view could hide:
  software finds them by the processor's model, and hv denies their MSRs. Linux looks for them wherever it sees no
  hypervisor. So on the 11th to 14th generation of Core, the root logs up to two `unchecked MSR access error` warnings
  in each boot, each with a call trace: for its read of 396H as it boots, and for its first write of the counters'
  global control (E01H on the 11th generation, 2FF0H from the 12th on). Both are known and harmless: the root goes
  without those counters (#2961). Linux warns only of the first refused read and the first refused write, whatever the
  MSR, so after these, it says nothing of another. On the KVM lane's Xeon 8573C runners, the first refused read is of
  620H, the limits of the uncore's clock, which Linux's `intel_uncore_frequency` reads.
- On a KVM that lists fewer than three fixed counters in leaf 0AH, as on some of the KVM lane's runners, the root logs
  that warning for its write of `IA32_PERF_GLOBAL_CTRL` (38FH) as it boots, and its counters don't count. Linux
  assumes three such counters wherever it sees no hypervisor. hv lets the write through, and KVM refuses it. No
  processor that hv starts on has fewer, so it can't happen on bare metal, and hv leaves it (orchestrator, 2026-12-23).
- `IA32_TME_CAPABILITY` (981H) reads as the processor has it too, though its bit 30 enumerates
  `IA32_TME_CLEAR_SAVED_KEY` (9FBH), a write-only MSR of memory encryption, which hv denies as it denies every write
  to those (see Intercepts).
- The bits that reflect CR4 (OSXSAVE, OSPKE) follow the root's own CR4.
- The topology leaves (0BH and 1FH, and AMD's 8000_0026H) count only the root's logical processors, so the parked
  SMT siblings don't appear, but they keep the APIC-ID layout, since physical APIC IDs are exposed as-is.
- The hypervisor bit is hidden by default, so the root behaves as on bare metal.
- hv's discovery leaves at `0x4000_0000` and up are always present; that's how `hvdrv` finds hv.
- Root vCPU *i* always runs on CPU *i*, so on hybrid CPUs each root vCPU sees its own core's CPUID.

## Intercepts

The root runs on (almost) bare hardware: its memory accesses, interrupts, timer, and most instructions never exit.
Its MSRs are the exception: they're **default-deny**, so an MSR that hv hasn't reviewed gets #GP (owner decision,
2026-12-02; [rationale](#design-rationale)). Two instructions that VMX can intercept may stay native:
- WBINVD, which only writes the caches back and invalidates them, so it loses no data, and which nested VMX can't
  intercept anyway;
- ENCLS, where the processor doesn't allow "enable ENCLS exiting", as it stayed everywhere in v0 (owner decision,
  2026-12-02). SGX is hidden: the root's CPUID doesn't report it, and its `IA32_FEATURE_CONTROL` reads clear the SGX
  enables, so a root kernel never uses it. CPUID doesn't control ENCLS itself, though, so where firmware enabled SGX,
  a root that ignores its CPUID could still execute it. So wherever the processor allows the control, hv's VMCS for
  the root sets it, with an all-ones ENCLS-exiting bitmap: an ENCLS at any leaf that gets past its own checks exits,
  and hv raises #UD, so no leaf runs. Those checks come first: inside a TSX transaction, ENCLS aborts it, and the
  processor raises #UD itself outside protected mode, in virtual-8086 mode or SMM, above CPL 0, without SGX1, or with
  a LOCK, 66H, REP or VEX prefix (`perf-hardening`, #2400). A child's VMCS sets the control in the same way (#3194).

These intercepts are T3's second half: the identity EPT and the VT-d domain confine what the root reaches through
memory and DMA, and the intercepts keep it from reaching past them through the processor and the platform. hv-spec
states what T3 needs of them, and hv-partition proves that the root's policies meet it, and that the MSR and port
policies answer as hv-spec's handlings say. It proves that for each backend, with its vendor's MSR table: under VMX on
Intel's processors, and under SVM on AMD's, where hv also owns EFER.SVME. The SVM part rests on the backend's
completion of the root's EFER accesses, which hv-svm proves to keep SVME set (`canonical_save`). The proof covers every
platform that hv starts on: hv refuses to start where the firmware lists no FADT, which names the sleep registers, or
two (#3046), and where a sleep register is neither a PM1 control register in I/O space nor the first or second byte of
PM1a's. It polices firmware's S4BIOS request at the SMI command port, if the FADT names one. hv assumes that the
platform has no other way to sleep than PM1's registers and that request, and that their ports are where the FADT has
them, and nowhere else. It requires the firmware's promise that no software moves them, unless the development-only
`unsafe_unlocked_platform` lets it start without ([threat model](../threat-model.md#assumptions), #3085). hv-vp proves
what T3 needs of the ICR's emulation: no physical INIT or SIPI, and IPIs only to root vCPUs. It also proves that its
dispatcher of the root's exits makes an MSR or port access only where those policies pass it, or hand it to hv's
configuration lock (#3022) or to hv's glue for the SMI command port ([above](#commands-to-the-firmwares-smi-handler)).

| Intercept | Why | Effect |
|---|---|---|
| VMX instructions | No nested virtualization in partitions | Inject #UD |
| VMX and feature-control MSRs | VMX belongs to hv, and TXT and SGX stay off | The VMX capability MSRs get #GP. `IA32_FEATURE_CONTROL` reads as locked, without its VMX, SENTER, and SGX enables, and writes to it get #GP |
| Memory encryption's MSRs (TME, 981H to 984H) | Firmware sets up how memory is encrypted, hv's own included, so the root mustn't change it. Linux needs `IA32_TME_ACTIVATE` (982H), whose key-ID bits narrow its physical addresses | Reads are native. They show what the processor supports, whether encryption is on and with how many key-ID bits, and the range of physical memory, if any, that firmware left unencrypted (983H and 984H, #2893). Writes get #GP |
| Any MSR outside the root's MSR policy | Default-deny: one verified table per vendor, of about 70 ranges for Intel's processors and 50 for AMD's that hv reviewed, says for each MSR and direction whether the root accesses it natively or hv intercepts it, and how hv answers. Each vendor's table denies the other's MSRs | #GP, as if the CPU didn't implement the MSR; the root's CPUID hides the features that need one, where a CPUID bit enumerates them |
| AMD's MSRs that SVM can't let run natively | SVM's MSR permissions map intercepts every access to C001_0000H to C001_1FFFH, and the SMCA banks lie outside it (orchestrator, 2026-12-05, provisional, with T3 under SVM) | hv reads and writes them for the root on the same CPU (`Forward`), and the CPU's #GP goes to the root: the SMCA banks, the event selects and counters, the P-states, CPPC, and RAPL's energy, as the root has them natively on Intel's processors. Event-select writes that set HostOnly get #GP. No write of the root's reaches an MSR that hv owns: SYSCFG's, HWCR's, NB_CFG's, and the microcode loader's are dropped, since Linux makes them without checking for #GP; TOP_MEM's, TOP_MEM2's, and the IORRs' get #GP; and SVM's, SMM's, and hv's configuration MSRs (DE_CFG, DE_CFG2, BP_CFG, FP_CFG, and LS_CFG) aren't listed. `IA32_DEBUGCTL` takes BTF only, since no control block virtualizes the LBR records |
| `IA32_SPEC_CTRL` where hv doesn't switch it | hv switches the register at every entry and exit wherever the CPUs have it, and the root reaches it natively there. On a nested host that lets it work though CPUID doesn't list it, the root's value would otherwise stay in it for the children | #GP, as CPUID implies: the table's row for it follows the policy's `Config`, which says whether hv switches it |
| `IA32_EFER`, under SVM | hv keeps SVME set, which VMRUN needs, so the backend completes every access itself | The root reads SVME clear. It may set SCE, LME, NXE, FFXSR, TCE, and AIBRSE where the CPU has their features. Setting another enable gets #GP, and the root's CPUID hides those enables' features, but for LMSLE's ([above](#cpuid-policy)) |
| CPUID | The CPUID policy | As above |
| CR4 writes | hv owns VMXE, SMXE, UINTR, and FRED, and CET where the root's CPUID view hides it (SVM in v0), which the root reads as clear, so that no write that runs natively or that a backend completes enables a hidden feature | Setting an owned bit gets #GP, as on a CPU without the feature. The root runs with VMXE set under VMX, which VMX operation needs, and clear under SVM, where bit 13 is reserved. CR0.NE stays set, as VMX operation fixes it; SVM doesn't, but hv keeps NE set there too, and clearing it raises #GP on both backends: a v0 deviation under SVM, which Linux never meets (virt-arch, 2026-12-05) |
| CR0 writes that toggle PE or PG, clear NE, or change NW | The root's mode switches (AP start-up's real mode → protected mode → long mode, and back) must work on every platform, and under nested VMX the root's own IA-32e activation fails at L0; hv runs one path everywhere. NW, with CD, would stop the caches' coherency, on which the state that hv's CPUs share relies. NE stays set on both backends: VMX operation fixes it, and SVM fixes no CR0 bit, so hv owns it | hv owns PE, NE, PG, and NW, with the root's own values as their read shadow, NE's always set, so only a MOV to CR0 or an LMSW that changes one exits. The CPU never has NW, and the root's NW lives in the read shadow only (confirmed by the owner, 2026-12-04). hv applies it as the processor would: CR0, IA32_EFER.LMA (and with it IA-32e mode at the next entry), a flush of the vCPU's linear translations when PG changes, and #GP where the processor raises one, and for clearing NE, as VMX operation does (a v0 deviation under SVM, virt-arch, 2026-12-05). Under VMX, VM entry doesn't load CD and NW, so hv gives the CPU's own CR0 the write's CD; under SVM, VMRUN loads the root's CR0, whose CD disables caching for the root's accesses as hv's would, so hv's stays clear (APM Vol. 2 §15.25.9). A CR0 write that would leave the root in PAE paging resets the platform: one that switches to that mode, and one that keeps it, which the root reaches by a MOV to CR4 that sets PAE under 32-bit paging and runs natively. That mode needs the PDPTEs loaded, and hv doesn't run the root in it, so every CR0 write that hv applies leaves the root out of PAE paging. Such a write, at CPL 0, also leaves a state that the entry checks accept where the completed instruction's state is one, under SVM with CR3 below 4 GiB where the write leaves IA-32e mode (hv-vp's `root::proofs::lemma_cr0_accepted`, #2389, #2563) |
| XSETBV and `IA32_XSS` writes | The XSAVE states must be in the allowlist, which hv supports and switches | A state outside it, or an `IA32_XSS` write without XSAVES, gets #GP |
| MTRR reads and writes | Memory types live in the EPT | Virtualized in one shadow and folded into the identity EPT's memory types |
| `IA32_DEBUGCTL` writes | VM entry checks DEBUGCTL against the bits that hv knows are supported | Only LBR, BTF, and two freezes that Linux uses, where every CPU takes them (#2927): of the branch records when a counter overflows (bit 11), for `perf record -b`, and of the counters in SMM (bit 14), which Linux sets on each CPU as it starts, so that a counter for user space doesn't count the firmware. hv tries both on each CPU at boot, where its PMU lists them, since a hypervisor below hv may refuse them, as KVM does. A write that sets any other bit gets #GP, and bus-lock detection, which needs one, is hidden. The bits hold only while the root runs, since every VM exit clears the register (SDM, Vol. 3C, 30.5.1): an SMI that arrives while hv or a child runs doesn't stop the root's counters |
| `IA32_MISC_ENABLE` writes | VM transitions don't switch it, and hv depends on three of its bits too: ENABLE MONITOR FSM (18) and Limit CPUID Maxval (22) change the CPUID results that hv reads, and XD Bit Disable (34) would take execute-disable away from hv's own page tables | A write that changes one of them gets #GP (owner decision, 2026-12-02). Otherwise hv writes the value for the root, and if the CPU refuses it with #GP, the root gets the #GP. Reads stay native |
| `IA32_APIC_BASE` writes | The LAPIC contract | Leaving x2APIC mode gets #GP, as on a locked x2APIC; relocation refused |
| `IA32_ARCH_CAPABILITIES` and `IA32_XAPIC_DISABLE_STATUS` reads | The LAPIC contract | The x2APIC reported as locked |
| x2APIC ICR writes | No CPU may start outside hv's control, and no IPI may reach a parked sibling | INIT and SIPI become hv's own signals to the addressed root vCPUs ([INIT/SIPI state machine](boot.md#ap-start-the-initsipi-state-machine)), and an INIT for the BSP resets the platform; other IPIs re-sent to each addressed root vCPU in physical mode; reserved bits get #GP ([the LAPIC contract](#the-lapic-contract)) |
| VMCALL | Hypercalls | From the root kernel, the hypercall dispatcher; from root user mode, #UD |
| Microcode loads | A microcode update would change the CPU underneath hv; hv-managed early microcode comes later | Blocked |
| ACPI sleep requests | hv doesn't support suspend and resume | A write that sets SLP_EN in a PM1 control register (the FADT's I/O ports) is dropped unless its sleep type is the platform's S5 (soft-off), from the DSDT's `\_S5` object; if hv finds no `\_S5`, every such write is dropped. hv looks for SLP_EN in the register's second byte, which holds it, and at the same bit of the first one, whose port many FADTs give as the platform's sleep control register, though it isn't hardware-reduced (#3046). In the PM1 control register, that bit is reserved and reads as 0, so a normal root never sets it. Before it forwards an S5 write, hv logs that the root powers the platform off, and it logs the first request of each kind that it drops, S4BIOS among them (#3306). A write of the FADT's S4BIOS_REQ to its SMI command port, with which the firmware would hibernate the platform itself, is dropped too. hv makes every other access to that port itself, while no CPU has a register that hv goes on with ([above](#commands-to-the-firmwares-smi-handler)), and starts only where the firmware promises that its SMI handlers reach no memory of hv's for the root ([boot](boot.md#vt-d-first)). hv refuses to start where a sleep register isn't an I/O port that it polices: a hardware-reduced platform's sleep control register, or another platform's that isn't the first or second byte of PM1a's control register, a PM1 control block outside I/O space or past its first port's bit 0, a PM1 control block or SMI command port past port FFFFh, or a PM1 control block for which the FADT's two fields give different ports ([bare metal](../bare-metal.md#what-hv-refuses-on-bare-metal)). The root uses s2idle, with hibernation off |
| INVD | It would discard dirty cache lines, including hv's | Never executed natively: hv executes WBINVD instead, which writes the dirty lines back first |
| GETSEC | SMX is hidden, because TXT/SMX state affects VMX | Inject #UD |
| ENCLS, where the processor allows "enable ENCLS exiting" (VMX only: AMD's processors have no SGX) | SGX is hidden, but CPUID doesn't control ENCLS itself | Every leaf that gets past ENCLS's own checks exits, through an all-ones ENCLS-exiting bitmap: inject #UD |
| The ports of hv's serial console: COM1 by default and in QEMU, or the COM port that `hv.toml`'s `serial` picks | hv owns its console's UART ([consoles](consoles-and-logging.md)) | Reads return 0xFF, writes are dropped |
| The configuration ports, 0CF8h and 0CFCh to 0CFFh, on AMD platforms whose IVRS lists IOMMUs | Each IOMMU is also a PCI function, whose configuration space could reprogram it ([boot](boot.md#amd-vi-first)) | hv holds CONFIG_ADDRESS, a dword access at 0CF8h, itself: one value for every root vCPU, as on the chipset. It performs each CONFIG_DATA access with that value, both under one lock. A CONFIG_DATA access whose address has the enable bit set and names an IOMMU's function reads all ones, and its writes are dropped. A non-dword access that touches 0CF8h, which isn't CONFIG_ADDRESS, and CONFIG_DATA without the enable bit reach the ports as usual, under the same lock; the reset register, 0CF9h, stays native. Firmware's NB_CFG, whose writes hv drops, still decides whether CONFIG_ADDRESS's bits 27:24 extend the register number, and the function is the same either way |
| String I/O (INS, OUTS) to an intercepted port | hv doesn't emulate it | #GP |
| Port I/O that wraps past FFFFh | The processor exits on it whatever the I/O bitmaps say, and past FFFFh it reaches ports from 0 again, which hv may police | #GP |
| Native INIT exits | The root's INIT and SIPI reach hv only through the ICR | Dropped, such as an INIT that a device sends |
| HLT, MWAIT, and MONITOR, under nested VMX | Hyper-V forces these exits | HLT re-enters the root active, past the instruction, because WHPX fails every entry in the HLT activity state, so the root's idle loop spins through HLT exits there ([halted state](virtualization-interface.md#capabilities-and-the-nested-vmx-fallbacks)); MONITOR and MWAIT are hidden |
| PAUSE, under another hypervisor | [The LAPIC contract](#the-lapic-contract): there, the root's interrupts may wait for its vCPU's next exit | hv re-enters the root past the PAUSE |
| x2APIC TPR writes, under SVM and another hypervisor but KVM | WHPX's nested SVM never completes the root's own: its vCPU stays on the WRMSR, and no exit reaches hv ([testing](../testing.md)). KVM's completes it, so the test is PAUSE's. An owner decision (2026-12-01) intercepts only the ICR; this deviation under nesting alone is provisional (orchestrator, 2026-12-08) | hv writes the root's value to the TPR on the same CPU, as it writes AMD's forwarded MSRs, and the CPU's #GP goes to the root. Linux writes its TPR as each CPU starts, so that costs one exit each time |
| NMIs | The NMI policy | Mailbox work, or re-injection into the root |
| EPT violations, and nested page faults under SVM | The root reached memory that its identity EPT doesn't map: hv's frames, or the IOMMU's registers; or it wrote the read-only page of all ones at an IOMMU function's ECAM page | A root failure: hv panics and resets the platform explicitly. Once hv has installed the [hv-ctl device](hv-ctl.md), which it does where the root's ACPI view presents it, hv first checks the device's two ranges, hv frames that hold its segment's ECAM range and its register window: there it emulates the access, or raises #GP for one that the emulation refuses |
| Triple fault | A root failure | hv panics and resets the platform explicitly |
| Machine checks at VM entry | The root handles its own machine checks, as on bare metal ([crash diagnostics](crash-diagnostics.md#machine-checks)) | An entry that a machine check fails (exit reason 41) gets #MC, without an error code, ahead of the event that it would have delivered: an NMI or an external interrupt follows the #MC, and an exception or a software event is discarded, as the processor discards one that a machine check outranks. A machine check while the root takes another machine check would shut a processor down: hv resets the platform |

## Design rationale

- **A Linux root from day one** (PLAN.md §2.2), rather than a hybrid with devices inside hv, static partitioning,
  or a monolithic hypervisor: Linux brings drivers for all the hardware, so hv stays small enough to verify. The
  cost is the root in the children's trusted base, as with Xen's dom0.
- **Identity mapping:** devices and drivers work unchanged, because DMA addresses are physical addresses, and hv
  can use the root's hypercall arguments directly, because GPA = HPA.
- **A direct LAPIC:** the root keeps native interrupt and timer performance, and hv emulates no APIC for it. Only
  IPIs pay an exit, for the ICR intercept, and under nested SVM but KVM's, each CPU's start pays one for its TPR.
- **x2APIC before the root:** the ICR is then a single MSR, so hv intercepts it without trapping and decoding MMIO
  accesses.
- **Few exits, but default-deny MSRs** (owner decision, 2026-12-02, which reads PLAN.md §4.3's minimal intercepts as
  minimal exits). Exits stay off the root's hot paths, which keeps exit overhead low and the verified exit surface
  small. MSRs are allowlisted all the same, because several of them point the CPU at memory that the root's EPT
  doesn't confine: Processor Trace's output and the hardware-feedback table take physical addresses, and the debug
  store takes a linear address that stays in effect while hv runs, since VM exits don't stop PEBS. Through any of
  them, the CPU itself would write hv's memory or a child's, and new CPUs keep adding such MSRs. A table of the MSRs
  that hv reviewed fails closed on a new one, where a list of denied MSRs would leave it open until someone listed
  it. Linux tolerates the #GP: its MSR accesses recover from faults.
- **Fail-stop on a root failure** (owner decision, 2026-12-02). The root is the platform: its triple fault resets
  the platform, as a shutdown does on bare metal, rather than only the root's state. And a correct root never
  touches hv's memory, so a root that does has a bug or is compromised: hv stops it, rather than inject #GP or a
  machine check, or emulate the access as if nothing were there.
- **Hidden IOMMU functions on AMD** (virt-arch, 2026-12-05). They're hidden rather than read-only: a visible function
  would take the writes of the root's PCI enumeration, which hv would then have to emulate, and a nested page fault
  saves no next RIP (APM Vol. 2 §15.7.1), so emulating a write to ECAM means decoding its instruction. ECAM maps a
  read-only page of all ones rather than trapping. Trapping would need that decoder, which is on `main`, and the glue
  that routes the root's faults to an emulation, which comes with hv-ctl's virtual PCI device. Dropping the IOMMU's
  bus from the root's MCFG would cost the root the extended configuration space of that bus's root ports (AER, ACS).
  CONFIG_ADDRESS is one value for all root vCPUs, as on the chipset, under the lock that orders hv's CF8 and CFC
  accesses.

## Open points

- The `IA32_FEATURE_CONTROL` and TXT cases at boot, such as a CPU whose firmware locked VMX off (`vmx-enable`).
- hv-managed early microcode (not scheduled).

Related: [boot](boot.md), [memory](memory.md), [partitions and the world switch](partitions-and-world-switch.md).
