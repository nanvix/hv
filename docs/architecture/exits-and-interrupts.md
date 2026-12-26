# Exits and interrupts

Plan: §4.6, with details from the `guest-pt-walker`, `openvmm-virt-hv`, and `vlapic-hv` entries in §9.4.

hv handles the exits it can resolve from its own state and the VMM's policies. Everything that involves a
device goes to the child's VMM through the per-VP **run page**.

## Exit routing

```mermaid
flowchart TD
    X["VM exit from a child VP"] --> K{"Exit reason"}
    K -- "CPUID, XSETBV, CR access, policy-bound MSR" --> H["hv emulates it from the VMM's policies"]
    K -- "VMX instruction, MONITOR or MWAIT,<br/>or a VMCALL that the TLFS refuses while hv keeps<br/>the partition's hypercall page" --> UD["hv injects an invalid-opcode fault"]
    K -- "alignment check or debug exception" --> RF["hv reflects the exception into the child"]
    K -- "preemption timer, a window hv opened" --> W["hv's timer and event delivery"]
    K -- "external interrupt" --> RT["return to the root, with the interrupt still pending"]
    K -- "NMI" --> NM["hv serves the cross-CPU requests that its kicks carry; an NMI that none<br/>explains becomes a virtual NMI pending for the root"]
    NM --> OW{"Does hv owe the root an NMI,<br/>an INIT or a SIPI, or does<br/>another VP's flush wait?"}
    OW -- "yes" --> RN["return to the root"]
    OW -- "no" --> RES
    K -- "port I/O, MMIO to an unmapped GPA, an access that<br/>a page's rights deny, an MSR that neither the policy<br/>nor a stage B vLAPIC covers, any other VMCALL, HLT,<br/>a window the VMM asked for" --> FW["exit message in the run page"]
    K -- "triple fault" --> TF["reported to the VMM"]
    K -- "EPT misconfiguration, or a nested page fault on<br/>a reserved bit that hv's own NPT sets" --> RS["platform reset: hv's own tables are wrong,<br/>which the proofs rule out"]
    H --> RES["re-enter the child, or return to the root<br/>after 64 exits in a row that hv handled,<br/>or at a second kick's in a row"]
    UD --> RES
    RF --> IV{"Did its exit interrupt<br/>another event's delivery?"}
    IV -- "yes, a double fault's:<br/>a triple fault" --> TF
    IV -- "yes, another event's" --> RP["return to the root, with the combined event<br/>pending for the next dispatch"]
    IV -- "no" --> RES
    W --> RES
    FW --> VMM["return to the root; the VMM handles it, then dispatches again"]
    TF --> VMM
```

The backend decodes each exit from the processor's raw exit information into one of hv's own exit kinds, the same for
every backend; an exit that hv never enables keeps the backend's raw reason, and stops the VP like a triple fault
([virtualization interface](virtualization-interface.md#exits-and-routing)). The root's unsupported exit resets the
platform, and hv first logs what the backend knows of it: under VMX, the processor keeps the raw fields of the exit
with which its last entry ended unsupported (the exit reason and qualification, the instruction length and
information, the interruption and IDT-vectoring information with their error codes, and the guest-linear and
guest-physical addresses), with why: the decoder reported it, it's a CR access that the block's controls say doesn't
exit or a CR0 access outside CPL 0, or the entry put back the state from before it, which leaves no trace of the exit
in the block. Under SVM, the run hands hv's wiring its record of the exit
([refusal](svm-events-and-paging.md#instruction-lengths-and-operands-without-next-rip)). The exit counters count
exits by their VMX basic exit reason ([crash diagnostics](crash-diagnostics.md#counters)).

**Handled inside hv:**
- CPUID, from the CPUID policy that the VMM pushes for each VP;
- XSETBV, CR accesses, and policy-bound MSRs, among them the synthetic MSRs of the enlightenments' fast paths that
  the VMM opted the partition into ([enlightenments](enlightenments.md#the-opt-in));
- external interrupts, the VMX preemption timer where the CPU offers it, and the interrupt and NMI windows that hv
  opens for its own injections;
- VMX instructions, by injecting #UD, since partitions get no nested virtualization;
- a VMCALL that the TLFS refuses, outside protected mode, above CPL 0, or while the hypercall page is disabled, by
  injecting #UD, for a partition whose hypercall page hv keeps;
- MONITOR and MWAIT, whose exits hv forces on for every child (hv-virt's `Intercepts::child_safe`), by injecting
  #UD, since the child's CPUID hides them: so no child takes its CPU out of C0 itself, which on AMD's Family 17h and
  Hygon's Family 18h processors would let the SMT sibling use the return predictions that it left (CVE-2022-27672);
- ENCLS, SGX's privileged instruction, by injecting #UD, since the child's CPUID hides SGX, wherever the processor lets
  hv intercept it (VMX's "enable ENCLS exiting"). A processor without SGX raises #UD itself;
- #AC and #DB, which hv always intercepts and reflects back into the child. If the exception's exit interrupted
  another event's delivery, hv combines the two as the processor would, so an exception during a double fault's
  delivery is a triple fault, which goes to the VMM. A child can make delivering one of them raise it again, and
  without the intercept that loop never exits, so the CPU hangs (CVE-2015-5307, CVE-2015-8104); KVM intercepts
  both for the same reason. With it, every delivery exits to hv, and hv returns the CPU to the root after
  reflecting an exception whose exit interrupted a delivery, so the loop can't keep the CPU in hv either
  ([world switch](partitions-and-world-switch.md#ending-a-dispatch));
- triple faults, by reporting them to the VMM. A child's triple fault stays isolated to that child;
- RDPMC, by injecting #GP, since the PMU stays hidden from children;
- EPT misconfigurations, by resetting the platform: one would mean that hv's own tables are wrong, which the proofs
  rule out. SVM has no exit of their own for them: a nested page fault then has RSV set, which an address that the
  processor refuses may cause too, such as one past the nested walk's reach. So hv walks its tables for the address
  (hv-paging's verified `npt::fault`). It resets the platform only if an entry on the walk sets a reserved bit, and
  otherwise the VMM gets the fault, as one on an unmapped GPA: a child can't stop hv with an address;
- machine checks: one during an entry into the root reaches the root as #MC, as on bare metal, while a child's
  machine check, or one during an entry into the child, stops hv through the fatal path
  ([crash diagnostics](crash-diagnostics.md#machine-checks)).

hv applies the VMM's CPUID and MSR policy only within the allowlist of features it can switch
([world switch](partitions-and-world-switch.md#state-switch-obligations)).

**Forwarded to the VMM**, as an exit message in the run page. Exit messages use the TLFS layout, Hyper-V's
intercept messages, so `virt_hv` decodes them as OpenVMM's MSHV backend does. The ABI lists the message types that
hv produces, the fields that it fills, and what the VMM completes before it dispatches the VP again, such as the
registers that an emulated instruction changes and RIP ([ABI](../abi.md#exit-messages)):
- port I/O;
- MMIO to unmapped GPAs, with a register snapshot, and up to 15 instruction bytes once the glue fetches them (none
  yet, [below](#the-mmio-emulation-path)). In stage A, the APIC page stays unmapped, so APIC accesses arrive this way;
- an access that a mapped page's rights deny, such as a write to a page that the VMM protected, with the same
  details as MMIO;
- MSRs that neither the partition's MSR policy nor, in stage B, its vLAPIC covers, including every Hyper-V synthetic
  MSR but those of the fast paths that the partition opted into, and in stage A `IA32_APIC_BASE` and the x2APIC MSRs;
- VMCALL: Hyper-V hypercalls, which OpenVMM's `hv1` emulator handles, but those that hv refuses itself;
- HLT, which hv completes before it exits, so the VMM only has to wait for the VP's next event. In stage B, a halted
  VP sleeps in `hvdrv` instead, and the VMM never sees it ([vLAPIC](vlapic.md#halts-and-wakes));
- an interrupt or NMI window that the VMM asked for, once the VP can take the event.

## The MMIO emulation path

hv fetches the faulting instruction itself, through a **verified guest page-table walker**. The walker covers real
mode and protected mode without paging, 32-bit paging with 4-KByte and 4-MByte pages, PAE paging, and 4- and 5-level
paging. It checks the access rights of the access that it translates: U/S, R/W with CR0.WP, execute-disable, SMEP,
SMAP, and, for data accesses in 4- and 5-level paging, protection keys. PAE walks start from the PDPTE registers that
the VM exit saved, not from the PDPT in memory. Every read of a paging-structure entry or an instruction byte goes
through the child's EPT, and the walker never writes the child's memory. hv reads each word of the child's memory at
most once per call and answers later reads of it from that first read, so the walks of one call see one memory,
however the child's other VPs change theirs meanwhile. The fetch applies the child's code segment,
then translates each 4-KByte page once, as an instruction fetch at the child's CPL. It stops at the first byte that
the child couldn't fetch. The VMM decodes and emulates the instruction.

The exit glue doesn't call the fetch yet. Today's IO and memory messages carry no instruction bytes (the count is 0),
and the VMM fetches the instruction at RIP itself, as it does when a fetch stops early
([ABI](../abi.md#exit-messages)).

```mermaid
sequenceDiagram
    autonumber
    participant C as Child VP
    participant H as hv
    participant W as Guest page-table walker
    participant V as VMM, through hvdrv
    C->>H: EPT violation on an unmapped GPA
    H->>W: fetch the instruction at RIP
    Note over W: walk the child's page tables in its current mode,<br/>each access through the child's EPT
    W-->>H: up to 15 instruction bytes
    H-->>V: exit message: GPA and GVA, instruction bytes, register snapshot
    Note over V: x86emu decodes and emulates the instruction,<br/>a device model performs the access
    opt the instruction has another memory operand
        Note over V: walk the child's page tables in user mode,<br/>through the pinned mappings
    end
    V->>H: DispatchVp, with the instruction's register updates
    H->>C: VM entry after the instruction
```

The same walker serves the `TranslateGva` hypercall. The VMM doesn't need that call to emulate: like OpenVMM's MSHV
and WHP backends, it walks the child's page tables itself, starting from the GVA and GPA in the exit message. So
`TranslateGva` serves the debugger, and differential tests of hv's walker against the VMM's.

## Event injection

Each entry into a guest injects at most one event, which a verified planner picks for the root and the children
alike ([virtualization interface](virtualization-interface.md#events-and-windows)):

```mermaid
flowchart TD
    S["Entering a guest"] --> I{"Does an exception that hv reflects,<br/>or a delivery that the last exit cut short,<br/>wait? Combined as the CPU would"}
    I -- "yes" --> R{"Can the guest take it?"}
    R -- "yes" --> IN1["inject that event"]
    R -- "no" --> W1["hold it back, and open<br/>only its window"]
    I -- "no" --> D{"Does the entry deliver<br/>a debug exception first?"}
    D -- "yes" --> NO
    D -- "no" --> N{"Does an NMI wait that<br/>the guest can take?"}
    N -- "yes" --> IN2["inject the NMI"]
    N -- "no" --> X{"Does an interrupt wait that<br/>the guest can take?"}
    X -- "yes" --> IN3["inject the interrupt"]
    X -- "no" --> NO["inject nothing"]
    IN1 --> W2["open a window for each<br/>event that still waits"]
    IN2 --> W2
    IN3 --> W2
    NO --> W2
```

- **What the guest can take:** an interrupt needs RFLAGS.IF and no STI or MOV SS shadow, and an NMI needs no NMI
  blocking and no shadow; an exception always goes. VM entry rejects an injection that the guest couldn't take, so
  hv never makes one (T8). An exit that cuts an NMI's delivery short leaves NMI blocking clear, since the handler
  hasn't started, so hv can deliver the NMI again.
- **An exception that hv reflects, or a delivery that an exit cut short, goes first,** combined into one event as the
  CPU combines them, a double fault for example. An exception always goes; while hv holds back an interrupt or NMI
  whose delivery an exit cut short, it opens only that event's window: no other event can go first, so any other
  window would only bring the guest back to the same plan.
- **An event that goes first displaces the one that hv took.** When an exception that hv reflects or raises, or a
  delivery that an exit cut short, takes the place of an NMI or an external interrupt that hv had taken for the VP,
  before the guest ran any of its handler, hv gives that event back to its source: the root's to the events that hv
  owes the root, and a child's to the VP's pending events, as its VMM's in stage A, and to its vLAPIC in stage B,
  where an NMI pends again and an interrupt's vector leaves the ISR for the IRR, but for the PIC's vector, which goes
  back to the run page unless the VMM left another vector there ([vLAPIC](vlapic.md#running-a-stage-b-vp)). A
  displaced exception or software event is dropped instead, since its instruction runs again. In hv-spec's model, the
  give-back is a step of its own, before the exit's.
- **A pending debug exception goes before fresh events.** A single step, or a breakpoint that DR7 enables, that the
  guest's last instruction raised is a trap that the processor takes before NMIs and interrupts (Intel SDM Vol. 3A,
  Table 7-2), such as the single-step trap that hv leaves when it completes an instruction under RFLAGS.TF. While one
  is pending, hv injects no NMI or interrupt, and opens the window of each one that waits: the entry delivers the trap
  (VMX: the pending debug exceptions; SVM: hv-svm injects it), a debug trap goes ahead of an NMI window's exit, and
  its delivery through an interrupt gate clears RFLAGS.IF, so each event goes in after the trap, as on the processor.
  - A delivery that an exit cut short never waits for it, and nothing assumes that a delivery to redo means no single
    step: VM entry treats the pending debug exception as for any vectoring entry, keeping it only after a software
    interrupt or exception under blocking by MOV SS, and otherwise losing it (SDM Vol. 3C §29.7.3).
  - The exception that the VMM asks for (pending event 0) goes first as well, and the pending debug exception is then
    lost, by VMX's rule for a vectoring entry. That's hv's choice: no window brings the guest back right after an
    exception's delivery, so holding the VMM's exception for the trap would delay it until some later exit, and a VMM
    that wants the trap first injects the #DB as pending event 0 itself.
- **Whose window:** a window that hv opened for an event of its own brings the guest back to hv, which injects the
  event and enters again. In stage A, a child's interrupts and NMIs belong to its VMM, and a window that the VMM
  asked for returns to the VMM with an interruption-deliverable message ([below](#child-interrupts-stage-a)).

## Child interrupts, stage A

At first, child interrupts are emulated by the VMM: OpenVMM's user-mode LAPIC, plus its IOAPIC, PIC, PIT, and RTC.
hv injects the interrupts and NMIs that the VMM selects at dispatch time, and re-checks them at VM entry. When the VMM
asks for an interrupt or NMI window, hv exits to it once the VP can take the event.
- hv holds an event that the VP can't take yet, and re-checks the VP's CR8 for it as well: a fixed interrupt waits
  while CR8 is at or above its class, which the guest may have raised since the VMM selected it. hv opens no window
  for such an interrupt, since the window opens whatever CR8 is: the guest's writes of CR8 all exit to hv, which
  decides again after each. CR8 blocks by class, so whatever waits behind an interrupt that it holds back is held
  back too, and the VMM still gets the windows that it asked for.
- The VMM reads and writes what hv holds for a VP in two registers, with a bit per vector
  ([ABI](../abi.md#registers)). So it can drop those events at an INIT or a restore, and save them.
- Device threads assert interrupts into the user-mode APIC, then kick the target VP.
- HLT exits go to the VMM, which waits on its APIC timers and events. hv forces HLT exiting for children on every
  platform, so each halt of an idle child is a round trip to the VMM, and its wake-up costs the VMM's scan and kick.
- The user-mode APIC has no TSC-deadline mode, so `virt_hv` hides that feature in the child's CPUID.
- Guest memory is accessed through OpenVMM's guest-memory layer over the pinned mappings, and GVAs are translated in
  user mode, by a walk of the child's page tables.
- [docs/openvmm-integration.md](../openvmm-integration.md) pins these contracts down for ABI v0.

```mermaid
sequenceDiagram
    participant DT as Device thread
    participant AP as User-mode LAPIC
    participant VT as VP thread
    participant H as hv
    participant C as Child VP
    DT->>AP: assert an interrupt
    AP->>VT: kick the VP (run cancellation)
    VT->>AP: take the highest-priority pending vector
    VT->>H: DispatchVp, with the event to inject
    alt the child can take it now
        H->>C: VM entry with the event injected
    else the child blocks interrupts
        H->>C: VM entry with an interrupt window requested
        C->>H: interrupt-window exit
        H->>C: VM entry with the event injected
    end
```

## Run cancellation

A VMM thread stops a VP's run call with the `immediate_exit` flag in the run page plus a signal (and so an IPI) to
the VP thread. If the child is running, the IPI's physical interrupt forces it to exit, and the run call returns
`EINTR`. Only `hvdrv` reads the flag, so hv needs no kick hypercall.

```mermaid
sequenceDiagram
    participant O as Another VMM thread
    participant RP as Run page
    participant VT as VP thread, in hvdrv
    participant H as hv
    O->>RP: set immediate_exit
    O->>VT: signal, with an IPI if the thread runs on another CPU
    alt the VP thread is about to dispatch
        Note over VT: the run loop sees the flag or the signal,<br/>and doesn't dispatch
    else the child is running
        Note over H: the physical interrupt forces a VM exit,<br/>and hv returns to the root
        Note over VT: interrupts are enabled again,<br/>and the signal is noticed
    end
    VT-->>O: the run call returns EINTR
```

## Child interrupts, stage B

Stage B (`vlapic-hv`, landing in steps) puts a **verified vLAPIC inside hv** on the hot paths, and `virt_hv` picks it by
default where hv offers it ([OpenVMM on hv](openvmm.md#interrupts)). The [vLAPIC](vlapic.md) page covers its state, its
proofs, its contract with the VMM, and how a child moves to it:
- x2APIC mode through MSR exits first, then xAPIC mode, with a verified MOV decoder for the APIC page's accesses,
  then APICv and posted interrupts, or AVIC, where the CPU has them; neither nested VMX under WHPX nor TCG offers
  them, so the verified fallback carries stage B there;
- TSC-deadline timers on `hvdrv`'s hrtimer, at the deadline that hv reports, and later on the VMX preemption timer
  where the CPU offers it;
- IPIs, including INIT and SIPI; priorities, the TPR, and EOIs, of which those of level-triggered vectors reach the
  VMM's IOAPIC;
- halts in `hvdrv`, which wakes a halted VP at its deadline, after the VMM's interrupt, or when another VP's IPI
  sends the sender's DispatchVp back with the VPs to wake. Later the [hv-ctl device](hv-ctl.md), a virtual PCI
  function with MSI-X that hv presents to the root, spares the sender that return.

```mermaid
flowchart LR
    subgraph SA["Stage A"]
        DA["VMM device models"] --> LA["VMM: LAPIC, IOAPIC, PIC, PIT, RTC"]
        LA -- "event, at dispatch" --> HA["hv: injection and windows"]
    end
    subgraph SB["Stage B"]
        DB["VMM device models"] --> LB["VMM: IOAPIC, PIC, PIT, RTC"]
        LB -- "assert interrupt" --> HB["hv: verified vLAPIC"]
        HB -- "halts, and the VPs to wake" --> RB["hvdrv"]
    end
```

**Interrupt isolation (T5):** a VP only receives interrupts from its own partition, its VMM, or its assigned
devices (none until device assignment). In stage A, only the VMM driving a VP can have events injected into it;
in stage B, the vLAPIC delivers IPIs only within a partition, and a VMM's interrupts only to its own partition's VPs.

## Under nested VMX

Under QEMU/WHPX on an Intel development host, nested VMX lacks some VMX features
([nested-probe.md](../nested-probe.md)). The KVM lane's nested VMX, on hosted Intel runners
([CI](../ci.md#the-kvm-lane)), differs in places: it forces no MWAIT or MONITOR exit, for one. hv reads what each
offers, and the exit design works without these features:
- **No VMX preemption timer.** hv doesn't need it to bound how long a child runs: a dispatch ends on any physical
  interrupt, so the root's own LAPIC timer, through external-interrupt exits, gets the CPU back whenever the root
  needs it. Stage B's TSC-deadline timers run on `hvdrv`'s hrtimer there, as on every CPU without the preemption
  timer ([vLAPIC](vlapic.md#the-timer)).
- **HLT, MWAIT, and MONITOR exits are forced on.** hv forces them on for children anyway, so this changes nothing
  for them. hv never enters a VP in the HLT activity state there: WHPX advertises it, but every VM entry
  in it fails ([virtualization interface](virtualization-interface.md#capabilities-and-the-nested-vmx-fallbacks)).
  hv leaves MONITOR and MWAIT out of the CPUID it offers children, and injects #UD if a child executes them anyway,
  as for VMX instructions. The root's side is on the [root partition](root-partition.md#intercepts) page.
- **No APICv or posted interrupts,** so stage B relies on its verified fallback.
- **INITs sent to a CPU that runs a partition are dropped.** hv doesn't need them: INIT and SIPI for the root's
  CPUs are hv's own signals on every platform ([boot](boot.md#ap-start-the-initsipi-state-machine)), and a child's
  INIT and SIPI are APIC work, done by its VMM in stage A and by hv's vLAPIC in stage B.

## Design rationale

- **Devices stay in the VMM**, in the root's user space, so hv has no device emulation (PLAN.md §2.1).
- **hv fetches the instruction bytes** because it already holds the child's paging state and EPT, so a single exit
  carries everything the emulator needs. Decoding and emulation stay out of hv.
- **A fetch that stops early isn't a fault.** If the child couldn't fetch a byte (a not-present or reserved-bit entry,
  denied rights, the segment limit, or memory that its EPT doesn't map readably), hv reports the bytes before it,
  possibly none, and injects nothing. The exit message carries the byte count, and the VMM fetches more itself if it
  needs them. The bytes are a best-effort copy of the instruction that exited: hv walks the child's current paging
  structures, while the hardware may have fetched through cached translations, and another VP or a device can change
  the code or the paging structures after the exit.
- **The walker only reads.** A hardware walk sets accessed and dirty flags, but hv's walks serve the VMM and the
  debugger, and the flags don't change any translation, so the walker sets none. `TranslateGva` rejects the check
  that would set them with `INVALID_PARAMETER`.
- **Stage A first** reuses OpenVMM's APIC emulation and gets children running early. Stage B then moves timers,
  IPIs, and EOIs into hv for latency, with proofs.

## Open points

- Stage B's open points are on the [vLAPIC](vlapic.md#open-points) page.

Related: [partitions and the world switch](partitions-and-world-switch.md), [hypercall interface](hypercall-interface.md),
[root-side software](root-software.md).
