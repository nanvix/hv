# The vLAPIC

Plan: §4.6 ("Child interrupts, stage B"), with details from the `vlapic-hv` entry in §9.4.

hv's **vLAPIC** (`hv-vlapic`) is a verified virtual local APIC for each child VP, kept inside hv. In stage B it
takes over the work that the VMM's user-mode APIC does in stage A: the child's APIC register accesses, its IPIs,
its priorities and EOIs, its timer, and its halts. This page covers how a partition moves to stage B and what its VMM
then sees, the vLAPIC's state and what drives it, how hv runs a stage B VP, what is proven about it, and the choices
it makes where the SDM leaves room.

**Status:** the verified core is on `main`, and so is stage B's integration, designed here. The owner ratified stage
B's ABI on 2026-12-21 and 2026-12-22 ([#2099](https://github.com/nanvix/hv/issues/2099)), and on 2026-12-23 the
register of a VP's latched INIT and SIPI and the timer's other two modes. The rest of the design has only the
orchestrator's provisional approval of 2026-12-06, for the owner's review.

## Stage A and stage B

- **Stage A** (M5, `openvmm-virt-hv`): OpenVMM's user-mode LAPIC emulates every child APIC in the VMM. The
  child's APIC accesses are forwarded exits, and the VMM picks the event that hv injects at each dispatch
  ([exits and interrupts](exits-and-interrupts.md#child-interrupts-stage-a)). hv keeps no APIC state for children.
- **Stage B** (M6, `vlapic-hv`): hv keeps each child VP's APIC. hv handles the child's APIC accesses, its IPIs
  between the partition's VPs, its EOIs, its timers, and its halts itself, without a round trip to the VMM. The VMM
  keeps the IOAPIC, the PIC, and the device models, and asserts their interrupts into the vLAPIC.

**A partition picks its stage when it's created.** hv announces stage B in its discovery leaves (`4000_0002h`,
bit 0; [ABI](../abi.md)), and a VMM that wants it sets the stage B flag of `CreatePartition`. The
partition keeps its stage for its lifetime, and one created without the flag runs stage A as before. `virt_hv`
([OpenVMM on hv](openvmm.md)) picks stage B for each partition that it creates, whenever hv's discovery leaves offer it
([#2052](https://github.com/nanvix/hv/issues/2052)), unless the backend's option, `Hv::set_keep_stage_a`, keeps stage A,
as OpenVMM's `--hypervisor hv:stage=a` asks. In stage B, hv keeps the whole APIC, as the Microsoft hypervisor does for
OpenVMM's MSHV backend. OpenVMM's other way to share an APIC, its user-mode APIC with the pending and in-service vectors
offloaded to the hypervisor, isn't used.

## The contract with the VMM

```mermaid
flowchart LR
    subgraph VMM["VMM"]
        IO["IOAPIC and MSIs"]
        SY["hv1: SINTs and<br/>synthetic timers"]
        PIC["PIC"]
    end
    subgraph HV["hv"]
        LA["The VPs' vLAPICs"]
        IJ["Injection"]
    end
    IO -- "destination-based assert" --> LA
    SY -- "AssertInterrupt, for one VP" --> LA
    PIC -- "interrupt window, then the<br/>PIC's vector in the run page" --> IJ
    LA --> IJ
    LA -- "EOI of a level-triggered<br/>vector: X64_APIC_EOI" --> IO
```

**Interrupts from the VMM:**
- **`AssertInterrupt` names one VP.** In stage B its fixed interrupt goes into the VP's vLAPIC, edge-triggered, and
  its NMI becomes the VP's pending NMI. In setup both go to the claimed record's APIC side, never to the stage A
  slot words. A globally or software-disabled vLAPIC drops a fixed vector; an NMI still pends. A drop is a
  successful call, just like acceptance: the receipt is part of the proof, not a wire output. The setup view's
  pending events are the side's, and finalization moves that same side into the slot. The finalized slot's
  addressed-receipt operation marks the resulting pending events under the same APIC lock as the delivery.
  An addressed NMI adds the VMM event even off the APIC bus; it neither changes the VP's activity nor uses
  the stage A event words. Even a fixed drop refreshes the mark; an absent side returns no receipt and
  leaves the mark alone. Only after an accepted delivery releases the lock does the slot read the
  runner to kick, so a dispatch that missed the delivery during entry can be interrupted. The
  finalized call uses that hold's receiver and receipt, refreshes the cached deadline and CR8 on
  acceptance or drop, and kicks only a remote runner. It does not claim the VP's record or change
  a parked VP's shutdown state. hv1's SINTs and synthetic timers use the call without auto-EOI,
  as in stage A.
- **A destination-based call** serves the IOAPIC's routes and MSIs. It takes the input of the TLFS's
  `HvCallAssertVirtualInterrupt`:
  - the type: fixed, lowest priority, NMI, or one VP's LINT0 or LINT1;
  - level- or edge-triggered;
  - physical or logical destination, and the destination APIC ID;
  - the vector.

  hv resolves the destination among the partition's VPs as an IPI's destination names a local APIC, but against
  each VP's vLAPIC in that vLAPIC's own mode, where a guest's IPI is matched in its sender's mode, and never against
  a globally disabled one, which takes no interrupt messages. A LINT pulse goes instead to each VP whose APIC ID is
  the destination, whatever its vLAPIC's mode, since the pins work without the APIC: the pin's LVT entry delivers
  it, or, at a globally disabled vLAPIC, the pin is the VP's INTR input (LINT0) or NMI input (LINT1). Each VP that
  receives a fixed or lowest-priority interrupt takes it into its vLAPIC, with the TMR bit set for a
  level-triggered one. The call's output names the halted VPs that took the interrupt, a pulse's INIT included, so
  that `hvdrv` wakes their threads ([below](#halts-and-wakes)) and each one's next dispatch takes what it got. It
  never names a VP that already waits for a SIPI, unlike an IPI's wake set: nothing that this call delivers starts
  such a VP, so waking it would only cost a dispatch that returns **halted** again. Nor does it name a VP that shut
  down, which hv never leaves halted ([below](#halts-and-wakes)). A destination that names no VP drops the
  interrupt, and hv counts it. Any other type, or a vector below 16 for a fixed or lowest-priority interrupt, fails
  the call with `INVALID_PARAMETER`; an NMI or a LINT pulse ignores the vector. Only the partition's own VMM can make
  the call: `hvdrv` makes it only for a partition that the caller created, as for every call.

  In setup the VP port owns the APIC sides. Its destination-based request checks the full vector for
  fixed and lowest-priority interrupts before narrowing it and rejects logical LINT pulses before delivery.
  The partition table checks the child's phase before calling the setup port. It returns the port's wake
  bitmap and uses the port's receipts for the single-state call; it neither reapplies the receipts nor
  counts an empty destination a second time. A finalized child is left untouched for the ordered scan,
  not rejected as an invalid setup request.
  The port matches fixed interrupts, NMIs, and physical LINT pulses
  against the claimed records in the incoming partition state. A matched NMI pends even with the SVR
  disabled. A matched fixed interrupt keeps its trigger mode on acceptance; a disabled receiver drops it
  without making the destination empty. Each pin match uses its own LVT or off-bus pin behavior. An INIT
  latches on that record and survives finalization; it does not change the VP's activity at the pulse.
  Only halted VPs that accepted the interrupt need waking, even on a repeat. No setup VP has a runner to
  kick. After finalization, the table lock keeps membership
  fixed, not the state of running VPs. hv visits those VPs in ascending index, taking only one APIC lock at a
  time. It matches the destination, applies the receipt and records a wake for a halted receiver that didn't
  drop it, all in that hold. Lowest priority stops in the first matching software-enabled VP's hold. If there
  was none, the first disabled match is the receiver: its legal vector was dropped in its original hold, so hv
  need not revisit it. Only a scan with no match counts as an empty destination. This rule is for the VMM's
  destination-based call, not a change to guest IPIs or the VP-addressed `AssertInterrupt`. In the
  [T7 model](../theorem-coverage.md#t7-hypercall-correctness), the return reports the visits' wake set;
  it neither resamples the VPs nor applies their receipts again. In both phases, only the 32 bytes of
  the delivery's wake bitmap go on the output page. The receipt data and empty-destination flag are
  not part of that output.

  During setup no VP can change its APIC between selection and delivery. For lowest priority the port picks
  the first software-enabled match by VP index, or the first match if all are disabled, then delivers once
  on that record. A disabled fallback drops the vector without incrementing the empty-destination counter.

  For finalized children, the VP port delivers fixed interrupts, lowest-priority interrupts, NMIs, and
  LINT pulses to the slot-owned APIC sides of its own VPs of the child. It visits them in ascending index
  and holds each one once in its slot (`Slot::assert_at`), with its mark and seal of the side. So the
  holds are exactly the child's VPs, not every slot that holds a side, and the hold of a VP that the port
  parked shut shows that its side kept the port's mark. A VP whose slot holds no side contradicts the
  port, which stops hv.
  A bus NMI needs a destination match, even though a VP-addressed NMI does not. Every match takes the NMI,
  even with the SVR disabled. For NMI and fixed delivery, the receiver's hold supplies the model receipt:
  vector 2 for a taken NMI, the post-delivery APIC for a taken fixed vector, and a dropped receipt for a
  named fixed drop. A miss supplies no receipt. The run-page PIC event stays separate even when its vector
  also enters the IRR. Lowest priority stops on acceptance, not on a wake: an active receiver wins too.
  Only the selected VP supplies a model receipt. A disabled match that is passed over leaves its side
  unchanged and supplies no receipt; if every match is disabled, the first supplies a dropped receipt.
  Both the selection and the empty-destination flag use the APICs observed in the visited prefix.
  A LINT scan uses the actual pin result, including a named drop that leaves delivery to the PIC.
  The receiver's modeled step keeps the run page's PIC event separate: even if its vector equals a
  fixed LINT vector or an error vector, the pulse neither consumes it nor attributes it to the vLAPIC.
  The scan visits a parked-shut VP like any other: the receipt reads only its APIC, and its step keeps
  its own activity, a shutdown, which only its record holds. Its APIC side is never halted then
  ([below](#halts-and-wakes)), so its wake bit is clear, as the model's wake set leaves it out.
  A receiver that took the interrupt and runs on another CPU than the caller's gets a kick after its
  hold, through the VP-runner adapter (`Blocks::kick_runner`), as for the VP-addressed call.
  For all four kinds, the scan returns the wake bitmap and whether no destination matched. In that case it increments
  the child's `Stats` counter once, after the last hold. The counter starts at zero when the partition ID is
  allocated to a new child. The finalized VP port validates the full request before touching a receiver,
  then returns the scan's outcome and its holds, by VP index and in order, without rereading the VPs or
  counting another miss. Its empty-destination result depends only on the APICs observed in the visited
  prefix, not on their activity or wake bits. A named drop is still a match, even when lowest priority
  passes it over. The port's contract states the scan in hv-spec's terms (`ports::interrupt::finalized`):
  a run of the finalized call over the child's VPs (`Request::run`), each of whose holds found the VP that
  its view settles to once other CPUs ran, with the run's wake set and empty destination as the outcome.
  hv-spec's receiver of a lowest-priority call is the VP that the scan stopped at, or, if none took the
  interrupt, the first one that it named, whose hold dropped it. Each hold, a miss included, refreshes its
  VP's view, mark, cached deadline and CR8 from the side that it left, as the VP-addressed call does, so the
  view shows the VP that the call's step left there once other CPUs ran (`finalized::refreshed`): a VP that a
  triple fault shut down keeps the events that the call gave it, as hv-spec's `env::runs_settle` from the
  call's end needs. The scan changes nothing else, and the lock holder holds no VP during it. The table
  runs the scan before releasing its membership hold, and its `0303h` method returns the scan's result as
  the call's: success, with the wake set on the output page (`Partitions::virtual_interrupt_call`). The
  port's contract also gives each hold's position in the scan's order, from which the table proves T7's
  steps for the call (`partition::vp::interrupt::walk`): the scan is hv-spec's execution of the call, with one
  `InterruptVisit` per hold, in the scan's order, at the VP as its hold found it once other CPUs ran, then the
  root's return. Other CPUs' runs then take that return to the state that the table holds after the call,
  with the refreshed views. The dispatcher returns the holds with the call, and hv-hypercall's `lemma_t7`
  makes them T7's sequence.
- **The PIC stays the VMM's,** with its INTR line. When its PIC raises an interrupt, the VMM kicks the VP's thread, as
  it does for every event of its own, as in stage A, and that thread asks for the run page's interrupt window before
  its next dispatch. In stage B the window opens once the VP can take an external interrupt and its vLAPIC accepts
  the PIC's: LINT0's LVT entry unmasked in ExtINT mode, or the APIC globally disabled, as KVM decides for a PIC in
  user space. A halted VP whose window can open gets the window's exit rather than **halted**
  ([below](#halts-and-wakes)). The VMM then acknowledges its PIC, and injects the vector through the run page as an
  external interrupt that bypasses the vLAPIC's IRR and ISR, so it sets no ISR bit, and the guest's EOI goes to the
  PIC. hv injects that vector only while the vLAPIC accepts the PIC's interrupts, which the guest can change in
  between: otherwise the vector stays in the run page, untaken, as KVM leaves it in the PIC. The run page holds one
  vector, so a VP has one PIC interrupt pending at most, and the model keeps it so: an injection that an exit
  displaces gives the vector back to the run page only where that holds none or the same one. Linux masks LINT0 on
  its APs, and on its BSP once the IOAPIC takes over.
- **A LINT pulse from the VMM** reaches the pin's LVT entry. A fixed or NMI entry delivers it as on hardware, a fixed
  LINT1 entry always edge-triggered ([below](#choices-where-the-sdm-leaves-room)), an INIT entry latches an INIT as an
  IPI's does, and an ExtINT entry leaves the delivery to the window; an SMI entry, since children have no SMM, and a
  reserved delivery mode deliver nothing. At a globally disabled vLAPIC, LINT1 is the VP's NMI input, and LINT0 its
  INTR input, which leaves the delivery to the window too. Wake eligibility follows the receipt, not a change
  in an IRR bit: a fixed LVT vector that already pends is still received, as is an illegal LVT vector that the
  vLAPIC records as an error. A masked pulse or one left to the PIC is not a wake. For a finalized receiver,
  the pin path checks the full `InitialApicId` and pulses the pin in the same APIC hold. A miss and a named
  drop leave the receiver's history unchanged; a taken pulse records its activity even if the event already
  pends.

**EOIs to the VMM.** The vLAPIC broadcasts every EOI of a level-triggered vector, since it doesn't suppress EOI
broadcasts. hv completes the guest's EOI write, then ends the dispatch with the TLFS's `X64_APIC_EOI` message, naming
the VP and the vector. The VMM's IOAPIC takes it as OpenVMM's MSHV backend does. Edge-triggered EOIs stay in hv.
`child-events` tests this under OpenVMM, with EOIs through the MSR and through the xAPIC page (#2805).

**CPUID.** A stage B VP's table reports:
- **TSC-deadline mode** (CPUID.01H:ECX[24]). It's the vLAPIC's own, so it's offered on every host, AMD hosts that lack
  it natively included, but only to a stage B partition: `SetVpCpuid` refuses it in stage A. The vLAPIC's one-shot and
  periodic modes need no bit of CPUID ([the timer](#the-timer)). Linux uses TSC-deadline mode whenever CPUID reports it,
  except that on some Intel processors, from Haswell to Kaby Lake, it gives the mode up for the other two if the
  microcode is too old, and OpenVMM tells a guest revision 0. The hypervisor bit spares the timer that check, but
  OpenVMM sets it only with `--hv` ([#2803](https://github.com/nanvix/hv/issues/2803)).
- **x2APIC,** as in stage A, but **no extended APIC space** on AMD hosts (CPUID.8000_0001H:ECX[3] clear). The vLAPIC
  is an Intel-style local APIC on every host, as KVM's is, so AMD's extended registers (840H to 857H) raise #GP,
  like every unlisted x2APIC MSR.
- **No synthetic APIC MSRs or lazy EOI.** With `--hv`, the VMM recommends neither until hv's APIC fast path takes
  them ([enlightenments](enlightenments.md#the-apics-synthetic-msrs-and-the-vp-assist-page)). Otherwise a guest would
  write the synthetic EOI MSR, which only the VMM's APIC served.

**A VP's APIC in its state.** The VMM saves and restores a VP whole, as in stage A:
- **The APIC state type.** `GetVpState` and `SetVpState` take it in the TLFS's interrupt-controller layout, the
  Microsoft hypervisor's, so `virt_hv` reuses its MSHV backend's conversion, but for one field. It holds:
  - the IDs, the version, the LDR, the DFR, the spurious-interrupt vector register, the ISR, TMR, and IRR, the
    ESR, the ICR, and the LVT entries;
  - the errors detected since the last ESR write, in its error-status field, apart from the ESR. OpenVMM's saved
    state has no room for them, and the MSHV conversion fills the field from the ESR on a restore, which would latch
    again errors that the guest has already read. So `virt_hv` restores 0 there: a save and restore loses only the
    errors that no ESR write has latched yet, as OpenVMM's MSHV backend loses them;
  - a pending NMI, as IRR bit 2. That's the Microsoft hypervisor's convention, and the bit is free, since vectors
    below 16 never pend.

  The timer's initial count, current count, and divide configuration are as a guest's reads of them would find them at
  the call, so the current count is what a running count has left. `SetVpState` starts the count again with that much to
  go, so it stands still from a save to the restore, and an interrupt that was due comes one count after it. Before
  finalization, `GetVpState` reads the APIC registers and the pending NMI from the claimed VP record. `SetVpState`
  restores that same side only if both the APIC state and the register page are valid. Finalization moves the restored
  side to the slot; subsequent reads and restores use its lock.
- **The TLFS register names:**
  - `ApicBase`: IA32_APIC_BASE;
  - `InitialApicId`: the VP's APIC ID, set during setup and unique within the partition; the VP index by default;
  - `TscDeadline`;
  - `InternalActivityState`: halted, or waiting for a SIPI.

  A stage A partition keeps v0's rules: the first two names are unknown there, and the last two read as zero.
- **A name of hv's own for the latched INIT and SIPI** ([below](#init-and-sipi)), `LATCHED_INIT_SIPI`, which nothing
  else shows. A VMM restores it last, as OpenVMM's `virt_hv` does (nanvix/openvmm#214), since a write of the activity
  state or of the APIC state clears it.
- **The TPR's class is CR8.** A save and restore keeps the class, but not the TPR's sub-class, as with the Microsoft
  hypervisor's state. Only the class decides dispatch. The register page's CR8 (word 47) and an exit message's show
  the class too: hv reads it from the TPR whenever it rewrites the page, so a `DispatchVp` that returns, with or
  without entering the VP, shows the guest's and the VMM's latest writes of CR8 and the TPR, as a processor would
  report the guest's CR8. The VP's record keeps a copy of the class only for that, which no entry loads.

## State, inputs, and outputs

Each VP's vLAPIC holds the registers of a local APIC: the x2APIC and xAPIC IDs, the version, the IRR, ISR, and
TMR, the TPR, the spurious-interrupt vector register with its software enable, the error status and the errors
detected since its last write, the LDR, the DFR, the ICR, and the local vector table. It also holds the mode that
IA32_APIC_BASE selects (disabled, xAPIC, or x2APIC), the timer's TSC deadline, and the count of the timer's other two
modes, with the rate of its clock ([the timer](#the-timer)).

```mermaid
flowchart LR
    subgraph CH["One child partition"]
        VA["VP A"]
        VB["VP B"]
    end
    subgraph HV["hv"]
        EX["Exit handling"]
        LA["VP A's vLAPIC"]
        RS["IPI resolution, among<br/>the partition's VPs only"]
        LB["VP B's vLAPIC"]
        IJ["Event injection<br/>at VM entry"]
    end
    VMM["VMM: IOAPIC, PIC,<br/>device models"]
    DRV["hvdrv"]
    VA -- "APIC register access,<br/>ICR write, timer" --> EX --> LA
    LA -- "IPI" --> RS --> LB
    VMM -- "AssertInterrupt, and<br/>LINT0 and LINT1" --> LB
    LB -- "highest pending vector<br/>above the processor priority" --> IJ --> VB
    LA -- "EOI broadcast of a<br/>level-triggered vector" --> VMM
    LB -. "wake-up of a halted VP:<br/>the sender's return, later hv-ctl" .-> DRV
```

**Inputs:**
- the child's accesses: RDMSR and WRMSR of the x2APIC MSRs, accesses to the xAPIC page, IA32_APIC_BASE, CR8,
  and IA32_TSC_DEADLINE;
- interrupt messages that the VMM asserts for its device models, from its IOAPIC and MSIs: fixed interrupts and
  NMIs;
- signals that the VMM raises at the local interrupt pins, which the pins' LVT entries deliver, such as an NMI
  source at LINT1. The VMM's PIC reaches a VP whose LINT0 entry lets it through, as an external interrupt whose
  vector the PIC gives ([above](#the-contract-with-the-vmm));
- IPIs from the partition's other VPs, including INIT and SIPI;
- the passage of time, against the TSC deadline.

**Outputs:**
- the next event for the VP: a maskable interrupt, which is either the highest pending vector whose priority class
  is above the processor priority or an external interrupt whose vector the VMM's PIC supplies; or an NMI, an INIT,
  or a SIPI;
- IPIs to the partition's VPs, which hv wakes or kicks;
- #GP for the x2APIC MSR accesses that the architecture faults;
- EOI broadcasts of level-triggered vectors, which the VMM's IOAPIC takes;
- wake-ups of halted VPs, which reach `hvdrv` through the sending VP's return to the root, and later through the
  [hv-ctl device](hv-ctl.md).

The vLAPIC also raises interrupts of its own: the timer's, and the error interrupt, when it detects an error such as
an IPI with an illegal vector.

## Running a stage B VP

**Exits.** The x2APIC MSRs (800H to BFFH, the range that hv-hwspec's model gives them), IA32_APIC_BASE, and
IA32_TSC_DEADLINE go to the vLAPIC, whatever the partition's MSR policy holds. MOVs to and from CR8 read and set its
TPR's class, and HLT completes in hv. Both backends intercept a child's CR8 both ways, so the vLAPIC's TPR is the only
TPR, and SVM's virtual TPR plays no part. Every child's accesses to the APIC's MSRs exit too, in either stage, since
the children's filter lets none through (hv-vp's `lemma_apic_msrs_exit`). The interface's exits serve them unchanged:
the APIC's MSRs count as covered for a stage B partition. In the exit model, their reads and writes and MOVs to and
from CR8 take `Exit::Apic`, never an ordinary MSR or control-register step. HLT's route also depends on the stage
([virtualization interface](virtualization-interface.md#exits-and-routing)). Every other exit is routed as in stage A,
nested faults included, but hv takes back a nested fault at the VP's APIC page while its vLAPIC is in xAPIC mode,
which the vLAPIC serves ([below](#the-assists-in-order)). Neither backend turns on the
CPU's own APIC virtualization for any guest (hv-virt's `Processor::apic_unvirtualized`), so a stage B child's only
APIC is its vLAPIC.

**Serving an access.** hv serves each of these accesses from the VP's vLAPIC under the VP's vLAPIC lock, a read
under a read hold and a write under a write hold, and acts on it only once it released the lock. It completes the
instruction, with a read's value in EDX:EAX, or in the MOV's register for CR8, or raises #GP(0) where the vLAPIC
faults, as the SDM's local APIC does: an x2APIC MSR outside x2APIC mode, a read-only or reserved register, reserved
bits, a change of IA32_APIC_BASE's mode that the SDM forbids, or CR8 bits 63:4. An EOI that the vLAPIC broadcasts
ends the dispatch once hv completed it ([EOIs to the VMM](#the-contract-with-the-vmm)). An ICR write's IPI goes out
once hv released the lock, by the IPIs' path ([below](#ipis-and-kicks)). A write that changes the timer, or which
vector the vLAPIC lets through, needs nothing more: hv plans the next entry in a hold of its own, which reads the timer
again. Were the VP's vLAPIC missing, which it never is while the VP runs, the run would end **interrupted** with
nothing changed, and the VP would make the access again at its next dispatch.

**Injection.** The dispatch takes the run page's injection before the run: an NMI there becomes the VP's pending NMI,
from its VMM, in the hold of the VP's vLAPIC lock in which hv decides whether a halted VP wakes
([below](#halts-and-wakes)), as `AssertInterrupt`'s does, and the PIC's vector stays in the run page, which hv zeroes
as the dispatch ends only once it injected the vector. Each entry plans from these sources, in this order:
1. a delivery that the last exit cut short, or the exception that the VMM asked for (pending event 0);
2. the VP's pending NMI;
3. the VMM's PIC vector, from the run page, while the vLAPIC accepts the PIC's interrupts (ahead of the vLAPIC's
   vector, as KVM orders them);
4. the vLAPIC's highest pending vector above its processor priority.

A pending debug exception, which the entry delivers first, holds up sources 2 to 4 but not source 1
([exits and interrupts](exits-and-interrupts.md#event-injection)).

Injecting the vLAPIC's vector moves it from the IRR to the ISR. A delivery that an exit cuts short comes back as the
interrupted event, without a second move; one of the PIC's vector stays the PIC's in the VP's record, across
dispatches too. The VMM reads that mark as hv's own register, the PIC origin (`PENDING_INTERRUPTION_ORIGIN`), beside
the pending interruption, and restores it after the pending interruption, so a VP that it saves and restores keeps
its delivery's origin ([ABI](../abi.md#stage-b-hvs-apic-for-children)). The origin reads 1 only while the delivery to
redo is an external interrupt that the record marks the PIC's, and any write of the pending interruption clears it.
A delivery that an exit's handling displaces, before the VP ran any of its handler, because a delivery goes
first, such as an exception that hv reflects or raises, goes back: the vector leaves the ISR for the IRR, an NMI pends
again, and the PIC's vector goes back to the run page, never to the IRR, where it would bypass LINT0's entry and stay
in the ISR, since the guest acknowledges the PIC. The run page holds one vector: should another one wait there, which
only a VMM that injects without waiting for its window leaves, the displaced one is lost
([ABI](../abi.md#stage-b-hvs-apic-for-children)). hv opens the interrupt window for its own vector, even when the PIC's
vector goes ahead of it, and the NMI window for the VP's pending NMI, and keeps both windows' exits: the VP's NMIs are
hv's own events in stage B. The VMM's interrupt window is for its PIC alone: hv opens it while the vLAPIC accepts the
PIC's interrupts and no PIC vector waits in the run page, which hv's own window brings in, and its exit returns to the
VMM even when hv waits for it too, since the PIC goes first. The VMM's NMI window works as in stage A. Before each
entry, hv checks the timer's deadline against the guest's TSC, or the end of its count against the timer's clock, and
expires the timer when it's due.

In hv-spec's model, #2050's, a displaced redo is an `Untake` whose source is the PIC exactly when the VP's PIC
origin is set. hv-vp proves it on the model's side (`lemma_origin_b`, #2665), and hv-spec's `exit::injected` sets
that origin as hv's record does when a run ends before its entry, or at an entry that ran nothing (`lemma_late_b`,
`child::requeue`). #2665's two premises are proved: an exit's handling takes the PIC's vectors as the entry's plan
left them (`child::pic_from`), so the take-backs of one exit and `Pic::handled` name the same carried vector, and
the run's returns before an exit's handling, after a plan or before one, leave the PIC mark (`redo_pic`) that the
next run's tie reads (`child::unplanned`, `switch::unplanned`). A failed entry's machine check stops hv, so nothing
reads the mark that it leaves. The run's refinement carries these ties to each of its returns
([#2231](https://github.com/nanvix/hv/issues/2231)).

hv expires the timer, plans the entry, and takes what the plan injects in one hold of the VP's vLAPIC lock, so no
sender's vector slips in between the plan and the take, and it releases the lock before the entry. The VP's vLAPIC
is always there for its dispatch: FinalizePartition puts it in before the VP can first be dispatched, and DeleteVp
takes it out only once the VP is gone. Were it missing, the run would end **interrupted** with nothing changed, as it
does for a VP that isn't active, since hv plans a halted VP's entry only once it decided that the VP wakes
([below](#halts-and-wakes)), and for one with a latched INIT or SIPI, which its next dispatch applies
([below](#init-and-sipi)). So no VP runs on past a latch, not even one that it sent itself, for which hv kicks no CPU.

**Where the vLAPIC lives.** A stage B VP's vLAPIC, its timer's count and clock, its activity, its pending NMI, and its
latched INIT and SIPI are in one place at a time. CreateVp puts them in the VP's record, which hv's partition calls own
during the partition's setup, so only those calls reach them. FinalizePartition moves them under the VP's vLAPIC lock in
its slot, before it parks the record, where the VP's dispatches, its partition's IPIs, and its VMM's interrupts reach
them; DeleteVp takes them out. So the VMM's interrupt for a stage B VP pends in the record before FinalizePartition,
under the partition table's lock, and under the VP's vLAPIC lock after it (`Slot::deliver`). No VP runs during setup, so
no IPI needs the lock then.

### Halts and wakes

HLT halts the VP only when nothing can wake it. hv completes the instruction first, which ends an STI shadow. A latched
INIT or SIPI goes first: the run ends **interrupted**, and the VP's next dispatch applies the latch
([below](#init-and-sipi)). Otherwise hv enters the VP again, active, if something waits that the VP can take: while its
RFLAGS.IF is set, the vLAPIC's highest vector above its processor priority, or a PIC vector in the run page; while NMIs
aren't blocked, an NMI; a delivery that its registers hold and that VM entry makes now (the pending interruption, a
cut-short delivery or the VMM's, once the VP can take it: an interrupt while IF is set and an NMI while NMIs aren't
blocked, each outside an interrupt shadow; the VMM's pending event 0; or, outside an interrupt shadow, a pending debug
exception that VM entry delivers: a single step, such as an HLT's under TF, or a breakpoint that DR7 enables, since
under a shadow the entry may hold it back as MOV SS blocking does). The pending interruption goes first: until the VP
can take it, hv injects none of the VP's events, so they don't wake the VP, and the VMM's window waits too. With IF
clear, only an NMI or such a delivery wakes the VP, as on hardware, which Linux's `cli; hlt` relies on, and a latch
still ends the run. A VP that waits for a SIPI keeps such a delivery until the SIPI's entry. Otherwise, if the VMM asked
for the interrupt window and the VP can take its PIC's interrupt, the window's exit goes to the VMM. Otherwise
DispatchVp returns **halted**, with the VP's deadline, and the VP's thread sleeps in `hvdrv`, never in the VMM, until
one of these:
- its hrtimer reaches the deadline;
- the VMM asserts an interrupt for it. After a successful call, `hvdrv` wakes the VP that `AssertInterrupt` names,
  and those in the destination-based call's wake set;
- another VP's IPI gives it an event. The sender's DispatchVp returns **interrupted** with a wake set, the VPs to
  wake, and the sender's `hvdrv` wakes them before it dispatches the sender again. If the sender shuts down at the
  final XSAVE check, `hvdrv` wakes the same receivers before returning its shutdown message to the VMM. The
  [hv-ctl device](hv-ctl.md) later spares the sender that return;
- a signal, or `immediate_exit`, as for any run. The VMM's own events reach the VP this way, as in stage A: its
  PIC's interrupts, and hv1's synthetic timers and messages, which it then asserts through hv.

`hvdrv` then dispatches the VP again, and hv either enters it or returns **halted** again. A VP that waits for its SIPI
sleeps the same way, until an INIT or a SIPI latches. hv decides in one hold of the VP's vLAPIC lock: at the VP's HLT,
once it completed the instruction, and at a dispatch, once it took the run page's injection, which an NMI there joins in
that hold, and applied the VP's latched INIT and SIPI ([below](#init-and-sipi)). Either way, the timer expires first in
that hold, if it's due, so that its vector can wake the VP. A VP that wakes at its HLT runs on, and the next entry
injects what woke it; one that doesn't ends the run with the window's exit or **halted**, and one with a latch ends it
**interrupted**. A VP that doesn't wake at its dispatch isn't entered: the dispatch returns the window's exit or
**halted** at once.

A VP that shuts down in its run, at a triple fault, an exception that it can't take or an exit that hv doesn't
support, or at the XSAVE area's check after it, isn't halted, even if it halted earlier in that dispatch: only its
record holds the shutdown, so the dispatch leaves its vLAPIC side active before it hands the VP back to be parked
shut. A destination-based call still reaches a parked-shut VP: it may match it, and the VP's vLAPIC takes the
interrupt, which stays pending, but the call's wake set never names the VP, whose dispatch hv refuses until the VMM
revives it.

```mermaid
sequenceDiagram
    autonumber
    participant B as VP B
    participant DB as VP B's thread, in hvdrv
    participant H as hv
    participant DA as VP A's thread, in hvdrv
    participant A as VP A
    B->>H: HLT, with nothing to take
    H-->>DB: DispatchVp: halted, with B's deadline
    Note over DB: arm the hrtimer at the deadline,<br/>then sleep unless B's wake flag is set
    A->>H: ICR write: an IPI to B
    Note over H: B's vLAPIC takes the vector,<br/>and B, halted, joins A's wake set
    H-->>DA: DispatchVp: interrupted, with the wake set
    DA->>DB: set B's wake flag, and wake B's thread
    DA->>H: DispatchVp: A again
    DB->>H: DispatchVp: B
    H->>B: VM entry, with the IPI's vector injected
```

`hvdrv` sleeps between dispatches, with interrupts on, and the sleep stays interruptible, so that the VMM's signals
end it. It checks the VP's wake flag after it marks the thread as sleeping, so no wake slips in between. It clears
the flag before each dispatch, so a wake that arrives during the dispatch stops the next sleep. A spurious wake costs
one dispatch that doesn't enter the VP, and so switches none of its state: no XSAVE switch and no IBPB, since hv
decides before the switch and rewrites the register page from the VP's record.

### The timer

- **The deadline.** The vLAPIC's deadline counts in the guest's TSC. As each `DispatchVp` that succeeds returns to the
  root, hv reports it in the run page in the root's TSC, which hv doesn't offset: the root's TSC plus the guest's
  cycles left until the deadline, which is the guest's deadline less the partition's offset, but saturating at the
  largest TSC value, so that a deadline beyond the root's TSC's reach never reads as passed (hv-vp's `apic::timer`).
  So `hvdrv` compares it with its own TSC. A failed `DispatchVp` leaves the run page's deadline as it was.
- **hvdrv's hrtimer.** `hvdrv` keeps an hrtimer at that deadline for the VP, pinned to the CPU that dispatches the
  VP, and moves it first when the VP's thread dispatches the VP on another CPU. The timer's interrupt ends a running
  child's run, as any interrupt does, or wakes a halted VP. A deadline that has passed, such as the one that woke a
  halted VP, arms nothing, and `hvdrv` dispatches the VP again at once: the dispatch's hold expires the timer before any
  entry, which a timer armed in the past would only interrupt at once, at the cost of an entry and an exit. For a VP
  that ticks at a steady pace, `hvdrv` arms the hrtimer for the next deadline by then, before hv knows it, so that hv
  needn't return for it ([hvdrv](../hvdrv.md#the-devhv-interface)).
- **An earlier deadline.** `hvdrv` tells hv, in the run page, where its timer is armed, or 0 for nowhere. When the VP's
  deadline is earlier than that, or is set while that value is 0, hv returns to the root, **interrupted**, so that
  `hvdrv` re-arms: before it enters the VP, which catches a deadline that a VMM's call set while the VP was idle,
  such as a restore's, and as soon as a running VP moves its deadline. hv checks before each entry, against the
  deadline that the plan's hold leaves, once it expired a due timer; what the hold took then waits in the record as
  the delivery to redo. A later deadline needs no return: the timer fires early and finds nothing due. Expiring a
  periodic count's timer sets its next deadline, so that dispatch returns too, before the entry with the interrupt,
  unless `hvdrv` has armed its hrtimer for that deadline by then, as it does for a VP that ticks at a steady pace.
- **A new TSC offset** moves every deadline of the partition in the root's TSC. A guest write to `IA32_TSC` exits
  to the VMM; it does not produce a dispatch wake set. If the VMM's `SetVpRegisters(TSC)` changes the offset, hv
  publishes it first. For each slot in that partition, hv reads the run-owner word and, if it names a CPU, reads
  the APIC side under its lock. Verus proves the mask passed to the host names exactly the CPUs so observed with
  a stage B APIC side. This is not a simultaneous snapshot: a VP can park after the word is read. A VP that
  starts running after its slot was scanned reads the new offset before entry. After releasing the partition
  table's lock, hv closes each named CPU's entry gate and kicks it. The run there plans again with the new offset, and
  ends if `hvdrv`'s timer would now fire too late (above). `hvdrv` covers halts: after any successful TSC register
  write, it wakes the partition's sleepers.
- **The one-shot and periodic modes.** A VP's APIC side keeps their count beside the vLAPIC's registers: the initial
  count, the divide configuration, and where the running count ends. A guest's access to the timer's three registers,
  through an MSR or the xAPIC page, reads or writes the count in the hold that serves it. A change of the timer's mode
  to or from TSC-deadline mode stops the count there, while one between the two modes keeps it. The count runs on a
  clock of the timer's own, which follows the root's TSC at a fixed rate. So the end of a count is a value of that
  clock: a new TSC offset doesn't move it, and nothing drifts. `CreateVp` makes the rate of the partition's frequency
  for its timers (`APIC_FREQUENCY`) and the TSC's. In a partition without one, the clock stands still: the registers
  keep what the guest wrote, the current count stays at the initial one, and the timer raises no interrupt. OpenVMM's
  backend sets 200 MHz, its own APIC's rate, which it tells the guest ([OpenVMM on hv](openvmm.md#setting-up-a-child)).
- **The end of a count.** The holds that expire a passed deadline expire an ended count too, unless the timer's LVT
  entry is masked: such an end raises nothing, and an unmask doesn't bring it back, while a periodic count keeps its
  pace. The vLAPIC takes the timer's vector, once for all the ends since the last interrupt, and a periodic count goes
  on to its next end. The next interrupt then comes 0.2 ms later at the earliest, KVM's least period, or 5 ms where hv
  itself runs under another hypervisor. A guest starts a periodic count once, however short its period, so this floor
  bounds what the count costs the root. A new count has none, since it costs the guest a write. The run page reports the
  end as it does a deadline: the first value of the root's TSC at which the timer's clock gets there, or to the floor if
  that's later. It reports none for a masked count, or on a clock that stands still.
- **No timer of hv's own.** hv never touches the root's LAPIC timer, which the root's kernel keeps in whatever mode
  the processor offers. This is KVM's path where it has no preemption timer.
- **Later, the VMX preemption timer.** Where the CPU has it, hv may arm it at the deadline to spare those returns.
  It needs a hardware model, which the owner approves. SVM has no guest timer, and nested VMX under WHPX lacks one,
  so the hrtimer stays their path.

### IPIs and kicks

After a completed ICR write, an x2APIC one or a store to the xAPIC page, whose destination is the ICR's bits 63:56,
DispatchVp delivers its fixed, lowest-priority or NMI interrupt, or its INIT or SIPI ([below](#init-and-sipi)),
through the sender's directory. An INIT level de-assert delivers nothing, as for the root. It returns immediately
only when there are sleeping receivers to wake. A final shutdown does not discard their wake set; delivery to active
receivers alone leaves the sender running.

- **Receipt.** A fixed or lowest-priority IPI is edge-triggered at the receiver regardless of the ICR's trigger bit:
  accepting a legal vector sets its IRR bit and clears its TMR bit. A globally disabled vLAPIC ignores fixed and NMI IPIs; the VMM's
  `AssertInterrupt` NMI still pends. A globally enabled vLAPIC records a receive-illegal-vector error for a fixed vector below 16,
  even when software-disabled. A fixed IPI with vector 2 is therefore not an NMI.
- **Sender errors.** An ICR write records a send-illegal-vector error on the sender for a fixed or
  lowest-priority send of vector 0 to 15. Any error interrupt it raises belongs to the sender. Both are part
  of the ICR write under the sender's lock, once even if there are no receivers or several. Only delivery
  to the receivers happens after that lock is released.
- **Locks.** After the ICR write releases the sender's lock, the send path samples each of the partition's slots
  under its own lock. The samples are not a simultaneous partition snapshot. The verified resolver selects among
  the sampled VPs on the APIC bus. Delivery rechecks the receiver's enable and reads its activity under the same
  lock that pends the event. No two locks are held at once; no other partition's slots are read or written (T5).
- **Ordering.** The sender sets the receiver's IRR, under the receiver's vLAPIC lock, and reads where the receiver
  runs only once it released the lock. The receiver's dispatch names its CPU in the VP's slot before it plans from the
  IRR, and its entry checks the CPU's gate after the plan. So either the receiver's plan has the vector, or the sender
  finds the receiver's CPU and kicks it: the gate holds the entry back, or the NMI makes the VP exit, and hv plans
  again, as KVM orders a vCPU's mode against its kicks. The run opens a gate that a kick closed only before a plan,
  which then has the vector. A halted VP decides to halt under its own vLAPIC lock, so a sender either finds the vector
  taken or the VP halted. A sender never waits for a kicked CPU, so kicks add no wait to the vLAPIC locks or to hv's
  lock.
- **A receiver that runs on another CPU** gets a kick: hv closes that CPU's entry gate before marking it and sending
  or coalescing an NMI. This is the same operation as a timer rearm; it does not depend on shootdown membership.
  The NMI makes the VP exit, and the CPU serves the mark in its NMI handler, as for the shootdown's kicks. The run
  then goes on, without a return to the root: it plans the next entry, which injects the vector. So an IPI to a running
  CPU takes about half of the time that it took before, measured nested ([performance](../perf.md#results)).
- **What still ends the run.** Before each plan, the run opens the gate if a kick closed it, and only then looks whether
  hv owes the root an NMI, an INIT or a SIPI on that CPU, or whether a remote TLB flush marked the VP. Either ends the
  run **interrupted**. A look that came first could miss work whose closed gate the run then opens, as hv-vp's
  `signal::window` shows. The first plan matters too: a dispatch names its CPU in the VP's slot well before it plans,
  and a kick that comes meanwhile mustn't hold back an entry whose plan has the vector anyway. A kick between the plan
  and the entry closes the gate again. It holds the entry back, and the run ends **interrupted**, so `hvdrv` dispatches
  the VP again at once. hv doesn't plan again there itself, since the root's interrupts would wait meanwhile. A kick's
  exit is one of the 64 exits in a row after which hv returns to the root, so no sender can keep a CPU from it. And a
  second kick's exit in a row ends the run at once, since an NMI goes before one of the root's interrupts that waits for
  the same entry ([ending a dispatch](partitions-and-world-switch.md#ending-a-dispatch)). The next dispatch then plans
  with what that kick came for. A VP that takes each kick's interrupt exits for its EOI in between, so its run goes on.
  But a VP that sends IPIs without end can keep the other one from most of its running where VM exits are slow, as under
  another hypervisor ([performance](../perf.md#results)): each IPI costs the other one exits, and a kick between the
  plan and the entry costs it the entry too.
- **A kick for something else does no harm.** One that finds the CPU back in the root is still hv's: its mark explains
  the NMI, which never reaches the root. One that finds the CPU running another VP only has hv plan that VP's entry
  again. NMIs don't queue past one, so a kick can absorb a root NMI that arrives with it, such as the watchdog's, as the
  shootdown's kicks can: an accepted cost.
- **A halted receiver,** or one that waits for a SIPI, joins the sender's wake set ([above](#halts-and-wakes)),
  for an INIT or a SIPI as for an interrupt, so that `hvdrv` dispatches it and the dispatch applies the latch.
  The directory returns the run-page bitmap only if at least one such VP accepted delivery. Bit `i % 8` of byte
  `i / 8` names VP `i` of the sender's partition; a kick names a physical CPU instead.
- **A receiver between runs** takes the vector at its next entry, and a latch at its next dispatch.

### INIT and SIPI

hv applies a child's INIT and SIPI as it applies the root's
([virtualization interface](virtualization-interface.md#init-and-sipi)), with the same states for each backend:
- **INIT** gives the VP the INIT state, and its vLAPIC the state after INIT: every register back at its power-up
  value but the APIC ID, and IA32_APIC_BASE, and so the mode, unchanged. The VP then waits for a SIPI, and hv never
  enters it: DispatchVp returns **halted** for it, so neither backend needs a wait-for-SIPI state.
- **SIPI** starts a VP that waits for one, in real mode at the vector's page. A SIPI to any other VP is lost.
- **Both latch** at the receiver, as a processor would take them in order: an INIT drops a latched SIPI, which it
  would overtake, and latches unless one is, and a SIPI latches unless one is, since the first would have started the
  VP (hv-spec's `env::latch`). The receiver's next dispatch applies them, INIT first, once it took the VMM's
  register-page fields and its checks passed, in the hold of the VP's vLAPIC lock in which it decides
  ([above](#halts-and-wakes)). So an INIT discards the completion of the exit that it interrupted, as on a processor.
  The state that they give must pass the entry checks too: if it doesn't, DispatchVp fails with
  INVALID_REGISTER_VALUE and changes nothing, the latches included, which wait for the next dispatch. A receiver that
  runs elsewhere is kicked, and its run ends **interrupted** at its next plan, as does any run that plans an entry, or
  halts, with a latch, even one that the VP sent itself. The INIT state keeps the VP's XCR0 and XSAVE area loadable, as
  every parked VP's must be, and clears the delivery to redo, its PIC origin with it.
- **One owner of AP startup.** The VMM's register calls act on an idle VP, its activity state included. Every VP
  starts active, so a VMM sets startup suspend for each AP that must wait for its SIPI, before it dispatches any of
  the partition's VPs: a later write would drop an INIT or SIPI that the BSP had sent. OpenVMM's `virt_hv` does so
  during setup (#2692). A latched SIPI applies at the next dispatch only if the VP still waits for one then. A VMM's
  write of the VP's activity state, or of its APIC state, clears a latched INIT or SIPI, since the state that it
  writes replaces them. So a VMM that sets the VP's state itself, as a restore does, wins. One that saved the VP
  while a latch waited puts it back with the latches' own register, `LATCHED_INIT_SIPI` (hv-spec's `abi::latched`),
  after those writes.

## The assists, in order

The verified fallback comes first, since it runs on every lane that hv tests: Intel's under nested KVM, nested SVM
under WHPX, and QEMU's TCG.
1. **x2APIC,** through MSR exits. It needs no decoder and no new model. A child whose topology enables x2APIC at
   reset, as `hvctl`'s UEFI boots do, starts in x2APIC mode: `virt_hv` sets hv's `ApicBase` from that topology
   (#2686). Another starts in xAPIC mode, as `hvctl`'s direct boots do. Linux keeps or enters x2APIC mode only
   where something vouches for it without interrupt remapping, as the HV#1 interface does: without HV#1, Linux
   turns x2APIC off again, so a Linux child without it needs the xAPIC page, which hv serves (below, #2066). So a
   Linux child needs no HV#1 for its APIC in stage B: `child-linux` runs one without it on one VP, and
   `child-linux-smp` on two. Each CPU ticks on its APIC's own timer, and the two-VP child's CPUs start and
   signal each other through the page's ICR. Both scenarios have SVM twins (#2688). An access to the page that
   hv leaves to the VMM reaches no APIC. A read within a register's 4 bytes, such as UEFI firmware's `AND` of the
   SVR, gets hv's value: OpenVMM's instruction emulator reads it from hv's APIC state, as a save does
   (nanvix/openvmm#208, #2883). The emulator drops every other access, a write or a read that goes past a
   register's 4 bytes, with zeros for a read, and logs a rate-limited warning of it (nanvix/openvmm#201, #2757).
2. **The xAPIC page,** through the verified MOV decoder, which is on `main`, as are the page's step in hv-spec's exit
   model, hv-vp's service of a page access from the VP's vLAPIC (`apic::access`), and its fetch of a child's
   instruction under either backend (`child::fetch`), and the run's handling of the page's exits (`child::page`,
   [#2066](https://github.com/nanvix/hv/issues/2066)).
   - The page stays unmapped in the child's nested tables, so an access to it faults: an EPT violation, or a nested
     page fault.
   - hv fetches the instruction through the verified walker, and the decoder reads a load or a store from it, between
     memory and a general-purpose register or an immediate, and its length, exactly as hv-hwspec's model of MOV's
     memory forms relates them. The address is the exit's, and the partition's other VPs may change the bytes after
     the exit, so what hv completes is a MOV that the guest could have run itself. The vLAPIC completes a 4-byte
     access at an offset that's a multiple of 16: the access that the SDM has software use, and that hv-hwspec
     models. Any other access, bytes that encode no MOV that the decoder knows or a MOV of another size or alignment,
     goes to the VMM, unchanged, as the nested fault that it is.
   - In hv-spec, the access is `Exit::Apic` with `ApicAccess::Page`: the faulting address is the APIC page's register
     `index`, in a frame that the partition doesn't map with the access's rights; the fetched bytes encode the MOV in
     the VP's code (IA32_EFER.LMA, CS.L, and CS.D); and the vLAPIC, in xAPIC mode, allows the result as hv-hwspec's
     register model says, with an xAPIC ICR write's send errors. The completions, `exit::page_loaded` and
     `page_stored`, write a load's 4-byte value to its register, zero-extended, and move RIP past the MOV that hv
     decoded, as the MSR and CR8 completions move it past theirs.
   - hv-vp serves the access from the VP's vLAPIC under its slot's lock, as it does an MSR's (`apic::access`), with a
     store's low 32 bits. Outside xAPIC mode, and outside the page that IA32_APIC_BASE gives, which the hold
     checks with the mode, the address isn't the APIC's: the vLAPIC leaves the access, unchanged, to the VMM, as
     the nested fault that it is (`Outcome::Unclaimed`). With the MOV that hv decoded, a load completing into its
     register, the access is `Exit::Apic` on the VP's model (`switch::stage_b::access::lemma_access_b`).
   - hv-vp's `child::fetch` fetches the instruction at the VP's CS:RIP, with hv-guest's verified fetch through a
     memo that reads each word once, as hv-svm's fetch does for SVM's own exits: through the segmentation and
     paging that the VP's control block holds, at its CPL, over the partition's memory as DispatchVp's glue reads
     it (its host's `child::fetch::Port`: the root's RAM that the partition's nested tables map write-back, read
     through `world::fetch` at the VP's nested root). The bytes are the fetch model's for one memory, the memo's,
     whatever the partition's other VPs write meanwhile. The port names each word that it read, with the CPU that
     read it and how many runs of guests that had made then (`child::fetch::spec::word`), so the run's step for a
     served MOV says that its bytes are the ones that hv fetched on the VP's CPU after this exit
     (`child::spec::page_op`, [#3304](https://github.com/nanvix/hv/issues/3304)). The fetch works the same under VMX and SVM, since it reads the
     block only through hv-virt's backend-neutral view. Its caller must rule out 32-bit PAE paging (`pae_mode`),
     whose PDPTEs v0 doesn't keep: the run leaves the page's accesses under it to the VMM.
   - In the run (`child::page`), a nested fault of a stage B VP's final translation, which `route` returns to the
     root, goes to the vLAPIC first: a read hold checks that the vLAPIC claims the page, and only then does hv fetch
     and decode. hv leaves two faults to `handle_exit`, as before: one of an event's delivery, such as an interrupt's
     stack push, which isn't the instruction's, and a spurious one, which the nested tables now allow. A MOV
     whose direction isn't the fault's, after the partition's other VPs changed its bytes, resumes the VP, which runs
     the instruction again. The vLAPIC serves an aligned 4-byte MOV, and the VP runs on, unless the access ends the
     run as an MSR's does: an IPI that woke receivers, an EOI that the vLAPIC broadcasts, or a slot that holds no APIC
     side. A fault at the page's offset 0, which is reserved, goes to the VMM, since an access that starts before the
     page faults there. hv serves only the page's faults, so an access that the partition's nested tables allow reaches
     the memory, not the vLAPIC, while one that they refuse, such as a store to a page mapped read-only, is hv's to
     serve. In the exit model, `route` still returns the fault to the root (`lemma_route`), so T7's refinement of the
     run takes a served access as `Exit::Apic` ([#2231](https://github.com/nanvix/hv/issues/2231)), with the registers
     that the MOV's completion writes: a load's 4-byte value in its register and RIP past the length that hv decoded
     (hv-spec's `page_loaded`, `page_stored`; `switch::stage_b::page`,
     [#2784](https://github.com/nanvix/hv/issues/2784)).
   - The decoder's instruction-encoding model is a hardware model, which VMX code is to use too: the orchestrator
     approved it provisionally on 2026-12-06, for both backends, pending the owner's review.
   - The decoder sits beside the walker and serves the root and children alike: the
     [hv-ctl device](hv-ctl.md) uses it for the root's accesses.
3. **APICv and posted interrupts** (VMX), and **AVIC** (SVM), on hardware that has them. Neither nested VMX under
   WHPX nor TCG offers them. Their VMX models, like the preemption timer's, are the owner's to approve. An AMD-only
   model takes the provisional route instead.

## What stage B adds to hv and to the theorems

- **hv's state:** for each VP of a stage B partition, its vLAPIC (IA32_APIC_BASE, the registers, the deadline, and the
  timer's count and clock), its activity (active, halted, or waiting for a SIPI), its pending NMI, and its latched INIT
  and SIPI; for each partition, its stage.
- **T5:**
  - hv-spec's IPI step pends events only at VPs of the sender's partition, and the destination-based call only at
    VPs of the calling VMM's partition. The timer's and the error's interrupts are the VP's own, the error interrupt
    that a VMM's pulse raises included, and a LINT pin's interrupt is the VMM's, which pulses the pin.
  - The DispatchVp glue's trusted row says that a stage A VP's events come only from its VMM, and a stage B VP's from
    its VMM, its partition's VPs and its own vLAPIC. The decision of what to inject stays in the verified vLAPIC.
- **T6:** a child's view gains its VPs' APIC state and activity. hv's choices in its steps depend only on that view
  and the step's inputs: the lowest-priority receiver, and the timer's expiry against the platform's clock. The wake
  sets and EOI messages that the VMM gets name only the child's own VPs. Which VPs a finalized call visits, where a
  lowest-priority one stops, and its wake set and empty-destination flag follow from the child's membership and its
  VPs as the holds found them, one VP at a time, whatever other partitions hold.
- **T7:**
  - The stage B flag, the destination-based call, the APIC state type, the registers, the halted outcome, and the
    run page's new fields join hv-spec's ABI model, with their refinements.
  - The dispatch's verified contract with its host changes too. Today a VP's pending events are the VMM's, from
    `AssertInterrupt` and the run page's injection; for a stage B VP they're the vLAPIC's IRR, its pending NMI, and
    its latched INIT and SIPI, and the injection's move from IRR to ISR is the dispatch's take. hv-spec's VP gains
    the activity state and the halted outcome; hv never enters a halted VP, so "the VP isn't halted" stays a fact
    at the run's entry. That change, with hv-spec's per-VP pending events for IPIs, gets a PR of its own, which
    world-switch and spec-model review.
- **T8:** unchanged by the fallback. APICv's controls come with their models.

## Invariants and theorems

| Invariant | Why it holds | Theorem |
|---|---|---|
| An IPI reaches only VPs of the sender's partition | The resolution looks only at the sender's partition's VPs, so a target outside it can't be named | T5 |
| A VMM's interrupt reaches only VPs of its own partition | hv resolves its destination among that partition's VPs, with the IPIs' resolution | T5 |
| Each access, IPI, EOI, INIT, mode switch, timer expiry, and local interrupt takes the vLAPIC from one state to another that hv-hwspec's local-APIC models allow | Each operation is proven against the models | None: the vLAPIC's functional correctness |
| A VP's pending events, as the model has them, are its vLAPIC's IRR and its pending NMI, with the PIC's vector apart, in the run page | The VP's lock holds both, and every write under it changes them together, as the lock's invariant states | T7 |
| A VP's pending events come from sources that hv-spec permits at a child's VP: its VMM, or a VP of its partition | Every write under the VP's lock pends only an IPI from a VP of its partition, the VP's own new vectors, or the VMM's events: its interrupts, and what hv pends again as the VMM's (a delivery that it takes back, and an NMI or IRR that a register or state write leaves) | T5 |
| Every operation does bounded work | Vector sets are four words, and an IPI scans at most a partition's 256 VPs | None: Verus proves that each operation terminates |
| A stage B VP's vLAPIC is in one place: its record during setup, then its slot's lock | The VP port owns the record through its claim in setup, and keeps the vLAPIC there as the lock's invariant needs it (hv-vp's `vps::spec::side_wf`); FinalizePartition moves it into the lock unchanged as the model reads it, as the VP port proves of that write (hv-partition's `Vps::handed`), before it parks the record | T7 |

The first two are T5's stage B half: in hv-spec's model, a VP's IPI pends an event only at a VP of its own partition,
and a VMM's interrupt only at a VP of the partition that it drives. The third makes the child see an architectural
APIC, within the room that the SDM leaves; the next sections say how. The fourth lets an entry's plan, which reads
the vLAPIC, choose among the model's pending events. The fifth completes T5's half: whatever pends at a VP, hv-spec
permits its source there. The last keeps one copy of the APIC state that the model's VP has, from CreateVp to
DeleteVp ([where the vLAPIC lives](#running-a-stage-b-vp)).

## Verified, modelled, and trusted

- **Modelled:** hv-hwspec's local-APIC models, which are trusted and need the owner's approval, like every
  hardware model ([verification](verification.md#growing-the-trusted-base)). They cover fixed interrupts and the
  priorities, the register interface with what each read and write does, IPI destinations in either mode with
  lowest-priority delivery, the registers across power-up, INIT, and mode switches, the timer in each of its modes, and
  the local interrupts of the LINT0 and LINT1 pins and of errors. The owner approved them on 2026-12-03, the local
  interrupts on 2026-12-04, and the timer's one-shot and periodic modes on 2026-12-23. They describe a processor with
  TSC-deadline mode, as the vLAPIC is. Stage B's first slice needs no other model. The xAPIC page's MOV decoder rests on
  an instruction-encoding model of MOV's memory forms, which the orchestrator approved provisionally on 2026-12-06,
  pending the owner's review.
- **Verified:** `hv-vlapic`, whose every operation is proven against those models. It adds no trusted code. Stage B
  adds, in verified code: the routing, injection planning from the vLAPIC, the resolution of IPIs and of the VMM's
  interrupts among the partition's VPs, INIT and SIPI, halts, and the MOV decoder, which is on `main`, beside the
  guest page-table walker.
- **Trusted code:** the glue that holds each vLAPIC's lock and sends kicks, and the DispatchVp glue row's clause on
  where a VP's events come from. These are routine, since what to inject stays the vLAPIC's decision. Each item gets
  its row when it lands.

## Choices where the SDM leaves room

Where the SDM allows several behaviors, the models allow each one, and the vLAPIC picks one:

| Case | The vLAPIC | Why |
|---|---|---|
| The version register | Version 14H, six LVT entries with no CMCI entry, and no EOI-broadcast suppression (value 0005_0014H) | A Pentium 4-class integrated xAPIC, which has six LVT entries; every EOI of a level-triggered vector reaches the VMM's IOAPIC |
| A legal fixed interrupt to a software-disabled APIC | Dropped, even if its vector is already pending | The SDM doesn't say; KVM drops it too |
| The PPR's sub-class, with equal TPR and ISR classes | The TPR's | Only the class decides dispatch; one fixed answer |
| A write to the xAPIC ID | Ignored | The VMM fixes each VP's ID during setup (`InitialApicId`) |
| A read of the x2APIC ICR | The last value written | The SDM leaves it unspecified; this is the simplest |
| The registers that a change of IA32_APIC_BASE to or from the disabled state doesn't preserve | The values that INIT leaves, the timer's initial count and divide configuration among them, with both IDs kept | The SDM keeps only the IDs; one fixed answer, so a VMM's `ApicBase` write has one result |
| The registers that the change from xAPIC to x2APIC mode doesn't preserve: the LDR, the xAPIC ID, and ICR bits 63:32 | Their power-up values; the others keep theirs | One fixed answer, so a VMM's `ApicBase` write has one result |
| A reserved xAPIC offset, or a read of the EOI register | Writes ignored, reads 0, no error recorded | The SDM makes the error model-specific; recording none is the simplest |
| Lowest-priority IPIs, and the VMM's lowest-priority interrupts | Sent, to the lowest-index addressed VP that's software-enabled, or else the lowest-index addressed one | Deterministic, and cheap: it reads no other VP's priority |
| A logical destination of FFH | Every VP, even one whose logical ID is 0 | A broadcast, as KVM treats it |
| DFR models other than flat and cluster | No VP addressed | The SDM defines none; KVM addresses none |
| A VMM's destination wider than the field of a VP's mode (8 bits in xAPIC mode, 32 in x2APIC mode) | That VP isn't addressed | No truncation: a destination's low bits never name a VP that the whole destination doesn't |
| ICR combinations that the SDM marks invalid, and lowest-priority broadcasts | Delivered as if valid, a lowest-priority one to one VP | Still within the partition, so the child only affects itself |
| Reserved delivery modes, of IPIs and of LVT entries | Dropped | The SDM doesn't say what they do |
| A LINT entry in SMI mode, when the VMM pulses the pin | Dropped | Children have no SMM |
| Registers left undefined across mode switches | Their power-up values | Predictable for the child |
| A TSC deadline that passes while the timer's LVT entry is masked | Disarms the timer | The SDM doesn't say; KVM disarms too |
| A write of the divide configuration while a count runs | The count goes on from where it stands, at the new rate | Neither manual says; KVM does so |
| The current count from a count's end until its interrupt comes | Reads 1 | A running count never reads 0, which stands for a stopped timer |
| The timer's initial count after a change to or from TSC-deadline mode | 0, and no count runs | The SDM says only that the mode ignores writes to it; one fixed answer |
| The reserved timer mode | IA32_TSC_DEADLINE reads 0 and ignores writes | As in the one-shot and periodic modes |
| IA32_TSC_DEADLINE and the LVT timer's mode field, when the VP's CPUID.01H:ECX[24] is clear | As if it were set: no #GP, and TSC-deadline mode can be selected (hv-vp's `apic::access`, hv-vlapic's `Vlapic`) | The vLAPIC doesn't read the VP's CPUID table. KVM doesn't raise #GP either, but masks the mode field's bit 18, so its IA32_TSC_DEADLINE then reads 0 and ignores writes |
| The local interrupt pins of a globally disabled APIC | LINT0 is the VP's INTR input, and LINT1 its NMI input | The processor then works as one without an APIC |
| A level-triggered, fixed LINT1 entry | Delivered edge-triggered | LINT1 doesn't support level-sensitive interrupts |
| Errors detected after the first since the last ESR write | No further error interrupt until the next ESR write | An ESR write rearms the error interrupt |
| The LVT's delivery-status and remote IRR flags | Read 0 | The vLAPIC delivers at once and keeps no remote IRR |
| Bit 12 of an x2APIC ICR write | Ignored, on every host | The vLAPIC is an Intel-style APIC everywhere, as KVM's is; AMD's processors require the bit clear |
| AMD's extended APIC registers (840H to 857H) | Not offered: their MSRs raise #GP | The same; the VMM's CPUID clears the extended APIC space |
| The TPR's sub-class across a save and restore | Lost: the TPR comes back from CR8, its class | The TLFS's state has no TPR; only the class decides dispatch |
| An xAPIC page access other than a 4-byte load or store at an offset that's a multiple of 16 | Goes to the VMM, as the nested fault that it is | The SDM leaves other sizes and alignments model-specific, and hv-hwspec doesn't model them |
| A fault at the xAPIC page's offset 0 | Goes to the VMM, as the nested fault that it is | The offset is reserved, and an access that starts before the page faults there, so the VMM's emulator does both halves |
| A VMM's interrupt whose destination names no VP | Dropped, and counted | It has no receiver |
| A HLT under RFLAGS.TF | Wakes the VP at once, for the single step's #DB | As KVM does, and hv-spec counts the trap as a delivery that wakes the VP (`delivery_pending`); bare hardware stays halted until an interrupt, then delivers the #DB first, which only a debugger that steps through `hlt` can tell |

## Design rationale

- **The APIC's semantics live in hv-hwspec**, as owner-approved hardware models, rather than in a specification
  private to the vLAPIC: they're facts about the hardware, which the root's x2APIC handling uses too.
- **Each VP's vLAPIC has its own lock,** and a delivery to a running VP kicks it. Lock-free pending bits come only
  with APICv's posted interrupts.
- **IPIs resolve among the sender's partition's VPs only**, so T5 holds by construction, whatever the child
  writes to its ICR. The VMM's interrupts resolve the same way, among its own partition's VPs.
- **The sender's return wakes a halted VP, at first.** Only another VP's IPI can wake a halted VP without the root
  knowing. Returning the VPs to wake to the sender's `hvdrv` needs no device and no new trusted code, so children
  don't wait for the hv-ctl device, which later spares the sender that return.
- **`hvdrv`'s hrtimer, rather than a timer of hv's own.** It works the same on every backend and under nesting, and
  it leaves the root's LAPIC timer to the root's kernel. Sharing that timer would have hv save and restore the root's
  timer in either of its modes, one-shot where the processor or the hypervisor below lacks TSC-deadline mode, and
  absorb the interrupts that it raises at the root's vector.
- **The TLFS's layouts** for the APIC state, the destination-based call, and the EOI message, so `virt_hv` reuses
  its MSHV backend's code.
- **The PIC goes through the interrupt window,** as KVM's does with a PIC in user space. The PIC's acknowledgment
  keeps its timing, and hv holds no PIC state.
- **INIT and SIPI in hv,** with the root's machinery. The vLAPIC already resolves them, and a VP that waits for its
  SIPI needs no state that a backend lacks.
- **The TSC-deadline timer came first**, since Linux prefers it. The one-shot and periodic modes followed, for guests
  that use the APIC timer without it. The UEFI firmware, mu_msvm, ticks on the SynIC's synthetic timers, which stay in
  the VMM and whose interrupts reach the vLAPIC as fixed interrupts that the VMM asserts, until their fast path
  ([enlightenments](enlightenments.md#the-synic-and-the-synthetic-timers)).
- **Stage A came first** to run children early on OpenVMM's APIC. Stage B then moves the hot paths into hv for
  latency, with proofs.

## Open points

- The MOV decoder's encoding model is pending the owner's review (`vlapic-hv`).
- APICv and posted interrupts, AVIC, and the VMX preemption timer, with their models (`vlapic-hv`).
- The wake-ups that raise the [hv-ctl device](hv-ctl.md)'s entries
  ([#2838](https://github.com/nanvix/hv/issues/2838)); its verified model, its ACPI view
  ([#2067](https://github.com/nanvix/hv/issues/2067)), the glue that emulates it, with the device in the root's
  ACPI view ([#2068](https://github.com/nanvix/hv/issues/2068)), and `hvdrv`'s driver
  ([#2613](https://github.com/nanvix/hv/issues/2613)), are on `main`.

Related: [exits and interrupts](exits-and-interrupts.md), [OpenVMM on hv](openvmm.md), [hv-ctl](hv-ctl.md),
[verification](verification.md), [virtualization interface](virtualization-interface.md),
[hypercall interface](hypercall-interface.md).
