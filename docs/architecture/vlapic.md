# The vLAPIC

Plan: §4.6 ("Child interrupts, stage B"), with details from the `vlapic-hv` entry in §9.4.

hv's **vLAPIC** (`hv-vlapic`) is a verified virtual local APIC for each child VP, kept inside hv. In stage B it
takes over the work that the VMM's user-mode APIC does in stage A: the child's APIC register accesses, its IPIs,
its priorities and EOIs, and its timer. This page covers the vLAPIC's state, what drives it and what it produces,
what is proven about it, and the choices it makes where the SDM leaves room.

## Stage A and stage B

- **Stage A** (M5, `openvmm-virt-hv`): OpenVMM's user-mode LAPIC emulates every child APIC in the VMM. The
  child's APIC accesses are forwarded exits, and the VMM picks the event that hv injects at each dispatch
  ([exits and interrupts](exits-and-interrupts.md#child-interrupts-stage-a)). hv keeps no APIC state for children.
- **Stage B** (M6, `vlapic-hv`): hv keeps each child VP's APIC. hv handles the child's APIC accesses, its IPIs
  between the partition's VPs, its EOIs, and its timers itself, without a round trip to the VMM. The VMM keeps
  the IOAPIC, the PIC, and the device models, and asserts their interrupts into the vLAPIC.

**Moving a child from stage A to stage B** is planned through OpenVMM's APIC offload, the mode in which a
backend's hypervisor keeps the APIC, as OpenVMM's MSHV backend does. hv will announce the vLAPIC in its discovery
leaves, clear in v0 ([ABI](../abi.md)), and `virt_hv` ([OpenVMM on hv](openvmm.md)) will pick the stage for each
partition when it creates it, from what hv reports. A partition then keeps its stage for its lifetime. In stage B,
`virt_hv` will route its device interrupts into hv with `AssertInterrupt` instead of its user-mode APIC, and save
and restore each VP's APIC with the VP's state, and APIC accesses will no longer reach the VMM. Today `virt_hv`
does stage A only.

## State, inputs, and outputs

Each VP's vLAPIC holds the registers of a local APIC: the x2APIC and xAPIC IDs, the version, the IRR, ISR, and
TMR, the TPR, the spurious-interrupt vector register with its software enable, the error status and the errors
detected since its last write, the LDR, the DFR, the ICR, and the local vector table. It also holds the mode that
IA32_APIC_BASE selects (disabled, xAPIC, or x2APIC) and the timer's TSC deadline.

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
    LB -. "wake-up of a halted VP<br/>(hv-ctl MSI-X)" .-> DRV
```

**Inputs:**
- the child's accesses: RDMSR and WRMSR of the x2APIC MSRs, accesses to the xAPIC page, IA32_APIC_BASE, CR8,
  and IA32_TSC_DEADLINE;
- interrupt messages that the VMM asserts for its device models, from its IOAPIC and MSIs: fixed interrupts and
  NMIs;
- signals that the VMM raises at the local interrupt pins, which the pins' LVT entries deliver: its PIC's interrupt
  at LINT0, usually as an external interrupt, and an NMI source at LINT1;
- IPIs from the partition's other VPs, including INIT and SIPI;
- the passage of time, against the TSC deadline.

**Outputs:**
- the next event for the VP: a maskable interrupt, which is either the highest pending vector whose priority class
  is above the processor priority or an external interrupt whose vector the VMM's PIC supplies; or an NMI, an INIT,
  or a SIPI;
- IPIs to the partition's VPs, which hv wakes or kicks;
- #GP for the x2APIC MSR accesses that the architecture faults;
- EOI broadcasts of level-triggered vectors, which the VMM's IOAPIC takes;
- wake-ups of halted VPs, which reach `hvdrv` through the hv-ctl device.

The vLAPIC also raises interrupts of its own: the timer's, and the error interrupt, when it detects an error such as
an IPI with an illegal vector.

## Invariants and theorems

| Invariant | Why it holds | Theorem |
|---|---|---|
| An IPI reaches only VPs of the sender's partition | The resolution looks only at the sender's partition's VPs, so a target outside it can't be named | T5 |
| Each access, IPI, EOI, INIT, mode switch, timer expiry, and local interrupt takes the vLAPIC from one state to another that hv-hwspec's local-APIC models allow | Each operation is proven against the models | None: the vLAPIC's functional correctness |
| Every operation does bounded work | Vector sets are four words, and an IPI scans at most a partition's 256 VPs | None: Verus proves that each operation terminates |

The first is T5's stage B half: in hv-spec's model, a VP's IPI pends an event only at a VP of its own partition.
The second makes the child see an architectural APIC, within the room that the SDM leaves; the next sections say
how.

## Verified, modelled, and trusted

- **Modelled:** hv-hwspec's local-APIC models, which are trusted and need the owner's approval, like every
  hardware model ([verification](verification.md#growing-the-trusted-base)). They cover fixed interrupts and the
  priorities, the register interface with what each read and write does, IPI destinations in either mode with
  lowest-priority delivery, the registers across power-up, INIT, and mode switches, the TSC-deadline timer, and the
  local interrupts of the LINT0 and LINT1 pins and of errors. The owner approved them on 2026-12-03 and, for the
  local interrupts, on 2026-12-04. They describe a processor with TSC-deadline mode, as the vLAPIC is.
- **Verified:** `hv-vlapic`, whose every operation is proven against those models. It adds no trusted code.
- **Trusted code:** none beyond the models above, which the proofs rely on. Exit handling, injection, kicks, and the
  hv-ctl device come later in `vlapic-hv`, under the usual rules for the trusted base.

## Choices where the SDM leaves room

Where the SDM allows several behaviors, the models allow each one, and the vLAPIC picks one:

| Case | The vLAPIC | Why |
|---|---|---|
| The version register | Version 14H, six LVT entries with no CMCI entry, and no EOI-broadcast suppression (value 0005_0014H) | A Pentium 4-class integrated xAPIC, which has six LVT entries; every EOI of a level-triggered vector reaches the VMM's IOAPIC |
| A fixed interrupt to a software-disabled APIC | Dropped | The SDM doesn't say; KVM drops it too |
| The PPR's sub-class, with equal TPR and ISR classes | The TPR's | Only the class decides dispatch; one fixed answer |
| A write to the xAPIC ID | Ignored | hv assigns each VP's ID |
| A read of the x2APIC ICR | The last value written | The SDM leaves it unspecified; this is the simplest |
| A reserved xAPIC offset, or a read of the EOI register | Writes ignored, reads 0, no error recorded | The SDM makes the error model-specific; recording none is the simplest |
| Lowest-priority IPIs | Sent, to the lowest-index addressed VP that's software-enabled, or else the lowest-index addressed one | Deterministic, and cheap: it reads no other VP's priority |
| A logical destination of FFH | Every VP, even one whose logical ID is 0 | A broadcast, as KVM treats it |
| DFR models other than flat and cluster | No VP addressed | The SDM defines none; KVM addresses none |
| ICR combinations that the SDM marks invalid, and lowest-priority broadcasts | Delivered as if valid, a lowest-priority one to one VP | Still within the partition, so the child only affects itself |
| Reserved delivery modes, of IPIs and of LVT entries | Dropped | The SDM doesn't say what they do |
| Registers left undefined across mode switches | Their power-up values | Predictable for the child |
| A timer expiry through a masked LVT entry | Disarms the timer | The SDM doesn't say; KVM disarms too |
| The reserved timer mode | IA32_TSC_DEADLINE reads 0 and ignores writes | As in the one-shot and periodic modes |
| The local interrupt pins of a globally disabled APIC | LINT0 is the VP's INTR input, and LINT1 its NMI input | The processor then works as one without an APIC |
| A level-triggered, fixed LINT1 entry | Delivered edge-triggered | LINT1 doesn't support level-sensitive interrupts |
| Errors detected after the first since the last ESR write | No further error interrupt until the next ESR write | An ESR write rearms the error interrupt |
| The LVT's delivery-status and remote IRR flags | Read 0 | The vLAPIC delivers at once and keeps no remote IRR |

## Design rationale

- **The APIC's semantics live in hv-hwspec**, as owner-approved hardware models, rather than in a specification
  private to the vLAPIC: they're facts about the hardware, which the root's x2APIC handling uses too.
- **The core takes each VP's vLAPIC exclusively.** The integration serializes delivery with a per-VP lock and a
  kick, and lock-free pending bits come only with APICv's posted interrupts.
- **IPIs resolve among the sender's partition's VPs only**, so T5 holds by construction, whatever the child
  writes to its ICR.
- **The TSC-deadline timer comes first**, since Linux prefers it. The one-shot and periodic modes wait until a child
  needs them: Linux uses TSC-deadline mode, and the UEFI firmware, mu_msvm, ticks on the SynIC's synthetic timers,
  which stay in the VMM and whose interrupts reach the vLAPIC as fixed interrupts that the VMM asserts.
- **Stage A came first** to run children early on OpenVMM's APIC. Stage B then moves the hot paths into hv for
  latency, with proofs.

## Open points

- The stage B contract between hv and `virt_hv`: how a partition starts in stage B, the APIC in a VP's saved state,
  what `AssertInterrupt` means in stage B, the PIC's ExtINT path through LINT0, and the CPUID that a stage B
  child sees, which must report TSC-deadline mode (`vlapic-hv`).
- The timer path without the VMX preemption timer, which nested VMX doesn't offer (`vlapic-hv`).
- The hv-ctl device contract (`vlapic-hv`).
- APICv and posted interrupts, the APIC-access page and APIC-write exits, and the verified MOV decoder that backs
  them up (`vlapic-hv`).
- The one-shot and periodic timer modes, when a child first needs them: a model for the owner, and a timer frequency
  per partition that the VMM sets when it creates the partition (provisional, orchestrator, 2026-12-04;
  `vlapic-hv`).

Related: [exits and interrupts](exits-and-interrupts.md), [OpenVMM on hv](openvmm.md),
[verification](verification.md), [virtualization interface](virtualization-interface.md),
[hypercall interface](hypercall-interface.md).
