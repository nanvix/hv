# Exits and interrupts

Plan: §4.6, with details from the `guest-pt-walker`, `openvmm-virt-hv`, and `vlapic-hv` entries in §9.4.

hv handles the exits it can resolve from its own state and the partition's policy. Everything that involves a
device goes to the child's VMM through the per-VP **run page**.

## Exit routing

```mermaid
flowchart TD
    X["VM exit from a child VP"] --> K{"Exit reason"}
    K -- "CPUID, XSETBV, CR access, policy-bound MSR" --> H["hv emulates it from the partition's policy"]
    K -- "VMX instruction" --> UD["hv injects an invalid-opcode fault"]
    K -- "preemption timer, interrupt or NMI window" --> W["hv's timer and event delivery"]
    K -- "external interrupt" --> RT["return to the root, with the interrupt still pending"]
    K -- "port I/O, MMIO to an unmapped GPA, unknown MSR, VMCALL, HLT" --> FW["exit message in the run page"]
    K -- "triple fault" --> TF["reported to the VMM"]
    H --> RES["re-enter the child"]
    UD --> RES
    W --> RES
    FW --> VMM["return to the root; the VMM handles it, then dispatches again"]
    TF --> VMM
```

**Handled inside hv:**
- CPUID, from the per-partition policy table that the VMM pushes;
- XSETBV, CR accesses, and policy-bound MSRs;
- external interrupts, the preemption timer, and interrupt and NMI windows;
- VMX instructions, by injecting #UD, since partitions get no nested virtualization;
- triple faults, by reporting them to the VMM. A child's triple fault stays isolated to that child.

hv applies the VMM's CPUID and MSR policy only within the allowlist of features it can switch
([world switch](partitions-and-world-switch.md#state-switch-obligations)).

**Forwarded to the VMM**, as an exit message in the run page:
- port I/O;
- MMIO to unmapped GPAs, with up to 15 instruction bytes and a register snapshot;
- unknown MSRs, including the Hyper-V synthetic MSRs;
- VMCALL: Hyper-V hypercalls, which OpenVMM's `hv1` emulator handles;
- HLT.

## The MMIO emulation path

hv fetches the faulting instruction itself, through a **verified guest page-table walker**. The walker covers real
mode, protected mode, PAE, and 4- and 5-level long mode, with permission checks, and every page-table access goes
through the child's EPT. The VMM decodes and emulates the instruction.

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
    H-->>V: exit message: GPA, instruction bytes, register snapshot
    Note over V: x86emu decodes and emulates the instruction,<br/>a device model performs the access
    opt the instruction has another memory operand
        V->>H: TranslateGva
        Note over V: access guest memory through the pinned mappings
    end
    V->>H: DispatchVp, with the instruction's register updates
    H->>C: VM entry after the instruction
```

The same walker serves the `TranslateGva` hypercall.

## Child interrupts, stage A

At first, child interrupts are emulated by the VMM: OpenVMM's user-mode LAPIC, plus its IOAPIC, PIC, PIT, and RTC.
hv injects events at dispatch time and handles interrupt windows.
- Device threads assert interrupts into the user-mode APIC, then kick the target VP.
- HLT exits go to the VMM, which waits on its APIC timers and events.
- Guest memory is accessed through OpenVMM's guest-memory layer over the pinned mappings, and GVAs are translated
  with `TranslateGva`.
- `openvmm-backend-spike` pins these contracts down before ABI v0 is frozen.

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
`EINTR`.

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

Later (`vlapic-hv`), a **verified vLAPIC inside hv** takes over the hot paths:
- x2APIC and xAPIC modes, using the APIC-access page and APIC-write exits, with a verified MOV decoder as fallback;
- TSC-deadline timers on the VMX preemption timer where the CPU offers it, and on another path under nested VMX,
  which doesn't;
- IPIs, including INIT and SIPI; priorities, the TPR, and EOIs;
- APICv and posted interrupts when the CPU has them; nested VMX offers neither, so the verified fallback carries
  stage B there;
- wake-ups to the root through a virtual **hv-ctl** PCI device with MSI-X, which hv presents to the root by
  trapping configuration-space accesses; `hvdrv` handles halts with a kernel timer plus a wake-up.

```mermaid
flowchart LR
    subgraph SA["Stage A"]
        DA["VMM device models"] --> LA["VMM: LAPIC, IOAPIC, PIC, PIT, RTC"]
        LA -- "event, at dispatch" --> HA["hv: injection and windows"]
    end
    subgraph SB["Stage B"]
        DB["VMM device models"] --> LB["VMM: IOAPIC, PIC, PIT, RTC"]
        LB -- "assert interrupt" --> HB["hv: verified vLAPIC"]
        HB -- "wake-ups via hv-ctl MSI-X" --> RB["hvdrv"]
    end
```

**Interrupt isolation (T5):** a VP only receives interrupts from its own partition, its VMM, or its assigned
devices (none until device assignment). In stage A, only the VMM driving a VP can have events injected into it;
in stage B, the vLAPIC delivers IPIs only within a partition.

## Design rationale

- **Devices stay in the VMM**, in the root's user space, so hv has no device emulation (PLAN.md §2.1).
- **hv fetches the instruction bytes** because it already holds the child's paging state and EPT, so a single exit
  carries everything the emulator needs. Decoding and emulation stay out of hv.
- **Stage A first** reuses OpenVMM's APIC emulation and gets children running early. Stage B then moves timers,
  IPIs, and EOIs into hv for latency, with proofs.

## Open points

- The exit-message layout, TLFS-style or native, which is still open with the owner, and how the VMM hands back
  instruction completions (`openvmm-backend-spike`, `hv-abi-v0`).
- Whether the VMM ever sees interrupt-window or NMI-window exits (`openvmm-backend-spike`).
- What hv reports when the instruction fetch itself faults (`guest-pt-walker`, `hv-abi-v0`).
- Stage B's timer path without the VMX preemption timer, which nested VMX doesn't offer (`vlapic-hv`).
- The hv-ctl device contract (`vlapic-hv`).

Related: [partitions and the world switch](partitions-and-world-switch.md), [hypercall interface](hypercall-interface.md),
[root-side software](root-software.md).
