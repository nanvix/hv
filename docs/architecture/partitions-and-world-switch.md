# Partitions and the world switch

Plan: §4.4, with details from the `world-switch`, `hvdrv-module`, and `perf-hardening` entries in §9.4.

A child partition is an address space (its EPT), a set of VPs, its policies (a CPUID policy for each VP and an MSR
policy for the partition), and one TSC offset, which all its VPs share. The root sets it as a partition property,
or by writing any VP's TSC register: hv then moves the offset so that this VP's TSC reads as the value written, and
every other VP's TSC moves with it, as in Hyper-V.
One VMM process in the root drives it. Its VPs run only when the root dispatches them.

## The dispatch model

Child VPs are **dispatched by the root**, KVM-style: a VMM thread issues the `DispatchVp` hypercall, through
`hvdrv`, on its current CPU. hv runs the VP on that CPU until an exit needs the root.
- Linux schedules the VP threads. Dedicated cores come from `isolcpus` and affinity, and overcommit comes from the
  Linux scheduler. SMT is off by default; with the explicit SMT opt-in, isolation between siblings comes from core
  scheduling.
- hv has no scheduler and no run queues.
- Any physical interrupt ends the dispatch. While a child runs, external-interrupt exiting is on and
  acknowledge-on-exit is off, so the interrupt stays pending, and the root takes it natively once it re-enables
  interrupts. Signals, IPIs, and rescheduling work as they do with KVM.
- A child can't keep a CPU from exiting, either: hv always intercepts #AC and #DB, whose delivery a child could
  otherwise make loop forever ([exits](exits-and-interrupts.md#exit-routing)).

**Why** (PLAN.md §2.2): the alternatives were hv-scheduled dedicated cores, an hv scheduler, or both. Root dispatch
keeps scheduling out of the verified core, reuses Linux's scheduler with its pinning and overcommit, and gives
OpenVMM the KVM-like semantics its backends expect. A child's progress depends on the root's scheduling, but the
root is trusted by its children anyway.

## Partition lifecycle

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Configuring: create
    Configuring --> Configuring: properties, memory, VPs, policies
    Configuring --> Finalized: finalize
    Finalized --> Finalized: dispatch VPs, change mappings, delete VPs
    Configuring --> [*]: delete, once it has no mappings and no VPs
    Finalized --> [*]: delete, once it has no mappings and no VPs
```

A partition is deleted only once it's empty: `DeletePartition` fails with `OBJECT_IN_USE` while the partition still
has a GPA mapping or a VP. So the root first unmaps the child's memory, through the [unmap protocol](memory.md), and
deletes its VPs, each of which must be idle. Then it deletes the partition, whose remaining metadata pages go back
to hv's pool, and withdraws what it deposited ([teardown](hypercall-interface.md#tearing-down-a-child)). Every step
is a bounded call, and hv has no "deleting" state. ABI v0 fixes which calls are valid in which state.

## The run loop

`hvdrv` runs this protocol in the VMM thread's context:
1. Disable preemption, then interrupts.
2. Check for pending signals, a pending reschedule, and the `immediate_exit` and kick flags.
3. Mark this CPU "in child", which also holds off CPU hotplug.
4. Issue `DispatchVp`.
5. Clear the per-CPU mark, re-enable interrupts (a pending physical interrupt is taken here), re-enable
   preemption, and loop.

```mermaid
sequenceDiagram
    autonumber
    participant V as VMM thread
    participant D as hvdrv
    participant H as hv
    participant C as Child VP
    V->>D: run the VP
    loop until an exit needs the VMM
        Note over D: disable preemption, then interrupts
        Note over D: a signal or immediate_exit returns EINTR,<br/>a pending reschedule yields first
        Note over D: mark this CPU "in child"
        D->>H: DispatchVp
        Note over H: claim the VP, save the root,<br/>load the child, mitigations
        H->>C: VM entry
        loop exits that hv handles itself
            C->>H: VM exit
            H->>C: VM entry
        end
        C->>H: VMM-bound exit or physical interrupt
        Note over H: save the child, VMCLEAR, mitigations,<br/>restore the root, release the VP
        H-->>D: return to the root
        Note over D: clear the mark, enable interrupts<br/>(a pending interrupt is taken here),<br/>enable preemption
    end
    D-->>V: exit message in the run page
```

## VP run ownership

`DispatchVp` doesn't take the lock that serializes the partition, memory, and other VP calls. It finds the VP in a
directory that hv allocates at boot and never frees, with an entry per slot of the partition table: the child's
phase, and a run-owner word per VP, which dispatches change atomically. The partition calls keep the phases in step
with the partition table, under the lock, and a VP of a child in setup never runs.

A verified, atomic state machine guarantees that a VP never runs on two CPUs at once:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Idle: VP created
    Idle --> Running: DispatchVp on CPU c claims it
    Running --> Idle: return to the root on CPU c
    Idle --> [*]: VP deleted
    note right of Running
        Running records CPU c. A concurrent
        DispatchVp for the same VP is refused.
    end note
```

## State-switch obligations

On every world switch, hv saves the outgoing partition's state and loads the incoming one's. The obligations are
generated from the same CPUID/MSR allowlist that defines what a child may see:
- general registers, FS and GS bases, `KERNEL_GS_BASE`, the syscall MSRs, PAT, `DEBUGCTL`, the debug registers,
  CR2, `TSC_AUX`, and `SPEC_CTRL`;
- XSAVE and XSAVES state, including `IA32_XSS` and PKRU; XFD and `XFD_ERR`; PKRS;
- CET: the VMCS CET fields or MSRs, plus the shadow-stack pointers.

VM entries and exits switch part of this themselves: RSP, RIP, RFLAGS, CR0, CR3, CR4, the segment and
descriptor-table registers, the SYSENTER MSRs, the FS and GS bases, and, as hv's child controls load and save
them, DR7, `DEBUGCTL`, PAT, and EFER. The backend's entry and exit path switches `SPEC_CTRL` at every entry and exit,
so hv always runs with its own. hv switches the rest that a child can reach in software: the other general
registers, CR2, DR0 to DR3 and DR6, XCR0, the XSAVE components that a child may enable (x87, SSE, AVX, AVX-512,
and PKRU), the syscall MSRs, `KERNEL_GS_BASE`, `TSC_AUX`, and `IA32_XSS`, which XSAVES and XRSTORS use.
Everything else that a child could reach exits or stays hidden: CR8, the MSRs that hv handles, CR0's cache
controls, which hv owns, and, in v0, AMX (with XFD), PKS, CET, and the user waits (WAITPKG). The proof checks the
split against the hardware model of VM transitions (T6).

A feature stays masked until every register, VMCS field, reset value, and migration rule for it is implemented and
tested. PT, LBR, and the PMU stay hidden from children until then. XSAVE areas are sized for the maximum over all
supported features, never from the size for the current XCR0, which changes at run time (and which QEMU 11.1 under
WHPX misreports).

## Speculation mitigations

Every partition change applies IBPB, VERW where needed (RFDS affects the Alder Lake E-cores), an RSB fill, and the
BHI mitigation. Each CPU chooses them from its own CPUID and `IA32_ARCH_CAPABILITIES`, since a hybrid CPU's core
types enumerate differently:

| Mitigation | Where the CPU needs it | When |
|---|---|---|
| IBPB | Wherever it has IBPB | Before entering a child after the root, and the root after a child: the root runs as a guest too, and enhanced IBRS doesn't separate one guest from another |
| L1D flush | L1TF affects it, and VM entries don't skip the flush | Right before every entry into a child |
| VERW | Its buffers or register files can leak (MDS, TAA, MMIO stale data, RFDS), and VERW clears them | As the last instruction before every entry into a child |
| RSB fill | Always | After every exit from a child, before hv's first return |
| BHI | BHI affects it | `BHI_DIS_S` in the speculation controls that hv runs with, where the CPU has it; else a branch-history clear after every exit from a child |

SMT is off by default: partitions run on one hardware thread per core, and hv parks each sibling
after starting it once ([boot](boot.md)), so no sibling thread runs another partition. Enabling SMT is an explicit
opt-in, and then isolation between siblings comes from Linux core scheduling of the VP threads, which is part of the
root's configuration. These mitigations aren't covered by the proofs; see the [threat model](../threat-model.md).

## VMCS migration

A VP's VMCS can move between CPUs, because its VMM thread can.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Clear: allocated
    Clear --> Active: VMPTRLD on CPU c
    Active --> Launched: VMLAUNCH
    Launched --> Launched: VMRESUME
    Active --> Clear: VMCLEAR on CPU c, acknowledged
    Launched --> Clear: VMCLEAR on CPU c, acknowledged
    Clear --> [*]: VP deleted
```

- hv starts with a VMCLEAR on every return to the root, so every dispatch begins in `Clear` and the VMCS may load
  on any CPU.
- Launch state (VMLAUNCH versus VMRESUME) is tracked per VMCS. A VMCS may only be loaded on a new CPU after the
  old CPU acknowledges its VMCLEAR.
- A VPID is reused only after every CPU has invalidated it (T4); an explicit INVVPID policy implements that.
- Later, `perf-hardening` replaces the VMCLEAR on every return with a lazy cross-CPU VMCLEAR, requested through
  the old CPU's mailbox; the acknowledgment rule stays the same.

The root's VMCS on each CPU never moves.

## Invariants

- A VP runs on at most one CPU, and a VMCS is active on at most one CPU.
- hv only enters a partition with VMCS state that passes the modeled VM-entry checks (T8).
- No partition can observe another partition's register state across world switches (T6).
- Every partition change applies the speculation mitigations.

## Open points

- Which partition calls are valid in which lifecycle state (`hv-abi-v0`).
- VPID allocation and the INVVPID policy (`world-switch`; `perf-hardening` tunes VPID use).
- The order in which features leave the mask, as their switch obligations land (`world-switch` and later).
- How a root NMI that arrives while a child runs reaches the root (`world-switch`).

Related: [memory](memory.md), [exits and interrupts](exits-and-interrupts.md), [verification](verification.md).
