# Partitions and the world switch

Plan: §4.4, with details from the `world-switch`, `hvdrv-module`, and `perf-hardening` entries in §9.4.

A child partition is an address space (its EPT), a set of VPs, its policies (a CPUID policy for each VP and an MSR
policy for the partition), and one TSC offset, which all its VPs share. The root sets it as a partition property,
or by writing any VP's TSC register: hv then moves the offset so that this VP's TSC reads as the value written, and
every other VP's TSC moves with it, as in Hyper-V. A VP that runs meanwhile reads the new offset from its next entry,
since hv loads the partition's offset before each one.
One VMM process in the root drives it. Its VPs run only when the root dispatches them.

## The dispatch model

Child VPs are **dispatched by the root**, KVM-style: a VMM thread issues the `DispatchVp` hypercall, through
`hvdrv`, on its current CPU. hv runs the VP on that CPU until an exit needs the root.
- Linux schedules the VP threads. Dedicated cores come from `isolcpus` and affinity, and overcommit comes from the
  Linux scheduler. SMT is off by default; with the explicit opt-in (`smt` in `hv.toml`), isolation between siblings
  comes from the root's core scheduling of each partition's VMM.
- hv has no scheduler and no run queues.
- Any physical interrupt ends the dispatch. While a child runs, external-interrupt exiting is on and
  acknowledge-on-exit is off, so the interrupt stays pending, and the root takes it natively once it re-enables
  interrupts. Signals, IPIs, and rescheduling work as they do with KVM.
- A child can't keep a CPU away from the root, either: hv always intercepts #AC and #DB, whose delivery a child
  could otherwise make loop forever ([exits](exits-and-interrupts.md#exit-routing)), and it bounds how long a
  dispatch stays in hv ([below](#ending-a-dispatch)).
- Whatever its VMM asks for, a child runs with the intercepts that keep hv in control of the CPU: physical
  interrupts, NMIs (hv's cross-CPU kicks are NMIs), #AC and #DB, CR8 accesses (a child's task priority is
  virtual, and the root owns the physical one), RDPMC (the PMU stays hidden from children), and HLT (its VMM owns
  its halts in stage A, and `hvdrv` in stage B).

**Why** (PLAN.md §2.2): the alternatives were hv-scheduled dedicated cores, an hv scheduler, or both. Root dispatch
keeps scheduling out of the verified core, reuses Linux's scheduler with its pinning and overcommit, and gives
OpenVMM the KVM-like semantics its backends expect. A child's progress depends on the root's scheduling, but the
root is trusted by its children anyway.

## Partition lifecycle

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Setup: create
    Setup --> Setup: properties, memory, VPs, policies
    Setup --> Finalized: finalize
    Finalized --> Finalized: dispatch VPs, change mappings, delete VPs
    Setup --> [*]: delete, once it has no mappings and no VPs
    Finalized --> [*]: delete, once it has no mappings and no VPs
```

A partition is deleted only once it's empty: `DeletePartition` fails with `OBJECT_IN_USE` while the partition still
has a GPA mapping or a VP. So the root first unmaps the child's memory, through the [unmap protocol](memory.md), and
deletes its VPs, each of which must be idle. Then it deletes the partition, whose remaining metadata pages go back
to hv's pool, and withdraws what it deposited ([teardown](hypercall-interface.md#tearing-down-a-child)). Every step
is a bounded call, and hv has no "deleting" state. ABI v0 fixes which calls are valid in which state, and a call
that the partition's state doesn't allow fails with `INVALID_PARTITION_STATE` ([ABI](../abi.md#calls)).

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
        loop exits that hv handles itself, within its bound (below)
            C->>H: VM exit
            H->>C: VM entry
        end
        C->>H: an exit that ends the dispatch (below)
        Note over H: save the child, VMCLEAR, mitigations,<br/>restore the root, release the VP
        H-->>D: return to the root
        Note over D: clear the mark, enable interrupts<br/>(a pending interrupt is taken here),<br/>enable preemption
    end
    D-->>V: exit message in the run page
```

## Ending a dispatch

hv returns the CPU to the root when an exit needs the VMM or a physical interrupt arrives. An NMI doesn't end a
dispatch by itself: hv serves the cross-CPU requests that its kicks carry, and enters the child again, unless one of
these is waiting:
- **something that hv owes the root on that CPU:** an NMI that no request explains, which becomes a pending virtual
  NMI of the root, or an INIT or a SIPI for the CPU's root vCPU. The root takes it when hv enters it again;
- **another VP's TLB flush,** which waits until this VP has left its run;
- **an INIT or a SIPI for the VP itself,** which its next dispatch applies;
- **a deadline of the VP's timer that `hvdrv`'s timer would miss,** as after a new TSC offset, so that `hvdrv` arms its
  timer again.

hv looks for the first two before it plans each entry, once it has opened the CPU's entry gate if it was closed, and
finds the other two as it plans. Whoever has something for the VP or for the root there closes that gate before the
kick ([kicks](vlapic.md#ipis-and-kicks)). If that happens between the plan and the entry, the closed gate holds the
entry back, and hv returns without having run the child again. An unmap's kick closes no gate, since hv's NMI handler
does its work. hv also returns in three more cases, so that neither a child nor whoever kicks its CPU can keep a
physical CPU in hv:
- **After it reflects an exception whose exit interrupted the delivery of another event**, as the exit's
  IDT-vectoring information reports. hv combines the two as the processor would
  ([exits](exits-and-interrupts.md#exit-routing)), leaves the result pending, and returns instead of re-entering the
  child. An exception during a double fault's delivery combines into a triple fault, which goes to the VMM like any
  other. A loop in which each delivery raises the next #AC or #DB (CVE-2015-5307, CVE-2015-8104) thus returns to
  the root at every turn, where Linux takes its pending interrupts and can reschedule.
- **After 64 exits in a row that it handled itself**, whatever they were, as defense in depth. A kick's NMI is one of
  them, so kicks without end can't keep a CPU in hv either.
- **At a second kick's exit in a row**, with no other exit of the child's in between. An NMI goes before an interrupt:
  if a kick and one of the root's interrupts wait for the same entry, the kick's exit comes first, and the interrupt
  waits for the next entry. While another VP sends the child's VP IPIs without a pause, kick may follow kick. With this
  return, the interrupt usually waits through two of their exits at most, not 64, which matters where an exit is slow,
  as under another hypervisor. But the entry itself can make another exit in between, before the VP runs any code: a
  nested fault as hv injects an event, or hv's own interrupt window. Then the row starts again, and the bound of 64
  holds. A VP that takes an interrupt for each kick makes another exit in between, for its EOI. So this return costs it
  something only where kicks come faster than it ends their interrupts, or bring none, as an unmap's do.

In each case, hv returns with the child's state exactly as it would have re-entered it, so any event that hv was
about to inject, such as a reflected exception, stays pending, and the next dispatch continues from there. The same
holds for the returns above. `DispatchVp` reports all of these returns as `interrupted`, as after a physical
interrupt, since they carry nothing for the VMM ([ABI](../abi.md#the-run-loop)). So `hvdrv`'s run loop
dispatches the VP again once it has taken any pending interrupt and checked for signals and rescheduling. The
normal path costs nothing: an exception that the child raises outside an event's delivery, such as a single-step
debug trap, is reflected, and hv re-enters the child at once. A native INIT doesn't end a dispatch either: hv drops
it and re-enters the child, as it does for the root, since INIT and SIPI are hv-level signals and hv sends no
physical INIT once its CPUs are up. The drop counts toward the 64 exits. Nor does an EPT violation that the
partition's EPT no longer explains: a call that widens a table-backed large page's rights rewrites its entries one at
a time, so a child can fault on an access that the EPT allows by the time hv looks. hv walks the current EPT without
a lock ([memory](memory.md)) and re-enters the child if it now allows the access; the violation itself dropped the
translations that the CPU had cached for the address. This also counts toward the 64 exits.

An exception that the VMM asks for, the VP's pending event 0 (an emulator's #PF or #GP, say), starts the next
dispatch as a reflected exception would: hv-vp makes it the delivery that the first entry makes, with its error
code except in real mode, where no exception pushes one, and its parameter as the payload, CR2 for a #PF and DR6's
conditions for a #DB (B0 to B3, BLD, BD, BS, BT, and RTM, active high as in VMX's pending debug exceptions; hv
ignores a #DB parameter's other bits). The event then reads as not pending, and the pending interruption holds it
until its delivery completes, so a VP never holds both. A dispatch refuses a VP that the VMM gave both
(`INVALID_REGISTER_VALUE`), before it takes the run page's inputs, and one whose first delivery VM entry couldn't
make (`INVALID_REGISTER_VALUE` too), before it takes the event: an exception that, outside real mode, pushes no error
code where its vector pushes one, or the reverse, or that pushes one in real mode. Some CPUs (IA32_VMX_BASIC[56])
take such a delivery, but hv refuses it on every CPU.

A machine check that hits a child, at an exit or during an entry, ends the dispatch differently: every child
intercepts #MC, and hv stops, through its fatal path ([crash diagnostics](crash-diagnostics.md#machine-checks)).

## What a dispatch accepts

`DispatchVp` enters a VP only in a state that it accepts, and fails without entering it otherwise
([ABI](../abi.md#calls)):
- **The VP:** its partition is finalized, and the VP is idle and not shut down (`INVALID_VP_STATE`). A VP that a
  triple fault shut down stays that way until its VMM writes its activity state, as a reset does.
- **Each value:** the calls that set registers or state check each value on its own, against reserved bits and the
  VP's CPUID features. The checks that tie registers together, as VM entry's do, wait for the dispatch, so a VMM can
  restore a VP's state in any order.
- **The state as a whole:** the registers, with the VMM's dirty values, and the activity must be a state that the
  platform's CPUs can enter with hv's controls, which hv fixes at boot (`INVALID_REGISTER_VALUE`). The abstract
  model holds that as one set of enterable states, so it stays free of VMX, and the backend's checks refine it
  (owner decision, 2026-12-03). The backend keeps every other input of the entry checks in a canonical form, so
  acceptance depends only on the registers and the activity (T8).
- **No 32-bit PAE in v0:** a VP with paging and PAE on but IA-32e mode off isn't accepted (owner decision,
  2026-12-03): entering it would need its page-directory pointers, which hv would have to load from guest memory,
  as MOV to CR3 does. A 64-bit guest passes from protected mode without paging straight into IA-32e mode, so it
  never stops there.

## VP run ownership

`DispatchVp` doesn't take hv's lock ([hypercall interface](hypercall-interface.md#calls-and-their-guarantees)),
which an unmap holds while it waits for other CPUs, so a verified, atomic state machine decides who owns a VP's
state. Each VP has a word in a directory that hv allocates at boot and never frees, with an entry per partition
identifier, and `DispatchVp` reads it without the lock. The partition calls keep each entry's phase in step with
the partition table, under the lock, and a VP of a child in setup never runs:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Setup: CreateVp
    Setup --> Idle: FinalizePartition
    Setup --> [*]: DeleteVp
    Idle --> Held: a call holds it, or a dispatch checks it
    Held --> Idle: the call is done, or the checks fail
    Held --> Running: the checks pass, on CPU c
    Running --> Idle: return to the root, after VMCLEAR on CPU c
    Running --> Shut: a triple fault, after VMCLEAR on CPU c, through the call's lock
    Held --> Running: a dispatch finds it shut down
    Shut --> Held: the call that keeps its token holds it
    Held --> [*]: DeleteVp
```

- One owner at a time holds a VP's state: the partition calls while its partition is in setup or while they hold
  it, or the CPU that runs it. So a VP never runs on two CPUs at once, nor while a call reads or writes its state.
- A dispatch holds the VP while it checks it, and runs it only if the checks pass, so no call sees a VP running
  whose dispatch then fails. A call that finds the VP held waits for the dispatch's checks, and a dispatch that finds
  it held waits for the call; both are bounded. A dispatch, or a call that needs an idle VP, fails if it finds the VP
  running.
- A dispatch that fails changes nothing, as the ABI says of every failed call. The entry checks must see the
  register-page fields that the VMM changed, so hv-vp writes them into the VP's state first, and puts back what they
  replaced if the checks fail. Only a dispatch that succeeds clears their dirty bits and queues the run page's
  injection, whether or not its run enters the VP.
- A VP that a triple fault shut down parks as `Shut`, behind a token: the dispatch hands the VP back still claimed as
  running on its CPU, and DispatchVp's glue parks it shut through the partition calls, under their lock, which keep
  the token. A dispatch refuses a `Shut` VP, and only the call that keeps its token holds it again, for the state
  that it parked, as when the VMM writes its activity state to make it active again. So while a call holds the
  lock, a shut-down VP's state changes only by that call, apart from the events that `AssertInterrupt` adds and, in
  a stage B partition, what the IPIs of the partition's running VPs do at its APIC side: they write its vLAPIC's
  registers and add pending events, and an INIT that latches drops a latched SIPI. hv-spec's model bounds such a
  VP's pending events the same way (`env::shut_run`): the VP port marks the side with the events as it holds it,
  which leaves the side clean, and every other write but a delivery marks it dirty, so the port's next hold of the
  shut-down VP finds those events still pending, but a latched SIPI, and maybe more (#2185). None of them is the
  VMM's PIC's: the side never holds one, and the model's only sources of one are DispatchVp's injection from the run
  page, which a shut-down VP doesn't get, and an `Untake` at the VP that a CPU runs, which an idle VP isn't (#2278).
- `AssertInterrupt` needs no owner, so it works whatever the VP's state ([ABI](../abi.md#calls)): a VP's pending
  events live in the directory, outside the state that an owner holds, where any CPU adds one atomically, and hv
  injects it at a later entry, once the VP can take it. Before each entry, the CPU that runs the VP reads the
  pending events as they all were at one moment, rereading them until two reads agree, so it injects the event
  that comes first at that moment; only that CPU removes a VP's events, those that it injects, and a VP starts
  with none.
- An idle VP's state is parked: its VMCS is clear, so any CPU may load it ([below](#vmcs-migration)).
- The directory's words outlive the VPs, whose state lives in pool frames that `DeleteVp` releases (the VP's
  record, with its VMCS shadow and the registers that hv switches in software, its XSAVE area, and its CPUID table),
  so a racing dispatch never touches a freed frame.

## State-switch obligations

On every world switch, hv saves the outgoing partition's state and loads the incoming one's. The obligations are
generated from the same CPUID/MSR allowlist that defines what a child may see:
- general registers, FS and GS bases, `KERNEL_GS_BASE`, the syscall MSRs, PAT, `DEBUGCTL`, the debug registers,
  CR2, `TSC_AUX`, and `SPEC_CTRL`;
- XSAVE and XSAVES state, including `IA32_XSS` and PKRU.

VM entries and exits switch part of this themselves: RSP, RIP, RFLAGS, CR0, CR3, CR4, the segment and
descriptor-table registers, the SYSENTER MSRs, the FS and GS bases, and, as hv's child controls load and save
them, DR7, `DEBUGCTL`, PAT, and EFER. The backend's entry and exit path switches `SPEC_CTRL` at every entry and exit,
so hv always runs with its own, wherever the CPUs have the register. Where hv leaves it alone, a child's accesses to it
exit (`ChildFilter`), and the root's raise #GP (its MSR policy's `Config`), so no partition's value stays in it for the
next, even on a nested host that lets the register work though CPUID doesn't list it. hv-vp's dispatch runs no child
that reaches the register on a CPU that doesn't switch it. hv raises #GP for a child's accesses where the child's MSR
policy holds the register, as a CPU without it does, and its VMM gets them otherwise.
The backend also switches CR2, DR0 to DR3, and DR6, which no VM transition switches: its `run` loads a child's before
each of the child's entries and saves them after the exit, and the root gets its own back at its next entry. The VMX
backend proves that each guest finds its own there, in the general registers, and in the registers that VM entries and
exits switch: what it left, or what hv has set since. SVM's hardware switches CR2 and DR6 itself, and the SVM backend
proves the same of every register that it switches. It changes RIP, RFLAGS, DR6, and `DEBUGCTL` itself around a run, for
the events that it injects, its single steps, and the instructions that it completes, and proves that this is exactly
what each exit asks for. Of a general register, both backends speak of the bits that the guest's mode has. hv switches
the rest that a child can reach in software: the other general registers, XCR0, the XSAVE components that a child may
enable (x87, SSE, AVX, AVX-512, and PKRU), the syscall MSRs, `KERNEL_GS_BASE`, `TSC_AUX`, and `IA32_XSS`, which XSAVES
and XRSTORS use. Each dispatch reads the MSRs and writes LSTAR and CSTAR always, since they hold the root's kernel
addresses, and the others only where the CPU doesn't already hold their value, through hv-vp's verified `switch::msrs`,
which proves that the CPU holds the VP's values as the VP runs and the root's after it; `leave` takes the VP's
`IA32_XSS` from its record, since a child's accesses to it exit. XSETBV runs only where XCR0 holds another value.
Everything else that a child could reach exits or stays hidden: CR8, the MSRs that hv handles, and the features
below.

The backend and hv-vp share this work. The backend switches what the processor's transitions move, and, with its own
code around them, the other general registers, `SPEC_CTRL`, CR2, DR0 to DR3, and DR6. hv-vp switches XCR0, the XSAVE
components, and the MSRs that the backend leaves alone, around a child's runs. Under SVM, the processor's transitions
switch CR2 and DR6 too, but not `DEBUGCTL`, which is the trampoline's there. VMLOAD and VMSAVE move the syscall MSRs and
`KERNEL_GS_BASE`, which are thus the backend's ([SVM backend](svm-backend.md)). On either backend, hv-vp's proofs show
that each register on its list of those that a child reaches without an exit is the backend's to switch or hv-vp's, and
that the backend leaves hv-vp's alone (T6). What the processor's transitions switch is derived from hv-hwspec's model of
them, for the controls that hv enters with. What hv's own code switches is a list, so these proofs say who is
responsible for each register, and not that the code switches it. That's for the contracts of the code: the backend's
entry, and hv's glue, which is trusted. hv-vp proves from them that each entry of a child finds the values of its VP in
hv-spec's model, which GetVpRegisters reads, and that at an exit of the child's own, the VP then has what the child
left. That's proved of each register that a child reaches, but for a few: DR6, the bits of CR0 and CR4 that hv owns, the
XSAVE components that the VP's CPUID hides, and under SVM, RIP, RFLAGS, and `DEBUGCTL`. T6 has the exact list, and what
holds at an exit that hv may have made itself. It takes one premise: that a record can have what the CPU holds of a VP
at each exit ([theorem coverage](../theorem-coverage.md#t6-cpu-state-isolation)). The model leaves out `SPEC_CTRL` and
`DEBUGCTL`, which the ABI doesn't name, so those two hold the VP's own values, from its control block.

**The v0 feature set.** A feature stays hidden from children until every register, VMCS field, reset value, and
migration rule for it is implemented and tested. In v0, children don't see AMX and its XFD, PKS, CET (shadow stacks
and indirect-branch tracking), WAITPKG, Intel PT, LBR, or the PMU. A child reads its own `DEBUGCTL`, which stays 0,
and its writes exit. Where the partition's MSR policy holds `DEBUGCTL`, as a new child's does, hv accepts a write of
LBR and BTF and ignores both, as KVM does where it doesn't virtualize them, since hv switches no LBR stack and the
model has no `DEBUGCTL`, whose BTF VM entry's checks read, and raises #GP for any other bit, as hv-vp's proofs check.
Otherwise the VMM gets the write. A hidden CPUID bit doesn't stop a MOV to CR0 or CR4 on a CPU that has the
feature, so hv also owns, for children, CR0.CD and CR0.NW, which VM transitions don't switch, and the CR4 enables of
Key Locker, CET, PKS, UINTR, and FRED, whose state neither VM transitions nor hv switch: no child can turn them on.
hv owns CR4.MCE as well, and keeps it set while a child runs, whatever the child writes, so that a machine check that
hits the child exits to hv, which reports it ([machine checks](crash-diagnostics.md#machine-checks)). With the bit
clear, an Intel CPU would shut down instead, and some of AMD's would report a shutdown, as for a triple fault. The
child reads back its own value, and a MOV to CR4 that changes it exits: hv-vp completes it, or raises #GP, as the
processor would without the features that hv hides, and drops the VP's guest-linear translations.
hv owns PG too, so that every switch of paging, and of IA-32e mode with it, goes through hv as the root's do, rather
than happen in VMX non-root operation. A child's MOV to CR0 that changes CD, NW,
NE, or PG exits, and hv-vp applies it as the processor would: the child reads back what it wrote, while it runs with
CD and NW clear, and a write that turns paging on or off also sets IA32_EFER.LMA to LME ANDed with the new PG, and
with it the VMCS's IA-32e mode guest control at the next entry, and drops the VP's guest-linear translations. A write
that turns on 32-bit PAE paging takes effect too, but hv doesn't load that mode's page-directory pointers in v0, so
the run ends there with `INVALID_VP_REGISTER_VALUE`, as `DispatchVp` would refuse it. When a feature leaves the
mask, its obligations join the list above: XFD and `XFD_ERR` for AMX, PKRS for PKS, and for CET the VMCS CET fields
or MSRs, plus the shadow-stack pointers. The root may use CET: hv doesn't switch the CET MSRs, since its VMCSs leave
the CET load controls off, so the root's values stay in the CPU while a child runs. No child can use them: hv owns
CR4.CET for children, the children's filter makes the CET MSRs exit, and a child's IA32_XSS, which hv switches,
holds no CET bit.

XSAVE areas are sized for the maximum over all supported features, never from the size for the current XCR0, which
changes at run time (and which QEMU 11.1 under WHPX misreports).

`DispatchVp` saves the root's XSAVE components with XSAVEC into such an area, one per CPU, and loads the child's
from the child's own area, in the compacted format of the components that its CPUID enables. XRSTOR initializes
every other component that hv switches, so none of the root's values reach the child. hv zeroes the root's areas at
boot: XSAVEC writes none of the XSAVE header's reserved bytes, and XRSTOR faults unless they're zero. Children run
only where the CPU has XSAVEC and XSAVES, without which it has no `IA32_XSS` for hv to switch, `IA32_TSC_AUX`, which
hv switches too, and, if it has
protection keys, XSAVE's `PKRU` component: hv switches `PKRU` only through XSAVE, so that XRSTOR initializes it for
a child whose area doesn't hold it, and a child may set CR4.PKE whatever its CPUID says. `SetVpCpuid` refuses a table
that reports protection keys without the component, so a child whose CPUID offers them keeps its `PKRU` across runs.
hv takes the components that
it switches, and the size of every CPU's area for the root's state, from the bootstrap processor, so a CPU whose XSAVE
enumeration differs runs no children. Before it loads
anything, hv checks what the VMM may have set: an XCR0 that the child's XSETBV could load, MSR values that WRMSR
takes, a CR0 and CR4 without the bits that hv keeps clear for a child (CR0's CD and NW, and CR4's SMXE and the bits
of the features whose state nothing switches for children; hv owns CR0.NE and CR4.VMXE too, and keeps set the ones
that the backend fixes: both under VMX, as VMX operation requires, and neither under SVM, where a child runs with its
own NE; and it keeps CR4.MCE set under both), and an area that XRSTOR takes.

## Speculation mitigations

Every dispatch that enters a child applies IBPB in both directions, from the root to the child and back, as defense in
depth: enhanced IBRS doesn't separate guests, and the root is a guest of hv too. A dispatch that only finds a halted
VP still asleep runs no guest code, so it switches none of the VP's state and applies no IBPB
([vLAPIC](vlapic.md#halts-and-wakes)). Every partition change also applies VERW where
needed (RFDS affects the Alder Lake E-cores), an RSB fill, and the BHI mitigation. Each CPU chooses them from its own
CPUID and `IA32_ARCH_CAPABILITIES`, since a hybrid CPU's core types enumerate differently. Intel enumerates IBPB and the
controls of `IA32_SPEC_CTRL` in CPUID leaf 7, and AMD in leaf 8000_0008h, so hv reads both:

| Mitigation | Where the CPU needs it | When |
|---|---|---|
| IBPB | Wherever it has IBPB | Before entering a child after the root, and the root after a child |
| L1D flush | L1TF affects it, and VM entries don't skip the flush | Right before every entry into a child |
| VERW | Its buffers or register files can leak (MDS, TAA, MMIO stale data, RFDS), and VERW clears them | As the last instruction before every entry into a child |
| RSB fill | Always | After every exit from a child, before hv's first return |
| BHI | BHI affects it | `BHI_DIS_S` in the speculation controls that hv runs with, where every CPU has it; else a branch-history clear after every exit from a child, which hv's NMI entry runs too, for an NMI that comes before the exit's |
| IBRS | Every CPU has enhanced IBRS | Set in the speculation controls that hv runs with, so a guest's branch training can't steer hv's indirect branches, nor can that of a child on the core's other thread, with SMT on |

The L1D flush, VERW for those leaks, the BHI mitigation, and enhanced IBRS are Intel's. AMD's CPUs, which the SVM
backend runs (M8), have their own vulnerabilities, which go by the CPU's family, as AMD's bulletins and Linux list them;
CPUID leaves 8000_0008h and 8000_0021h enumerate the CPUs that one doesn't affect. Where AMD's papers on Branch Type
Confusion, SRSO, and TSA leave a CPU out, hv takes the strict side, as the SVM design's model 11 reads them: a family
that the BTC paper predates, such as 1Ah, counts as affected unless it enumerates BTC_NO, as do the families before 15h,
which the paper doesn't clear and which run no children on bare metal, and an IBPB drops the predicted types of branches
only where CPUID, the SRSO paper's list of models, or family 19h's SBPB says so, SRSO counts on every family without
SRSO_NO, since the SRSO paper names none, and TSA counts on every family from 19h on unless its CPUID bits say
otherwise. On those CPUs, hv chooses these as well, and the SVM backend applies them ([the SVM backend's
gate](svm-backend.md#open-points)):

| Mitigation | Where the CPU needs it | When |
|---|---|---|
| Automatic IBRS | Wherever it has it | Set in hv's `EFER` before the CPU's first guest entry, so a guest's branch training can't steer hv's indirect branches; it also clears the return predictions at every exit |
| IBRS | Every CPU has IBRS | Set in the speculation controls that hv runs with, which hv writes after every exit of every guest, since AMD's IBRS guards only against branches from before the write. It's redundant on CPUs with Automatic IBRS, but it keeps one without it that comes online later protected too. With SMT on, it also keeps a child on the core's other thread from steering hv's indirect branches |
| IBPB after exits | Branch Type Confusion (every family but 19h, without BTC_NO) or SRSO (every AMD or Hygon family, without SRSO_NO) affects it, and for SRSO, it can't reduce speculation instead: it lacks `BP_CFG`'s control, or the control doesn't read back set | After every exit from a child, before hv's first return, and before the RSB fill: a call that the child trained the processor to predict before the IBPB may leave an entry in the return address predictor (SRSO), which IBPB clears only where CPUID 8000_0008h's IBPB_RET says so |
| BpSpecReduce | SRSO affects it, and it has the control in `BP_CFG` | Set in `BP_CFG` as the CPU starts, for hv's lifetime; where the bit doesn't read back set, as under a hypervisor that drops the write, IBPB after exits takes its place |
| VERW | TSA affects it (families 19h and later, unless CPUID says otherwise) | In its memory form, as the last instruction before every entry into a child; it clears what TSA reads where the microcode has the fix |
| Serializing LFENCE | CPUID doesn't say that LFENCE always serializes | Set in `DE_CFG` as the CPU starts: every fence of hv's, such as the one where the conditional steps around an entry or exit join, relies on it |
| Zen 1's fixes | Family 17h, models 00h to 2Fh and 50h to 5Fh | The fix in `FP_CFG` against FPDSS, set as the CPU starts, and an innocuous division right before every entry into a child, against DIV0 |
| Zen 2's fixes | Family 17h, models 30h to 4Fh, 60h to 7Fh, 90h and 91h, and A0h to AFh | Set as the CPU starts: the fix in `DE_CFG` against Zenbleed, `DE_CFG2`'s suppression of predictions from the middle of a basic block, and the fix in `BP_CFG` that keeps the op cache's resources apart |

IBPB at every partition change and the RSB fill apply on AMD's CPUs too, and the IBPB before hv enters the root after
a child also keeps the child's branch training from reaching the root's VMM (VMSCAPE). hv can't use Linux's safe RET
against SRSO and Branch Type Confusion, whose return thunks stable Rust can't build, so it takes IBPB after a child's
exits instead, as Linux's `spec_rstack_overflow=ibpb-vmexit` does. A guest disables speculative store bypass through
`IA32_SPEC_CTRL`'s SSBD, which moves with its VP like the rest of the register. hv doesn't offer `VIRT_SSBD` in v0, and
the older CPUs whose only control is the family-specific `LS_CFG` are below v0's floor for AMD's CPUs, Zen 2 (the
[SVM backend](svm-backend.md)'s provisional choice): AMD's families before 17h, Zen 1 (family 17h, models 00h to 2Fh
and 50h to 5Fh), and Hygon's family 18h, which is Zen 1's design. They run the root but no children (hv-vp's verified
`Enumerated::below_floor`), and each warns so as it starts. The root's Linux finds no control there that it can use,
since the root's MSR policy denies `LS_CFG`, and reports the CPU vulnerable to speculative store bypass. The floor goes
by family and model, since a nested host may hide `IA32_SPEC_CTRL`'s controls from CPUID on any CPU, and holds on bare
metal only: under a hypervisor, which may report any family, as QEMU's TCG reports AMD's family 6, the outer
hypervisor's offer decides, under the rule for missing microcode below.

The fixes for Zen 1 and Zen 2 follow Linux's lists of models. Zen 2's fix against Zenbleed is set on every Zen 2,
although the microcode fixes Zenbleed too on recent revisions; skipping it there is a later refinement for performance.
The registers that hv sets as each CPU starts are AMD's, in the range that every guest's accesses exit for, and hv's
MSR policies keep their bits: the root's pins them, and a child's accesses go to its VMM, which can't write them. On
Zen 4 (family 19h, models 10h to 1Fh and 60h to AFh), hv also sets `BP_CFG`'s workaround for erratum 1485, as Linux
does: the root's MSR policy refuses the root's own write of it, and hv's code needs it too. hv sets each bit by a
read-modify-write that recovers from the #GP of a CPU that refuses it, then reads the bit back, and where a CPU refuses
one, hv warns and runs on. Where it refuses BpSpecReduce, the CPU also takes IBPB after a child's exits instead, and
where it refuses the serializing LFENCE, hv refuses to start, as where a CPU lacks microcode (below).
Under a hypervisor, which CPUID.1:ECX's bit 31 says, Zen 2's three fixes and Zen 4's workaround are the outer
hypervisor's, as Linux leaves them: hv doesn't write them, and warns that they're left to it.
It still sets the serializing LFENCE and Zen 1's fix there, as Linux does.

These measures need microcode: IBPB itself; on family 19h, the update that makes IBPB drop the predicted types of
branches too (IBPB_BRTYPE), without which IBPB doesn't fully mitigate SRSO, after exits or across partitions; and AMD's
fix for TSA, without which VERW clears nothing that TSA reads. Intel's need it too: IBPB, the L1D flush, and the VERW
that clears the buffers. So does the fix against Gather Data Sampling, short of taking AVX from the children. hv refuses
to start on a CPU that's known to lack a fix that it needs (owner decision, 2026-12-22). Once every CPU that runs a root
vCPU is online, and before any guest runs, the bootstrap processor finds what each CPU lacks against the vulnerabilities
that affect it (hv-vp's verified `Enumerated::gaps`). Where one is known to lack a fix, hv stops, with an error for each
such CPU that names what it lacks (`Enumerated::missing` and `SpecCtrl::refusal`, verified too). hv loads no microcode,
and drops the root's loads ([root partition](root-partition.md#intercepts)), so on a real machine, only newer firmware
brings a fix. The gaps are:
- IBRS in hv's speculation controls, or Automatic IBRS. Many Zen 2 processors list neither, such as most desktop ones
  (family 17h, model 71h), so hv doesn't start on them (provisional, orchestrator, 2026-12-23), though the IBPB after a
  child's exits keeps a child's training from hv there while SMT is off;
- IBPB;
- where SRSO affects the CPU, an IBPB that drops the predicted types of branches, since the IBPB of every partition
  change keeps a child's training from the next partition, which BpSpecReduce doesn't, and without BpSpecReduce the
  IBPB after exits keeps it from hv: the CPU enumerates IBPB_BRTYPE, or it's one of the family 17h models whose IBPB
  AMD's SRSO paper lists as doing so (00h to 7Fh and A0h to AFh, Zen 1's and Zen 2's but 90h and 91h), or, on family
  19h, `IA32_PRED_CMD` takes SBPB, whose microcode makes IBPB do it too, which hv probes as each CPU starts, as Linux
  does;
- on AMD's CPUs with ERAPS, an IBPB that clears the return address predictor (IBPB_RET), since model 11 credits the RSB
  fill there with no clear: the predictor may hold more return addresses than the fill pushes. Without it, a child's
  return addresses may reach the next partition's returns, and where hv takes IBPB after exits against SRSO, those
  that the child's training made the CPU push before that IBPB may reach hv's;
- where TSA affects the CPU, a VERW that clears what TSA reads, which the CPU enumerates outside family 19h, and which
  family 19h never says;
- an LFENCE that always serializes, by CPUID or by `DE_CFG`'s bit, where that bit doesn't read back set, as an outer
  hypervisor may drop hv's write;
- on Intel's CPUs, the L1D flush where L1TF affects the CPU; a VERW that clears the buffers where MDS or TAA does; one
  that clears the fill buffers where MMIO stale data does, which `FB_CLEAR` says, or `MD_CLEAR` with `L1D_FLUSH` on a CPU
  that MDS affects, as Linux decides; and one that clears the register files (`RFDS_CLEAR`) unless the CPU says that
  RFDS spares it, since RFDS affects only some Atom cores, which hv can't tell apart;
- on the Intel CPUs that Gather Data Sampling affects, the microcode against it, which `GDS_CTRL` reports. Without it, a
  child that runs gather instructions may infer what another partition left in the core's vector registers, which no
  VERW clears. It affects the models that Linux lists (Skylake to Comet Lake, Ice Lake, Tiger Lake, and Rocket Lake),
  where the CPU has AVX and doesn't say that it's spared (`GDS_NO`). Of the lines that hv starts on, those are the 11th
  generation's.

The fix against Gather Data Sampling is on unless software turns it off on every thread of a core. The root can do that
only where it runs on all of them: with `smt = true` in `hv.toml`, or where a core has one thread, as with
hyperthreading off in the firmware. Its MSR policy gives it `IA32_MCU_OPT_CTRL`, as Intel's guidance asks for a root
partition, and Linux sets `GDS_MITG_DIS` there where its command line has `mitigations=off` or
`gather_data_sampling=off`. The children, which trust the root, then lose that fix too. Otherwise, the thread that hv
parks keeps the fix on for its core, though the root's Linux then reports the machine as vulnerable.

hv starts on two kinds of CPU with a warning instead. One doesn't say whether it has the fix: against TSA on family 19h,
and against RFDS on Intel's CPUs, where a refusal would keep hv off CPUs with current microcode too. The other is below
v0's floor for AMD's CPUs, and runs the root but no children. Elsewhere, hv goes by what the CPU reports, even where it
may have a fix, or need none, without saying so: against MMIO stale data on an 11th-generation Core (owner decision,
2026-12-22), and against SRSO on Zen 2's models 90h and 91h.

For test setups, `hv.toml`'s `unsafe_missing_microcode = true` has hv warn rather than refuse, and run children on every
CPU above the floor, where a child may then read hv's memory, or another partition's, through the CPU's side channels.
Some outer hypervisors hide the fixes from a nested hv, as those of most of the KVM lane's runners do
([CI](../ci.md#kvm)). hv warns of the setting on every boot, and of what each CPU lacks. A CPU that comes online once hv
has started runs no guest where hv would have refused to start on it, and hv logs why.

On a CPU that Branch Type Confusion affects and that runs children, Zen 2 among them, hv also warns of the residual that
the gate names there (hv-vp's verified `Enumerated::btc_window`): a child's branch training may still redirect the steps
that the trampoline runs between the child's exit and the IBPB after it, none of them a return or an indirect branch.
AMD's paper bounds each such redirect's speculation by the early redirect, which no model states ([SVM
backend](svm-backend.md), the gate), and on Zen 2 on bare metal, `DE_CFG2`'s suppression of predictions from the middle
of a basic block leaves only those steps' branches open. With SMT on, that bound is weaker ([threat
model](../threat-model.md#residual-risks-and-known-limitations)).

On a CPU with ERAPS that SRSO affects and that runs children, where hv takes IBPB after a child's exits against SRSO,
since the CPU lacks BpSpecReduce or the control didn't read back set, hv also warns of the gate's residual for SRSO
(hv-vp's verified `Enumerated::srso_window`): a child's branch training may make the CPU push a return address at the
IBPB's own write, and model 11 credits neither that IBPB's clear of the return address predictor nor the RSB fill
with dropping it. Where BpSpecReduce reads back set, there's no such window.

Where a CPU doesn't say, hv's isolation against these side channels assumes current microcode, as it does against those
that hv can't check for, such as Branch Privilege Injection ([threat model](../threat-model.md#assumptions)). Tables of
the microcode revisions with AMD's fixes, which would tell where the microcode fixes TSA on family 19h and Zenbleed on
Zen 2, are open (#2881). TSA's VERW doesn't wait for the CPUID bit that says VERW clears what TSA reads: family 19h
never sets it, even with the fix, and a VERW without the fix is harmless. Family 19h never sets the bit for TSA's third
variant either, which doesn't affect it, so there the other two variants' bits decide. A family that AMD's bulletins
don't list gets an entry when AMD says it's affected.

hv runs with one `IA32_SPEC_CTRL` value on every CPU, which its NMI handler restores wherever the NMI lands, so a
control goes in it only where every CPU has it. hv leaves the register alone only where no CPU has it: a CPU that lacks it,
where another has it, runs no guest, since a guest's native writes of the register would otherwise stay in hv and
reach the next partition. A CPU that comes online after hv chose the value runs no guest either if it lacks one of the
value's controls, or if it has the register where hv leaves it alone. A guest's own value of the register moves with
its VP, and a child's VP moves between CPUs, so only the CPUs that enumerate the boot CPU's controls of the register run
children: elsewhere, hv's entry could fault loading a child's value with a control that the CPU lacks. They must also
enumerate the boot CPU's other facts about speculation that a child's CPUID offers, which the child relies on wherever
its VP runs: Intel's MD_CLEAR in leaf 7 and MCDT_NO in leaf 7.2, and AMD's IBPB, hints, SSB_NO, BTC_NO, and IBPB_RET in
leaf 8000_0008h's EBX. Real CPUs, hybrid ones included, enumerate the same controls on every core, so this costs no
CPU in practice. hv doesn't compare the facts of AMD's leaf 8000_0021h that OpenVMM gives a child, for the reasons in
[the AMD-V backend](svm-backend.md#leaf-8000_0021h-in-a-child).

A child's own IBPB, a write of 1 to `IA32_PRED_CMD`, exits, and hv issues it on the child's CPU, since the child's
VMM can't: the MSR holds no state to switch. A write of 0 commands nothing, and hv completes it; a write that
sets a reserved bit, a read, and any access on a CPU without IBPB raise #GP, as on the CPU, which hv-vp's proofs
check. A child's `IA32_SPEC_CTRL` is its own, which every entry and exit switches.

On AMD's CPUs that virtualize `IA32_SPEC_CTRL` (GuestSpecCtrl, CPUID Fn8000_000A_EDX[20]), VMRUN loads a guest's
value from its VMCB's SPEC_CTRL field (VMCB offset 6E0h, 2E0h in the state-save area) and #VMEXIT saves it there, while
writes outside a guest reach only hv's copy. A VP's value lives in the field there, and the entry checks refuse one
with bits outside the controls that the CPU enumerates. Elsewhere, and under TCG, it lives in the backend's own state,
hv's trampoline switches the register around every run, and the field stays 0, since the APM leaves it undefined
there. Every CPU that runs guests has the boot CPU's GuestSpecCtrl (hv-svm's `Caps::same`), so a VP's value has one
home per boot. Either way, the trampoline writes hv's value after every exit of every guest, as the IBRS row above
says.

SMT is off by default: partitions run on one hardware thread per core, and hv parks each sibling after starting it
once ([boot](boot.md)), so no sibling thread runs another partition. Enabling SMT is an explicit opt-in (`smt` in
`hv.toml`), and then isolation between siblings comes from Linux core scheduling, which is part of the root's
configuration: `hvctl` starts each partition's VMM under a core-scheduling cookie of its own, which its VP threads
inherit ([hvctl](../hvctl.md#core-scheduling)), and `hvdrv` runs a partition's VPs only under a cookie that no other
partition has ([hvdrv](../hvdrv.md#the-devhv-interface)). Each of these mitigations acts on its own thread, except that
hv's IBRS also keeps the core's other thread from steering hv's indirect branches, so hv doesn't set STIBP. The proofs
cover none of this; the [threat model](../threat-model.md#residual-risks-and-known-limitations) says what the vendors'
documents promise, and what stays open.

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
  old CPU acknowledges its VMCLEAR: the old CPU parks the VP, making it idle again, only after its VMCLEAR, and the
  next owner takes it from there.
- Under VMX, each child's VP has a VPID of its own, apart from the root's (`perf-hardening`; v0 had all children
  share one): VP i of partition p takes 3 + (p mod 255)·256 + i for its life, so no two VPs of a partition share
  one, and no two of partitions 1 to 255. VPIDs 0, 1, and 2 stay VMX root operation's, the root's, and the
  children's shared tag's, which SVM's children keep, since SVM's processors map it to ASIDs on each CPU. A CPU uses
  only the translations that it cached itself, so a dispatch invalidates the VP's VPID on its CPU (INVVPID, which
  drops combined translations and needn't touch guest-physical ones) unless the VP last ran on this CPU and, since
  then, hasn't had its registers or state set by a call. Such a call can change the VP's paging state (CR3, for
  example) without the invalidation that the guest's own change would bring, and a VM entry doesn't invalidate
  either, so each such call leaves the VP current on no CPU, which the proofs check of the setters of its registers,
  its XSAVE state and its activity. A write of hv's own PIC-origin register keeps it, and so do the VP's other writes
  from outside, none of which reaches its paging state: its TSC sets its partition's offset, its partition's page
  MSRs are the partition's, and a stage B VP's APIC registers are its virtual local APIC's. The other VPs that ran on
  the CPU meanwhile don't matter: they cached under other VPIDs, or under another partition's EPT root. Under the
  shared tag, the dispatch also invalidates it where another VP ran on the CPU last. So no VP runs with another VP's
  translations, nor with stale ones of its own.
- A VPID passes to another VP in two ways, and each CPU drops its old translations under the VPID and the nested
  root before the new VP uses them there. A VP that is deleted and created again counts as a new one: its first
  dispatch on each CPU invalidates its VPID there before it runs. And another partition's VPs, those that take the
  identifier again or are 255 identifiers apart, use a VPID only under their own partition's EPT root, which hv
  reuses only after the retire protocol has invalidated it on every CPU (T4). The proofs show that a dispatch enters
  with the VP's VPID dropped from the CPU's guest-linear tags (`Processor::linear`) wherever the rule finds the VP
  stale, and that a VP keeps its formula's VPID for its life: each VP slot has its VP's VPID for good, the formula's
  once the VP directory is told that VPs take VPIDs of their own (under VMX, the backend's constant tells it so, by
  construction), so no two VPs of a partition share one, CreateVp gives a new VP its slot's VPID and a record that
  no CPU's translations are current for, and the slots' run-owner protocol hands out and takes back a VP's state
  only under its slot's VPID, which a dispatch's run keeps from each of its entries to the next and asserts of each
  entry. That the CPU's translations under a VP's VPID are then the VP's own and current stays argued, not proven,
  for the reasons that [theorem coverage](../theorem-coverage.md#t4-unmap-and-tlb-safety) gives.
- Partitions don't rely on the VPID to stay apart: the CPU tags guest-physical translations with the partition's
  EPT root (the EPTRTA) alone, and combined translations with the VPID and the EPTRTA, and an EPT root is reused
  only after the retire protocol has invalidated it on every CPU (T4). So the VPs of partitions 255 identifiers
  apart may share VPIDs, and a bug in the VPID's flush rule could only confuse one partition's VPs, never let one
  partition use another's translations.
- Later, `perf-hardening` replaces the VMCLEAR on every return with a lazy cross-CPU VMCLEAR, requested through
  the old CPU's mailbox; the acknowledgment rule stays the same.

The root's VMCS on each CPU never moves.

## Invariants

- A VP runs on at most one CPU, and a VMCS is active on at most one CPU.
- hv only enters a partition with VMCS state that passes the modeled VM-entry checks (T8).
- No partition can observe another partition's register state across world switches (T6).
- Every partition change applies the speculation mitigations.

## Open points

- The order in which features leave the mask, as their switch obligations land (`world-switch` and later).

Related: [memory](memory.md), [exits and interrupts](exits-and-interrupts.md), [verification](verification.md).
