# The virtualization interface

Plan: §5 (crate roles) and the `virt-arch-abstraction` entry in §9.4, with §4.3–§4.6, the nested-VMX gate
([nested-probe.md](../nested-probe.md)), and the `vmx-enable`, `root-vmx`, and `svm-backend` entries.

hv's VP, exit, and world-switch logic is written once, against an arch-neutral interface. A **backend** implements
the interface for one virtualization extension: VMX (`hv-vmx`), and SVM (`hv-svm`), which is in progress (M8,
[SVM backend](svm-backend.md)). The routing of exits, the priorities of event injection, the INIT/SIPI handling, and
their proofs therefore exist once, above both backends.

## Components

```mermaid
flowchart TB
    subgraph CORE["hv core (arch-neutral)"]
        WS["World switch and run loop"]
        EH["Exit handlers"]
        AP["INIT/SIPI state machine"]
        PM["Partition and address-space managers"]
    end
    subgraph IF["Virtualization interface"]
        CAP["Capabilities"]
        CB["Control blocks"]
        PR["Processors"]
        EX["Exits and routing"]
        EV["Events and windows"]
        NP["Nested-paging formats"]
        FL["Invalidation"]
        SG["AP signals"]
    end
    subgraph BE["Backends"]
        VMX["VMX: VMCS, EPT, INVEPT/INVVPID"]
        SVM["SVM (M8): VMCB, NPT, ASIDs"]
    end
    SPEC[("Abstract model (hv-spec)")]
    CORE --> IF
    IF --> VMX
    IF -.-> SVM
    IF -. "spec hooks" .-> SPEC
```

| Part | Responsibility | VMX | SVM |
|---|---|---|---|
| Capabilities | What a backend offers: forced and available intercepts, how runs are time-bounded, a halted state, optional features | Capability MSRs | CPUID leaf 8000_000Ah |
| Control block | One VP's guest state and controls, through typed accessors with exact effects | The VMCS, plus the registers it lacks | The VMCB, plus the registers it lacks |
| Processor | A CPU's virtualization context: load, clear, check, enter, flush | VMXON region and current VMCS | Host save area |
| Exits | Normalized exit reasons with their operands, and where each goes | Exit reason and qualification | Exit code and EXITINFO |
| Events | One injection per entry, and windows for the events that wait | Entry interruption information; window exiting | EVENTINJ; virtual interrupt and IRET intercepts |
| Nested paging | What a leaf of a partition's nested tables means: rights and a memory type | EPT | NPT |
| Invalidation | Dropping cached translations by partition, by VP, or all | INVEPT, INVVPID | The TLB control at VMRUN, without flushes by ASID |
| AP signals | INIT and SIPI as hv-level signals | x2APIC ICR intercept | The same |

## Capabilities and the nested-VMX fallbacks

The interface treats every feature that nested VMX lacks as optional, so hv runs under QEMU/WHPX on its fallbacks:
- **Intercepts:** a backend may force some exits on (nested VMX forces HLT, MWAIT, and MONITOR exiting) and may lack
  others (WBINVD exiting). Every control block has the forced intercepts on, only available ones, and NMI exits,
  since hv owns the physical NMIs, which carry its kicks
  ([root partition](root-partition.md#the-nmi-policy-mailboxes-and-kicks)). A child's block also has hv's own on,
  whatever its VMM asks: external interrupts, #AC, #DB, RDPMC, CR8 accesses, HLT, MONITOR, and MWAIT
  ([exits and interrupts](exits-and-interrupts.md)). hv answers RDPMC with #GP: the PMU stays hidden from children,
  and in kernel mode RDPMC would read the CPU's counters. CR8 is the CPU's TPR, which belongs to the root: a child
  that set it could mask the interrupts that end its runs. A child's HLT exits on bare metal too, where nothing
  forces it: hv completes it, and the VMM, which owns a child's halts, learns of each one, so a child's VP never
  halts in its block. Its MONITOR and MWAIT exit too, and raise #UD, since its CPUID hides them, so no child takes
  its CPU out of C0 itself (CVE-2022-27672, [threat model](../threat-model.md)).
- **Bounded runs:** a guest timer (the VMX preemption timer) where available; otherwise external-interrupt exits,
  so the root's own LAPIC timer ends every child run. Nested VMX and SVM use the fallback.
- **Halted state:** where the backend has one, hv resumes a halted root VP in the guest; a child's VP never halts
  there. VMX's HLT activity state counts only when no hypervisor runs below hv (CPUID.1:ECX[31] clear): WHPX
  advertises it, but every VM entry in it fails as invalid guest state. Without a halted state, a halted VP
  re-enters active, past its HLT, so under nesting the root's idle loop spins through HLT exits, which only
  development and test runs see.
- **Native instructions:** RDTSCP, INVPCID, XSAVES, and the user-wait instructions run in a guest only where the
  backend enables them (VMX's secondary controls; they raise #UD otherwise). hv hides the others from guests' CPUID.
  Children never get the user-wait instructions: hv doesn't switch the register whose time limit ends their waits
  and shows in their result (IA32_UMWAIT_CONTROL). A child's XSAVES and XRSTORS reach only its own state
  components: hv switches IA32_XSS, which VM transitions don't, at every world switch.
- **Never required:** APIC virtualization, posted interrupts, control-block shadowing, and dirty logging.
- **SVM without its optional assists** (M8): the SVM backend does without next-RIP saving, decode assists, flushes by
  ASID, and virtual NMIs, which QEMU's software emulator doesn't offer, so CI can run its scenarios there; a manual
  run on an AMD host checks how it invalidates (owner decision, 2026-12-03).
- The capabilities are the same on every CPU (the intersection over hybrid cores), so a VP migrates with its
  controls. Entry validity is still checked per CPU.

## Control blocks and processors

A control block holds one VP's registers, activity, event blocking, pending injection, windows, intercepts, guest
timer, and translation tags, plus three controls that come from its partition: an **intercept filter** (which MSR
accesses and which ports exit; VMX's MSR and I/O bitmaps), which blocks share, **CR0/CR4 ownership** (the bits hv
owns and what the guest reads for them), and the **TSC offset**, which the guest's TSC adds to the CPU's (the
partition's offset; 0 for the root). An access that the filter intercepts never runs natively, and an MSR outside
the filter's ranges always exits. A MOV to CR0 or CR4 exits exactly when its operand, the register's low 32 bits
outside 64-bit mode, would change an owned bit from what the guest reads for it, and LMSW and CLTS likewise
(`Owned::write_exits`, `lmsw_exits`, and `clts_exits`); reads of CR0 and CR4 never exit, and the other writes run,
and leave the owned bits. A processor reports no other access to them as an exit, and none to CR0 outside CPL 0, or
in virtual-8086 mode, where it faults first (`Guest::cr_exit_ok`, `Guest::cpl0`), and reports an access to CR8 only
as a MOV, since LMSW and CLTS write only CR0. Only reads of the TSC are offset, so a child's filter intercepts writes
to it, and the guest timer counts in the CPU's TSC. hv reads and writes a block only through typed accessors. A
processor loads, clears, and enters blocks on its CPU.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Inactive: created
    Inactive --> Active: load on CPU c
    Active --> Launched: enter on CPU c
    Launched --> Launched: enter on CPU c
    Active --> Inactive: clear on CPU c
    Launched --> Inactive: clear on CPU c
    note right of Inactive
        Only an inactive block may be
        loaded on another CPU, as VMCS migration requires.
    end note
```

**What an entry requires:**
- the CPU's current block, active on that CPU;
- a block that passes the backend's entry checks for that CPU (T8). hv checks a block that it changed since the last
  exit, and the check is exact: it fails only for a block that the entry checks would refuse, so DispatchVp refuses
  exactly the VP states that the hardware would. On a canonical block, whose state beyond the view the backend
  derives from the view, with no injection planned, NMI exits on with the NMI window, and the guest outside 32-bit
  PAE paging (whose page-directory pointers the view leaves out, so hv refuses that mode in v0), the checks split
  into the block's controls with the CPU's host state, and the guest's state, which they read through its
  registers, activity, and blocking alone, with the CPU's entry capabilities.
  hv checks at boot that every CPU's entry capabilities are the bootstrap processor's, so the VP states that hv
  accepts are one set. hv keeps each block's controls well formed for the CPUs' shared capabilities (the nested
  tables' root aligned and addressable, a VP tag that the CPUs have, allowed intercepts with NMI exits, the guest
  timer only where there is one, and a usable filter), so they pass on whichever CPU runs the block. An exit leaves the block passing the checks without a trusted assumption:
  the backend checks the state that the hardware saved, and should a check fail, it puts back the state from before
  the entry and reports an unsupported exit;
- an enterable activity: active, or halted where the backend has a halted state. Never waiting for a SIPI, and never
  shut down;
- the forced intercepts on, only available ones, and NMI exits;
- for a child's block, the intercepts that a child can't turn off (external interrupts, #AC, #DB, #MC, RDPMC, CR8
  accesses, and HLT);
- for a child's block, hv's ownership of the CR0 and CR4 bits that a child must not change itself: CR0's CD and NW,
  which set how the CPU caches memory and which VM transitions never load, and the CR4 enables of Key Locker, CET,
  PKS, user interrupts, and FRED, whose state neither the transitions nor hv switch for children; and its ownership of
  CR4.MCE, with the bit set, so that a machine check in the child exits. The backend fixes whether a block is a child's
  when it creates the block.

**What a run promises:**
- it changes only the guest's own registers, activity, and blocking, and consumes the injection: delivered, or
  reported as interrupted by the exit. The controls stay as hv set them;
- it ends only in an exit that the block's controls enable;
- a **gated entry** runs nothing: when a kick lands after hv's last look at the CPU's pending work and before the
  guest runs, the backend abandons the entry. Nor does an entry that a machine check fails. Either way, the block
  stays as it was, its launch state included, except that the injection it planned comes back as the interrupted
  event;
- a child's run sets no bit of its IA32_DEBUGCTL, and leaves the child in the activity that it had, or active: hv
  intercepts writes of the MSR and HLT, a triple fault exits, an INIT exits from a VMX guest, and an SVM guest has no
  activity but its block's. The backend checks both in the state that the exit saved. Should a check fail, it puts
  back the state from before the entry and reports an unsupported exit, which shuts the VP down. By the SDM, only a
  machine check that the CPU can't deliver to a VMX guest gets there. Since a child's CR4.MCE is always set, that's one
  that comes while an earlier machine check is still in progress (Vol. 3B §18.3.1.2). It puts the CPU in the shutdown
  state, which the next NMI's exit saves;
- an NMI's exit and a machine check's are reported as what they are, or the processor says that it gave the exit up
  (`Processor::given_up`), as where the state that the exit saved fails a check. hv acts on both all the same: VMX's
  exit consumes the NMI, so hv's handler still takes it, and a child's machine check stops hv. SVM's exit leaves the
  NMI pending for hv's handler;
- a child runs on its own registers, in each register that the backend switches but the few that T6 names
  ([theorem coverage](../theorem-coverage.md#t6-cpu-state-isolation)): it finds what its block has for it, and at an
  exit of its own, its block then has what it left. At an exit that the backend makes itself, such as the NMI window's
  under SVM, the backend may have completed one of its instructions since, or handed it a page fault, with the address
  in CR2. Where the backend gives up on an exit, the block may have what the child found (`Processor::lemma_own`);
- the CPU caches translations only under the tag of the block's nested tables, which the processor adds to the tags
  it tracks for the CPU;
- the CPU virtualizes none of the guest's APIC: a block that passes the entry checks has each APIC virtualization
  feature off (VMX's TPR shadow, APIC-access, x2APIC, and APIC-register virtualization, virtual-interrupt delivery,
  posted interrupts, and IPI virtualization; SVM's AVIC and x2AVIC), so a child's APIC is only what hv makes of it
  through exits (`Processor::apic_unvirtualized`).

**Which registers a backend switches.** A backend says of each of the processor's registers whether it keeps each
guest's own value of it from run to run (`ControlBlock::switches`), or leaves it alone (`untouched`). Every backend
switches those that hv leaves to it, and leaves alone XCR0, the XSAVE components but CET's, `TSC_AUX`, and `IA32_XSS`,
so that hv-vp can switch them around a child's runs. Each entry takes a token of what the CPU holds in the ones of these
that a child may have (`held::Held`), and says that the guest finds it there, and what the guest leaves
(`Processor::lemma_passes`). SVM's switches the SYSCALL MSRs and `KERNEL_GS_BASE` too, and VMX's leaves them alone.
SVM's claims nothing of CET's registers, since the APM doesn't say whether VMRUN loads them, and children don't have
CET. What the processor's transitions switch is derived from hv-hwspec's model of them, and what the backend's own code
switches is a list, so this says who is responsible for a register, and not that the switch happens, which a run
promises (above; [state-switch obligations](partitions-and-world-switch.md#state-switch-obligations)).

## Exits and routing

A backend decodes every exit into a normalized exit: the reason, its operands, the instruction length, and any event
delivery that the exit interrupted. hv routes it by partition:

| Exit | At the root | At a child |
|---|---|---|
| CPUID, XSETBV, CR accesses, virtualization instructions, and other instructions that hv hides (SVM's RDPRU, and ENCLS under VMX, where the processor lets hv intercept it) | hv handles it, with #UD for the last two | hv handles it, with #UD for the last two |
| MSR accesses | hv handles it | hv, if the partition's policy covers the MSR or its stage B [vLAPIC](vlapic.md#running-a-stage-b-vp) owns it; otherwise the VMM |
| HLT | Only where nesting forces it: hv re-enters the root active, past the HLT | the VMM, once hv completes the HLT; in stage B, hv, which re-enters the VP or halts it in `hvdrv` |
| MONITOR, MWAIT, GETSEC, INVD, PAUSE, RDPMC, WBINVD, intercepted exceptions | hv's root intercepts | hv: #UD for the hidden instructions, #GP for RDPMC, or reflection |
| Port I/O, nested faults | hv: hidden ports, refused sleep requests, frames hv keeps | the VMM (MMIO with the guest-linear address where the backend reports it, and the instruction bytes once hv fetches them); in stage B, hv takes back a fault at the VP's APIC page while its vLAPIC is in xAPIC mode, and the vLAPIC serves an aligned 4-byte MOV ([vLAPIC](vlapic.md#the-assists-in-order)) |
| External interrupts | not enabled | return to the root, which takes the interrupt |
| NMIs | hv's mailbox work, or re-injection into the root | hv's mailbox work, then the VP again, unless the root's NMI, INIT or SIPI or another VP's TLB flush waits ([kicks](vlapic.md#ipis-and-kicks)): then return to the root |
| Gated entries | hv's mailbox work | return to the root |
| The hypercall instruction | hv's dispatcher (#UD from root user mode) | the VMM (Hyper-V hypercalls), but #UD from hv for one that the TLFS refuses while hv keeps the partition's hypercall page ([enlightenments](enlightenments.md#the-opt-in)) |
| Interrupt and NMI windows that hv asked for, the guest timer | inject what waits | inject what waits |
| Interrupt and NMI windows that the VMM asked for | — | the VMM, with an interruption-deliverable message |
| Native INIT | dropped; under SVM, hv fail-stops ([#SX](svm-control-blocks.md#entry-and-exit)) | dropped; under SVM, hv fail-stops |
| Triple faults, unsupported exits | platform reset | the VP stops; the VMM gets the report |
| Machine checks | #MC injected into the root, ahead of what a failed entry planned or of the delivery that the machine check cut short; a platform reset where that was another machine check, or a double fault's delivery | hv's report, then a platform reset |
| Malformed nested tables | platform reset | platform reset |

Two rules bound how long a child can keep a CPU in hv, with its interrupts off (owner decision, 2026-12-02). After hv
reflects an exception whose exit interrupted another event's delivery, as every exit of an exception-delivery loop does
(CVE-2015-5307, CVE-2015-8104), it returns the CPU to the root instead of entering the child again, and injects the
exception at the next dispatch. And after 64 exits of a child in a row that it handled itself, a kick's NMI among them,
it returns the CPU to the root as well. It also returns at a second kick's exit in a row, so that one of the root's
interrupts usually waits through two of them at most, not 64 ([ending a
dispatch](partitions-and-world-switch.md#ending-a-dispatch)). Each time, DispatchVp returns as it does for a physical
interrupt, and the root dispatches the VP again.

```mermaid
flowchart LR
    P["plan the VP's events"] --> C{"block passes<br/>the checks?"}
    C -- "no" --> R["don't enter"]
    C -- "yes" --> E["enter, run until an exit"]
    E --> X{"route the exit"}
    X -- "handle" --> H["serve it from the VP's state and policy"]
    X -- "deliver, drop, a child's NMI" --> L{"a child's 64th exit in a row<br/>that hv handled, or its<br/>second kick's in a row?"}
    H -- "otherwise" --> L
    H -- "a child's exception that<br/>cut a delivery short" --> Y["return to the root, which<br/>dispatches the VP again"]
    L -- "no" --> W{"at a child: does the root's NMI, INIT<br/>or SIPI, or another VP's flush, wait?"}
    W -- "no" --> P
    W -- "yes" --> Y
    L -- "yes" --> Y
    X -- "to the root" --> T["return to the root VP with the exit message"]
    X -- "root's NMI, hypercall" --> N["mailbox work, or the dispatcher"]
```

## Events and windows

Each entry injects at most one event: first an exception that hv reflects or a delivery that the last exit
interrupted, combined as the CPU combines them (into a double fault, for example), then a pending NMI, then the pending
interrupt. It injects only an event that the guest can take, which VM entry checks (T8), and it requests an interrupt
or NMI window for each event left waiting. A blocked NMI doesn't hold up an interrupt. A pending debug exception, a
single step or a breakpoint that DR7 enables (`event::debug_pending`, which both backends decide alike), holds up the
NMI and the interrupt but not a delivery: the entry delivers it first, and the windows bring the guest back after it
([exits and interrupts](exits-and-interrupts.md#event-injection)). An interrupt that a stage A child's CR8 holds back
stays out of the plan (`event::above_cr8`), so it's neither injected nor given a window
([stage A](exits-and-interrupts.md#child-interrupts-stage-a)).

Who owns a waiting event decides what its window does. hv's own events, such as a delivery that an exit interrupted
or an NMI that hv re-injects into the root, wait in hv, and hv injects them at the window. In stage A, a child's
interrupts and NMIs belong to its VMM, which injects only what the VP can take now and otherwise asks for a window
([exits and interrupts](exits-and-interrupts.md)). Such a window returns to the VMM with an interruption-deliverable
message, since only the VMM knows the event. In stage B, the vLAPIC's vectors and a VP's NMIs are hv's own events,
and only the VMM's PIC keeps a window at the VMM; when both wait, the PIC's goes first
([vLAPIC](vlapic.md#running-a-stage-b-vp)). An NMI or an interrupt that hv took for an entry, and that a delivery
going first then displaces before the guest ran any of its handler, goes back to its owner as an event that waits
([exits and interrupts](exits-and-interrupts.md#event-injection)).

## Nested paging and invalidation

- A nested-paging format describes a leaf by its rights and memory type (`hv-paging`'s `Nested`, whose views and
  types the interface uses as they are, with their meaning in hv-spec's terms). The generic table engine and the
  per-partition manager serve EPT and NPT alike.
- Every translation that hv creates is readable: write-only and execute-only translations are never used, so EPT
  and NPT express every right set the model allows.
- A leaf's memory type combines with the guest's PAT (EPT's ignore-PAT stays clear, §4.3). The exception is child
  RAM on a CPU without self-snoop, where hv sets ignore-PAT: the child's uncached or write-combining alias of the
  VMM's write-back mapping wouldn't stay coherent there ([ABI](../abi.md#calls), "Memory").
- CPUs cache a partition's translations under its nested-table tag, and a VP's guest-linear ones under its VP tag
  and its partition's nested-table tag together. A flush names a partition, a VP, or everything, and takes effect
  before the CPU next enters a guest. A nested-table tag is bound to one partition, and reused only after every CPU
  has flushed it (T4). A VP tag is a VP's own, which no other VP of its partition has (VMX), or serves all the
  children's VPs (SVM), because a CPU uses only the translations that it cached itself: before a CPU enters a VP,
  hv flushes the VP's tag on the CPU, unless the VP last ran on that CPU and has since not had its registers set,
  and, for the shared tag, no other VP ran on the CPU since
  ([world switch](partitions-and-world-switch.md#vmcs-migration)).
- Each processor tracks the tags under which its CPU may cache translations, and updates them exactly: an entry adds
  the block's tag, and a flush removes the tags it names. A backend can't report less than the CPU may hold, so hv
  knows when no CPU can still use a tag.

## INIT and SIPI

INIT and SIPI are hv-level signals on every platform (owner decision, 2026-12-01). hv intercepts the root's x2APIC
ICR writes and delivers INIT and SIPI to the target CPU's root VP itself. It never relies on the wait-for-SIPI
activity state, which nested VMX lacks, nor on native INIT, which nested VMX drops for a CPU that runs a guest. An
INIT for root VP 0, which runs on the bootstrap processor, resets the platform instead, as the root's triple fault
does; the diagram shows the other root VPs. INIT gives a root VP the CR4 bits that its backend fixes
(`ControlBlock::fixed`: VMXE under VMX, none under SVM), and INIT and SIPI leave CS's attributes at 93H under VMX,
as INIT does, and at 9BH under SVM, whose backend's entry checks refuse a data-type CS in real mode
([SVM control blocks](svm-control-blocks.md)). `hv_vp::signal::Init` carries both. In stage B, hv applies a child's
INIT and SIPI, which its vLAPIC resolves, the same way, and a child's VP that waits for its SIPI waits in `hvdrv`
([vLAPIC](vlapic.md#init-and-sipi)).

```mermaid
stateDiagram-v2
    direction LR
    Running: Active or halted
    Parked: Waiting for a SIPI, its CPU parked in hv
    Stopped: Shut down
    Running --> Parked: INIT
    Stopped --> Parked: INIT
    Parked --> Parked: INIT
    Parked --> Running: SIPI, at the vector's page
    note right of Running
        A SIPI to a VP that
        isn't waiting is lost.
    end note
```

## Verification

- Contracts are stated over a ghost view of each control block and CPU. A backend proves them against the hardware
  models (VMX: hv-hwspec's VMCS, entry-check, and TLB models), with no trusted assumption: it checks the guest state
  that an exit saved before it reports the block valid again.
- Spec hooks tie the interface to the abstract model: each exit's routing agrees with the model's exit relation (an
  exit that hv serves, or one that returns the CPU to the root); a fresh injection is the model's injection of a
  pending event; INIT and SIPI are the model's INIT and SIPI steps; hv enters only VPs that the model lets run; and a
  partition flush is the model's flush of that partition (T4).
- A mock backend runs the generic code in host tests, and checks every precondition as it goes.

## Design rationale

- **One interface above both backends:** the policy (routing, injection priorities, INIT/SIPI, invalidation rules)
  and its proofs exist once, and the SVM backend adds only the hardware mapping.
- **Normalized exits, separate from the exit messages:** hv's exits carry what its handlers need; the messages that
  VMMs read keep the TLFS layouts ([hypercall interface](hypercall-interface.md)).
- **Typed accessors with exact effects** rather than raw control-block fields, so the generic code's proofs don't
  depend on VMCS or VMCB encodings.

## Open points

- The naming between a block's registers and the model's register identifiers, which the ABI's register calls
  define (`hv-abi-v0`, `world-switch`).
- Creating control blocks from deposited frames (`world-switch`, `hypercall-core`).
- The nested-paging format as an extension of the shared table format (`ept-manager`).
- The SVM entry-check model and its mapping of these contracts (`svm-backend`).

Related: [partitions and the world switch](partitions-and-world-switch.md), [exits and interrupts](exits-and-interrupts.md),
[memory](memory.md), [boot](boot.md), [verification](verification.md).
