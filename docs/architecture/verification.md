# Verification

Plan: §6, with details from the `spec-model` entry in §9.4. The commands and the pipeline are in
[docs/verification.md](../verification.md), and the trusted items are listed in [TRUSTED.md](../TRUSTED.md).

hv is verified with Verus at maximal depth: all of hv's logic is proven, apart from a small, inventoried trusted
base. Every component lands with its proofs, so there's no separate verification phase.

## Layers

```mermaid
flowchart TB
    SPEC["hv-spec: the abstract model<br/>partitions, VPs, frame ownership, address spaces,<br/>device domains, interrupt routes, ABI semantics,<br/>theorems T1–T10"]
    HWS["hv-hwspec: trusted hardware models<br/>paging, and EPT's and NPT's walks with memory types,<br/>VMX's and SVM's entry checks and control blocks,<br/>VT-d's and AMD-Vi's tables and caches,<br/>invalidation on ghost TLBs, the speculation controls,<br/>LAPIC and IPI delivery, a register file"]
    IMPL["Implementation crates<br/>executable code, contracts, and proofs"]
    IMPL -- "concrete tables and registers, read through the models" --> HWS
    HWS -- "equal the abstract maps" --> SPEC
    IMPL -- "each hypercall and exit refines a transition" --> SPEC
```

1. **`hv-hwspec`** models the hardware that hv relies on: 4- and 5-level paging, and the EPT and NPT walks, with
   memory-type rules; the VMX capabilities and the subset of VM-entry checks that hv relies on; SVM's capabilities,
   what enabling it takes, the VMCB, VMRUN's checks, the intercepts, and what #VMEXIT reports; VT-d's root, context,
   and second-level tables, and AMD-Vi's device table, page tables, and caches; how INVEPT, INVVPID, TLB_CONTROL, and
   the IOMMUs' invalidations act on ghost TLBs and caches; the speculation controls, such as which earlier branches
   may steer an indirect branch's prediction under IBRS (`svm::predict`); LAPIC and IPI delivery; and a register-file
   model for world switches. The models are trusted: they're reviewed against Intel's and AMD's manuals, not proven.
2. **`hv-spec`** is the abstract system. Every hypercall and every exit is a state transition, and the ABI
   semantics live here too. The theorems are statements about this model.
3. **The implementation crates** prove four things:
   - **refinement:** the concrete tables in memory, read through the hardware models, equal the abstract maps;
   - a **global invariant**, preserved by every hypercall and exit handler, which implies the theorems;
   - **freedom from panics, overflow, and undefined behavior**;
   - **concurrency safety**, for the protocols below.

## The abstract model

`hv-spec` describes the whole system as one abstract state, and every hypercall, exit, and hardware step as a
transition of that state. The implementation crates refine it: their tables, read through `hv-hwspec`, equal its
maps, and each of their handlers is one of its transitions.

```mermaid
flowchart LR
    subgraph S["Abstract state"]
        F["Frame table<br/>Hv · HvPool · Root · Shared(child) · Reserved"]
        P["Partitions<br/>address space · VPs · EPT generation"]
        D["Device domains<br/>DMA translations · devices · interrupt routes"]
        C["CPUs<br/>root or child VP · flushed generations · ghost TLB"]
        I["IOTLBs"]
        B["Platform<br/>lock bits · SMT · cores · TSC frequency · partition cap"]
    end
    H["Hypercalls from the root kernel:<br/>simple calls and single reps"] --> S
    X["Exits and event injection"] --> S
    E["Hardware steps: guest execution,<br/>TLB fills, interrupts, NMIs"] --> S
```

- **Frames.** Every frame of RAM and MMIO has one owner: hv (`Hv`); hv's pool of deposited frames (`HvPool`, free
  or holding one partition's metadata); the root (`Root`); the root, with the frame also mapped into exactly one
  child (`Shared`); or the root through passthrough (`Reserved`: the root-accessible ACPI and RMRR ranges, and
  device MMIO). Frames are never shared between children. VP run pages, where hv writes exit messages, are always
  `Root`.
- **Address spaces.** The root's is the identity map over the frames it may access. A child's translates only to
  frames shared with it, each from a single guest frame.
- **Device domains.** A domain translates DMA for its devices, never beyond its owner's address space. The root's
  identity domain covers the root's address space below the end of the memory that the platform describes (the
  first 4 GiB, RAM, hv's regions, and the RMRRs), child memory included: children trust the root, so below that end
  its devices are kept only from hv's frames and its pool ([boot](boot.md#vt-d-first)).
- **Run ownership.** A child VP runs on at most one CPU, and each CPU runs its root VP or the one child VP that root
  VP dispatched.
- **Invalidation.** CPUs cache translations under their partition's tag. A call that removes translations or rights
  renews the partition's EPT generation: CPUs running the partition flush at once, the others when they next enter
  it, and the IOTLBs drain before the call returns. Deleting a partition drops its translations on every CPU, so a
  tag is reused only after every CPU has dropped its entries.
- **Interrupts.** Pending events carry their source, and routes deliver a device's interrupts only to its own
  partition's VPs. hv injects an event only once the VP can take it, and a stage A child's fixed interrupt only above
  the VP's CR8. An event that hv took for an entry, and that an exit's handling displaces before the VP ran any of its
  handler, pends again at that VP, from a source that the VP may have, in a step of its own before the exit's.
- **Hypercalls.** Only the root's kernel calls hv: VMCALL from the root's user mode gets #UD, and a child's VMCALL
  goes to its VMM. While hv keeps the child's hypercall page, though, hv raises #UD itself for a call that the TLFS
  refuses, and handles itself one that the child's hypercall policy names, a policy that stays empty while hv has no
  fast path with hypercalls; every other call still goes to the VMM. A simple call is one transition. A rep call is a
  sequence of single-rep transitions, each of which preserves the invariant, so hv may stop after any rep to bound its
  time: it returns with RIP still at the VMCALL and the rep start index advanced, and the root re-executes the call.
  The start index is the only continuation state. A call or rep fails as invalid exactly when its preconditions fail,
  and otherwise only for lack of hv memory. Every call does bounded work: a partition is deleted only once the root
  has unmapped its memory and deleted its VPs.

The global invariant holds in every initial state and after every step, and it implies T1–T5 and T10. It assumes
the boot preconditions: firmware closed the host bridge's registers, which hv checks at boot, and SMT is off unless
enabled explicitly.

T6 is stated over what a child observes, its view (owner decision, 2026-12-03): its VPs' architectural state,
activities, run states, and pending events; the frames that it reaches; the CPUs that run its VPs; its interrupt
routes; the rest of what's its own, such as its CPUID and MSR policies, its run pages, and its device domains, but not
its EPT generation; and the platform. Three facts, each proven for every state and step of the model, make it up:
- from two states that a child can't tell apart, the same step leads to two states that it can't tell apart;
- a step that the child takes no part in, such as one of another partition's VPs, leaves its view as it was;
- what hv returns to the child's VMM, for a call on the child's behalf, doesn't depend on other partitions'
  registers.

So two runs that start from states that a child can't tell apart, and take the same steps that it takes part in, end
in states that it can't tell apart, whatever other partitions do meanwhile. The model's first statement, over every
partition's registers, still holds of the model, but it left hv an obligation that no hypervisor can meet: whether hv
injects an event into a VP depends on that VP's registers. That the hardware's and hv's choices in a child's own
steps depend only on its view and the step's inputs, apart from the resource channels and timing that T6 leaves out
([below](#what-the-proofs-dont-cover)), is the implementation's part: the world switch's split of the registers for
guest execution, and lemmas in the crates that make hv's own choices, such as the event to inject, or where a rep
call stops, which also depends on hv's time bound.

A few operations are still placeholders, functions about which nothing is known, so the proofs hold whatever they
turn out to be: the register effects of the exits that hv handles itself, of an injection, and of saving a VP at an
exit, and what CPUID reports on hv's CPUs, with their XSAVE layout.

**hv's execution and the model.** hv-spec also states the end-to-end obligation that ties hv itself to the model:
every state that hv starts in abstracts to an initial state, and each of hv's transitions, from a state whose
abstraction keeps the invariant, is a run of the model's steps, possibly none, after which the CPUs' caches settle,
since a shootdown batches its invalidations. It proves that every state that an execution meeting the obligation
reaches keeps the invariant, so T1–T5 and T10 then hold of hv. Boot isn't a transition: the state in which it has
handed every CPU to its root VP is a start state, and nothing before it is a transition. A transition can be coarse,
such as one root exit that hv handles, or a whole hypercall under hv's lock, abstracted only at its return, once
its shootdown has finished. [Composition](../composition.md) says how hv's execution divides into transitions.

**The isolation theorems at each VM instruction.** Since such a transition isn't atomic, and other CPUs run children
meanwhile, T1, T2, T3, T4, T5, and T10 are also proven at a finer grain, as far as hv-intrinsics' model of the hardware
takes them in: they hold at every boundary of a VM instruction (#2196). Each wrapper of a VM instruction requires that
they hold, and that the instruction keeps them after whatever steps the hardware and hv take meanwhile without the
hardware's token, and hv executes them only through an atomic invariant around the token (`hardware::machine`), which
keeps them with what keeps them across those steps. Ghost labels on memory say whom hv keeps each frame for, which
frames hold its guests' tables and filters, and which roots are its children's (`Labels`): T1, T2, T3, and T10 bound
where each guest's tables reach, T4 where what each processor caches for its guest does, and T5 has each guest run with
NMIs exiting, a child with external interrupts exiting too, and its writes of the x2APIC ICR exiting. That hv's stores
and label edits between its VM instructions, its edits of its guests' tables among them, keep that invariant is trusted
([TRUSTED.md](../TRUSTED.md#hvs-steps-without-the-hardwares-token)); its writes to its registers and MSRs, and the IPIs
that it sends, keep it by proof.

## The theorems and where they're proven

| # | Theorem | Main components |
|---|---|---|
| T1 | Child memory isolation: no frame is reachable by two children. Child-to-child sharing is excluded, now and later | Frame ownership, the EPT manager, the GPA map and unmap calls |
| T2 | hv integrity: no EPT or IOMMU mapping ever reaches an hv-owned frame | Frame ownership, the EPT manager, the VT-d driver, deposits, root construction |
| T3 | Root confinement: the root reaches only root-owned or shared frames, permitted MMIO, and the root-accessible firmware regions (ACPI, RMRR), never `Hv` or `HvPool` frames, and its intercepts keep it from reaching past its EPT and domains through the processor and the platform | Identity EPT and VT-d domain construction, the frame table's `Reserved` frames, the intercept policy, which the model's platform requires to confine the root |
| T4 | Unmap/TLB safety: after an unmap returns, no CPU or IOTLB can use a stale translation, and no CPU uses a cached translation under a reused EPT root or VPID before it has invalidated it | EPT generations, the TLB shootdown protocol for unmaps and deposits (kicks only bound its waits), IOTLB invalidation, EPT and VPID tag reuse |
| T5 | Interrupt isolation: a VP only receives interrupts from its own partition, its VMM, or its assigned devices | Event injection, the vLAPIC, the interrupt calls |
| T6 | CPU-state isolation: no partition observes another's register state across world switches | The abstract model's steps, the world-switch state model, the switch obligations, the CPUID/MSR policy |
| T7 | Hypercall functional correctness against the ABI specification | The abstract model's ABI semantics, the hypercall dispatcher, and every call handler |
| T8 | VM-entry validity: hv only enters guests with VMCS states that pass the modeled checks | The typed VMCS shadow, and the entry checks that the backend runs before every entry |
| T9 | Panic and UB freedom across hv | Every verified component |
| T10 | Child confinement: a child reaches only frames it owns or `Shared(Root, itself)` | Frame ownership, the EPT manager, the GPA map calls |

Where each theorem's proof stands is tracked in [theorem coverage](../theorem-coverage.md).

**Root devices and child RAM.** In v0, child RAM stays in the root's VT-d domain, because children trust the root:
root devices may DMA into it, and the VMMs can do zero-copy I/O. T3 allows this, since child RAM is
`Shared(Root, P)`, and T2 still keeps every device away from `Hv` and `HvPool` frames.

**The boot preconditions.** hv establishes the global invariant at boot, and only on a platform that the hardware
models describe. It refuses to start unless firmware closed the host bridge's registers, because the root could
otherwise remap memory or move the IOMMU's registers underneath the models. It checks them on the Intel Core lines
that its table of host bridges lists: MSR_BIOS_DONE's IA_UNTRUSTED, which keeps the ones that place memory or an IOMMU
read-only outside SMM, SMRR over TSEG on every CPU, and the lock bits that those lines still have. It refuses every
other host bridge. The models leave SMM out, so hv also refuses to start unless the firmware promises, in its ACPI
table WSMT, that its SMI handlers reach no memory of hv's for the root (#3121). With another flag of that table, it has
to promise that no software moves the registers that ACPI's fixed tables name, among them those at which hv polices the
root's sleep requests (#3085). The models also take it that a processor writes no memory by itself, so hv refuses to
start where firmware left on a CPU feature that does, such as Processor Trace (#3158). And hv refuses to start unless
VT-d supports draining and needs no write-buffer flushing (RWBF = 0), as the VT-d models assume, and refuses units in
caching mode (CM = 1), which may cache non-present entries ([boot](boot.md#vt-d-first)). QEMU's q35 machine has no such
locks, and its firmware makes no such promise, so an explicit, documented dev-only override lets hv start there,
without that guarantee.

**Re-entering a guest (T8).** A VM exit saves guest state that the guest chose, so hv doesn't assume that it passes
the entry checks again: the backend checks the saved state against an executable refinement of the entry checks, and
should a check fail, it puts back the state from before the entry and reports an unsupported exit, which stops a
child's VP and resets the platform at the root. Wherever hv changes guest state, for example to emulate an
instruction or inject an event, it checks the result the same way, and never enters with state that fails them. hv
leaves every VMX control that the models don't cover turned off.

hv-vmx states T8 for hv itself. Its entries are the VMCS states that the VMX backend's run
function executes VMLAUNCH or VMRESUME with: the fields that it writes to the current VMCS, decoded as VM entry
reads them, over whatever the VMCS held in the fields that it doesn't write. Every VMCS, the root's, a child's, or an
AP's after INIT and SIPI, reaches the processor through that function. That only it executes those instructions,
and that the VMCS field encodings are the SDM's, are review facts.

## Verified and trusted

```mermaid
flowchart LR
    subgraph VER["Verified"]
        V1["BootInfo validation, ACPI parsing, root ACPI view"]
        V2["Linux boot-protocol setup"]
        V3["Frame ownership, allocators, hv page tables"]
        V4["EPT and NPT, VT-d"]
        V5["Partitions and VPs, VMCS shadow and validity"]
        V6["Exit handlers, CPUID/MSR policy"]
        V7["Guest page-table walker, vLAPIC, MOV decoder"]
        V8["Hypercall dispatcher; locks, mailboxes, shootdowns"]
        V9["World-switch state model, hv-ctl device"]
    end
    subgraph TRU["Trusted, listed in TRUSTED.md"]
        R1["Assembly entry, exit, and trampolines"]
        R2["Instruction wrappers with external_body specifications"]
        R3["hvloader, the UEFI phase"]
        R4["Output-only console drivers"]
        R5["Hardware models"]
        R6["Linker layout"]
        R7["Root-side software, trusted by children"]
        R8["Library specifications for core and alloc"]
        R9["hv wiring: unverified glue in hv"]
    end
    subgraph ASM["Assumed, see the threat model"]
        A1["CPU, chipset, firmware, SMM, microcode"]
        A2["Verus, Z3, rustc, and the linker"]
    end
    VER -- "calls through specifications" --> R2
    VER -- "proofs are stated over" --> R5
```

Code crosses from verified to trusted only through a specification. Each trusted item has a TRUSTED.md entry
that says why it's trusted and how it's validated. Verified crates see the ABI crate, which is plain Rust, through
`hv-abi-verus`: Verus specifications of its types, listed as library specifications, and verified copies of its
constants and of the hypercall page's code, which a compile-time check keeps equal to the originals.

## Concurrency proofs

Every CPU runs hv code concurrently, and the shared protocols are proven with VerusSync tokenized state machines
and ghost atomics:
- the ticket spinlock;
- the generation-numbered per-CPU mailboxes, with acks and retries;
- the per-CPU INIT/SIPI latches of the root's vCPUs, which hand their CPU every latched signal once, in order;
- the TLB shootdown protocol, for unmaps and deposits;
- the VP run-owner state machine.

Each protocol is a state machine whose global state is split into tokens, held by the CPUs that take part. An
atomic operation can move tokens only as the machine allows, so the protocol's invariant holds in every
interleaving. The ghost TLB records which translations each CPU and IOMMU may have cached, and the hardware models
say how each invalidation removes them. T4 follows from the shootdown protocol's invariant and the tag-reuse rule.
The protocol's ghost TLB refines hv-spec's CPUs: each of its pairs, a partition and the generation that the CPU
had flushed for it, stands for every translation that the partition's EPT held from that generation to its current
one, so with no unmap or retirement in progress, the protocol's invariant gives hv-spec's invariant for the CPUs'
caches.
A pair covers all that the CPU may really read as long as the memory that is current when a generation comes, and
every one that hv writes after it, holds only translations of that generation or later ones. That holds when the
current memory translates as the address space does, each change goes through memories that translate every address
as before or as after it, a map keeps its generation, and an unmap or a change of rights takes a new generation
only once its writes are done.
The partition table proves this of every call: it keeps each partition's address space at each of its generations,
and the memory at which each generation began, in ghost state, and its invariant says that each partition's EPT
memories are covered from there for every generation up to the partition's current one. For the root, a deposit
hides a frame and takes a new generation once the EPT's writes are done, a withdrawal reveals one within the
generation, and a retype keeps the translations through both of its generations.
What a CPU really caches meets that (T4's O1 and O2). Hardware walks hv's tables while hv changes them, reading each
level as it gets there, and it caches paging-structure entries that later walks resume from.
- The page-table engine says what each change does to the walks: every memory's walks read only
  well-formed entries. Each write keeps every table that a walk reads, linked by the same entry, or drops a table
  that maps nothing, which the next change gives up.
- Its model of a processor's cache, against the hardware model's TLB, keeps a cache invariant through fills,
  evictions, INVEPT, and hv's changes:
  - every cached mapping was read from a memory since the processor's flush;
  - every cached link is still on a walk of the current memory, or reaches a dropped table, which reads as not
    present.

  So whatever the processor may translate is what one of those memories translates.
- The EPT manager's calls keep the discipline, and what a memory's walks translate is what that memory holds of the
  address space.
- An unmap's memories only lose frames, so a table that it drops stays out of every later memory, unwritten, while
  the partition table keeps it free until the unmap's invalidation.

The cache model takes two facts about physical memory as hypotheses: an EPT's tables in memory hold its current
memory, and a dropped table reads as not present. A write to a frame that holds none of those tables keeps both, and
every table lies in hv's own memory, which neither a guest nor a device can write (T2). So proofs show that guests'
and devices' writes between calls keep both facts, and keep the IOMMUs' tables and caches within bounds too.
[Composition](../composition.md) argues the rest, under "TLB fills": that every change of physical memory is a write
that a model allows, the writes during a call, and devices' writes while hv is partway through a hide or a reveal.

The table's invariant also keeps the pool frames that hold metadata out of reach of what the root's CPUs and devices
may still cache (T4's pool side). It records the root's generation at its last invalidation, which every CPU that
runs the root has flushed, and no memory of the root's EPT from where that generation or a later one began
translates to such a frame; no IOTLB caches one either. So a call takes pool frames for metadata only once the
root's invalidation is done and no drain is pending: a map rep carries out the pending invalidation first, and fails
for lack of memory while a deposit's drain is pending, which hv's dispatcher never lets happen.
The partition table assembles T4 between calls: from any state of the shootdown
protocol whose invariant holds, and whose identifiers' operations, generations, and last generation are the
table's, which only its calls change, under its lock (CPUs read the generations without it), with hv-spec's CPUs
the protocol's and each CPU reading a partition's EPT only from the memories from the one at which a generation
that it flushed began, hv-spec's invariant for the CPUs' caches holds, and what each CPU really caches is within
what hv-spec's CPU caches.
The cache model discharges that last hypothesis. A CPU's pair is at its last flush of the partition (O2). For each
live pair, one that's current or whose partition the CPU runs or may enter without a flush, each step of the CPU, of
the protocol, and of hv's calls keeps what the CPU really caches within the cache invariant from the memory at which
the pair's generation began. A CPU whose pair went stale flushes the partition before it runs it again, so the
tables that an unmap's wait releases meanwhile don't matter to it.
For VPIDs, each child's VP has one of its own under VMX, which no other VP of its partition has, and the EPT root
(EPTRTA), which tags every guest-physical and combined translation, keeps partitions apart, those whose VPs share
VPIDs included ([world switch](partitions-and-world-switch.md#vmcs-migration)). Each CPU drops a VPID's old
translations under a nested root before another VP uses them there (T4): a VP created again in its slot flushes its
VPID on each CPU at its first dispatch there, and another partition's VPs use theirs only under their own EPT root,
which hv reuses only after the retire protocol has purged it from every CPU, as for any EPT root. hv-virt's
`Processor::linear` tracks the VP tags under which each CPU may cache guest-linear translations, as `cached` tracks
nested roots, and hv-hwspec's `vpids_within` lemmas tie it to VMX's combined mappings. hv-vp's dispatch is proven to
enter a VP with its tag dropped from `linear` wherever the flush rule finds the VP stale, and the VP directory to
keep each VP's VPID for its life, the formula's, which no other VP of its partition has, once the directory is told
that VPs take VPIDs of their own (under VMX, the backend's constant tells it so, by construction): CreateVp gives a
new VP its slot's VPID and a record that's current on no CPU, and the slots' run-owner protocol parks and hands out
a VP's state only under that VPID, which a dispatch's run keeps from each of its entries to the next and asserts of
each entry. The setters of a VP's registers, its XSAVE state and its activity are proven to leave its record current
on no CPU, so that its next dispatch on any CPU flushes its VPID, but for a write of hv's own PIC-origin register,
which changes no paging state; the VP's other writes from outside reach no paging state either: its TSC sets its
partition's offset, its partition's page MSRs are the partition's, and a stage B VP's APIC registers are its virtual
local APIC's. That the rule catches every VP whose translations on the CPU under its tag aren't its own and current
is argued, not proven, and stays so: no model names which VP's entries cached what; a per-CPU ghost record that did,
kept through the slots' run-owner protocol against every VP's record, would cost far more than it proves, and would
still leave the glue's part between dispatches as a premise; and the hardware model leaves a guest's linear mappings
to the guest, so no proof could show translations current. A mistake there could only confuse one partition's VPs
about their own memory
([theorem coverage](../theorem-coverage.md#t4-unmap-and-tlb-safety)).

VT-d units walk hv's tables while hv changes them, so the IOMMU's cache invariant holds after every individual table
write, not only once a whole hide or reveal is done: in every intermediate state, whatever a unit may walk or cache
maps only frames that the root's devices may reach at that point (owner decision, 2026-12-02). The page-table
engine supports this: its memory records, in a ghost history, what the tables held after each change, and each
operation that runs while hardware walks the tables says what that history went through. Unmapping, remapping, and
changing a page's rights write one entry. Splitting a page fills a new table that nothing links yet, so every
memory meanwhile holds the old tables unchanged, and then one write links it.

## The IOMMU port over the vendors

What the partition table proves of the IOMMUs for T4, its device side of O1, reads them through one port, the root's
identity domain: the bound on each IOMMU's caches that the run loop carries (`memory_ok`), devices' writes between
calls, each IOMMU's steps through a hold of the table's lock, and boot's takeover of each IOMMU. The port is generic
over the vendor, as the CPU side is over each backend's cache model
([T4's cache model over the backends](svm-events-and-paging.md#t4s-cache-model-over-the-backends)), so that AMD-Vi
gets the same proofs over `amdvi`'s model as VT-d over `vtd` and `iotlb`. A platform's IOMMUs are one vendor's
([boot](boot.md#amd-vi-first)), so the run loop's proofs take one port.

```mermaid
flowchart TB
    subgraph GEN["Generic, in hv-partition"]
        O1["T4's device side:<br/>the bound on each IOMMU's caches, devices' writes,<br/>each hold's traces, boot's takeover"]
        PORT["The identity domain's port:<br/>each IOMMU's registers and caches, the bound,<br/>the hardware's steps, the forwarded lemmas"]
        O1 -- "reads the IOMMUs only through" --> PORT
    end
    MT["hv-hwspec: the IOMMU model trait<br/>(the hardware's steps, without bodies)"]
    PORT -- "takes the hardware's steps from" --> MT
    subgraph VTD["VT-d"]
        VG["hv's glue: the root domain<br/>over VT-d (trusted)"]
        VX["hv-iommu: VT-d's model<br/>(its choice of relations trusted)"]
        VI["hv-iommu: VT-d's cache invariant<br/>and its step lemmas (verified)"]
        VM["hv-hwspec: vtd and iotlb (trusted models)"]
        VG -- "forwards" --> VI
        VG -- "names as the port's model" --> VX
        VI -- "stated over" --> VX
        VX -- "binds the steps to" --> VM
    end
    subgraph AMD["AMD-Vi"]
        AG["hv's glue: the root domain<br/>over AMD-Vi (trusted)"]
        AX["hv-iommu: AMD-Vi's model<br/>(its choice of relations trusted)"]
        AI["hv-iommu: AMD-Vi's cache invariant, its step lemmas,<br/>and its ghost registers (verified)"]
        AM["hv-hwspec: amdvi and its caches (trusted models)"]
        AG -- "forwards" --> AI
        AG -- "names as the port's model" --> AX
        AI -- "stated over" --> AX
        AX -- "binds the steps to" --> AM
    end
    PORT -- "implemented for VT-d by" --> VG
    PORT -- "implemented for AMD-Vi by" --> AG
    VX -- "implements" --> MT
    AX -- "implements" --> MT
```

- **Registers and caches are the vendor's.** The port names what the vendor's model reads of IOMMU `i`'s registers,
  which every call on the domain keeps, and what an IOMMU caches:
  - VT-d: a unit's capabilities, with the address of the root table that it translates with; its context-cache,
    IOTLB, and paging-structure caches.
  - AMD-Vi: the registers that `amdvi` reads, the device table's base among them; its caches of device table
    entries, page directory entries, and translations.

  The bound on each IOMMU's caches (`dma_ok`) is stated over them. VT-d's root table is part of its registers, and
  its domain-id part of its drain, which the generic proofs never read.
- **The hardware's steps are the vendor's model's.** The port takes each from the vendor's model, an instance of
  `hv-hwspec`'s IOMMU model trait in `hv-iommu`, and the run loop's statements are written over them:
  - DMA that may reach a frame, for some request;
  - a fill from the tables that memory holds, and evictions;
  - the drain's invalidation: VT-d's domain-selective IOTLB invalidation, and AMD-Vi's INVALIDATE_IOMMU_PAGES over the
    whole domain, with S and PDE set;
  - boot's takeover (below).

  For VT-d, each relation is the `iotlb` relation that the run loop's statements named before the port was generic,
  so they say what they said. Verus checks the port's use of the model's relations, and that the model names
  existing relations of the vendor's hardware model, over which `hv-iommu`'s lemmas hold; that rejects a relation too
  weak for those lemmas. It doesn't check which relation stands for each step, since one stronger than the step, such
  as `false`, still verifies: that choice is trusted, and docs/TRUSTED.md lists each model with it.
- **The lemmas are forwarded:** DMA through caches within the bound reaches only frames that the domain translates to
  themselves, or stale ones; and writes that miss the tables, fills, evictions, the drain's and the takeover's
  invalidations, hides, reveals, and fault reads keep the bound. Each vendor proves them in `hv-iommu`, over its
  model's relations, and hv's glue forwards them, under a trusted row per vendor.
- **Boot's takeover** is a vendor's invalidations, which the IOMMU completes in order. VT-d's begins with the
  context-cache's global invalidation. Through the window up to the IOTLB's global invalidation, the unit fills and
  evicts, and its context-cache holds only entries that hv's tables give. AMD-Vi's INVALIDATE_IOMMU_ALL empties every
  cache, the cache of device table entries included, so it needs no first invalidation, and nothing of the window. The
  port names the first invalidation, what the window keeps, and the last one, and the run loop's traces of the
  takeover read them.

**AMD-Vi's ghost registers.** `amdvi` reads two things that hv doesn't program and leaves unconstrained: HtAtsResv
(Capability Offset 10h, which IVinfo copies), and whether the IOMMU takes the MSI window as memory, which no
register reports. `hv-iommu`'s link between an IOMMU that hv brought up and the model's registers pins every
register that hv programs and leaves those two free, so its lemmas hold for every value of them. The bound can't
quantify over them inside, though: an IOMMU fills under its one actual value, and a fill keeps the bound only under
that value. So AMD-Vi keeps one register value per IOMMU as ghost state, fixed at bring-up from a ghost argument that
leaves the two free, and the port's registers are that value. T4 then holds for every such value, the hardware's
included, with no trusted assumption about the two (virt-arch, 2026-12-07).

**Generic and per-vendor proofs.**
- Generic, in `hv-partition`: the bound that the run loop carries, and what keeps it: hardware's writes between
  calls, the IOMMUs' own steps, each hold's per-IOMMU traces, and the takeover's traces; `kept`'s clause on the
  domain; and where the calls drain.
- Per vendor, in `hv-iommu`: the vendor's model, which names the hardware model's relations as the port's steps;
  each IOMMU's cache invariant and what keeps it, write by write; where DMA reaches; the tables' frames; and the
  takeover's window.
- Per vendor and trusted: the hardware models in `hv-hwspec`; which of their relations each vendor's model takes for
  each of the port's steps; and hv's glue, which forwards hides, reveals, drains, and fault reads, with its rows: that
  the vendor's contracts give the port's, and that each IOMMU's steps through a hold are the port's.

**Reveals and the drain.** A reveal needs no invalidation for isolation, on either vendor. A VT-d unit caches no
absent translation (CAP.CM clear, which hv requires). An AMD IOMMU may cache the walk that faulted on a hidden frame
(§2.1.3). A faulting walk only denies access, so the revealed frame is safe, but a device's DMA to it may keep
faulting until the next invalidation. So the port says, per vendor, whether reveals drain (`REVEAL_DRAINS`):
AMD-Vi's do, and VT-d's don't. Where they do, a call that reveals frames, a withdrawal or a deposit that undoes its
hide, leaves a drain for the end of its reps, as a deposit's hides do, and a drain that fails stops hv. No theorem
depends on it, since it's about liveness, not isolation, but the contracts of `Root::reveal_to_devices` and of `end_reps`
ensure it (#3035).

iommu-port built the port in five steps, with paging-ept and hypercall-core reviewing, and virt-arch on the design:
the design (#2012), AMD-Vi's ghost registers (#2013), VT-d's side of the port in `hv-iommu` (#2014), the port generic
over the vendor (#2015), and the reveals that drain (#2016). hv's glue implements it for both vendors (A8d): hv holds a
partition table over each vendor's root domain under each backend, and boot starts the one over the platform's IOMMUs.
AMD-Vi's glue binds the port to `amdvi`: `Caps` is the ghost registers, the relations are AMD-Vi's model's, and reveals
drain. Since #2057, as virt-arch suggested on 2026-12-07, the bindings are stated once, in the vendors' models: each
instance in `hv-iommu` of the model trait in `hv-hwspec`, which `hv-iommu` and `hv-partition` both see, names the
vendor's relations, `hv-iommu`'s lemmas are stated over them, and the glue names the instance as the port's model.
docs/TRUSTED.md lists the two models in place of the bindings that the glue's rows listed: the trusted content is
unchanged.

## What the proofs don't cover

- Microarchitectural side channels: T6 is about architectural state. Of the speculation mitigations, it's proved that hv
  chooses the ones that each CPU's enumeration calls for, that each run of a guest asks for the ones that hv's glue gave
  its CPU, and, by hv-hwspec's models, what they do on AMD's processors where hv names no gap ([theorem
  coverage](../theorem-coverage.md#t6-cpu-state-isolation)). That the glue gives each CPU the chosen ones, that hv's
  trusted code applies them, and what they do on Intel's processors rest on review and tests.
- Resource channels that the root's calls drive: hv's deposit pool, its partition identifiers, the frame table, and
  the frames of VPs' run pages. Through them, the root's calls on one partition's behalf can change the outcomes of
  its calls on another's. They carry only the root's decisions, never register state, and T6 leaves them out, as it
  does timing.
- Hardware behavior beyond the models, errata, firmware, and SMM.
- Whether the locks that hv checks, on the host-bridge families that it accepts, cover every register that could
  remap memory or move the IOMMU: the [threat model](../threat-model.md) assumes they do, as the families'
  datasheets say.
- The root-side software, and the root's behavior toward its children, including its devices' DMA into their RAM.
- Liveness and timing: for example, how long a shootdown takes.
- That hv meets the end-to-end obligation ([above](#the-abstract-model)). Each verified crate refines its own
  transitions against its ports, and hv's wiring, which is trusted, composes them. [Composition](../composition.md)
  argues it path by path, and says what review and the QEMU scenarios check and what nothing checks.

## Policies

- No `assume` or `admit` on `main`.
- Every `external_body`, `assume_specification`, `#[verifier::external]` item, and external type specification has a
  TRUSTED.md entry, and so does every other trusted item. The trust report inventories them in CI, so the trusted
  base doesn't grow without review and approval ([below](#growing-the-trusted-base)).
- Per-crate rlimit budgets and proof-stability checks.
- Verus is pinned to one release and bumped weekly, through a dedicated PR.

## Growing the trusted base

The trusted base grows only by explicit approval. A PR that adds a trusted item, or widens what an entry trusts,
records the approval in its description, and it doesn't merge before then ([TRUSTED.md](../TRUSTED.md#policy)). Who
approves depends on what the change adds (owner decision, 2026-12-02):

```mermaid
flowchart TD
    PR["A PR adds a trusted item,<br/>or widens what an entry trusts"] --> K{"What does it add?"}
    K -- "a routine kind of trust" --> ORC["The orchestrator approves,<br/>as the owner delegated"]
    K -- "a new kind of assumption" --> OWN["The owner approves"]
    ORC --> REC["The PR records the approval,<br/>and only then merges"]
    OWN --> REC
    REC --> DIG["The owner's daily digest lists<br/>the entries added on main"]
```

- **Routine:** assembly entry and exit paths, and trampolines; thin wrappers for hardware access, such as MSRs, port
  I/O, control registers, VMX and SVM instructions, atomic physical-memory accesses, and MMIO; hv wiring that only
  connects verified components; boot glue and the linker layout; specifications that make plain-data types usable
  in verified code; and test-only items. Each covers something that review and tests check directly, such as an
  instruction, a layout, wiring between verified parts, or a test, and verified code still makes every isolation
  decision.
- **New kinds of assumption:** a new axiom, or a specification assumed for a library function; a new or changed
  hardware model; and trusted code that makes an isolation or security decision by itself. The proofs build on
  these: a wrong axiom or model can make a theorem vacuous or false without any check failing, and a decision made
  in trusted code lies outside the theorems altogether. So the owner reviews each one.
- **Widened entries** are judged by what they add, since entries widen as hv's wiring grows: a widening is routine
  if the trust it adds is of a routine kind, and goes to the owner otherwise.

## Design rationale

Maximal verification (PLAN.md §2.2), rather than verifying only a core or adding targeted proofs: the isolation
guarantees hold only if every component that touches the tables, the world switch, or hypercall inputs is proven.
The cost is managed with early specifications, a layered invariant, per-module verification, and proof budgets.
Prior art includes VeriSMo, Atmosphere, HyperEnclave's page-table verification, COCONUT-SVSM, and Verus's own
page-table work.

Related: [memory](memory.md), [partitions and the world switch](partitions-and-world-switch.md),
[threat model](../threat-model.md).
