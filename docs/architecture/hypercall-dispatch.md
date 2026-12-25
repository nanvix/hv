# Hypercall dispatch

Plan: §4.8 and §5, with details from the `hypercall-core`, `vp-calls`, and `world-switch` entries in §9.4. The ABI
that the root sees, and what each call guarantees, are on the [hypercall interface](hypercall-interface.md) page.

This page describes hv's side of a hypercall: how a root VMCALL reaches the verified dispatcher, how the dispatcher
decodes and checks it, and how the components that hold hv's state carry it out. On AMD's and Hygon's processors,
the instruction is VMMCALL, so this page's VMCALL means either
([hypercall interface](hypercall-interface.md#calling-convention)).

## From a VMCALL to hv's components

```mermaid
flowchart TB
    X["A root vCPU's VMCALL exit"] --> G["The hypercall glue, in hv's wiring:<br/>registers in, the result applied"]
    G --> D["The verified dispatcher:<br/>checks, one copy in, decoding, one write out"]
    D -- "partition, memory, VP, event,<br/>and policy calls, under hv's lock" --> T["The partition table"]
    D -- "LogRead, Stats" --> DG["The log ring and the counters"]
    G -- "DispatchVp, whose control word<br/>the dispatcher checks, without the lock" --> WS["The world switch"]
    T --> FT[("The frame ownership table and the pool")]
    T -- "ports" --> AS["The children's address spaces"]
    T -- "ports" --> RE["The root's identity EPT"]
    T -- "ports" --> IO["The root's VT-d domain"]
    T -- "ports" --> SD["The shootdown protocol:<br/>EPT generations and kicks"]
    T -- "ports" --> VP["The children's VPs"]
```

- **The glue** is the only unverified step on the path, part of hv's wiring in the [trusted base](../TRUSTED.md).
  It reads the control word, the page addresses, and the caller's privilege level, gives the dispatcher the CPU's
  own input and output buffers, and applies the result: a status and the reps completed, with a fast call's outputs
  and RIP past the VMCALL, which completes it as the processor completes an instruction
  ([hypercall interface](hypercall-interface.md#calling-convention)); a new rep start index, with RIP left at the
  VMCALL, so that the root executes it again; or an invalid-opcode fault.
- **The lock:** the glue takes hv's lock at the dispatcher's first use of the partition table and releases it when
  the VMCALL execution ends, after its shootdown and drain. A page check uses the table, since the table knows which
  frames are the root's RAM, so every call with pages takes the lock, `LogRead` and `Stats` included, and they read
  the log under it. Only an invalid-opcode fault, a VMCALL that its registers alone refuse, and `DispatchVp` never
  take it ([world switch](partitions-and-world-switch.md#vp-run-ownership)).
- **Root pages:** whether a page is the root's RAM is the partition table's answer, from the frame ownership table.
  hv reads or writes a root page only after that answer, under the same hold of the lock, and it reads each input
  word once.
- **The partition table** carries out the partition, memory, VP, event, and policy calls, each as a refinement of
  its transition in the abstract model (T7). It changes what other components own only through **ports**: a child's
  address space, the root's EPT, the root's VT-d domain, the shootdown protocol, and the children's VPs. hv's wiring
  binds each port to its verified component, which refines its own part of the model. Its contract also gives T4
  for the CPUs' real caches, under a premise about them: a state of the shootdown protocol that agrees with the
  table, each CPU inside the partition that it runs, current IOTLBs, and EPT reads only from the memories since a
  generation that the CPU flushed. Whenever the table refines a state and the CPUs' caches meet that premise, those
  caches lie within that state's, which keeps the TLB invariant, so no CPU uses a stale translation of the partition
  that it runs. The dispatcher doesn't establish the premise: like refinement, it's the run loop's obligation. Each
  of the table's calls also keeps a relation between the table before and after it (`Model::kept`), reflexive and
  transitive, so a whole VMCALL keeps it too: what the run loop's invariant needs of each hold of the table's lock
  beyond refinement. For the table (`o1::call::kept`), each partition still in it keeps its EPT's root and bounds,
  its EPT's history grows only by steps that keep what hardware that walks it relies on, and its generations and
  release index only grow. Its new generations begin at the last memory that the hold found or later, and no change
  since its current generation began drops a table: a change that drops one begins a generation after it. A child
  created since is a later holder of its identifier, and nothing has dropped a table of it. The root's identity domain
  keeps its IOMMUs and the links between its tables, its successful drains only grow, and until one succeeds, DMA
  reaches every frame that it reached. The table's calls outside VMCALLs, the DMA-fault drain, the root's MTRR
  writes, and the parking of a VP that a triple fault shut down, keep it too.
- **The diagnostics** are the dispatcher's own: `LogRead` reads the log ring. `Stats` for hv as a whole combines the
  partition table's counts with the log's size; its exits scope adds up each CPU's counts of its VM exits, and its
  frames scope is the frame table's census of its frames by owner. For a child or one of its VPs, `Stats` comes from
  the table, which fails it if that child or VP doesn't exist. After either call, the glue logs the DMA faults that
  the IOMMUs recorded since, in VT-d's fault-recording registers or AMD-Vi's event logs (an owner decision: hv
  collects run-time DMA faults whenever the root asks for stats or reads the log). It takes them through the
  partition table's root identity domain, under the same hold of the lock, which the table's refinement survives,
  and at most 64 a call: a device that keeps faulting refills the records as hv clears them, and the rest wait for
  the next call. Each one that it takes is a fault that a unit recorded, or an event at the head of an IOMMU's log,
  and taking it clears that record, or moves the head past that entry, and no other. The next read of the log returns
  them.
- **`DispatchVp`:** the dispatcher checks its control word, as any call's, but leaves the call itself to the glue,
  which hands it to the world switch without the lock. The world switch reads its arguments, and completes the
  VMCALL when the run ends ([world switch](partitions-and-world-switch.md#the-run-loop)).

## The dispatcher

The dispatcher owns the ABI's decoding for every call but `DispatchVp`, whose arguments the world switch reads:

```mermaid
flowchart TD
    V["A root VMCALL exit"] --> C{"Root kernel, CPL 0?"}
    C -- "no" --> UD["invalid-opcode fault, RIP unchanged"]
    C -- "yes" --> R{"Register checks"}
    R -- "fail" --> ST["status in RAX, no effect"]
    R -- "pass, a call with pages" --> CP["copy the input page, once,<br/>into a per-CPU buffer"]
    R -- "pass, a fast call" --> DV
    CP --> DV{"Decode and validate the inputs"}
    DV -- "fail" --> ST
    DV -- "pass" --> HD["the call class's handler:<br/>typed arguments, state preconditions, the work"]
    HD --> OUT["write the outputs once: to the output page,<br/>after re-checking its frame, or to RDX (DispatchVp)"]
    OUT --> RET["status and reps completed in RAX"]
```

- **The register checks,** in order: reserved control-word bits, an unknown call code, the call's form (the fast
  flag and the rep fields, with a rep count above the start index), and the rep count limit. For a call with pages,
  they go on with the pages that the call uses: page alignment, distinct input and output pages when it uses both,
  and that each page is root memory: a `Root` or `Shared` frame, never hv's, the pool's, a `Reserved` one, or MMIO.
  A fast call passes its inputs in RDX and R8 instead, so there are no pages to check.
- **One copy in:** only then does hv copy a call's input page into a per-CPU buffer, and it decodes and validates
  only that copy.
- **Handlers by class:** the partition table handles the partition and memory calls with typed arguments, and checks
  the state's preconditions. The VP, event, and policy calls decode their own inputs, since some come from a VP's
  own pages, such as its run page. The diagnostics calls, `LogRead` and `Stats`, are the dispatcher's own.
  `AssertInterrupt` names one VP. The dispatcher uses the state returned by the table for that receiver's
  model step, including its fixed-vector receipt; it writes no output bytes. Stage A and setup use the
  table's entry state. Finalized stage B supplies the receiver's state and receipt from the same APIC hold.
  For `AssertVirtualInterrupt`, the input-page reader and both VP delivery paths share one request type.
  The table checks the request and its child before touching a receiver. In setup it writes the
  delivery's 32 wake bytes to the dispatcher's output buffer, leaving the rest alone. Refusals write
  nothing. For a finalized child the table keeps membership stable, and its own state unchanged, while the VP
  port runs the [ordered receiver scan](vlapic.md). That port owns the kicks and counts an empty destination once.
  The table writes the scan's 32 wake bytes to the output buffer too, and returns success with the scan's
  holds, not a single post-state: the dispatcher returns them, and hv-hypercall's `lemma_t7` makes the call
  T7's sequence, one `InterruptVisit` per hold, then the root's return.
- **One write out:** at the end of the execution, hv writes the call's outputs once. A simple call writes all of
  them, such as the new partition's ID or the log records; a rep call writes only the output elements of the reps
  that this execution completed, so an earlier execution's elements stay. For an output page, hv re-checks the
  frame's ownership when it writes, so it never writes a frame that became hv's in the meantime: a root that
  deposits its own output page during the call just loses the output.
- **`DispatchVp`:** the dispatcher returns it to the glue after the register checks, and the glue hands it to the
  world switch.

## Construction at boot

hv builds the partition table late in its boot: after the APs are online, since the shootdown protocol and the VP
directory cover every CPU that hv listed, and after it has logged VT-d's boot-time faults, but before the root's
vCPUs start. The table takes over the frame ownership table and the deposit pool, the root's EPT, and the root's
VT-d domain. It has a slot for each partition up to the cap that `hv.toml` sets, the root's included, and each slot
comes with its entry in the VP directory and its shootdown state ([boot](boot.md),
[memory](memory.md#deposits-and-withdrawals)). If hv's boot-time memory lacks their share, hv stops, naming the
settings that size it. Where children can't run on the platform, since its CPUs lack what a child's VPs need, the
table has the root's slot alone, and discovery reports a cap of 1, so every `CreatePartition` fails with
`NO_RESOURCES` rather than any later call stopping hv; hv logs why. The table never grows after that: a deleted
partition's slot serves a new one, which it may do at once, because the deletion flushed the slot's tags from every
CPU ([memory](memory.md#unmap-and-tlb-shootdown)).
While every slot is taken, `CreatePartition` fails with `NO_RESOURCES`, which no deposit can change
([hypercall interface](hypercall-interface.md#calls-and-their-guarantees)).

## Design rationale

- **Ports,** rather than a partition table that writes EPT entries, programs VT-d, and kicks CPUs itself: each
  component proves its own refinement of the abstract model, and the table's proofs reason only about the ports'
  views. So they don't depend on the EPT's format, VT-d's registers, or how the CPUs' invalidations interleave, and
  the SVM backend's nested page tables can stand behind the same port later.
- **A thin trusted glue:** only the register access, the lock's hold, and the copies are trusted. Whether a frame is
  the root's, whether a call is valid, and what it does are all decided in verified code. The dispatcher's contract
  names the copies too: the input page that it decodes is what the glue read of the frame that RDX names, and the
  glue's ghost log of its copies to the root grows by the call's output alone, at the frame that R8 names, so the
  glue's word covers only that each copy reads or reaches the frame that it names.

## Open points

- Per-partition locks, which replace hv's one lock for the partition, memory, and VP calls (later).

Related: [hypercall interface](hypercall-interface.md), [partitions and the world switch](partitions-and-world-switch.md),
[memory](memory.md), [verification](verification.md).
