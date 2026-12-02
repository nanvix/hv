# The hypercall interface

Plan: §4.8, with details from the `hv-abi-v0` and `hypercall-core` entries in §9.4. Encodings and per-call details
are in the [ABI](../abi.md).

The root drives hv through hv's own hypercall ABI. Its calling convention, status values, exit messages, and register
names follow the Hyper-V TLFS, while its calls and their semantics are hv's own. Children get no native hv calls at
first.

## Layers

```mermaid
flowchart TB
    subgraph RU["Root user space"]
        HVCTL["hvctl"]
        VMM["OpenVMM with virt_hv"]
        TVMM["hv-testvmm"]
        LIB["libhv"]
    end
    subgraph RK["Root kernel"]
        DRV["hvdrv, /dev/hv"]
    end
    subgraph HVB["hv"]
        DISP["Hypercall dispatcher"]
        COMP["Partitions, memory, VPs, policies, diagnostics"]
    end
    ABI[["hv-abi: shared definitions"]]
    SPEC[["hv-spec: ABI semantics"]]
    HVCTL --> LIB
    VMM --> LIB
    TVMM --> LIB
    LIB -- "ioctls" --> DRV
    DRV -- "VMCALL" --> DISP
    DISP --> COMP
    ABI -.- LIB
    ABI -.- DRV
    ABI -.- DISP
    SPEC -. "specifies" .- DISP
```

## Discovery

The CPUID leaves from `0x4000_0000` up return hv's vendor signature, the ABI version, features, the call classes the
partition may use, its limits (VPs, and the width of a child's guest-physical addresses), and the TSC frequency
([ABI](../abi.md#discovery)). They're
root-only: the root always sees them, even though its hypervisor bit is hidden, and `hvdrv` uses them to find hv.
For a child, that range belongs to its VMM: hv returns what the VMM put there in the child's CPUID policy, such as
the Hyper-V leaves of OpenVMM's `hv1` emulator, and never its own discovery leaves.

## Calling convention

The convention is the TLFS's, and the [ABI](../abi.md#calling-convention) gives its encodings.
- The instruction is VMCALL, and only `hvdrv`, in the root kernel, issues it.
- RCX holds a control word: the call code, whether the call is fast, and, for a rep call, a rep count and a rep
  start index. RDX and R8 hold the GPAs of the input and output pages, which must be page-aligned, or carry a fast
  call's data. Each call has one form, fast or with pages. RAX returns the status, a TLFS status value, and the
  number of reps completed.
- For the root, a GPA is a host-physical address (identity EPT), so hv can reach input and output pages directly.
- A **rep call** applies one operation to a list of elements, such as the pages of a GPA range. hv bounds the time
  it spends on each VMCALL: when the bound is reached, hv updates the rep start index in RCX and returns to the root
  without advancing RIP. The root takes any pending interrupt and executes the same VMCALL again, which continues
  where it stopped.

```mermaid
sequenceDiagram
    participant D as hvdrv
    participant H as hv dispatcher
    D->>H: VMCALL: a rep call, start index 0
    Note over H: process elements until the time bound
    H-->>D: new start index in RCX, RIP still at the VMCALL
    Note over D: the root takes any pending interrupt,<br/>then executes the same VMCALL again
    D->>H: VMCALL: the new start index
    Note over H: process the remaining elements
    H-->>D: status and reps completed in RAX, RIP past the VMCALL
```

## Call classes

| Class | Calls |
|---|---|
| Partitions | Create, delete, get and set properties, finalize |
| Memory | Deposit and withdraw; map, unmap, protect, and query GPA ranges (rep calls) |
| VPs | Create and delete VPs; `DispatchVp`; get and set registers and state (XSAVE, APIC) |
| Translation and events | `TranslateGva`; assert an interrupt or inject an event |
| Policy | Set each VP's CPUID policy, and the partition's MSR policy |
| Diagnostics | `LogRead`, `Stats` |

All of them are root-only. `MapGpaPages`, `UnmapGpaPages`, and `ProtectGpaPages` take a large-page flag, with which
each rep covers a 2 MiB page instead of a 4 KiB one ([memory](memory.md#child-ram-pinning-and-mapping)).

## Privilege model

- Only the root partition may call hv, and hv checks the caller on every call.
- Within the root, only the kernel may: a VMCALL from root user mode (CPL 3) gets #UD, so every hypercall goes
  through `hvdrv`.
- `/dev/hv` is root-only, and each open file manages only the partitions it created. Root frames never come from
  user space: `hvdrv` names them itself ([root-side software](root-software.md#the-devhv-interface)).
- A child's VMCALL is forwarded to its VMM; OpenVMM's `hv1` emulator handles Hyper-V-style hypercalls.

## Calls and their guarantees

```mermaid
sequenceDiagram
    participant U as hvctl or a VMM
    participant L as libhv
    participant D as hvdrv
    participant H as hv dispatcher
    U->>L: an operation
    L->>D: ioctl on /dev/hv
    Note over D: build the input page
    D->>H: VMCALL with the control word and the page GPAs
    Note over H: check the caller, copy the input in,<br/>validate it against the ABI
    Note over H: perform the call, a bounded<br/>chunk at a time for rep calls
    H-->>D: status, with the output page copied out
    D-->>L: result
    L-->>U: result
```

- hv copies the input page in, and the output page out, exactly once per VMCALL, so the root can't change an
  argument after hv has checked it. When the root executes a continued rep call again, hv copies and checks its
  input again.
- Every VMCALL does a bounded amount of work, so no call holds a CPU in hv for long: a simple call is one bounded
  operation, and a rep call stops at its time bound and continues when the root executes it again. The bound is a
  TSC deadline, about 50 µs after the exit, which hv checks after each completed rep. hv stops at the deadline, to
  continue later, only while reps remain and only once the execution has completed at least one rep, so every
  re-execution makes progress; a rep that fails ends the call at once instead. Batched work completes before hv
  returns, continuation included: one TLB shootdown per execution for unmap and protect, and one flush of the root's
  EPT and one IOTLB drain for deposits.
- In v0, one lock, hv's lock, serializes every partition, memory, and VP call but `DispatchVp`. It covers the
  partition table, hv's pool, the root's EPT and VT-d domain, and the VPs of partitions in setup, and a call holds
  it for a whole VMCALL execution, its shootdown and drain included. `DispatchVp` takes no lock, so other CPUs keep
  running child VPs while a call holds it. Once its partition is finalized, a call that needs a VP idle also holds
  that VP while it works: it waits while a dispatch is still checking the VP, which is bounded, and fails with
  `INVALID_VP_STATE` if the VP is running ([world switch](partitions-and-world-switch.md#vp-run-ownership)). Not
  every VP call needs the VP idle: `AssertInterrupt` posts its event in any state. Per-partition locks come later.
- Unmapping and protecting a child's pages never need hv memory, so they never fail for lack of it: neither splits
  a 2 MiB large page, which is one whole mapping ([memory](memory.md#child-ram-pinning-and-mapping)), and unmapping
  only frees tables. Unmapping also skips pages that aren't mapped, so the root can always undo what it mapped.
- A call fails, with no effect, exactly when its inputs or the state don't allow it, with a status that says why. A
  call that they allow can still fail, but only for lack of hv memory (`INSUFFICIENT_MEMORY`), and the root then
  deposits pages and retries. For a rep call, both apply to each rep: the reps before a failed one keep their
  effects, and the root retries from the rep that failed.
- Every call preserves the global invariant (T1–T5, T10), behaves as the ABI specification says (T7), and can't
  make hv panic (T9).

## The dispatcher

The root's exit handling hands each root VMCALL to the dispatcher, which owns all of the ABI's decoding:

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
    HD --> OUT["write the outputs once: to the output page,<br/>after re-checking its frame, or to RDX and R8"]
    OUT --> RET["status and reps completed in RAX"]
```

- **The register checks,** in order: reserved control-word bits, an unknown call code, the call's form (the fast
  flag and the rep fields, with a rep count above the start index), and the rep count limit. For a call with pages,
  they go on with the pages that the call uses: page alignment, distinct input and output pages when it uses both,
  and that each page is root memory: a `Root` or `Shared` frame, never hv's, the pool's, a `Reserved` one, or MMIO.
  A fast call passes its inputs in RDX and R8 instead, so there are no pages to check.
- **One copy in:** only then does hv copy a call's input page into a per-CPU buffer, and it decodes and validates
  only that copy.
- **Handlers by class:** each call class's component (partitions, memory, and later VPs, events, and policy) gets
  typed arguments and checks the state's preconditions; the diagnostics calls, `LogRead` and `Stats`, are the
  dispatcher's own.
- **One write out:** at the end of the execution, hv writes the call's outputs once. A simple call writes all of
  them, such as the new partition's ID or the log records; a rep call writes only the output elements of the reps
  that this execution completed, so an earlier execution's elements stay. For an output page, hv re-checks the
  frame's ownership when it writes, so it never writes a frame that became hv's in the meantime: a root that
  deposits its own output page during the call just loses the output.
- **`DispatchVp`:** the dispatcher decodes and checks it, then hands the VP to the world switch, which completes the
  VMCALL when the run ends ([world switch](partitions-and-world-switch.md#the-run-loop)).

## Tearing down a child

`DeletePartition` deletes only an empty partition, one with no GPA mappings and no VPs; otherwise it fails with
`OBJECT_IN_USE`, without effect. So `hvdrv` tears a child down in four steps, each a bounded hypercall:

```mermaid
sequenceDiagram
    participant D as hvdrv
    participant H as hv
    D->>H: UnmapGpaPages over each range pinned for the child (rep calls)
    Note over H: the acknowledged shootdown,<br/>and the frames return to Root
    D->>H: DeleteVp, for each of the child's VPs (each idle)
    D->>H: DeletePartition, now that the child is empty
    Note over H: the child's remaining metadata frees into the pool
    D->>H: WithdrawMemory for the pages it deposited for the child
    Note over D: unpin the child's RAM
```

Every step does bounded work, and hv has no "deleting" state: a partition exists, with everything it had, until
the call that deletes it. An unmap that covers each of its mappings whole, as `hvdrv`'s does, never fails, so the
teardown can always finish.

## The ABI crate

`hv-abi` is the single definition of the ABI and of the boot protocol: the control word and the result value, call
codes, input and output layouts, status codes, the run-page layout with its exit messages, and BootInfo.
- It's plain Rust: no dependencies, no Verus macros, `no_std`, and a minimum Rust version at or below the root
  kernel's Rust toolchain (1.94.1), so it compiles inside the kernel.
- hvloader, hv, `libhv`, and `hvdrv` all use it. `hvdrv` compiles it as part of the module's own sources, because
  the kernel build can't use Cargo crates.
- Its semantics are specified by `hv-spec`, where every call is a transition of the abstract model; `hv-spec`'s
  planned ABI module (`hv-abi-v0`) will tie the encodings to those transitions, and the dispatcher's proofs target
  it (T7).
- Verified crates use it through `hv-abi-verus`, which gives Verus specifications of its types and verified copies of
  its constants, each checked against hv-abi's at compile time.
- ABI v0 is frozen and tagged `abi-v0`. Later changes only clarify its specification, or go into a later version,
  which adds calls, fields, or message types without changing what v0's encodings mean, and which discovery reports
  ([ABI](../abi.md#versioning)).

## Design rationale

hv has its own ABI (PLAN.md §2.2) instead of the Microsoft Hypervisor's, which would have let the root run the
upstream `mshv_root` driver unmodified. hv's own ABI stays small, is shaped around root dispatch, and has a
specification that matches exactly what hv implements. Within it, hv follows the TLFS where that pays off:
- **The TLFS calling convention,** rather than one bounded operation per call. A rep call bounds hv's time, not the
  size of the batch: a batch that hv finishes within the bound takes a single VMCALL, and a longer one continues
  without a loop in `hvdrv`. Bounding each call's size instead would split every large batch, such as mapping a
  child's RAM, into many VMCALLs. The cost is in the specification: partial progress and re-execution are part of
  every rep call's semantics (T7).
- **TLFS exit messages and register names,** rather than a native layout: `virt_hv` reuses the exit decoding of
  OpenVMM's MSHV backend and OpenVMM's register conversions unchanged. The cost is that the run page follows
  Hyper-V's formats, so hv's specification states which of their fields hv fills.
- **The TLFS's large-page flag** (`HV_MAP_GPA_LARGE_PAGE`, which Linux's `mshv_root` uses), on the map, unmap, and
  protect calls: a map call holds at most 509 entries, fewer than the 512 pages of a 2 MiB range, so without the
  flag a child's RAM would never get 2 MiB pages. A large page is one whole mapping, so unmapping still needs no
  split and no memory. On CPUs affected by iTLB multihit, hv backs a large page with 4 KiB entries
  ([memory](memory.md#child-ram-pinning-and-mapping)): there, the flag saves reps, but not TLB reach.

## Open points

- Native hv calls for children (not scheduled).

Related: [root-side software](root-software.md), [exits and interrupts](exits-and-interrupts.md),
[verification](verification.md).
