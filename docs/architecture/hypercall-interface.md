# The hypercall interface

Plan: §4.8, with details from the `hv-abi-v0` and `hypercall-core` entries in §9.4. Encodings and per-call details
are in the [ABI draft](../abi.md).

The root drives hv through hv's own hypercall ABI, whose conventions follow the Hyper-V TLFS. Children get no native
hv calls at first.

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

The CPUID leaves from `0x4000_0000` up return hv's vendor signature, version, features, and privileges. The root
always sees them, even though its hypervisor bit is hidden; `hvdrv` uses them to find hv. A child's leaves in that
range come from its CPUID policy, for example the Hyper-V interface that its VMM emulates.

## Calling convention

- The instruction is VMCALL, and only `hvdrv`, in the root kernel, issues it.
- For the root, a GPA is a host-physical address (identity EPT), so hv can reach input and output pages directly.
- How a call is encoded is still open with the owner. One option follows the TLFS: a control word in RCX (the call
  code, and whether the call is fast or rep), the GPAs of the input and output pages in RDX and R8 (or fast-call
  data), and rep calls that continue where they stopped. The other is one bounded operation per call, with no rep
  count or continuation. The [ABI draft](../abi.md#calling-convention) presents both.

## Call classes

| Class | Calls |
|---|---|
| Partitions | Create, delete, get and set properties, finalize |
| Memory | Deposit and withdraw; map, unmap, protect, and query GPA ranges |
| VPs | Create and delete VPs; `DispatchVp`; get and set registers and state (XSAVE, APIC) |
| Translation and events | `TranslateGva`; assert an interrupt or inject an event |
| Policy | Set a partition's CPUID and MSR policy |
| Diagnostics | `LogRead`, `Stats` |

All of them are root-only.

## Privilege model

- Only the root partition may call hv, and hv checks the caller on every call.
- Within the root, only the kernel may: a VMCALL from root user mode (CPL 3) gets #UD, so every hypercall goes
  through `hvdrv`.
- `/dev/hv` is root-only, and each open file manages only the partitions it created.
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
    D->>H: VMCALL with the call and its arguments
    Note over H: check the caller, copy the input in,<br/>validate it against the ABI
    Note over H: perform a bounded amount of work
    H-->>D: status, with the output page copied out
    D-->>L: result
    L-->>U: result
```

- hv copies the input page in, and the output page out, exactly once per call, so the root can't change an
  argument after hv has checked it.
- Every VMCALL does a bounded amount of work, so no call holds a CPU in hv for long: either rep calls continue
  where they stopped, or each call is one bounded operation, depending on the calling convention.
- Every call preserves the global invariant (T1–T5, T10), behaves as the ABI specification says (T7), and can't
  make hv panic (T9).

## The ABI crate

`hv-abi` is the single definition of the ABI and of the boot protocol: the call encoding, call codes, input and
output layouts, status codes, the run-page layout, and BootInfo.
- It's plain Rust: no dependencies, no Verus macros, `no_std`, and a minimum Rust version at or below the root
  kernel's Rust toolchain (1.94.1), so it compiles inside the kernel.
- hvloader, hv, `libhv`, and `hvdrv` all use it. `hvdrv` compiles it as part of the module's own sources, because
  the kernel build can't use Cargo crates.
- Its semantics are specified in `hv-spec`'s ABI module, which the dispatcher's proofs target (T7).
- ABI v0 is tagged once it's frozen, and discovery reports the version.

## Design rationale

hv has its own ABI (PLAN.md §2.2) instead of the Microsoft Hypervisor's, which would have let the root run the
upstream `mshv_root` driver unmodified. hv's own ABI stays small, is shaped around root dispatch, and has a
specification that matches exactly what hv implements. Its conventions take after the TLFS; whether that includes
the TLFS control word and rep calls is still open.

## Open points

- The calling convention: a TLFS-style control word with rep continuation, or one bounded operation per call
  (with the owner).
- Call codes, layouts, status codes, and the result encoding (`hv-abi-v0`, using the `openvmm-backend-spike`
  findings).
- Native hv calls for children (not scheduled).

Related: [root-side software](root-software.md), [exits and interrupts](exits-and-interrupts.md),
[verification](verification.md).
