# Hypercall ABI v0 (draft)

> **Draft: nothing here is frozen.** `hv-abi-v0` finalizes this document, using the requirements that
> `openvmm-backend-spike` records in `docs/openvmm-integration.md`. The owner reviews it, and the ABI is then tagged
> v0. Items marked *proposed* go beyond PLAN.md §4.8, and items marked *TBD* are open.

The architecture of the interface is on the [hypercall interface](architecture/hypercall-interface.md) page. Once it
exists, the `hv-abi` crate is the normative definition of the encodings, and `hv-spec`'s ABI module specifies the
semantics; this document describes both for readers.

## Conventions

- x86-64, little-endian, 4 KiB pages.
- The root passes GPAs, which equal host-physical addresses for the root (identity EPT).
- Reserved fields and bits must be zero, and hv rejects inputs where they aren't (*proposed*).
- Every structure has a fixed size and explicit padding, so it's laid out identically under both Rust toolchains
  that build `hv-abi` (*proposed*).

## Discovery

CPUID leaves from `0x4000_0000` return hv's vendor signature, version, features, and privileges. The root always
sees them, even though its hypervisor bit (CPUID.1:ECX bit 31) stays hidden.

| Leaf (*proposed*) | Contents |
|---|---|
| `0x4000_0000` | EAX: the highest hv leaf. EBX, ECX, EDX: the vendor signature (*TBD*) |
| `0x4000_0001` | The ABI version |
| `0x4000_0002` | Feature bits |
| `0x4000_0003` | Privileges: the call classes this partition may use |

## Calling convention

The root kernel issues VMCALL with:

| Register | Input | Output |
|---|---|---|
| RCX | The control word | Preserved (*proposed*) |
| RDX | The input page's GPA, or fast-call input | Fast-call output (*proposed*) |
| R8 | The output page's GPA, or fast-call input | Fast-call output (*proposed*) |
| RAX | — | The result value (*proposed*) |

**Control word** (*proposed*, the TLFS layout without its variable-size header):

| Bits | Field |
|---|---|
| 15:0 | Call code |
| 16 | Fast: the inputs are in registers, not in an input page |
| 43:32 | Rep count, for rep calls |
| 59:48 | Rep start index, for rep calls |
| All others | Reserved, zero |

**Result value** (*proposed*): bits 15:0 hold the status, bits 43:32 the number of reps completed, and the rest
are zero.

**Rep calls** (*proposed*, TLFS-style continuation): a rep call processes elements from the rep start index on. To
bound its time in hv, it may stop early: hv then updates the rep start index in RCX and returns without advancing
RIP. Any pending interrupt reaches the root, which then re-executes the VMCALL and continues where it stopped.

**Input and output pages:** hv copies the input page in once before it validates it, and copies the output page
out once after the call, so the caller can't change an argument after hv has checked it.

## Status codes

*Proposed* names; values *TBD*:

| Status | Meaning |
|---|---|
| `Success` | The call completed |
| `InvalidCallCode` | Unknown call code |
| `InvalidInput` | Malformed input, such as nonzero reserved bits |
| `InvalidAlignment` | A GPA or size isn't aligned |
| `InvalidParameter` | A field is out of range |
| `AccessDenied` | The caller may not make this call |
| `InvalidPartition`, `InvalidVp` | No such partition or VP |
| `InvalidPartitionState` | Not valid in the partition's lifecycle state |
| `FrameNotAvailable` | A frame isn't root RAM, or it's already shared with a child |
| `InsufficientMemory` | hv's pool is exhausted: deposit pages and retry |
| `Busy` | For example, the VP is already running on another CPU |

## Calls

All calls are root-only. Names other than `DispatchVp`, `MapGpaPages`, `TranslateGva`, `LogRead`, and `Stats` are
working names.

| Call | Kind (*proposed*) | Summary |
|---|---|---|
| `CreatePartition` | Simple | Create a child partition, and return its ID |
| `DeletePartition` | Simple | All VPs must be idle; the memory leaves through the unmap protocol |
| `GetPartitionProperty`, `SetPartitionProperty` | Simple | Read or write a property |
| `FinalizePartition` | Simple | End configuration |
| `DepositMemory` | Rep | Hand pages from `hvdrv`'s deposit allocator to hv's pool |
| `WithdrawMemory` | Rep | Return unused pool pages to the root |
| `MapGpaPages` | Rep | Map root RAM at child GPAs, with access rights |
| `UnmapGpaPages` | Rep | Unmap through the acknowledged shootdown (T4) |
| `ProtectGpaPages` | Rep | Change access rights; removing a right follows the unmap protocol |
| `QueryGpaPages` | Rep | Report mappings |
| `CreateVp`, `DeleteVp` | Simple | Create or delete a VP |
| `DispatchVp` | Simple | Run a VP on the calling CPU until an exit needs the root |
| `GetVpRegisters`, `SetVpRegisters` | Rep | Read or write registers |
| `GetVpState`, `SetVpState` | Simple | Read or write XSAVE and APIC state |
| `TranslateGva` | Simple | Translate a GVA with the VP's current paging state |
| `AssertInterrupt` | Simple | Assert an interrupt, or inject an event, into a VP |
| `SetCpuidPolicy`, `SetMsrPolicy` | Simple | Set the partition's CPUID and MSR policy |
| `LogRead` | Simple | Copy log records out of the log ring |
| `Stats` | Simple | Read counters |

## The run page

*TBD*, from `openvmm-backend-spike`. One page per VP, shared by hv, `hvdrv`, and the VMM:
- the `immediate_exit` flag, which the VMM sets to cancel a run;
- the exit reason and exit message, which hv writes: port I/O (port, size, direction, data); MMIO (GPA, access,
  up to 15 instruction bytes, a register snapshot); MSR (index, direction, value); VMCALL (registers); HLT;
  triple fault; cancellation;
- what the VMM hands back for the next dispatch: instruction completions and events to inject.

The run page is root memory, never an hv frame (T2), and hv reads each of its inputs once per dispatch
(*proposed*).

## The boot protocol

`hv-abi` also defines BootInfo, the record that hvloader hands to hv ([boot](architecture/boot.md)):
- a header with a magic number, a version, and a size (*proposed*);
- the UEFI memory map, the ACPI RSDP, the SMBIOS entry point, and the GOP framebuffer mode;
- the locations of hv, the root kernel, the initramfs, and the command line;
- hv's reserved memory, the AP trampoline page, and the initial page tables.

## Privileges

- The root may make every call above, from CPL 0 only. A VMCALL from root user mode gets #UD (*proposed*, as in
  the TLFS).
- A child's VMCALL is forwarded to its VMM, where OpenVMM's `hv1` emulator handles Hyper-V hypercalls. Children
  have no native hv calls in v0.

## Versioning

The version leaf reports the ABI version. v0 is tagged when `hv-abi-v0` finishes. Later versions add calls and
announce them through feature bits (*proposed*).

## Open questions for `hv-abi-v0`

- Every *TBD* and *proposed* item above.
- The partition properties, and which calls are valid in which lifecycle state.
- How the VMM hands back instruction completions and events, and whether it sees interrupt-window exits.
- Whether GPA mapping calls carry memory types, and whether one frame may be mapped at several GPAs.
- How the run page is registered for a VP.
