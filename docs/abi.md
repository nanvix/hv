# Hypercall ABI v0

> **Status: v0, frozen and tagged `abi-v0`.** This is the ABI that `hv-abi-v0` defines (PLAN.md §4.8, §9.4). Later
> changes never change what v0's encodings mean: they clarify this document, or go into a new version (see
> [Versioning](#versioning)).

The ABI follows the Hyper-V TLFS for its calling convention, its status values, its register names, and the
layouts of its exit messages and register page, so that OpenVMM's `virt_hv` reuses `virt_mshv`'s decoding. Its calls
and their semantics are hv's own: hv doesn't implement the Microsoft Hypervisor's ABI (PLAN.md §2.2).

- The `hv-abi` crate is the normative definition of the encodings: one module per part (`discovery`, `hypercall`,
  `partition`, `memory`, `vp`, `register`, `event`, `policy`, `diag`, `run_page`, `message`, `boot`, and, for the
  [fast paths](#enlightenment-fast-paths), `tlfs`). Its documentation states each call's inputs, outputs, and
  failures.
- `hv-spec` specifies the semantics: every call is a transition of its abstract model, and its `abi` module (in
  review) ties the encodings to those transitions. Verified crates, hv-spec among them, reach hv-abi's types and
  constants through `hv-abi-verus`, whose constants are checked against hv-abi at compile time.
- [OpenVMM integration](openvmm-integration.md) records what OpenVMM needs; [below](#what-openvmm-needs) maps each
  requirement to the ABI. The [hypercall interface](architecture/hypercall-interface.md) page has the architecture.

## Conventions

- x86-64, little-endian, 4 KiB pages. The root passes guest-physical addresses, which equal host-physical
  addresses for the root (identity EPT). Pages are often named by page number: an address divided by 4 KiB.
- Every structure is `repr(C)`, with explicit reserved fields, and its size and the offsets that the TLFS fixes are
  checked at compile time, so it's laid out the same under the kernel's Rust (1.94.1) and hv's (1.100.0).
- Reserved fields and bits of the hypercall inputs must be zero, and hv rejects inputs where they aren't. Reserved
  outputs are zero. (BootInfo's memory-map descriptors are the exception: their padding is the firmware's, and
  readers ignore it.)
- `hvdrv` includes `hv-abi`'s modules with `#[path]`, in edition 2021, inside an `#[allow(missing_docs)]` module:
  the kernel warns on undocumented items. The modules name each other through `super::`. CI's `linux-artifacts`
  job runs `hv-abi`'s tests under the kernel's rustc and edition 2021 ([docs/ci.md](ci.md)).

## Discovery

CPUID leaves from `4000_0000h` describe hv. Only the root sees them, even though its hypervisor bit (CPUID.1:ECX
bit 31) stays hidden, so hvdrv probes `4000_0000h` directly and checks the signature. A child's hypervisor leaves,
`4000_0000h` to `4FFF_FFFFh`, belong to its VMM: hv answers them from the child's CPUID table, such as with the HV#1
leaves of OpenVMM's emulator. For the root, the leaves ignore the subleaf, and registers or leaves not listed read as
zero.

| Leaf | Contents |
|---|---|
| `4000_0000h` | EAX: the highest leaf, `4000_0005h`. EBX, ECX, EDX: the signature `"Nanvix hv"`, padded with NULs |
| `4000_0001h` | EAX: the ABI version, 0 |
| `4000_0002h` | EAX: features, `0Fh`. Bit 0: hv's own APIC for children ([stage B](#stage-b-hvs-apic-for-children)). Bit 1: the registers of [the events that hv holds](#registers) for a stage A VP. Bit 2: that APIC's timer has its one-shot and periodic modes, at the partition's `APIC_FREQUENCY`. Bit 3: the register of a stage B VP's latched INIT and SIPI ([stage B](#stage-b-hvs-apic-for-children)) |
| `4000_0003h` | EAX: the call classes this partition may use, bit `n` for class `n`: `3Fh` for the root |
| `4000_0004h` | EAX: the most VPs a partition can have (256 in v0). EBX: the width of a child's guest-physical addresses, in bits (48 in v0). ECX: the most partitions hv hosts, the root's included (256 unless `hv.toml` sets it, or 1 where children can't run on the platform), so at most ECX − 1 children |
| `4000_0005h` | EAX, EBX: the low and high halves of the TSC frequency, in Hz |

## Calling convention

Only the root kernel calls hv, with VMCALL at CPL 0: at any other CPL VMCALL raises #UD, and a child's VMCALL exits to
its VMM, but where hv keeps the child's hypercall page, hv raises #UD itself for one that the TLFS refuses
([enlightenment fast paths](#enlightenment-fast-paths)). On a processor whose CPUID.0 vendor is AuthenticAMD or
HygonGenuine, where VMCALL raises #UD, the hypercall instruction is VMMCALL, with the same registers and the same
rules, so this document's VMCALL means either. The caller decides what a VMCALL is: the root kernel's is always an hv
call, and a child's is always a TLFS hypercall ([exit messages](#exit-messages)), never one of hv's calls. So hv's call
codes may share numbers with TLFS hypercalls (`0106h` is hv's `QueryGpaPages` and the TLFS's
`HvCallMemoryMappedIoRead`) without confusion. The root's hypervisor leaves name `"Nanvix hv"`, not Hyper-V, so the
root kernel never turns on its Hyper-V support and never issues a TLFS hypercall.

| Register | Input | Output |
|---|---|---|
| RCX | The control word | Unchanged, except for a continued rep call's start index |
| RDX | The input page's GPA, or a fast call's first input | A fast call's first output |
| R8 | The output page's GPA, or a fast call's second input | A fast call's second output |
| RAX | — | The result value |

- **Control word:** bits 15:0 the call code, bit 16 the fast flag, bits 43:32 the rep count, bits 59:48 the rep
  start index; the other bits are zero. A malformed control word (a reserved bit, a fast flag that doesn't match
  the call, a rep field in a simple call, a rep call whose count isn't above its start index, so a count of zero
  too, or a count above the call's limit) fails with `INVALID_HYPERCALL_INPUT`, as in the TLFS.
- **Result value:** bits 15:0 the status, bits 43:32 the reps completed; the other bits are zero.
- **Pages:** the input and output pages are page aligned (else `INVALID_ALIGNMENT`) and root RAM (else
  `ACCESS_DENIED`). A call without an output ignores R8. hv copies the input in once, before it checks it, and
  writes the output once, when the call has its result, so the root can't change an input after hv has checked it.
  hv preserves the other registers, and RDX and R8 too, unless the call succeeds and its row below names an output
  there.
- **Forms:** each call has one form. A simple call passes its input and output in pages; a fast call passes them
  in RDX and R8; a rep call's input page holds a header, then one element per rep for the calls whose reps take
  one (deposit and map: a root page each), and its output page, if any, one element per rep. The other rep calls
  take only the header: unmap, protect, and query apply it to guest page `first + i`, and withdraw returns one
  frame per rep.
- **Rep calls:** hv processes the reps in order, from the start index up to the count, and counts the reps
  completed from rep 0. If all succeed, the call returns `SUCCESS` with the count. If a rep fails, the call returns
  its status with that rep's index: the reps before it keep their effect, and it has none. To bound its time, hv
  may stop after any rep, once it has completed at least one: it then writes the next rep's index into RCX's start
  index and returns without advancing RIP, so the root takes any pending interrupt and executes the same VMCALL
  again, which hv copies and checks anew. hv keeps no state between the two executions.

## Status codes

hv returns the TLFS's `HV_STATUS` values, with these meanings:

| Status | Value | Meaning |
|---|---|---|
| `SUCCESS` | `0000h` | The call completed |
| `INVALID_HYPERCALL_CODE` | `0002h` | Unknown call code |
| `INVALID_HYPERCALL_INPUT` | `0003h` | Malformed control word |
| `INVALID_ALIGNMENT` | `0004h` | The input or output page isn't page aligned |
| `INVALID_PARAMETER` | `0005h` | An input is out of range, or a reserved field isn't zero |
| `ACCESS_DENIED` | `0006h` | A page or frame that the call names isn't root RAM that it may use |
| `INVALID_PARTITION_STATE` | `0007h` | The partition's phase doesn't allow the call (setup or finalized) |
| `UNKNOWN_PROPERTY` | `0009h` | The property is unknown, or can't be written |
| `PROPERTY_VALUE_OUT_OF_RANGE` | `000Ah` | The value is invalid for the property |
| `INSUFFICIENT_MEMORY` | `000Bh` | hv's pool can't hold the metadata the call needs: deposit memory and call again |
| `INVALID_PARTITION_ID` | `000Dh` | No such partition, or the call doesn't apply to it (the root for a child-only call) |
| `INVALID_VP_INDEX` | `000Eh` | No such VP, or an index at or above the partition's VP limit |
| `INVALID_VP_STATE` | `0015h` | The VP is running, or shut down |
| `OBJECT_IN_USE` | `0019h` | A mapped guest page, a frame shared with a child, a run page, or an existing VP |
| `NO_RESOURCES` | `001Dh` | No free pool frame to withdraw, or no room for another partition |
| `FEATURE_UNAVAILABLE` | `001Eh` | The option needs a feature that discovery reports clear |
| `INSUFFICIENT_BUFFER` | `0033h` | The output pages are too small; `GetVpState` still reports the size it needs |
| `CPUID_FEATURE_VALIDATION_ERROR` | `003Ch` | A CPUID entry sets a feature that hv doesn't support for children |
| `CPUID_XSAVE_FEATURE_VALIDATION_ERROR` | `003Dh` | The same for an XSAVE feature |
| `INVALID_REGISTER_VALUE` | `0050h` | A register value is invalid for the VP |
| `UNKNOWN_REGISTER_NAME` | `0087h` | hv doesn't support the register name |

A call fails exactly when its inputs or the state don't allow it, with a status that says why. A call that is
allowed may still fail with `INSUFFICIENT_MEMORY` if it needs metadata: `CreatePartition`, `CreateVp`,
`SetVpCpuid`, and the deposit and map reps. hvdrv then deposits pages and calls again, from the first
rep that didn't complete. A withdraw never needs metadata: a pool frame stays out of the root's mappings through the
tables that its deposit split, so returning it takes none, and a withdraw rep fails only with `NO_RESOURCES`. A
deposit that fails with `INSUFFICIENT_MEMORY` can't succeed by depositing more, so
hvdrv fails the request (with `ENOMEM`) instead of retrying. Either hv's pool is at the capacity that hv fixed at
boot, which deletions free again, or removing the page from the root's mappings needs a page-table split for which
hv's boot-time memory has no table left. Nothing frees that, since split tables stay, so hv sizes its boot-time
memory for the splits that it allows. `NO_RESOURCES` never asks for a deposit either: a withdraw found no free pool
frame, or `CreatePartition` found hv already hosting its most partitions (Partitions, below). hvdrv doesn't retry
it, and fails a `CreatePartition` with `ENOSPC`.

## Calls

All calls are root-only. A call code's high byte is its class, whose bit the privileges leaf reports.

| Code | Call | Form | Input → output |
|---|---|---|---|
| `0001h` | `CreatePartition` | Simple | Flags (zero, but bit 0 for [stage B](#stage-b-hvs-apic-for-children)) → the new child's ID |
| `0002h` | `DeletePartition` | Fast | RDX: an empty child (no mapped guest pages, no VPs) |
| `0003h` | `GetPartitionProperty` | Simple | Partition, property → value |
| `0004h` | `SetPartitionProperty` | Simple | Child, property, value |
| `0005h` | `FinalizePartition` | Fast | RDX: a child |
| `0101h` | `DepositMemory` | Rep (511) | Flags; one root page per rep |
| `0102h` | `WithdrawMemory` | Rep (512) | Flags → one root page per rep |
| `0103h` | `MapGpaPages` | Rep (509) | Child, first guest page, rights, large flag; one root page per rep |
| `0104h` | `UnmapGpaPages` | Rep (4095) | Child, first guest page, large flag |
| `0105h` | `ProtectGpaPages` | Rep (4095) | Child, first guest page, rights, large flag |
| `0106h` | `QueryGpaPages` | Rep (512) | Partition, first guest page → one mapping per rep |
| `0201h` | `CreateVp` | Simple | Child, VP index, the run page's two root pages |
| `0202h` | `DeleteVp` | Fast | RDX: child; R8: VP index |
| `0203h` | `DispatchVp` | Fast | RDX: child; R8: VP index → RDX: interrupted (0), exit (1), or, in [stage B](#stage-b-hvs-apic-for-children), halted (2) |
| `0204h` | `GetVpRegisters` | Simple | Child, VP, up to 256 names → their 128-bit values |
| `0205h` | `SetVpRegisters` | Simple | Child, VP, up to 127 name and value pairs |
| `0206h` | `GetVpState` | Simple | Child, VP, state type, up to 509 root pages → the state's size |
| `0207h` | `SetVpState` | Simple | Child, VP, state type, the root pages that hold it |
| `0301h` | `TranslateGva` | Simple | Child, VP, checks, guest-virtual page → result code, guest-physical page |
| `0302h` | `AssertInterrupt` | Simple | Child, VP, fixed (vector 16 to 255) or NMI |
| `0303h` | `AssertVirtualInterrupt` | Simple | Child, the TLFS's interrupt control, destination, and vector → the VPs to wake ([stage B](#stage-b-hvs-apic-for-children) only) |
| `0401h` | `GetSupportedCpuid` | Simple | Up to 256 (leaf, subleaf) queries → one result per query |
| `0402h` | `SetVpCpuid` | Simple | Child, VP, up to 127 CPUID entries |
| `0403h` | `SetMsrPolicy` | Simple | Child, up to 510 MSR ranges |
| `0404h` | `SetHypercallPolicy` | Simple | Child, up to 2040 TLFS call codes (additive: [fast paths](#enlightenment-fast-paths)) |
| `0501h` | `LogRead` | Simple | A log position → the next position, the bytes lost, and up to 4072 log bytes |
| `0502h` | `Stats` | Simple | Scope (hv, a child, a child's VP, hv's exits, or the frame census) → its counters |

Rep limits in parentheses are what one page holds, or the control word's limit.

**Partitions.** A child starts in setup, in which its VMM sets its properties, its CPUID and MSR policy, its memory,
and its VPs; `FinalizePartition` ends setup, fixes the properties and the policy, stops VP creation, and lets the
VPs run (teardown still deletes them). hv hosts at most the partitions that the limits leaf's ECX reports, the
root's included: beyond that, `CreatePartition` fails with `NO_RESOURCES`, never with `INSUFFICIENT_MEMORY`, until a
deletion frees a slot. A cap of 1 means that hv hosts the root alone, so no child runs on this platform: `hv.toml` set
it so, or hv's CPUs lack what a child's VPs need, such as the exits that hv forces for a child, or `XSAVEC` and
`XSAVES`. Every `CreatePartition` then fails with `NO_RESOURCES`.
`DeletePartition` deletes only an empty child, with no mapped guest pages and no VPs, and returns its metadata to
the pool. It fails with `INVALID_PARTITION_ID` if RDX isn't a child, and with `OBJECT_IN_USE` if the child isn't
empty. So every call does bounded work, and hv has no "deleting" state: hvdrv tears a child down with
`UnmapGpaPages` over its memory (rep calls, which continue as needed), `DeleteVp` for each VP, `DeletePartition`,
and then `WithdrawMemory` for the pool frames that the child's metadata freed. A child's ID isn't reused while a CPU
may still hold translations tagged with it. v0 has one property, `TSC_OFFSET` (1): the child's TSC reads as the
host's plus the offset; it defaults to 0, and the root's is always 0. Writing any of a child's VPs' TSC register sets
the offset too, at any time, as in Hyper-V: all the child's VPs share it, and `GetPartitionProperty` reads it. Stage B
adds one, `APIC_FREQUENCY` ([the timer's modes](#stage-b-hvs-apic-for-children)).

**Memory.** Deposit moves root RAM that no child shares and no VP uses as its run page into hv's pool, out of the
root's reach (and its devices'); withdraw returns free pool frames of hv's choosing, and every page that it returns
is zero: hv zeroes every frame that returns to its pool, a deleted VP's or partition's metadata among them, before
it reuses it or the root withdraws it, so no withdrawn page holds a child's state. A root frame maps into at most
one child, at one guest page, write-back with the child's PAT in effect. On a CPU without self-snoop
(CPUID.01H:EDX.SS), a child's uncached or write-combining alias of the root's write-back mapping wouldn't stay
coherent, so there hv ignores the child's PAT and every access is write-back. Rights are read, write, and execute,
and must include read: hv maps no execute-only or write-only pages. Unmap skips guest pages that aren't mapped, and
unmap and protect never need memory and return only after no CPU and no IOMMU can still use a translation of the
child's that they removed or narrowed (T4), so a well-formed unmap of a child's pages always succeeds. The root keeps
its own access to the frames, and so do its devices: child RAM stays in the root's DMA domain in v0. A query result
is zero for an unmapped page, else the root frame's address and the rights. The guest pages of every call stay below
2^52, the pages of 64-bit addresses: a call whose range reaches past them fails with `INVALID_PARAMETER`.

With the large-page flag (`HV_MAP_GPA_LARGE_PAGE`'s bit, 31), each rep of a map, unmap, or protect covers a 2 MiB
large page, and the rep count counts large pages: 512 guest pages from a multiple of 512, mapped to 512 contiguous
root frames from a multiple of 512, as one mapping. hvdrv maps large pages where its pinned memory is 2 MiB
contiguous, and 4 KiB pages elsewhere. hv maps, protects, and unmaps a large mapping whole: a large unmap clears its
2 MiB however it was mapped, and a rep without the flag on a page inside a large mapping fails with
`INVALID_PARAMETER`, since it would split it. A misaligned large page fails the same way. Queries stay per 4 KiB
page. On CPUs that iTLB multihit affects (CVE-2018-12207: `IA32_ARCH_CAPABILITIES` doesn't enumerate
`PSCHANGE_MC_NO`), and on CPUs whose EPT has no 2-MByte pages, hv backs a child's large mapping with one table of
512 4 KiB EPT entries, each with the mapping's rights, instead of a 2 MiB leaf, so only TLB reach changes; such a
map may take a pool frame for the table, and fails with `INSUFFICIENT_MEMORY` without one, like any map that needs
metadata.

**VPs.** `CreateVp` makes a VP of a child in setup: idle, in its reset state, with an empty CPUID table, and with
its run page. `DispatchVp` runs the VP on the calling CPU until an exit needs the VMM (exit: the message is in the
run page) or hv returns the CPU with nothing for the VMM (interrupted: hvdrv takes any pending interrupt and
dispatches again). hv returns that way, for example, when a physical interrupt arrives, and at three bounds that keep a
child from holding a CPU in hv: after it reflects an exception whose exit interrupted another event's delivery, which
stays pending for the next dispatch, after 64 exits in a row that it handled itself, and at a second NMI's exit in a
row. `DispatchVp` fails before
finalization and for a running or shut-down VP, and with `FEATURE_UNAVAILABLE` where children can't run: on a host
where hv can't switch a child's state, since its CPUs share no VMX capabilities for children, lack `XSAVEC`
or `XSAVES`, lack `IA32_TSC_AUX` (neither `RDTSCP` nor `RDPID`), which hv switches too, have protection keys without XSAVE's `PKRU` component, or can't hold the XSAVE components that a child
may enable in a page in the compacted format, and on a CPU whose `IA32_TSC_AUX`, XSAVE features or controls of `IA32_SPEC_CTRL` aren't
the boot CPU's, since a child's XSAVE state and its value of the register move with its VP (real CPUs enumerate the
same on every core). The
register and state calls need an idle VP. `SetVpRegisters`
sets all its values or none. The set calls check each value on its own (reserved bits, the VP's CPUID features);
the checks that tie registers together, as VM entry's do, wait for `DispatchVp`, which fails with
`INVALID_REGISTER_VALUE` without entering the VP, so a VMM can restore state in any order, except for a stage B
partition's APIC registers, which have an order ([stage B](#stage-b-hvs-apic-for-children)). In v0, `DispatchVp` also
fails that way for a VP in 32-bit PAE paging mode (CR0.PG and CR4.PAE set, EFER.LMA clear): entering it would need
its page-directory pointers, which hv would have to load from guest memory, as MOV to CR3 does. So a 32-bit PAE
guest can't run in v0. A 64-bit guest passes from protected mode without paging straight into IA-32e mode, so it
never stops in that mode. State types: `XSAVE`
(1), the compacted `XSAVES` format of the features that the VP's CPUID enables; `APIC` (2), the vLAPIC's registers
in a [stage B](#stage-b-hvs-apic-for-children) partition (`FEATURE_UNAVAILABLE` in stage A). `GetVpState` writes
the state into the pages that it lists, and its size into the
output page. If the pages are too small, it fails with `INSUFFICIENT_BUFFER` and still writes the size, so a VMM
asks for the size with no pages, as with `WHvGetVirtualProcessorState`. The size follows only from the VP's CPUID
table, which the VMM set. A new VP's CPUID table is empty and reports no features, so a VMM sets a VP's CPUID before
its registers: until then, a value that needs a feature, such as CR4.OSXSAVE, EFER.LME, or an XCR0 component beyond
x87 and SSE, fails with `INVALID_REGISTER_VALUE`. A `SetVpCpuid` that changes the XSAVE components that the table
enables resets the VP's XCR0 and XSAVE state, but XMM0 to XMM15, to their reset values. XCR0's is 1, x87 alone,
which every table allows, so the VP's XCR0 never enables a component that its table doesn't. An `XSAVE` state that
`SetVpState` takes is one that `XRSTORS` takes, with no reserved bit set in MXCSR even where its header leaves SSE's
state out. `GetVpState` writes SSE's state present, as `XRSTORS` loads it: XMM0 to XMM15 zero and MXCSR 1F80h where
the VP's state left it out.

**Translation and events.** `TranslateGva` walks an idle VP's page tables as an access with the given checks
would (read, write, execute, privilege exempt), and returns the TLFS result code (0 to 6) and the guest-physical
page; a failed walk is a successful call. It uses the paging features of hv's CPUs, as the processor does, with their
vendor's reserved bits: AMD's and Hygon's CPUs reserve bit 8 of a PML5E and of a PML4E, which Intel's ignore. In PAE
mode, the walk reads the four PDPTEs at CR3 again, as `MOV` to CR3 would, so a present one that sets a reserved
bit, which `MOV` to CR3 refuses, ends it with `INVALID_PAGE_TABLE_FLAGS`. A paging structure that the child's
memory doesn't map, or doesn't let it read, ends the walk with `GPA_UNMAPPED` or `GPA_NO_READ_ACCESS`, and a
non-canonical address, or a page beyond 52 bits, isn't present. The walk only reads: v0 doesn't take the TLFS flag
that sets the accessed and dirty bits, which fails with `INVALID_PARAMETER`. `AssertInterrupt` makes an NMI or a
fixed interrupt pending for a VP in any state; pending events are a set, and hv injects one per entry, NMIs first,
then the highest vector, once the VP can take it, opening the interrupt or NMI window when it can't yet. In a stage A
partition, a fixed interrupt also waits while CR8 is at or above its class, its vector's high 4 bits, as at the
processor's APIC, and hv injects it once CR8 is below its class. That goes for the run page's injection too, which
hv takes as `AssertInterrupt` would, so a VMM may have to deliver its PIC's interrupt another way
([the run page](#the-run-page)). CR8 holds back neither an NMI nor the pending interruption.

**Policy.** CPUID is set per VP, because leaves 1, 0Bh, and 1Fh carry the VP's APIC ID. `GetSupportedCpuid`
answers what hv can virtualize for a child: the CPU's features among those that hv offers a child, an allowlist
(hv-abi's `child_features`) that leaves out what hv doesn't virtualize yet; leaf 0Dh's XSAVE layout for the
components that a child may enable, with the CPU's largest XSAVE area in subleaf 0's ECX, which covers them; and
leaf 8000_0008h's address widths. The allowlist holds the controls of IA32_SPEC_CTRL and IA32_PRED_CMD wherever the
CPU enumerates them, leaf 7's on Intel's CPUs and leaf 8000_0008h's EBX on AMD's, with AMD's hints and the CPU's
immunity facts there, but not VIRT_SSBD. Every other field reads zero, since the VMM sets it: the vendor, the
signature, the topology, the caches, and leaf 7's highest subleaf. A later hv may offer more, so a VMM builds its
tables from `GetSupportedCpuid`. `SetVpCpuid` merges entries into a VP's table, all or none, during setup. An entry
has KVM's subleaf-significant flag: without it, the entry answers every subleaf of its leaf that has no entry of its
own. hv answers a child's CPUID with the subleaf's entry, else the leaf's, else zeros, and then sets the bits that
follow the VP's registers, as the CPU does: CPUID.01H:ECX.OSXSAVE follows CR4.OSXSAVE, CPUID.(07H,0):ECX.OSPKE follows
CR4.PKE, and leaf 0Dh's XSAVE sizes for the enabled features follow XCR0 and IA32_XSS: EBX of subleaf 0, and EBX of
subleaf 1 if its EAX reports XSAVEC or XSAVES (bits 1 and 3), as KVM does; else it stays as the table has it.
Outside the hypervisor range, an entry may set only the features that `GetSupportedCpuid` reports for the entry's
subleaf, or for subleaf 0 if the entry answers every subleaf, and otherwise `SetVpCpuid` fails with
`CPUID_FEATURE_VALIDATION_ERROR`:

- the feature bits that hv-abi's `feature_bits` names: ECX and EDX of leaves 1 and 8000_0001h (but OSXSAVE, and the
  hypervisor bit, which the VMM sets), EBX, ECX, and EDX of leaf 7's subleaf 0 (but OSPKE), every bit of its other
  subleaves, EDX of leaf 8000_0007h, and EBX of leaf 8000_0008h. An entry for leaf 7 names its subleaf;
- leaf 8000_0008h's physical and linear address widths, which an entry may narrow but not widen;
- in leaf 0Dh, whose entries name their subleaf and fail with `CPUID_XSAVE_FEATURE_VALIDATION_ERROR` instead: only
  the XSAVE components that a child may enable (x87, SSE, AVX, AVX-512, and PKRU: hv-abi's `XSAVE_COMPONENTS`), no
  supervisor component and no XFD, and the CPU's size, offset, and alignment for each of those components.

The table, once the call's entries are merged into it, must also report protection keys (CPUID.(07H,0):ECX.PKU)
only with XSAVE's PKRU component (component 9 in leaf 0Dh's subleaf 0), and otherwise `SetVpCpuid` fails with
`CPUID_XSAVE_FEATURE_VALIDATION_ERROR` too. hv's world switch saves a child's XSAVE components, its PKRU among them
only with the component, so a VP with protection keys keeps its PKRU across runs. A VMM that splits its table over
several calls sends leaf 0Dh's subleaf 0 with or before a leaf 7 entry that reports PKU. `GetSupportedCpuid` reports
the component wherever the CPU's XSAVE has it, as on every CPU with PKU that runs children (`DispatchVp`), so a table
built from it passes there.

Every other bit is the VMM's: the vendor, the signature, the topology and APIC IDs, the caches, and the brand.
The MSR policy is the partition's: hv handles a child's accesses to the MSRs in it, natively or through an exit to
hv, and forwards the others to the VMM, except the accesses that a child makes natively in v0, whatever its policy
(below). hv can handle the MSRs whose state it switches (hv-abi's `HANDLEABLE_MSRS`): the SYSENTER MSRs,
IA32_DEBUGCTL, IA32_PAT, IA32_SPEC_CTRL, IA32_XSS, IA32_EFER, the SYSCALL MSRs (STAR, LSTAR, CSTAR, FMASK), the FS
and GS bases, the kernel GS base, and IA32_TSC_AUX. It also handles IA32_PRED_CMD, a command MSR with no state: a
child's write of 1 runs IBPB on the CPU, and a write of 0 does nothing. Any other value, and every read, raise #GP,
as do all its accesses on a CPU without IBPB. A new child's policy holds all of them, and `SetMsrPolicy` replaces
it with a subset of the list. The list also holds the MSRs of the enlightenments' fast paths that hv has, which a new
child's policy doesn't hold ([below](#enlightenment-fast-paths)).

In v0, every child runs with the same MSR filter, so `SetMsrPolicy` can't route every one of these to the VMM. A
child always reaches some of them natively, with its own values, which hv switches for it, whatever its policy:
- the SYSENTER MSRs;
- IA32_PAT and IA32_EFER, and IA32_SPEC_CTRL wherever hv switches it, which it does wherever the CPUs list it;
- the SYSCALL MSRs;
- the FS and GS bases, and the kernel GS base;
- IA32_TSC_AUX;
- IA32_DEBUGCTL's reads.

The policy decides for the accesses that exit: IA32_XSS's, IA32_PRED_CMD's, IA32_DEBUGCTL's writes, IA32_SPEC_CTRL's
where hv doesn't switch it, and, once hv has them, those to the MSRs of the
[fast paths](#enlightenment-fast-paths) that the VMM opts into. hv handles them if the policy holds the MSR, and
forwards them to the VMM otherwise. hv accepts a child's write of IA32_DEBUGCTL's LBR and BTF and ignores both, so the
register reads back 0, and raises #GP for any other bit, so a child's single steps over branches only (Linux's
`PTRACE_SINGLEBLOCK`) step over every instruction instead. Where hv doesn't switch IA32_SPEC_CTRL, whose CPUs don't
list it, hv raises #GP for a child's access to it where the policy holds it, as a CPU without the register does. A
later ABI may let a policy route the natively run MSRs to the VMM too.

**Diagnostics.** hv's log is UTF-8 text, one line per record, of which hv keeps the latest bytes in a ring. A
position counts the bytes logged before it: `LogRead` returns up to 4072 bytes from the position, or from the oldest
kept byte if the ring overwrote it (`lost` says how many were lost), and a reader passes `next` to its next call
until a call returns no bytes, with the log's end in `next`. Position 0 starts at the oldest kept byte. Positions,
and `Stats`' bytes logged, count this boot's log only. After a warm reset, hv logs the last lines of the previous
boot's log, which it finds in the persistent log region ([the boot protocol](#the-boot-protocol)), as records of its
own, so a reader finds them in this boot's log. Each keeps the level that the previous boot logged it at, is marked
`previous boot:`, and holds only printable ASCII: the region is untrusted, so hv splits its text at line breaks and
replaces every other byte that isn't printable ASCII with `?`, and no line can pass for a record of this boot.
`Stats` returns fixed blocks of counters: hv's (children, pool frames, free pool frames, bytes logged), a child's
(VPs, mapped guest pages, pool frames that hold its metadata, interrupts whose destination named no VP), a VP's
(dispatches, exits for the VMM, interrupted dispatches, exits that hv handled), and hv's VM exits since it started:
for each VMX basic exit reason below 128 (SDM Vol. 3D, Appendix C), at 16 times the reason, the exits from the
root's VPs and then from the children's, and then,
at index 128, those of a kind that VMX has no basic reason for. A VM-entry failure counts under its basic reason.
Under SVM, hv counts each exit that its backend reports at the basic reason that VMX gives the same kind of exit, and
one with no such kind at index 128; the #VMEXITs that the backend completes by itself, which VMX doesn't take, aren't
counted: its CR and EFER completions, and the NMI window's steps. hv adds up each CPU's counts without stopping the
CPUs, so while VPs run, they aren't a snapshot. A later hv may count more reasons, after these. The frame census
counts the frames below the platform's physical-address limit by owner, each in one class, under the frame table's
lock: hv's (its memory, and the MMIO that it keeps from the root), the root's (RAM that only the root maps), shared
(root RAM that a child also maps, zero once no child maps any frame, so a frame that a deleted child left mapped
shows there), free and used pool frames, and reserved (firmware memory, MMIO that the root may access, and the frames
above the RAM).

## Registers

Register names and value formats are the TLFS's (`HV_REGISTER_NAME`). A value is 128 bits, zero-extended; segment
and table registers use the TLFS segment and table formats. A name with bit 31 set is hv's own: hv reserves those
names for its own registers, and no TLFS name, nor any that OpenVMM's `hvdef` knows, sets that bit today. v0 supports
these names, and others fail with `UNKNOWN_REGISTER_NAME`:

| Group | Names |
|---|---|
| General | RAX to R15, RIP, RFLAGS |
| Vector | XMM0 to XMM15 |
| Control | CR0, CR2, CR3, CR4, CR8, XCR0 (`XFEM`) |
| Debug | DR0 to DR3, DR6, DR7 |
| Segments and tables | ES, CS, SS, DS, FS, GS, LDTR, TR, IDTR, GDTR |
| MSRs | TSC, EFER, `KERNEL_GS_BASE`, PAT, SYSENTER_CS/EIP/ESP, STAR, LSTAR, CSTAR, SFMASK, the MTRRs, `TSC_AUX`, XSS, S_CET, SSP, the interrupt SSP table address, `TSC_DEADLINE` |
| Events | Internal activity state, pending interruption, interrupt state, pending events 0 and 1, pending debug exceptions; in a stage A partition, also the held events, `HELD_EVENTS0` (`8001_0004h`) and `HELD_EVENTS1` (`8001_0005h`), hv's own |

In v0, and in a stage A partition, the VMM keeps halt and wait-for-SIPI itself, and its APIC has no TSC-deadline mode
(CPUID hides it), so the internal activity state and `TSC_DEADLINE` read as zero and take only zero
([stage B](#stage-b-hvs-apic-for-children) gives them meaning); so does pending event 1, since an
exception's event fits in pending event 0. Children don't see CET in v0, so S_CET, SSP, and the interrupt SSP table
address read as zero and take only zero too. Writing the activity state makes a shut-down VP active again.
The pending interruption can have any TLFS type, 0 to 6, since an exit can interrupt a software
interrupt or exception. `SetVpRegisters` takes a pending interruption and a pending exception event (pending
event 0) together, since it checks each value on its own, but `DispatchVp` fails with `INVALID_REGISTER_VALUE` if
both registers are pending, and no exit leaves both. Any return, an `interrupted` one included, may leave the pending
interruption set, with a delivery that an exit cut short, or that hv took for an entry that it then didn't make, so a
VMM that sets pending event 0 reads the pending interruption first. `DispatchVp` delivers pending event 0 at the VP's
next entry, as an exception that hv reflects: with its error code, if it has one (none in real mode, where no
exception pushes one), and with a #PF's parameter in CR2 or a #DB's debug conditions in DR6 (B0 to B3, BLD, BD, BS,
BT, and RTM, active high as in VMX's pending debug exceptions). hv ignores a #DB parameter's other bits. The event
then reads as not pending, and the pending interruption holds it until its delivery completes. Pending event 0 goes
ahead of the VP's pending debug exceptions, which that entry loses, as VMX's entry does with an injected hardware
exception; a VMM that wants the trap first injects the #DB as pending event 0 itself. `SetVpRegisters` takes a
parameter only for #DB and #PF: any other exception's must be zero, or the call fails with `INVALID_REGISTER_VALUE`.
The pending debug exceptions (TLFS
`HvX64RegisterPendingDebugException`, 0001_0007h, in WHP's `WHV_X64_PENDING_DEBUG_EXCEPTION` format: bits 3:0, the
breakpoints met; bit 4, a single step) are the debug exceptions that an interrupt shadow or a halt held back at an
exit, such as a single step over MOV SS, which the VP's next entry delivers. When they hold a single step or a
breakpoint that DR7 enables, the entry delivers them before any NMI or interrupt, which hv holds back until then; a
delivery to redo or pending event 0 goes first, though, and that entry keeps them only after a software interrupt or
exception under blocking by MOV SS (Intel SDM Vol. 3C §29.7.3). hv sets the single-step bit itself when it
completes an instruction for a VP whose RFLAGS.TF is set, where the processor would raise the trap; no other write
changes the register implicitly. With an interrupt shadow, VM entry on Intel needs the bit set exactly when RFLAGS.TF is
(and the guest's IA32_DEBUGCTL.BTF clear), so `DispatchVp` fails with `INVALID_REGISTER_VALUE` otherwise. On AMD, with
an interrupt shadow, it fails so if the register holds a single step, or a breakpoint that DR7 enables, even where
another exception would go first or the dispatch would return `halted`: hv can't tell whether STI or MOV SS made the
shadow, which decides when the debug exception comes. A VMM that saves and restores a VP's registers saves and restores
this register too; it resets to zero, and INIT clears it. The
run page's injection is separate: hv queues it as `AssertInterrupt` would. VMX's unusable segments read as not present, and a segment set with P clear becomes
unusable, as in KVM. x87 and the other XSAVE features travel in the XSAVE state, which holds the XMM registers too,
and the APIC registers stay the VMM's until stage B.

**The held events (stage A).** hv holds each NMI and fixed interrupt that it takes for a stage A VP, with
`AssertInterrupt` or from the run page as a dispatch starts, until it injects it. Two registers of hv's own give them
to the VMM, where the features leaf has bit 1 set: `HELD_EVENTS0` has a bit for each vector from 0 to 127, and
`HELD_EVENTS1` for each from 128 to 255. The NMI is vector 2. hv holds no event with vector 0, 1, or 3 to 15, so those
bits of the first register are reserved: they read as zero, and a write that sets one fails with
`INVALID_REGISTER_VALUE`.
- A write replaces the events that the register has bits for, and keeps the other register's. Zeros in both drop every
  event that hv holds for the VP. A VMM that drops one event by writing back the others can lose one that
  `AssertInterrupt` adds between its read and its write.
- These registers don't show what else hv may deliver to the VP: the run page's injection, which hv takes when the next
  dispatch starts; a delivery that an exit cut short, which is the pending interruption; pending event 0; and the
  pending debug exceptions. If an exception that hv raises or reflects goes ahead of an NMI or an external interrupt
  in the pending interruption, even one that the VMM set, hv holds that event again, and these registers show it.
- So a VMM that applies INIT to a VP writes zeros to both registers, the pending interruption, pending event 0, and the
  pending debug exceptions, and clears the run page's injection. Otherwise the VP takes an event from before the INIT.
  A VMM that saves a VP saves all of them, and one that restores it writes all of them back.
- In a stage B partition, the VPs' vLAPICs hold their events, and a call that names one of these registers fails with
  `UNKNOWN_REGISTER_NAME`.

A new VP starts in its reset state: until the VMM sets a register or the VP runs, the register reads as its reset
value. That state is the architectural one after power-up (Intel SDM Vol. 3A, Table 10-1), as KVM and the Microsoft
hypervisor create VPs: real mode at the reset vector, with CS's selector F000h, base FFFF_0000h, limit FFFFh, and
attributes 9Bh, and RIP FFF0h. RFLAGS is 2, CR0 6000_0010h, XCR0 1, DR6 FFFF_0FF0h, DR7 400h, and PAT
0007_0406_0007_0406h. The other segments have limit FFFFh and attributes 93h (LDTR 82h, TR 8Bh), and GDTR and IDTR
have limit FFFFh. The TSC reads as it always does, the host's plus the partition's `TSC_OFFSET`. Everything else is
zero, RDX included: it holds the processor signature, CPUID.01H:EAX, which a new VP's empty CPUID table gives as 0.
The XSAVE state starts in its initial configuration.

`SetVpRegisters`, `SetVpState`, and the register page's dirty fields at `DispatchVp` take a value only if it fits
its register, sets no reserved bit, and uses only features that the VP's CPUID table reports; otherwise the call
fails with `INVALID_REGISTER_VALUE` (hv-spec's `abi::registers` states each register's rule). CR4's UMIP, LA57,
FSGSBASE, PCIDE, OSXSAVE, SMEP, SMAP, PKE, LASS, and LAM_SUP, and EFER's SCE, LME and LMA, and NXE need their
features; CR4's VMXE, SMXE, KL, CET, PKS, UINTR, and FRED stay clear. A VP's table narrows what CPUID reports and what
these calls take, not what the child's own MOV to CR4 may set: hv refuses only the enables whose features its offer
hides, and the CPU bounds the rest
([state-switch obligations](architecture/partitions-and-world-switch.md#state-switch-obligations)). XCR0 holds x87 and
only components that the table enables, in combinations that XSETBV takes; IA32_XSS takes only zero, since a child has
no supervisor XSAVE component; `TSC_AUX` holds 32 bits, zero without RDTSCP and RDPID; STAR's bits 31:0 stay clear
under VMX, since Intel 64 processors reserve them, while under SVM they hold any value, since AMD's processors hold
legacy mode's SYSCALL target there, so that a VMM can set back the STAR that a child's own WRMSR gave it, and
DispatchVp checks them by the same rule; the MTRRs are zero without the MTRR feature. The
table's address widths, CPUID.80000008H:EAX (48-bit linear and 36-bit physical without that leaf), bound addresses: the
MSRs that hold linear addresses, the GDTR and IDTR bases, and the bases of present FS, GS, LDTR, and TR segments are
canonical, present ES, CS, SS, and DS segments have bases below 4 GiB, and CR3 and the variable-range MTRRs stay below
MAXPHYADDR. A pending interruption or pending event 0 is one that VM entry can inject: an 8-bit vector that fits its
type, an error code below 2^16 and only for an exception that pushes one, an instruction length from 1 to 15 for the
software types, the nested bit clear (hv never reports a nested event), and in pending event 0 an exception, with a
parameter only for #DB and #PF. Every reset value passes under the empty table. Whether an exception's error code fits
the VP's mode waits for `DispatchVp`, which fails with `INVALID_REGISTER_VALUE` for a first delivery that VM entry
couldn't make: an exception that, outside real mode, pushes no error code where its vector pushes one, or that pushes
one in real mode.

## The run page

Each VP has a run page: two root pages that `CreateVp` registers and `DeleteVp` releases, which hv, hvdrv, and the
VMM share. They're never hv frames (T2). The VMM can write them at any time, so hv reads each input once, when the
call that takes it starts, and checks its own copy; it writes its outputs when the call or the dispatch ends.

**Page 0, control:**

| Offset | Field | Written by | Read by | Meaning |
|---|---|---|---|---|
| 0 | Exit message (256 bytes) | hv | VMM; hvdrv reads the kind on a stage B exit | The message of the exit that ended the dispatch |
| 256 | Injection (8 bytes) | VMM; hv zeroes it | hv | An external interrupt (vector 16 to 255) or an NMI, in the TLFS pending-interruption format; hv takes it at dispatch, as `AssertInterrupt` would. In [stage B](#stage-b-hvs-apic-for-children), the external interrupt is the PIC's, which hv injects only while the vLAPIC accepts the PIC's interrupts, and takes, so zeroes, only once it has injected it. hv writes the field as each dispatch that took the VMM's inputs ends, so the VMM writes it only between its dispatches. In stage B that may be a PIC vector that hv took in an earlier dispatch and that an exit's handling then displaced, which is still owed ([the PIC](#stage-b-hvs-apic-for-children)) |
| 264 | `immediate_exit` | VMM, at any time | hvdrv | Nonzero: hvdrv returns `-EINTR` instead of dispatching; hv never reads it |
| 265 | Interrupt window | VMM | hv | 0 or 1. 1: exit with `X64_INTERRUPTION_DELIVERABLE` once the VP can take an external interrupt of the class at 267 |
| 266 | NMI window | VMM | hv | The same for an NMI |
| 267 | Interrupt priority | VMM | hv | The waiting interrupt's class, its vector's high 4 bits (TLFS `InterruptPriority`): the window opens once RFLAGS.IF is set, no shadow or pending event blocks it, and CR8 is below the class; 0 skips the CR8 check. An interrupt that hv holds back for CR8 doesn't block it. [Stage B](#stage-b-hvs-apic-for-children) takes only 0 |
| 268 | Reserved (4 bytes) | | | Zero; hv doesn't read it |
| 272 | Deadline (8 bytes) | hv | hvdrv | [Stage B](#stage-b-hvs-apic-for-children): when the vLAPIC's timer is due next, in the root's TSC, which hv doesn't offset: at its armed TSC deadline, or at the end of its count. It's the root's TSC at the return plus the cycles left until then, saturating at FFFF_FFFF_FFFF_FFFFh, or 1 if that has passed; 0 when the timer isn't armed, and for a count whose LVT entry is masked. It's 0 too for a count whose clock stands still (provisional). Written whenever a `DispatchVp` succeeds, and left as it was when one fails; zero in stage A |
| 280 | Armed (8 bytes) | hvdrv | hv | Stage B: the root's TSC value at which `hvdrv`'s timer for the VP is armed, or 0 for none; all ones for a saturated deadline, for which `hvdrv` arms no timer: that deadline isn't below it, so the check doesn't loop. Once a deadline has passed, as hv reported it (1) or since, `hvdrv` arms no timer for it: hv's next `DispatchVp` expires the VP's timer before it enters the VP, so a timer that fired at once would only cost an entry and an exit. Instead, where the VP's deadlines have come at a steady pace, `hvdrv` arms its timer shortly before the one that it expects next, and this says where. Otherwise, this is 0, and that dispatch returns first if a deadline is set again. hv needn't know which it is: it returns for a deadline below this value, and for a later one, the timer only fires early. hv reads it once per `DispatchVp` |
| 288 | Wake set (32 bytes) | hv | hvdrv | Stage B: bit i % 8 of byte i / 8 set when VP i of the partition got an event while halted or waiting for a SIPI, and clear for an index without a VP. Written whenever `DispatchVp` succeeds; zero except on `interrupted` or a superseding `UNRECOVERABLE_EXCEPTION` exit. A failed dispatch leaves it untouched and `hvdrv` ignores it |
| 320 | Reserved | | | Zero; hv doesn't read it |

**The PIC's interrupt in stage A.** The TPR doesn't hold back an interrupt from the PIC (ExtINT), but hv can't tell
one in the injection from a fixed interrupt, and holds either back while CR8 is at or above its class. So a stage A
VMM sets a PIC's interrupt that CR8 would hold back as the VP's pending interruption instead, with `SetVpRegisters`,
as an external interrupt (type 0). The VP's next entry delivers it before any other event, whatever CR8 holds. If an
exception that hv raises or reflects goes first after all, as when an exit cuts the delivery short, hv holds the
interrupt from then on as it holds a fixed one, for CR8 too. The VMM first checks that:
- RFLAGS.IF is set and the interrupt state has no shadow. `DispatchVp` takes the pending interruption without them,
  but hv then holds it back until the VP can take it, and every other event behind it, NMIs included;
- no interruption is pending, since the write replaces it;
- pending event 0 isn't pending, since `DispatchVp` fails with `INVALID_REGISTER_VALUE` if both are;
- the pending debug exceptions hold no single step, and no breakpoint that DR7 enables, since that entry would lose
  them.

An `X64_INTERRUPTION_DELIVERABLE` exit for the interrupt window, which the VMM asks for with priority 0 for its PIC,
says that all of these hold, until the VMM changes the VP's state.

**Page 1, registers:** the TLFS `HV_X64_REGISTER_PAGE` layout (version 1, valid from `CreateVp` on). hv rewrites it
at every exit and whenever a call changes the VP's state. The VMM may change the general registers, RIP, RFLAGS,
XMM0 to XMM5, and the six segments, each group with its dirty bit; CR0, CR3, CR4, CR8, EFER, DR7, the pending
interruption, and the interrupt state are read only there. In a [stage B](#stage-b-hvs-apic-for-children) partition,
CR8 (word 47) is the class of the vLAPIC's TPR, as a read gives it. The calls that read registers or state, and
`TranslateGva`, see the dirty fields in place of hv's copy and leave them dirty. The calls that set registers or
state, and `DispatchVp`, take the dirty fields as values to set, below the ones that the call names, and clear the
dirty bits when they succeed. The VMM sets RIP when it completes the instruction that exited, so taking a dirty RIP
also ends an STI or MOV SS interrupt shadow, unless the call names the interrupt state. A reserved dirty bit fails
each of these calls with `INVALID_PARAMETER`, `TranslateGva` included, and so do a window field above 1, a priority
above 15, or a malformed injection for `DispatchVp`.

## Exit messages

hv writes a TLFS `HV_MESSAGE` (a 16-byte header and a 240-byte payload) for each exit that needs the VMM. Every
intercept payload starts with the TLFS intercept header: the VP index, the instruction length and CR8, the access
type, the execution state (CPL, CR0.PE, CR0.AM, EFER.LMA, an interrupted event delivery, the interrupt shadow),
CS, RIP, and RFLAGS. hv fills the fields listed and zeroes the rest.

| Type | Value | Exit | Payload | VMM completes |
|---|---|---|---|---|
| `X64_IO_PORT_INTERCEPT` | `8001_0000h` | Port I/O | Port, size, string and REP flags, RAX, DS, ES, RCX, RSI, RDI; no instruction bytes yet (the count is 0), so the VMM reads a string instruction at RIP | `IN`: RAX. `INS`: the guest memory and RDI; `OUTS`: RSI; with REP, also RCX. RIP moves past the instruction once it's complete; a REP form that stops early keeps RIP on it |
| `UNMAPPED_GPA` | `8000_0000h` | Access to an unmapped guest page (MMIO), or under SVM to an address that the processor refuses, whatever the VMM mapped there | Access type, GPA, GVA if valid and whether it translates to the GPA, where the GVA is never valid under SVM, whose nested page faults report none; no instruction bytes yet (the count is 0), so the VMM reads the instruction at RIP | The registers the instruction changes |
| `GPA_INTERCEPT` | `8000_0001h` | Access that the page's rights deny | As `UNMAPPED_GPA` | The same |
| `MSR_INTERCEPT` | `8001_0001h` | `RDMSR` or `WRMSR` outside the MSR policy | MSR, RDX, RAX | RAX and RDX for `RDMSR`; RIP |
| `HYPERCALL_INTERCEPT` | `8000_0050h` | A child's `VMCALL` | RAX, RBX, RCX, RDX, R8, RSI, RDI, XMM0 to XMM5 | The result; RIP |
| `X64_HALT` | `8001_0007h` | `HLT`, which hv has completed (stage A; in stage B, `DispatchVp` returns `halted` instead) | Header only | Nothing. hv may still have an event that the VP can take: one of [the held events](#registers), as after `STI; HLT`, where the STI's shadow held it back until the `HLT`, or a debug exception: a single step, such as the one over the `HLT`, or a breakpoint that DR7 enables, in the pending debug exceptions. The VMM then dispatches the VP again instead of halting it, and hv injects the event |
| `X64_INTERRUPTION_DELIVERABLE` | `8001_0008h` | A requested window opened | Interrupt or NMI | Inject |
| `X64_APIC_EOI` | `8001_0004h` | [Stage B](#stage-b-hvs-apic-for-children): the EOI of a level-triggered vector, which hv has completed | The TLFS `HV_X64_APIC_EOI_MESSAGE`: the VP index and the vector, without an intercept header | Nothing; the VMM's IOAPIC takes the EOI |
| `UNRECOVERABLE_EXCEPTION` | `8000_0021h` | Triple fault, or hv can't run the VP on for another reason than the next row's, such as an exit that it doesn't support, or one that left a state that its checks refuse. The VP is shut down | Header only | Reset or stop the VM |
| `INVALID_VP_REGISTER_VALUE` | `8000_0020h` | hv's checks before a VM entry refuse the VP's state, as after it turned on 32-bit PAE paging, which v0 doesn't run | VP index | Fix the state |

A child's VMCALL is a TLFS hypercall, which hv forwards at any CPL, but for the calls that it refuses itself (below),
with the registers of the TLFS calling convention, its 32-bit form's included. The VMM completes it through the
register page, as the TLFS returns:
- the status and the reps completed in RAX (EDX:EAX in the 32-bit form);
- a fast call's outputs in RDX, R8, and XMM0 to XMM5;
- RIP past the VMCALL, by the header's instruction length.

A rep call that the VMM stops early keeps RIP on the VMCALL, with its new start index in the control word, as hv's
own calls do: in RCX, or in EDX:EAX in the 32-bit form.
Unless the child's MSR policy holds the hypercall page's MSRs ([enlightenment fast paths](#enlightenment-fast-paths)),
hv enforces none of the TLFS's hypercall rules: the #UD for a call outside protected mode, from CPL above 0, or while
the guest's hypercall page is disabled, is the VMM's to inject, as pending event 0. Where it holds them, hv raises that
#UD itself.

hv handles CPUID (from the VP's CPUID table), XSETBV, control-register accesses, the MSRs in the policy, external
interrupts, its own injection windows, VMX instructions (#UD), MONITOR and MWAIT, which the VP's CPUID hides and
which raise #UD, and #AC and #DB, which hv intercepts for every child and reflects into
it, so that a guest can't hang a CPU in a loop of their deliveries (CVE-2015-5307, CVE-2015-8104), all without an
exit for the VMM. An intercept that interrupted an event delivery can't be emulated, and OpenVMM treats it as fatal.

## The run loop

hvdrv dispatches a VP for its VMM thread (PLAN.md §4.4). It disables preemption and then interrupts, and checks for
other work first: if `immediate_exit` is set or a signal is pending, it re-enables both and returns `-EINTR`; if the
thread must reschedule, it re-enables both, yields the CPU, and starts over. Otherwise it issues `DispatchVp`, and
when that returns it re-enables interrupts, which takes the physical interrupt that ended the run, if one did, and
then preemption. An `interrupted` outcome loops without returning to user space; an `exit` returns to the VMM, which
handles the message, completes the exit in the register page, and dispatches again. A kick sets the state the VP
loop checks, then signals the VP thread, whose handler sets `immediate_exit`
([OpenVMM integration](openvmm-integration.md) §4); the signal's IPI forces a running child to exit. hv itself needs
no kick call.

## What OpenVMM needs

| Requirement ([OpenVMM integration](openvmm-integration.md) §11) | ABI |
|---|---|
| TLFS exit messages, register page, and register names | [Exit messages](#exit-messages), [the run page](#the-run-page), [registers](#registers) |
| A two-page run page with `immediate_exit`, injection, and window requests | [The run page](#the-run-page) |
| A dispatch that returns `-EINTR` on `immediate_exit` or a signal, and loops when hv returns with nothing for the VMM | `DispatchVp`'s outcome in RDX; [the run loop](#the-run-loop) |
| Per-VP CPUID within `GetSupportedCpuid`, with the hypervisor leaves the VMM's | `GetSupportedCpuid`, `SetVpCpuid`; [discovery](#discovery) |
| Unmapping that never fails for whole mappings, and returns after the acknowledged shootdown | `UnmapGpaPages`, which needs no memory and skips unmapped pages |
| Injection checked at entry, interrupted events re-injected by hv, windows on request | The injection field and the window requests; the pending-interruption register |
| Forwarding APIC MMIO, `IA32_APIC_BASE`, the x2APIC and synthetic MSRs, VMCALL, and HLT | The default MSR policy holds none of these MSRs; `UNMAPPED_GPA`, `HYPERCALL_INTERCEPT`, `X64_HALT` |
| The TSC frequency and a per-partition TSC offset | Leaf `4000_0005h`; `TSC_OFFSET` |

## Stage B: hv's APIC for children

> **Status: ratified by the owner on 2026-12-21, 2026-12-22, and 2026-12-23, as this section states it
> ([#2099](https://github.com/nanvix/hv/issues/2099), [#2803](https://github.com/nanvix/hv/issues/2803)), but for one
> provisional sentence, on `APIC_FREQUENCY` after `FinalizePartition`; hv-abi defines its encodings, and hv runs stage B
> partitions, as leaf `4000_0002h` reports. ABI: v0, additive.** In a partition that its VMM creates in stage B, hv's
> verified vLAPIC keeps every VP's APIC ([vLAPIC](architecture/vlapic.md)). A VMM that never asks for stage B sees v0
> unchanged.

- **Discovery and creation.** Leaf `4000_0002h`'s EAX bit 0 is set when hv runs stage B partitions. Then
  `CreatePartition`'s flag bit 0 creates one, which stays in stage B for its lifetime. An hv without stage B fails
  the flag with `INVALID_PARAMETER`, as it fails any reserved bit. `hvdrv` passes the bit on to a VMM only when it
  serves stage B itself, so a VMM over an older `hvdrv` keeps stage A.
- **The APIC's MSRs.** A child's `RDMSR` and `WRMSR` of IA32_APIC_BASE (1Bh), IA32_TSC_DEADLINE (6E0h), and the
  x2APIC registers (800h to BFFh, the range that hv-hwspec's model gives them) go to the VP's vLAPIC, and never exit
  to the VMM. They aren't handleable MSRs, so no MSR policy names them. A MOV to or from CR8 sets or reads the
  vLAPIC's task-priority class.
- **The xAPIC page** (added with [#2066](https://github.com/nanvix/hv/issues/2066)). While a VP's vLAPIC
  is in xAPIC mode, hv completes its 4-byte MOVs to and from the page that IA32_APIC_BASE gives, at offsets that are
  multiples of 16 other than 0, where the partition's mapping doesn't allow the access and hv can fetch and decode the
  MOV. They don't exit to the VMM, but for the EOI of a level-triggered vector, which hv completes and reports as
  `X64_APIC_EOI`. An access that the mapping allows reaches the memory. Every other one exits as in stage A, as
  `UNMAPPED_GPA` where the page isn't mapped.
- **Halts.** hv completes a child's `HLT`, and sends no `X64_HALT`. Once it expired a timer that's due, it enters
  the VP again if the VP has an event that it can take, a PIC vector in the run page's injection and a delivery that
  its registers hold among them.
  The pending interruption goes first, though: while the VP can't take it, such as an external interrupt while
  RFLAGS.IF is clear, no interrupt or NMI wakes the VP, and the VMM's interrupt window waits too.
  Otherwise, if the VMM asked for the interrupt window and the VP can take its PIC's interrupt, the window's exit
  goes to the VMM. Otherwise hv ends the dispatch with the outcome `halted`, 2 in RDX. A VP that waits for a SIPI
  ends its dispatches the same way. `hvdrv` then waits for the run page's deadline, a wake, or a signal before it
  dispatches the VP again. A dispatch of a halted VP decides again, once it has taken the run page's injection and
  expired a timer that's due: it enters the VP if one of them, or another event, wakes it, and returns the
  window's exit or `halted` at once otherwise, without entering the VP.
- **The timer.** Whenever a `DispatchVp` succeeds, hv writes the vLAPIC's armed deadline into the run page, in the
  root's TSC, saturating as the run page's row says; a failed one leaves it as it was. Before each entry, and before
  it decides whether a halted VP wakes, hv expires the timer if the guest's TSC has reached the deadline. hv ends a
  dispatch as `interrupted`, so that `hvdrv` re-arms
  its timer, whenever the deadline, so converted, is below the run page's armed value, or is set while that value is
  0: before it enters the VP, which catches a deadline that a VMM's call changed while the VP was idle, and as soon as
  the VP moves its deadline while it runs. The VMM can write the run page's new fields too, so each reader takes
  each of them once: hv the armed value, and `hvdrv` the deadline and the wake set, which it bounds-checks against the
  partition's VPs and converts with saturation. A guest write to `IA32_TSC` exits to the VMM, as in stage A; it adds
  no VPs to the dispatch's wake set. When the VMM sets a VP's TSC through `SetVpRegisters`, hv kicks the partition's
  running VPs only if the committed offset changes. After the call succeeds, `hvdrv` wakes the partition's halted VPs so
  that they also recompute their deadlines.
- **The timer's one-shot and periodic modes.** In these, the timer counts down from its initial count at the partition's
  `APIC_FREQUENCY`, divided as its divide configuration says. The end of a count works as a deadline does above. An
  x2APIC `WRMSR` to the read-only current count raises #GP, as on a processor.
  - **`APIC_FREQUENCY`** (`0003_0004h`, the TLFS's `HvPartitionPropertyApicFrequency`) is a property, in hertz. The VMM
    sets it during setup, before it creates the partition's first VP; afterwards, `SetPartitionProperty` fails with
    `OBJECT_IN_USE`. Once `FinalizePartition` has ended setup, it fails with `INVALID_PARTITION_STATE` instead, as for
    every property. It fails with `PROPERTY_VALUE_OUT_OF_RANGE` for a value that isn't below the TSC's frequency, and
    with `FEATURE_UNAVAILABLE` outside stage B. Leaf `4000_0002h`'s EAX bit 2 is set when hv has the property.
  - **0, the default, is a clock that stands still:** the initial count and the divide configuration read as last
    written, the current count stays where the initial count put it, and the timer raises no interrupt.
  - **The clock follows the root's TSC,** so a new TSC offset doesn't move the end of a count.
  - **A periodic count's interrupts come at least 0.2 ms apart,** and one stands for every end of the count since the
    last. From an end until its interrupt, the current count reads 1. Where hv itself runs under another hypervisor,
    and only there, the interrupts come at least 5 ms apart.
- **IPIs, INIT, and SIPI.** The vLAPIC resolves a child's IPIs among its partition's VPs.
  - A receiver that runs on another CPU takes an interrupt in the dispatch that it's in, once it can, or in a later
    one if that dispatch ends first. An INIT or a SIPI ends that dispatch as `interrupted`, unless something else ends
    it first, and applies in the next one.
  - A halted receiver, or one that waits for a SIPI, joins the sender's wake set: the sender's dispatch ends
    `interrupted` at once, so that a sender that spins until the receiver answers doesn't keep it asleep, and the run
    page's wake set names the VPs that `hvdrv` wakes. If the final XSAVE check shuts down the sender after delivery,
    hv parks it shut and returns its `UNRECOVERABLE_EXCEPTION` message instead. `hvdrv` wakes the named VPs before
    returning that same exit to the VMM.
  - hv applies a child's INIT and SIPI itself. After INIT, the VP waits for a SIPI, and its dispatches end `halted`.
    The BSP (`ApicBase`'s BSP flag) does too, where a processor would resume at F000:FFF0 instead.
- **Interrupts from the VMM:**
  - **`AssertInterrupt`:** a fixed interrupt goes into the VP's vLAPIC, edge-triggered (a software-disabled vLAPIC
    drops it), and an NMI becomes the VP's pending NMI. After a successful call, `hvdrv` wakes the VP that the call
    names.
  - **`AssertVirtualInterrupt`** (`0303h`, simple) takes the TLFS's `HV_INPUT_ASSERT_VIRTUAL_INTERRUPT`, 32 bytes:
    - the partition (8 bytes);
    - the interrupt control (8 bytes): bits 31:0 the type, bit 32 level-triggered, bit 33 logical destination, the
      others zero;
    - the destination (8 bytes);
    - the vector (4 bytes);
    - the target VTL (1 byte, 0), and 3 reserved bytes.

    The types are fixed (0), lowest priority (1), NMI (4), and LINT0 (8) or LINT1 (9). The last two signal the pin
    of each VP whose APIC ID (`InitialApicId`) is the destination, which must be physical, whatever its vLAPIC's
    mode, a globally disabled one included. hv matches the other types' destination against each VP's vLAPIC in that
    vLAPIC's own mode, as an IPI's destination names a local APIC: a destination wider than the mode's field (8 bits
    in xAPIC mode, 32 in x2APIC mode) doesn't name the VP, and no destination names a VP whose vLAPIC is globally
    disabled. So FFh is a broadcast only to the VPs in xAPIC mode: to those in x2APIC mode it's an ordinary
    destination, the x2APIC ID FFh, or, logical, the first eight logical IDs of cluster 0. FFFF_FFFFh is a broadcast
    only to the VPs in x2APIC mode, and a pulse never broadcasts. Every VP named takes a fixed interrupt, an NMI, or
    a pulse, but a lowest-priority interrupt goes to one of them, chosen as for an IPI: the lowest-index VP among
    them that's software-enabled, or else the lowest-index one ([vLAPIC](architecture/vlapic.md)). A level-triggered
    fixed or lowest-priority interrupt sets its vector's TMR bit. NMIs and LINT pulses ignore the trigger flag. A
    pulse delivers as the pin's LVT entry says. A fixed entry's vector goes into the vLAPIC, level-triggered if the
    entry's trigger mode says so, but always edge-triggered at LINT1, which doesn't support level-sensitive
    interrupts; a vector below 16 records a receive-illegal-vector error instead, which can raise the error
    interrupt. An NMI entry's NMI pends, and an INIT entry's INIT latches, as an IPI's does. A masked entry, a
    reserved delivery mode, an SMI entry, since children have no SMM, and an ExtINT entry, whose interrupt the VMM's
    PIC supplies through the interrupt window, deliver nothing. At a globally disabled vLAPIC, LINT1 is the VP's NMI
    input, and LINT0 its INTR input, which the window serves. A fixed or lowest-priority interrupt's vector must be
    from 16 to 255, and the other types ignore the vector.

    In setup the VPs cannot run; the destination and all receipts use the partition's setup state. After
    finalization hv visits VPs in ascending VP index. Matching, taking the interrupt and testing whether the VP
    was halted use the state in that VP's own lock. The VMM is not promised that all targets matched at one
    instant. Lowest priority stops at the first match observed software-enabled. If every match was disabled, the
    first match dropped the vector when observed; enabling it later does not cause a retry.

    The output page receives the wake set, 32 bytes, in the run page's format: the receivers that are halted and
    took the interrupt, as a fixed vector that their vLAPIC accepted, an NMI, or a pulse that their pin delivered, an
    INIT included. `hvdrv` wakes them after a successful call, so that each one's next dispatch takes what it got: an
    event that may run it, or the INIT, which sends it to wait for a SIPI. Unlike an IPI's wake set, it never names a
    VP that already waits for a SIPI: nothing that this call delivers starts one, so waking it would only cost a
    dispatch that returns `halted` again.

    The call fails with `INVALID_PARTITION_ID` for a partition that isn't a child, and with `FEATURE_UNAVAILABLE`
    for a stage A one. It fails with `INVALID_PARAMETER` for another type, a reserved bit, a fixed or
    lowest-priority vector outside 16 to 255, a logical LINT, or a VTL other than 0. A destination that names no VP
    drops the interrupt: the call still succeeds, and the partition's Stats block counts it once. A named VP that
    drops a receipt, for example because its pin is masked, does not make the destination empty.
  - **The PIC.** When its PIC raises an interrupt, the VMM kicks the VP's thread, which sets the run page's interrupt
    window before its next dispatch. The window opens once the VP can take an external interrupt and its vLAPIC
    accepts the PIC's: LINT0's LVT entry unmasked in ExtINT mode, or the APIC globally disabled. The VMM then puts the
    PIC's vector in the run page's injection. hv injects it as an external interrupt, outside the vLAPIC's IRR and ISR
    and ahead of the vLAPIC's vectors, only while the vLAPIC accepts the PIC's interrupts. hv takes it only once it
    has injected it, and then zeroes the field when the dispatch ends; until then, it stays in the run page, untaken.
    A vector that hv injected, and that an exit's handling then displaced before the guest ran any of its handler,
    goes back to the field, still owed, even in a later dispatch, and never into the vLAPIC. The window's exit never
    comes while hv owes the VP a PIC delivery, so a VMM that waits for it never has a vector of its own in the field
    then. One that injects without waiting may lose the displaced vector: its 8259 has already acknowledged that
    vector, whose ISR bit stays set until the guest's next EOI to the 8259, which may end the wrong IRQ.
    The priority byte must be 0, since the TPR doesn't hold back the PIC: `DispatchVp` fails with `INVALID_PARAMETER`
    otherwise. An NMI in the injection becomes the VP's pending NMI.
- **EOIs.** After it completes a child's EOI of a vector whose TMR bit is set, hv ends the dispatch with
  `X64_APIC_EOI` ([exit messages](#exit-messages)).
- **Registers.** These rules hold in stage B only. A stage A partition keeps v0's, and `ApicBase`, `InitialApicId`,
  the PIC origin, and the latched INIT and SIPI are unknown names there.
  - **The order.** Six of these registers depend on others, which v0's rule that the set calls check each value on
    its own doesn't allow for:
    - `ApicBase`'s check depends on the current mode, through `WRMSR`'s transitions;
    - the `APIC` state depends on `ApicBase` and `InitialApicId`;
    - a `TSC_DEADLINE` write takes effect only in TSC-deadline mode, which the LVT's timer entry selects;
    - CR8 sets the TPR, which a change of `ApicBase`'s mode to or from the disabled state resets;
    - the PIC origin marks the pending interruption, which a write of the pending interruption clears;
    - the latched INIT and SIPI, which a write of the internal activity state or of the `APIC` state clears.

    So a VMM restores `InitialApicId` (in setup), then `ApicBase`, then the `APIC` state, then `TSC_DEADLINE` and
    CR8, the pending interruption before the PIC origin, and the latched INIT and SIPI after the internal activity
    state and the `APIC` state. In a stage B partition, one `SetVpRegisters` call applies its pairs in their order,
    each against the state that the earlier ones left, and still sets all or none.
  - `ApicBase` (`0008_0003h`): IA32_APIC_BASE. A value that the guest's `WRMSR` would refuse fails with
    `INVALID_REGISTER_VALUE`, and a change of mode changes the vLAPIC's registers as that `WRMSR` would. A new VP's
    value is FEE0_0800h, or FEE0_0900h, with the BSP flag, for VP 0. The BSP flag is as written, by the call or by
    the guest, since the SDM makes it read-write.
  - `InitialApicId` (`0008_000Ch`): the VP's x2APIC ID, whose low 8 bits are its xAPIC ID. It's the VP index by
    default, so VP 255's is FFh, which xAPIC mode reads as a broadcast. A VMM can set it only during setup; after
    that, the call fails with `INVALID_PARTITION_STATE`. FFFF_FFFFh, the x2APIC broadcast, fails with
    `INVALID_REGISTER_VALUE`. `FinalizePartition` fails with `INVALID_PARAMETER` if two VPs have the same 32-bit ID.
    hv doesn't reconcile the ID with the VP's CPUID (leaf 1's EBX bits 31:24, and leaves 0Bh's and 1Fh's EDX): the
    VMM's table states it, as in v0.
  - `TSC_DEADLINE` (`0008_0095h`): the vLAPIC's IA32_TSC_DEADLINE, in the guest's TSC, read and written as the
    guest's `RDMSR` and `WRMSR` would. It reads 0 once the timer fires, and outside TSC-deadline mode.
  - The internal activity state (`0000_0004h`): 0 for an active VP, bit 0 (startup suspend) for one that waits for a
    SIPI, and bit 1 (halt suspend) for a halted one. Any other value fails with `INVALID_REGISTER_VALUE`. Every VP
    starts active, so a VMM sets startup suspend for each AP that must wait for its SIPI, before it dispatches any of
    the partition's VPs: a later write would drop an INIT or SIPI that the BSP had sent. A SIPI that a VP latched
    applies at its next dispatch only if the VP still waits for one then. Setting this register, even to the VP's
    current activity, or setting the `APIC` state, clears a latched INIT or SIPI. No other register does, `ApicBase`
    included, but the one that holds them (below). A latched one applies once the dispatch took the register page's
    fields and its entry checks passed, for the VP's registers and for the state that the latches give, so a dispatch
    that fails them keeps it. A SIPI changes only CS and RIP, so a VP that the VMM set waiting for one with registers
    that no INIT gave it can fail them: the dispatch then fails with `INVALID_REGISTER_VALUE`.
  - CR8: a write sets the vLAPIC's TPR to the value shifted left by 4, with the sub-class clear, as MOV to CR8 does;
    a read gives the TPR's bits 7:4. It does so whatever `ApicBase`'s EN flag says, since the vLAPIC keeps its TPR
    while globally disabled. The register page's CR8 and an exit message's show the same class: hv takes it from the
    TPR whenever it rewrites the page, so a `DispatchVp` that returns, with or without entering the VP, shows the
    guest's and the VMM's latest writes of CR8 and the TPR.
  - The PIC origin (`8001_0002h`, hv's own name): 1 while the pending interruption is a delivery of the PIC's that
    hv owes the VP, an external interrupt that hv injected from the run page and an exit cut short, and 0 otherwise.
    An exit that displaces such a delivery gives its vector back to the run page, never to the vLAPIC (the PIC,
    above). So a VMM that saves a VP with a pending interruption saves the origin with it, and restores the pending
    interruption first, then the origin. The origin takes 0, or 1 while the pending interruption, as the call's
    earlier pairs left it, is an external interrupt from vector 16; any other value fails with
    `INVALID_REGISTER_VALUE`. Every write of the pending interruption clears the origin, since a delivery that the
    VMM sets is the vLAPIC's, so a pending interruption's pair after the origin's undoes it. A new VP's origin is 0,
    and INIT clears it with the pending interruption.
  - The latched INIT and SIPI (`8001_0006h`, hv's own name), where leaf `4000_0002h` has bit 3 set: the INIT and the
    SIPI that wait for the VP's next dispatch. Bit 0 is the INIT, bit 1 the SIPI, and bits 15:8 the SIPI's vector,
    which is 0 without one. The other bits are reserved, and read as zero.

    No other register or state shows them, so a VMM that saves a VP saves this register too. It restores it after the
    internal activity state and the `APIC` state, whose writes clear it: in one `SetVpRegisters` call, after the
    activity's pair. A write replaces both, so 0 drops them. While the partition's other VPs run, an INIT or a SIPI
    can latch between a VMM's read and its write, which then drops it. A write that sets a reserved bit, or a vector
    without a SIPI, fails with `INVALID_REGISTER_VALUE`. A new VP's value is 0.

    The VP's next dispatch applies the ones that are set as it applies an IPI's: the INIT first, and then the SIPI,
    which starts the VP if it waits for one, and is dropped if it doesn't.
- **The `APIC` state type** (2): the TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords (176 bytes), in this order:
  - the APIC ID, as the ID register reads in the VP's mode;
  - the version, the LDR, the DFR, and the spurious-interrupt vector register;
  - the ISR, the TMR, and the IRR, eight dwords each, with IRR bit 2 for a pending NMI: one that hv hasn't injected
    yet, unlike the pending interruption, which holds a delivery under way;
  - the ESR, and the ICR's high and low halves;
  - the LVT's timer, thermal, performance-counter, LINT0, LINT1, error, and CMCI entries;
  - the errors detected since the last ESR write;
  - the timer's initial count, current count, and divide configuration;
  - the remote-read register.

  `SetVpState` takes a state that the vLAPIC can hold in the VP's current mode, so a VMM sets `ApicBase` first:
  - the ID that `InitialApicId` gives, as the mode reads it, and the version, 0005_0014h;
  - no vector below 16 in the ISR, the TMR, or the IRR, but IRR bit 2;
  - every register as the mode reads it, with no reserved bit: in x2APIC mode, the LDR that the ID derives, and a
    DFR of 0, since the mode has none; in xAPIC mode, the DFR's bits 27:0 set, as they read;
  - every LVT entry but the CMCI entry masked while the spurious-interrupt vector register's enable is clear, as the
    processor forces;
  - zero in the CMCI entry, which the vLAPIC doesn't have, and the remote-read register;
  - a current count of at most the initial count, and both 0 while the timer entry selects TSC-deadline mode or the
    reserved one. `GetVpState` reports what a running count has left, and `SetVpState` starts it again with that much to
    go, so it stands still in between. A current count of 0 is a stopped timer;
  - with `ApicBase`'s EN clear, the state that INIT leaves, which `GetVpState` then reports, but for IRR bit 2: a VP
    keeps its pending NMI while its APIC is globally disabled. A globally disabled vLAPIC takes no interrupt from an
    IPI or from the VMM, as a processor's doesn't, so nothing else changes its state until EN is set.

  It fails with `INVALID_PARAMETER` otherwise, and then changes nothing. A state that it takes replaces the VP's pending
  interrupts, the vLAPIC's, with the IRR's, and its pending NMI with IRR bit 2, so a state without the bit drops one;
  the PIC's interrupt, which the run page holds, stays. It also clears a latched INIT or SIPI, as a write of the
  internal activity state does. The TPR isn't in the layout: it's CR8, so a save and restore keeps its class.
- **CPUID.** In a stage B partition, a `SetVpCpuid` entry may also set leaf 1's TSC-deadline bit (ECX bit 24). The
  timer is the vLAPIC's, so `GetSupportedCpuid`, which reports the CPU's features, never reports it.
- **Stats.** A child's block gains a counter, after the others: the interrupts that `AssertVirtualInterrupt` dropped
  because no VP matched their destination.

## Enlightenment fast paths

> **Status: defined in hv-abi; hv has fast paths 0, the hypercall page, 1, the remote TLB flushes, 3, the VP index,
> 4, reference time, where the TSC runs faster than 10 MHz, and 5, the MTRRs, and serves `SetHypercallPolicy`; fast
> path 2 isn't implemented yet. ABI: v0, additive.** These additions let a VMM have hv handle parts of the
> Hyper-V interface for a child, in M7's second step ([enlightenments](architecture/enlightenments.md)). A VMM that
> doesn't use them sees v0 unchanged. hv-abi defines them (`discovery::LEAF_FAST_PATHS` and `FastPaths`;
> `policy::FAST_PATHS`, `SET_HYPERCALL_POLICY`, and `HypercallPolicyHeader`; and `tlfs`, the encoding of the calls
> that hv handles), and discovery announces each fast path once hv implements it. Until then its bit in the leaf
> below reads as zero, and `SetHypercallPolicy` takes only the codes of the fast paths that hv has. An
> hv from before the call fails it with `INVALID_HYPERCALL_CODE`, as any unknown call, so a VMM makes it only once
> discovery reports a fast path.

A fast path is a set of TLFS hypercalls and MSRs that hv takes over from the VMM, all or none, for a partition whose
VMM opts in during setup: synthetic MSRs, or MSRs that v0 doesn't let a policy hold. hv-abi lists the fast paths
(`FAST_PATHS`), and the list only grows, at its end:

| Bit | Fast path | TLFS hypercalls | MSRs | Needs |
|---|---|---|---|---|
| 0 | Hypercall page | None | `4000_0000h` and `4000_0001h`: `HV_X64_MSR_GUEST_OS_ID` and `HV_X64_MSR_HYPERCALL` | — |
| 1 | Remote TLB flush | `0002h`, `0003h`, `0013h`, and `0014h`: `HvCallFlushVirtualAddressSpace` and `HvCallFlushVirtualAddressList`, each with its `Ex` form | None | Bit 0 |
| 2 | IPI | `000Bh` and `0015h`: `HvCallSendSyntheticClusterIpi` and its `Ex` form | None | Bit 0, and hv's APIC (stage B) |
| 3 | VP index | None | `4000_0002h` and `4000_0022h`: `HV_X64_MSR_VP_INDEX` and `HV_X64_MSR_TSC_FREQUENCY` | — |
| 4 | Reference time | None | `4000_0020h` and `4000_0021h`: `HV_X64_MSR_TIME_REF_COUNT` and `HV_X64_MSR_REFERENCE_TSC` | — |
| 5 | MTRRs | None | `FEh`, `200h` to `20Fh`, `250h`, `258h`, `259h`, `268h` to `26Fh`, `2FFh`, and `C001_0010h`: `IA32_MTRRCAP`, the 8 variable ranges' bases and masks, the 11 fixed ranges, `IA32_MTRR_DEF_TYPE`, and AMD's `SYSCFG` | — |

- **Discovery.** Leaf `4000_0006h`'s EAX has bit n set when hv has fast path n, and such an hv reports `4000_0006h`
  as its highest leaf. hv has fast path 4 only where the TSC runs faster than 10 MHz, by leaf `4000_0005h`, so that
  the reference TSC page's scale fits in 64 bits.
- **The MSR policy.** `HANDLEABLE_MSRS` grows with the MSRs of the fast paths that hv has, but a new child's policy
  holds only v0's handleable MSRs, none of which is a fast path's. `SetMsrPolicy` also fails with
  `INVALID_PARAMETER` for a policy that holds part of a fast path's MSRs, those of a fast path that discovery doesn't
  report, such as fast path 4's where the TSC is too slow, or those of a fast path that needs stage B in a partition
  without it.
- **The hypercall policy.** `SetHypercallPolicy` (`0404h`, simple) takes a child in setup and a list of TLFS call
  codes: a 16-byte header with the partition and the count, then up to 2040 two-byte codes. They replace the child's
  hypercall policy, empty when the partition is created. `FinalizePartition` fixes it with the MSR policy. It fails
  with `INVALID_PARTITION_ID` if the partition isn't a child, `INVALID_PARTITION_STATE` once it's finalized, and
  `INVALID_PARAMETER` for a reserved bit, a count above 2040, a code that no fast path of hv's takes, part of a fast
  path's codes, or a fast path that needs stage B in a partition without it. `FinalizePartition` fails with
  `INVALID_PARAMETER` if the hypercall policy isn't empty but the MSR policy lacks the hypercall page's MSRs.
- **The hypercall page.** hv handles the two MSRs for the partition as a whole, as OpenVMM's emulator does in step 1,
  so that the two paths match. The guest OS ID is a plain value. A write to the hypercall MSR raises #GP if it sets
  a reserved bit, or if the MSR's lock bit is set. A write that enables the page, or moves it, writes the
  emulator's page in place, byte for byte, into the frame that the child maps at the guest page that it names
  (hv-abi's `tlfs::hypercall_code`): the CPU's hypercall instruction and a RET at its start, then the emulator's
  four VTL call and return stubs, which a child of hv doesn't use, and INT3s to the page's end. The write is atomic
  with respect to the partition's mapping calls. If the child maps no frame there that it can write, the write
  raises #GP and changes nothing, so hv writes only bytes that the child could write itself. Disabling the page
  leaves its bytes. hv then raises #UD itself for a child's VMCALL outside protected mode, above CPL 0, or while
  the page is disabled, as the TLFS says, and the VMM sees only the other calls.
- **Handled hypercalls.** A child's VMCALL that the TLFS allows, and whose TLFS call code is in its partition's
  hypercall policy, doesn't exit to the VMM. hv runs the call, in either TLFS form, and checks its control word and
  input as OpenVMM's hypercall dispatcher (`hv1_hypercall`) does, which ignores the control word's reserved bits. It
  completes the call as a VMM would ([exit messages](#exit-messages)): the result in RAX, or in EDX:EAX in the 32-bit
  form, any fast outputs, and RIP past the VMCALL, as a processor completes an instruction: RFLAGS.RF clear, and
  under RFLAGS.TF a single-step trap pending. A call that fails reports its rep start index as the reps completed if
  its input's fields fail it, and zero if anything before them does: its control word, or its input's size, place, or
  reading, as `hv1_hypercall` does. Every other allowed VMCALL exits with `HYPERCALL_INTERCEPT`, as in v0. A
  processor set names VPs by their VP index, which the VMM reports as their TLFS VP index too.
- **State.** A fast path that keeps state lets a VMM read and write it while the VP is idle, so a VMM saves and
  restores a child whole: under the TLFS's register names with `GetVpRegisters` and `SetVpRegisters` for the values
  that the TLFS names as registers, the partition-wide ones through any of the partition's VPs, as in the TLFS, and
  as new `GetVpState` and `SetVpState` types for state that isn't a register. The flush, IPI, and VP index fast paths
  keep none, and the MTRRs' state is the VP's registers already.
- **The hypercall page's registers.** `HvRegisterHypercall` (0009_0001h) and `HvRegisterGuestOsId` (0009_0002h) hold
  the two MSRs' values, zero when the partition is created, for a child whose MSR policy holds the page's MSRs. For
  any other partition, and for a child once a later policy drops those MSRs, they fail with `UNKNOWN_REGISTER_NAME`,
  so a VMM that restores a child sets its MSR policy first. A VMM may read them at any time that the VP is idle, such
  as when it needs the guest's identity. Setting the hypercall register takes any value without a reserved bit, the
  lock bit included, so a VMM can restore or reset it. A value that enables the page, or moves it, writes the page as
  the guest's write would, or fails with `INVALID_REGISTER_VALUE` if the child maps no frame there that it can write.
- **Flushes.** hv takes the flush calls as OpenVMM's hypercall dispatcher (`hv1_hypercall`) parses them, so the
  forwarded and the fast paths agree. The space forms are simple calls whose input is the address space, the
  flags, and the processor mask, or, in the `Ex` form, a sparse VP set, with its banks in the variable header. The
  list forms are rep calls with the same header, whose reps are guest-virtual ranges. The targets are the VPs whose
  indexes the mask or the set names, or every VP of the partition with `HV_FLUSH_ALL_PROCESSORS`; an index without
  a VP is ignored. When the call returns, none of its targets can use a translation that it cached before the call.
  hv flushes more than the call asks, as the TLFS allows: each target's translations, whole, whatever the address
  space, the ranges, and the flags say. It completes every rep at once, so a list form returns its rep count as the
  reps completed. A call fails, and flushes nothing:
  - with `INVALID_HYPERCALL_INPUT` for rep fields or a variable header in a call that takes none, a list form's rep
    count of zero or start index not below its count, a fast form's input beyond what its registers hold (RDX, R8,
    and XMM0 to XMM5 in the 64-bit form, 112 bytes; one register pair, 16 bytes, in the 32-bit form), or an input
    that crosses its page or can't be read;
  - with `INVALID_ALIGNMENT` for an input page address that isn't 8-byte aligned;
  - with `INVALID_PARAMETER` for a VP set that isn't in the sparse format or whose banks don't match its mask, a
    reserved flag, or a target VTL other than 0.
- **IPIs.** Each target's APIC accepts a fixed interrupt with the call's vector, from 16 to 255, as from an x2APIC
  ICR write in physical destination mode. The call's target VTL must be 0, the only VTL that children have.

### The VP index and reference time

> **Status: available: hv has fast path 3, and fast path 4 where the TSC runs faster than 10 MHz, and discovery
> reports them. Their bits, 3 and 4, and their one register, `HvRegisterReferenceTsc`, are approved provisionally on
> 2026-12-06 and 2026-12-14 (the orchestrator, for the owner's review). ABI: v0, additive.** hv answers these synthetic MSRs itself
> for a child whose MSR policy holds them ([enlightenments](architecture/enlightenments.md)).

- **The VP index.** A child's RDMSR of `HV_X64_MSR_VP_INDEX` reads its VP's index, and of `HV_X64_MSR_TSC_FREQUENCY`
  the TSC's frequency in Hz, which leaf `4000_0005h` reports. A WRMSR to either raises #GP, as in OpenVMM's emulator.
- **Reference time.** A partition's reference time counts 100 ns units from the guest's TSC, the host's plus the
  partition's `TSC_OFFSET`, modulo 2^64: `(tsc × scale) >> 64`, where `scale` is `(10^7 << 64) / hz`, rounded down,
  for a TSC of `hz` Hz, as OpenVMM's emulator computes it in step 1. A RDMSR of `HV_X64_MSR_TIME_REF_COUNT` reads it
  at the TSC as hv handles the read, and a WRMSR raises #GP. A change of the partition's `TSC_OFFSET` reaches the
  counter at its next read, and a running VP's own RDTSC at its next entry, as on the forwarded path. The counter is
  monotone in the guest's TSC: it never goes backward while the offset stays the same, except when the guest's TSC
  wraps at 2^64, and only as far as the guest's TSC itself doesn't go backward.
- **The reference TSC page.** `HV_X64_MSR_REFERENCE_TSC` (TLFS `HV_REFERENCE_TSC_MSR`) enables the page in bit 0 and
  names its guest page in bits 63:12. Bits 11:1 are reserved, and a write that sets one raises #GP; the MSR has no
  lock bit. A write that enables the page, or moves it, writes it in place into the frame that the child maps at the
  guest page, and leaves the bytes that OpenVMM's emulator leaves, the whole page in the TLFS layout (hv-abi's
  `tlfs::ReferenceTscPage`): a new sequence number, the scale, an offset of 0, and zeros. hv writes sequence 0 first,
  then the rest of the page, and the new sequence last. The emulator writes sequence 0 first too, then copies the
  whole page at once, the new sequence included. A guest that reads sequence 0 reads the counter instead, and one
  whose two reads of the sequence differ reads the page again. A partition's sequence starts at 0 when it's created,
  and each page that hv writes takes the next one, skipping 0. The write is atomic with respect to the partition's
  mapping calls, and if the child maps no frame there that it can write, it raises #GP and changes nothing. hv
  doesn't rewrite the page while it stays enabled, not even when the TSC offset changes: the guest computes
  reference time from its own TSC, which the offset moves already, so the page and the counter agree. Disabling the
  page leaves its bytes.
- **The reference TSC page's register.** `HvRegisterReferenceTsc` (0009_0017h) holds the MSR's value, as
  `HvRegisterHypercall` holds the hypercall MSR's: zero when the partition is created, for a child whose MSR policy
  holds fast path 4's MSRs, and `UNKNOWN_REGISTER_NAME` otherwise. Setting it takes any value without a reserved bit,
  and one that enables the page, or moves it, writes the page as the guest's write would, or fails with
  `INVALID_REGISTER_VALUE` if the child maps no frame there that it can write. The TLFS's `HvRegisterVpIndex` and
  `HvRegisterTimeRefCount` aren't hv's registers, and fail with `UNKNOWN_REGISTER_NAME`: neither is state, since the
  VMM knows each VP's index, and derives reference time from the TSC offset, as its emulator does.

### The MTRRs

> **Status: available: hv has fast path 5, and discovery reports it. Its bit and MSRs were ratified by the owner on
> 2026-12-18 ([#2099](https://github.com/nanvix/hv/issues/2099)). ABI: v0, additive.** hv answers
> these MSRs itself for a child whose MSR policy holds them ([enlightenments](architecture/enlightenments.md)), with
> the values that OpenVMM's backend gives a child whose accesses exit to it, so a guest sees no difference.

- **The MTRRs.** A child's RDMSR of `IA32_MTRR_DEF_TYPE`, of one of the 8 variable ranges' bases and masks, or of a
  fixed range reads the VP's register of its TLFS name ([registers](#registers)), which `GetVpRegisters` reads too.
  A WRMSR sets that register to EDX:EAX if `SetVpRegisters` would take the value, and raises #GP otherwise, with
  nothing changed: for a reserved bit, a memory type that the MTRRs don't take, a base or mask with a bit at or above
  MAXPHYADDR, or any value but 0 where the VP's CPUID table doesn't report the MTRRs. The guest and the VMM thus share
  one set of registers, which hv keeps in the VP, as in v0: the fast path moves no state, and adds no register.
- **`IA32_MTRRCAP` and `SYSCFG`.** `IA32_MTRRCAP` reads 508h: 8 variable ranges, the fixed ranges, and write
  combining. AMD's `SYSCFG` reads 0 on the processors that have it, AMD's and Hygon's, where hv runs children under
  SVM, so a child sees none of its MTRR extensions. A WRMSR to either raises #GP, and so does any access to `SYSCFG`
  on Intel's processors. The variable ranges past the eighth, `210h` to `21Fh`, aren't the fast path's: their
  accesses exit to the VMM.
- **Memory types.** hv never uses a child's MTRRs for its nested tables' memory types, with or without the fast path.
  A child's pages are write-back, and its PAT combines with that type, or IPAT makes every access write-back on
  processors that don't self-snoop ([memory](architecture/memory.md)): a child that could make its RAM uncached
  would make an uncached alias of the root's write-back RAM, which wouldn't stay coherent. The processor doesn't
  apply a guest's MTRRs under EPT or NPT either, so the MTRRs are the guest's view alone: the values that its
  firmware and kernel read back.

## The boot protocol

`hv-abi` also defines BootInfo, which hvloader hands to hv ([boot](architecture/boot.md)): a header with a magic
number, a version, and a size; hv's console settings, among them how long hv shows its panic screen before it resets
the platform (from 0 seconds, which resets at once, to 65,535; 30 unless `hv.toml` sets `panic_seconds`); the
firmware's memory map at ExitBootServices; the firmware tables (ACPI, SMBIOS); the GOP framebuffer; the memory that
hvloader reserved for hv, hv's deposit-pool limit, the most partitions that hv hosts, the root's included (from 1 to
16,384; 256 unless `hv.toml` sets it), and the persistent log region; the address space and stack at hv's entry; the
root's payloads (kernel, initramfs, command line); development-only settings that weaken hv's protections, all
clear by default (`unsafe_vtd_without_catch_all`, `unsafe_unlocked_platform`, and `unsafe_missing_microcode` in
`hv.toml`); and settings that choose how hv runs, all clear by default too: whether every hardware thread runs a root
vCPU (`smt` in `hv.toml`). hv rejects a record whose magic or version it doesn't know.

The persistent log region is 17 pages of RAM that keep hv's log across a warm reset
([crash diagnostics](architecture/crash-diagnostics.md)), or an empty range (size 0) when hvloader couldn't claim
it, and then hv keeps its log in memory only. hv validates it as one of its own ranges: page-aligned, exactly
17 pages, in RAM, and disjoint from every other range in BootInfo, so it's hv's memory and the root never gets it.
Its contents are untrusted, since firmware, other systems, or another hv version may have written it: hv checks its
header's magic, layout version, size, and checksum, and bounds the ring's byte counter, before it reads any of it,
and starts a new, empty ring on any mismatch.

## Versioning

The version leaf reports the ABI version: 0 for this document. A later version adds calls, fields, or message types
and announces them through feature bits; it doesn't change what v0's encodings mean.
