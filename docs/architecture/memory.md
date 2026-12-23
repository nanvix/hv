# Memory

Plan: §4.5, with details from the `frame-ownership`, `ept-manager`, `hv-early`, and `hypercall-core` entries in §9.4.

hv decides who can reach every physical frame. It records ownership in one table and derives every translation
structure (EPTs and the VT-d domain) from it.

## Address spaces

```mermaid
flowchart LR
    HVV["hv"]
    RV["Root vCPUs"]
    CV["Child P's VPs"]
    DEV["Root's devices"]
    HVPT["hv page tables"]
    REPT["Root identity EPT"]
    CEPT["Child P's EPT"]
    DOM["VT-d root identity domain"]
    MEM[("Physical frames")]
    FOT[("Frame ownership table")]
    HVV --> HVPT --> MEM
    RV --> REPT --> MEM
    CV --> CEPT --> MEM
    DEV --> DOM --> MEM
    FOT -. "justifies every mapping" .-> REPT
    FOT -.-> CEPT
    FOT -.-> DOM
```

- **hv** runs in the higher half on its own verified page tables, which enforce W^X, NX, SMEP, and SMAP.
- **The root** sees guest-physical = host-physical, without hv's frames ([root partition](root-partition.md)).
- **A child** sees the guest-physical layout its VMM chose, backed by root RAM.
- **Devices** are in the root's VT-d identity domain. Children have no device domains until device assignment.

## hv's page tables

hv builds its own 4-level tables at boot, from a layout that it derives from the
validated BootInfo and the linker's symbols:

| Part | Where | Mapping |
|---|---|---|
| Image | Its link addresses, from `0xffffffff80000000` | Code R X, constants R, data and bss R W; global. The boot stack comes last, above a guard page that the tables leave unmapped |
| Stacks | A region below the image, from `0xffff_ffff_7000_0000`: a 256 KiB slot per CPU, with the CPU's own 128 KiB stack, which an AP runs on, and its three 16 KiB IST stacks, in frames from the boot pool | R W, not executable, global; WB. Each stack lies above a guard page that the tables leave unmapped |
| Identity segments | The boot pool, which holds hv's heap and these tables, and the GOP framebuffer, at their physical addresses, so that the pointers that hv made on the entry tables stay valid; the IOMMU's register windows join them | R W, not executable, global; WB (PAT entry 0, as on the entry tables, so the framebuffer keeps the type that the MTRRs give it), UC for the IOMMU's registers |
| Direct map | Physical address `pa` at `0xffff_8000_0000_0000 + pa`, for the first 64 TiB: RAM and the ACPI tables, without the image's frames | R W, not executable, not global; WB |

Every mapping is supervisor-only. Segments use 4 KiB pages unless their addresses allow larger ones, and the
direct map uses 1 GiB and 2 MiB pages wherever its ranges allow, with 4 KiB pages at their edges. Memory types
go through IA32_PAT, which hv sets before it loads the tables. Its entries 0 to 3 hold their power-up types (WB,
WT, UC-, and UC), and entries 4 and 5 hold WC and WP, so that NPT's leaves, which take their memory types from
this PAT, can have every type. hv's own entries use only entry 0, WB, and entry 3, UC. The entry tables map
all memory through entry 0 too, and only MMIO past it through entry 3, so the MTRRs keep deciding the types of
the memory that both map: no page goes from write-back, the only type that can leave dirty cache lines, to another
type, and the switch needs no cache flush. The AP start-up pages aren't executable in hv's tables: only the APs'
start-up tables run them.

hv builds the tables from the boot pool once it has validated BootInfo, and moves each processor onto them, the
bootstrap processor first and every AP on its way in. A processor sets IA32_PAT and EFER.NXE, which the entries
assume, loads CR3, then sets CR0.WP and, where the processor has them, CR4.SMEP and CR4.SMAP, and enables
global pages last, so that no translation of the entry tables survives the switch. Until the switch, hv reaches
physical memory through the entry tables' identity map; after it, through the direct map.

What's verified:
- The builder's layout check accepts exactly the layouts that the builder can map, and that keep W^X across
  aliases:
  - aligned segments in one half of the canonical addresses, outside the direct map, that don't overlap, with
    frames below MAXPHYADDR;
  - sorted, disjoint ranges below MAXPHYADDR and the direct map's end;
  - no frame of an executable segment that another segment or the direct map maps writable.

  hv's wiring, which derives the layout, isn't verified, so the builder checks the layout itself.
- The builder returns tables whose view maps exactly the layout, in frames that a verified allocator hands out
  from an arena that hv sets aside at boot, sized for the layout (tested).
- For any physical memory that holds the tables, hv-hwspec's walk of them, in 4-level paging with NXE, finds
  the layout's translation at every canonical address, or none. So:
  - every translation is supervisor-only, none is both writable and executable, and only hv's code is
    executable;
  - no frame is executable at one address and writable at another.
- The trusted part is the access to the tables' frames, which reads and writes them through raw pointers
  ([trusted base](../TRUSTED.md)).

## The root's EPT

The root's EPT is an identity map, built at boot from runs of frames: every frame
that the root may reach, each run with the EPT memory type that the host's physical-type map gives it. Each
frame maps at its own guest-physical address, readable, writable, and executable, with IPAT clear, so the
root's PAT combines with the EPT memory type as it would with MTRRs. The tables are 4-level, below 256 TiB, and
use 1 GiB and 2 MiB pages wherever the processor and the runs allow.

The map reaches each frame at one address, even where memory encryption gives it several. Where firmware turned on
Intel's multi-key memory encryption (TME-MK), the top bits of a physical address choose the key, and only the bits
below them choose the memory (SDM Vol. 3C §35.2), so every frame answers at an address for each key, programmed or
not. hv leaves all of those bits out of its physical-address width, as VMX discovery counts them in
`IA32_TME_ACTIVATE` (hv-vmx's `caps::spec::keyid_bits`). So the frame table ends below them, and the EPT maps no
address with one of them set, at which hv's own frames would pass for MMIO. The root can't change the count, since
its writes of that MSR raise #GP, and a CPU with another count than the bootstrap processor's runs no guests. Where
the key IDs leave fewer than 36 bits, the least that a child's EPT takes, hv runs no root. Under SVM, it runs none
with memory encryption on ([nested paging](svm-events-and-paging.md#nested-paging)).

What's verified: the builder's check accepts exactly the runs that it can map (aligned, sorted, disjoint, below
MAXPHYADDR and 256 TiB, with a memory type that EPT defines), and the builder returns tables whose view maps
exactly the runs' frames onto themselves. Through hv-hwspec's EPT walk, hardware translates as the view says.

hv keeps the root's EPT as deposits and withdrawals change the root's memory. A deposit hides a frame: hv
splits the large page around it down to 4 KiB, with tables from hv's own memory, never the pool, and
unmaps its page, which leaves an absent entry, its slot, in the last table. A withdrawal reveals it: hv
maps the page back into its slot, so it needs no memory and can't fail. Both keep the root EPT's invariant: a
hidden frame reaches nothing, every other frame reaches itself with its memory type, and every hidden frame
keeps its slot. Neither invalidates what processors cache; their callers do. Every memory that hiding, revealing,
splitting or retyping goes through translates each root frame as before or as after the call, memory types aside,
as a child's calls do (below). Splits and retypes change no frame's translation. A hide that succeeds, and a reveal,
change one frame's, in their last write; a hide that runs out of memory may have split pages already, but changes
no frame's translation.

The memory types come from the host physical-type map. Each frame gets the type that the MTRRs give it (fixed,
variable, and default ranges): RAM and root-accessible reserved memory take it as is, UC where the MTRRs leave it
undefined, and MMIO takes only UC or WC. The map comes in runs of frames with one type each, as long as the MTRRs
allow, so the EPT keeps its large pages. When the root writes an MTRR, its runs are retyped in two steps, each
followed by an invalidation of the root's translations on every processor. First, only the large pages that cross a
run's ends are split, with tables from hv's own memory, and every frame keeps its type. Then the leaves in between
are rewritten. No processor may hold a split page's translation together with translations of its parts of another
type (CVE-2018-12207). If hv runs out of memory, no type changes. Hidden frames keep their slots and take the new
type when they come back.

## Children's address spaces

Each child has its own 4-level EPT, which translates its guest frames, below 256 TiB, to host frames, with the
rights that the mapping call gives (always including read). A mapping is either one 4 KiB page or, with the
large-page flag, a large page: 512 guest frames from a multiple of 512 to as many contiguous host frames from a
multiple of 512, as one 2 MiB leaf. On processors that iTLB multihit affects (CVE-2018-12207), or whose EPT lacks
2 MiB pages, a large page is instead one table of 512 4 KiB leaves, each with the mapping's rights, which the
page's map adds and its unmap gives back. Either way, the large page's leaves carry the EPT's software mark (bit
11, which the processor ignores), which tells them from 4 KiB pages. A large page is one whole mapping. It's
protected and unmapped whole, never split, so unmapping it needs no memory, and a 4 KiB unmap or protect can't
touch a frame inside it.
Every page is write-back. The child's PAT combines with that type only on processors that self-snoop; elsewhere
IPAT is set and every access is write-back, because a child's uncached alias of the root's write-back mapping
wouldn't stay coherent ([ABI](../abi.md), "Memory").

The tables are child metadata in hv's pool. A mapping takes every table that it needs from the pool before it
links any, so a mapping that runs out of pool frames changes nothing, and an unmapping gives back the tables
that it leaves empty. A table thus leaves the EPT only in an unmapping, and the hypercall that unmaps
invalidates the partition's translations (below) before the pool can hand the frame out again: processors may
cache a pointer to a table even when none of its entries is present. So an address space that maps nothing holds
only its root table, which deleting the partition returns, and no call does more than a fixed amount of work.
What's verified: the address space's view, guest frame to host frame and rights, changes exactly as each call says;
no table but the root is ever empty between calls; a mapping that fails changes no table; the pool's accounting
changes only by the tables that come and go; and a table that an unmapping unlinks stays a free pool frame until the
invalidation that follows the unmapping is done, since the partition table quarantines it and a call that takes pool
frames first carries out the pending invalidation. Both forms of a large page translate every guest-physical address
alike through hardware's walk, to the same host address with the same rights and memory type; only the size of what a
processor caches differs. Every call that changes a mapping, of a 4 KiB
page or a large one, also goes through memories that each translate every guest-physical address as before or as
after the call, so a processor that walks the EPT meanwhile finds only an address's old translation or its new one,
even while a table-backed large page changes one entry at a time. The proofs consider each of those memories whole; a
walk that reads its levels at different times finds the same, since a mapping only fills entries that were absent,
and links each table that it adds once all of the table's entries are written, and the only links that the other
calls change are those to tables that they emptied, which keep their frames untouched until the invalidation. No call
invalidates what processors cache: the partition's generation and the shootdown do (below).

A child's VP tells whether an EPT violation is spurious, because a call widened the rights meanwhile, with a walk
of the EPT that takes no lock and loads one entry per level. It answers as the EPT
stood at one moment during the walk, for three reasons. Each entry changes in one store. A table is linked once it's
cleared or filled, and unlinked only once it's empty. And the walking CPU withholds its shootdown refresh, so no call
that unlinked a table can finish its wait, and let the pool hand the table out again, before the walk ends. So a page
that the walk finds was in the EPT at its last load, since the tables that lead to it aren't empty and stay linked.
No page was the EPT's answer at the walk's last load too, unless an unmap emptied and unlinked a table after the walk
loaded the link to it: the walk then reads that table, and the EPT said no page right before the unlink. The same
walk picks the exit message of a violation that isn't spurious: `GPA_INTERCEPT` if it found a page whose rights deny
the access, and `UNMAPPED_GPA` if it found none. A second walk could see the EPT at another moment, such as a page
that a map added after the first walk found none, and so report a denial that the EPT never made.

## The frame ownership table

The table covers all RAM, and every frame is in exactly one state. It's the core verified invariant.

| State | Meaning | Reachable by |
|---|---|---|
| `Hv` | hv's image, the memory reserved for it at boot, and the MMIO it keeps from the root (the IOMMU registers) | hv only |
| `HvPool` | Pages the root deposited, free or holding metadata of one partition | hv only |
| `Root` | The root's RAM | The root (identity EPT) and its devices (VT-d) |
| `Shared(Root, P)` | Root RAM mapped into child P | The root, its devices, and child P |
| `Reserved` / MMIO | Firmware regions (RMRRs, ACPI), MMIO, and every frame that no RAM backs | The root through its identity mappings |

hv builds the table at boot, before it allocates anything. It starts from the firmware's memory map, once
validated: RAM is the root's, hv's own memory is `Hv`, and everything else is `Reserved`. Then it marks the
RMRRs and ACPI ranges `Reserved`, and the MMIO it keeps `Hv`. The table takes 2 bytes per frame of its span:
the first 4 GiB, or up to the end of RAM and hv's own memory if that's higher, holes included. Every frame above the
span is `Reserved` and takes nothing, including the reserved and MMIO ranges that a memory map may list above its
RAM, such as the HyperTransport hole that AMD platforms reserve just below 1 TiB, which would otherwise cost the
table 512 MiB. So RAM that ends at 64 GiB takes 32 MiB, whatever the map lists above it. The map itself has a limit,
though: hv refuses one with any range past the end of the root's EPT or NPT, at 48 address bits at most, and hvloader
one with memory past 128 TiB ([bare metal](../bare-metal.md#what-hv-refuses-on-bare-metal)). If MMIO that hv must keep,
such as the IOMMU's registers, lies above the span, hv refuses to start: it couldn't mark those frames `Hv`, and the
root would reach them as `Reserved`. hv refuses to start, too, when an RMRR or ACPI range overlaps hv's own memory,
when an RMRR shares a frame with an IOMMU's registers, which hv keeps from the devices that the RMRR serves, or when
MMIO that it keeps overlaps RAM: the table's boot step fails and names the range or the DMAR's record.

```mermaid
stateDiagram-v2
    direction LR
    state "Shared(Root, P)" as Shared
    state "Reserved / MMIO" as Reserved
    [*] --> Hv: boot, hv's memory and the MMIO it keeps
    [*] --> Reserved: boot, RMRR, ACPI, and MMIO ranges
    [*] --> Root: boot, all other RAM
    Root --> HvPool: deposit
    HvPool --> HvPool: metadata taken or freed
    HvPool --> Root: withdraw, free pages only
    Root --> Shared: map into child P
    Shared --> Root: unmap completes
```

`Hv` and `Reserved` frames never change state after boot. Root devices may DMA into child RAM: in v0, child RAM
stays in the root's VT-d domain, because children trust the root, which also lets the VMMs do zero-copy I/O.

The invariants:
- No EPT or VT-d mapping reaches an `Hv` or `HvPool` frame (T2).
- The root's mappings cover only `Root` and `Shared` frames, permitted MMIO, and the root-accessible firmware
  regions (ACPI, RMRR); never `Hv` or `HvPool` frames (T3).
- No frame is reachable by two children (T1). Child-to-child sharing is excluded, now and in the future, so the
  `Shared` state always names exactly one child.
- A child reaches only frames it owns or `Shared(Root, itself)` (T10). v0 has no child-owned frames: all child RAM
  is `Shared(Root, P)`.
- A frame maps into a child at most once: a map call takes only `Root` frames, so a `Shared` frame can't be mapped
  again, at another GPA or into another child.
- hv never allocates from `Reserved` memory; only `Root` RAM can be deposited or mapped into a child.
- Frames are conserved: none appear or vanish. The `lifecycle-churn` scenario checks this at run time too.

hv keeps a census of the table that shows conservation at run time.
- **The classes.** It counts the frames in each class: `Hv`, `Root`, `Shared`, free and used `HvPool`, and
  `Reserved`. The reserved class includes every frame above the table's span. The classes add up to the table's
  frames, which is proved, as is each count.
- **Cost.** hv counts the classes once at boot, before any child exists. After that, each change of a frame's owner
  moves it from one count to another, so reading the census takes constant time and never scans the table. A root
  that reads it in a loop doesn't stall map, unmap, or dispatch.
- **Reading it.** The root reads the census through `Stats`, under the table's lock, so the counts are one
  consistent snapshot.
- **What `lifecycle-churn` checks.** `Shared` counts the root's RAM that some child maps, so it's 0 whenever no
  child maps a frame, and a destroyed child's leftovers show there. The scenario compares the census before and
  after its create, start, stop, and destroy cycles. Once every child is gone and its deposits are withdrawn,
  `Shared` and the used pool frames are 0, and `Root` and the free pool frames are back at their baselines.

## Child RAM: pinning and mapping

Child RAM is memory that the VMM allocates in the root, as with KVM.

```mermaid
sequenceDiagram
    participant V as VMM
    participant D as hvdrv
    participant H as hv
    V->>V: allocate guest RAM in its own address space
    V->>D: map this region at a child GPA range
    D->>D: pin the pages long-term
    D->>H: MapGpaPages (batched rep calls)
    Note over H: under hv's lock: every frame must be<br/>Root RAM, then write the EPT entries
    H-->>D: success, and the frames are now Shared(Root, P)
    D-->>V: done
```

- `hvdrv` pins a range for writing when the child may write it. A range without write rights, such as RAM that the
  child's chipset makes read-only, it pins for reading alone, and only if the VMM could make that memory writable
  itself: private anonymous memory, or shared memory (shmem), such as a memfd, that the VMM maps shared through a
  mapping that may still become writable, so not after a write seal or a seal of the mapping. It refuses any other
  range without write rights (owner decision, 2026-12-03). So, as with pins for writing, a child reaches only memory
  that its VMM could write, and hv's EPT maps such a range without write access.
- `MapGpaPages`, `UnmapGpaPages`, and `ProtectGpaPages` take a large-page flag ([ABI](../abi.md#calls),
  [rationale](hypercall-interface.md#design-rationale)). With it, each map rep maps one 2 MiB-aligned, physically
  contiguous range of root frames at a 2 MiB-aligned GPA, as one large mapping of the child's EPT: a 2 MiB page, or
  a table of 4 KiB entries on CPUs affected by iTLB multihit (below). `hvdrv` sets the flag where its pinned memory
  is 2 MiB contiguous, and maps the rest with 4 KiB reps.
- hv maps, protects, and unmaps a large page whole, so it never splits one, and unmapping never needs memory. With
  the flag, each unmap or protect rep covers a whole 2 MiB page, and an unmap clears it however it was mapped. An
  unmap or protect rep without the flag on a page inside a large mapping fails with `INVALID_PARAMETER`, since it
  would split it.
- On CPUs affected by iTLB multihit (CVE-2018-12207), a child can change the size of a code page in its own page
  tables so that an instruction fetch hits two entries of the instruction TLB, and the processor then takes a
  machine check that can lock it up. A CPU is affected unless it enumerates PSCHANGE_MC_NO, bit 6 of
  `IA32_ARCH_CAPABILITIES`; one without that MSR (CPUID.(7,0):EDX[29] clear) counts as affected. There, hv backs
  each large mapping with one table of 512 4 KiB EPT entries, each with the mapping's rights, instead of a 2 MiB
  leaf, so no child translation is larger than 4 KiB; elsewhere it uses the 2 MiB leaf. hv uses the table, too,
  where a CPU's EPT has no 2-MByte pages (`IA32_VMX_EPT_VPID_CAP` bit 16), since a 2 MiB leaf is an EPT
  misconfiguration there. Both backings give the same view, and the mapping stays one whole unit to the ABI, so
  only TLB reach changes. Unmapping a table-backed mapping frees its table, so unmapping still never needs memory,
  but a table-backed large map may need a pool frame for the table, and fails with `INSUFFICIENT_MEMORY` without
  one, as any map that needs metadata does. The root's identity EPT keeps its large pages on affected CPUs, since the
  root is trusted for availability ([threat model](../threat-model.md#residual-risks-and-known-limitations)).

## Unmap and TLB shootdown

Unmapping (verified, T4) follows a protocol after which no CPU or IOTLB can use a stale translation:

```mermaid
sequenceDiagram
    autonumber
    participant D as hvdrv
    participant H as hv, calling CPU
    participant R as CPUs running P's VPs
    participant I as Other CPUs
    D->>H: unmap a GPA range of P (a rep call)
    Note over H: take hv's lock
    loop each rep of this VMCALL execution
        Note over H: clear the EPT entry, bump P's EPT generation,<br/>its frames return to Root,<br/>emptied tables return to the pool
    end
    H->>R: NMI kick
    Note over R: leave the child, INVEPT for P
    R-->>H: ack
    Note over I: compare P's generation at their next<br/>dispatch of P, and INVEPT if it moved
    Note over H: release the lock
    alt the time bound passed and reps remain
        H-->>D: new start index in RCX, RIP still at the VMCALL
        Note over D: the root executes the same VMCALL again,<br/>which repeats these steps from that rep
    else the call ends
        H-->>D: status and reps completed in RAX
        D->>D: unpin the frames of the completed reps
    end
```

Why it's safe: a dispatch publishes which CPU runs the VP before it reads the partition's EPT generation, and an
unmap bumps the generation before it looks for running CPUs. So either the unmap sees a CPU and kicks it, or that
CPU sees the new generation and flushes before it enters the child. An idle CPU's stale entries are tagged with P's
EPT root (its EPTRTA) and can't be used outside P, and an EPT root is reused only after the retire protocol has
invalidated it on every CPU (T4). The VPID doesn't keep partitions apart: VPs of partitions 255 identifiers apart
share VPIDs ([world switch](partitions-and-world-switch.md#vmcs-migration)).
Process teardown follows the same path.

- The reps of one VMCALL execution share one invalidation, which hv carries out before the execution returns and
  before it releases the lock. In v0 that's hv's lock, which serializes every partition, memory, and VP call but
  `DispatchVp` ([hypercall interface](hypercall-interface.md#calls-and-their-guarantees)); per-partition locks come
  later. A frame is the root's again as soon as its rep completes, but no call can map or deposit it, or take a
  table that a rep freed, until the invalidation is done, because every such call holds the lock.
- Narrowing a page's rights (`ProtectGpaPages`) follows the same path. Unmapping skips pages that aren't mapped,
  and it never needs memory ([hypercall interface](hypercall-interface.md#calls-and-their-guarantees)).
- `DeletePartition` is allowed only for a child with no mappings and no VPs. Before it returns, every CPU flushes
  the child, in one purge round, so the tags of its cached translations, its identifier and its EPT root, can be
  reused at once (T4).
- A CPU acks from hv's NMI handler too, which refreshes the partition that the CPU publishes: the root, from a
  root exit until the next entry, so a CPU that waits in hv, for the lock for example, still acks. The CPU that
  waits serves itself rather than kick itself, and an NMI that interrupts a CPU's own check before an entry
  leaves its work to the CPU, which does it right after. A CPU that is behind invalidates the partition's EPT root
  alone (INVEPT, single context): before each entry, it hands its part of the protocol the nested root of the
  block that it enters, which keeps it as the partition's, and its proofs show that the CPU caches the
  partition's translations under that root alone. The processor refusing a single-context INVEPT, which hv
  requires of every CPU that runs guests, would make it invalidate every context instead. A purge round asks each
  CPU with a flag and a kick to invalidate every context, and the deleting CPU purges for a CPU that wasn't online
  when hv started the protocol, which never runs a partition.

## Deposits and withdrawals

hv's metadata (EPT tables, VMCSs, VP state) comes from a boot-time pool plus pages the root deposits.

```mermaid
sequenceDiagram
    participant D as hvdrv deposit allocator
    participant H as hv
    participant O as CPUs in root mode
    participant IO as VT-d
    D->>H: deposit pages (a rep call)
    Note over H: take hv's lock
    loop each rep of this VMCALL execution
        Note over H: the page must be Root RAM, not shared,<br/>and not a VP's run page: remove it from the identity EPT,<br/>then the root domain, and it becomes a free HvPool page.<br/>Bump the root's EPT generation
    end
    H->>O: NMI kick
    O-->>H: ack after INVEPT
    Note over H: CPUs that run a child INVEPT for the root<br/>when they return to it, since its generation moved
    H->>IO: invalidate the root domain's IOTLB, with drain
    IO-->>H: done
    Note over H: release the lock
    alt the time bound passed and reps remain
        H-->>D: new start index in RCX, RIP still at the VMCALL
        Note over D: the root executes the same VMCALL again,<br/>which repeats these steps from that rep
    else the call ends
        H-->>D: status and reps completed in RAX
    end
```

- Deposits come only from a dedicated `hvdrv` allocator: pages that were never DMA-mapped, and that stay allocated
  until they're withdrawn. That keeps the root's own drivers correct; the IOTLB drain is what keeps hv safe from
  any DMA still in flight.
- A page is `HvPool` as soon as its rep completes, but nothing takes it before the invalidation and the drain
  finish, because every call that takes pool pages holds the lock. If an IOMMU doesn't finish the drain in time,
  hv can't show that DMA to the pages has ended, and it stops. The drain is a domain-selective IOTLB invalidation
  of the root domain, with both drain hints, followed by a wait, on every unit.
- A withdrawal only adds translations, so it needs neither: a CPU, or a VT-d unit, caches no absent one. An AMD
  IOMMU may hold the walk that faulted on a hidden page, though, and fault DMA to it until it's invalidated. So on
  AMD-Vi, a call that reveals pages, a withdrawal or a deposit that undoes its hide, ends with the drain too, and hv
  stops if it fails ([boot](boot.md#amd-vi-first)).
- Removing a page from the identity EPT or the root domain may split a large page that holds it (on VT-d, down to
  4 KiB pages). The new tables come from hv's boot-time pool, never from deposits, because the root and its devices
  may still reach the pages it deposited until the invalidation and the drain. When the boot-time pool has no table
  left, the rep fails with `INSUFFICIENT_MEMORY` and has no effect. Unlike a full deposit pool, that
  doesn't clear when the root deletes a partition or withdraws pages, because split tables stay, so hv must size
  its boot-time pool for the splits it allows (below).
- Every frame that returns to the pool, from a deleted VP or partition, a pruned table, or any other metadata, is
  zeroed as it goes back on the pool's free list, and a withdrawal zeroes each page before the root gets it, so
  every page that a withdrawal returns is zero, a deposited page that hv never used included (owner decision,
  2026-12-02). A withdrawal comes long after the drain that ended the page's deposit, so no DMA still writes the
  page. Nothing can still write a frame that goes back on the free list: a VP's VMCS, for instance, has been
  cleared on the CPU that last loaded it. A CPU may still read a just-freed table, though, through a stale pointer
  until the call's invalidation. hv zeroes a frame with aligned 8-byte stores, so that CPU reads each entry either
  as it was or as not present, never torn: at worst it faults on a translation that the call already removed.
- Taking a page from the pool doesn't zero it: a deposited page that hv never used still holds the root's old data.
  So whatever takes a page for metadata initializes it.
- Children's metadata comes only from deposits. hv's boot-time pool backs hv's own heap, which holds the frame
  table, the pool's free list, the root's metadata, and a fixed slot for each partition up to the cap that `hv.toml`
  sets ([boot](boot.md)): its entry in the partition table and the VP directory, and its shootdown state, which
  holds 8 bytes on each CPU for the generation that the CPU last flushed and 8 for the root that it took, so 1 KiB
  on hv's most CPUs, 64, beside the partition's generation word and slot.
- The pool's free pages are a list whose capacity hv fixes at boot, plus a count of the pages in use, so the
  hypercall path never allocates, and returning a page to the pool can't fail. By default, the capacity is 1/64 of
  the root's RAM frames, and an `hv.toml` key overrides it: with 64 GiB of RAM, the pool holds up to 1 GiB. The
  capacity bounds every pool page, free or in use: a deposit beyond it fails with `INSUFFICIENT_MEMORY`. A
  call that needs metadata when no page is free fails the same way, without effect; a rep call keeps the reps it
  completed. The root deposits more and retries, a rep call from the rep that failed, which works while the pool is
  below its capacity. A pool at capacity with every page in use needs metadata freed first, for example by deleting
  a partition.
- The `hv.toml` key is `deposit_mib`, which BootInfo carries as the deposit limit; hv caps it at the root's RAM.
  hvloader refuses a `deposit_mib` above 256 times `reserve_mib`, and hv refuses to start if the free list, 8 bytes
  per page of capacity, doesn't fit in what is left of the boot-time pool.
- A withdrawal returns free `HvPool` pages, which hv picks: hv maps them back into the identity EPT and the root
  domain. This needs no memory: a removal leaves the page's absent entry in place, in the tables that the deposit's
  split added, which stay. It needs no invalidation either, because it only adds translations, and neither the CPU
  nor the IOMMU caches non-present entries: hv refuses VT-d units in caching mode ([boot](boot.md#vt-d-first)).
  Every page that a withdrawal returns is zero (above), so the root never gets back a child's state or hv's
  metadata.
- Deleting a partition, which hv allows only once the partition has no mappings and no VPs, frees its remaining
  metadata pages into the pool, zeroed, not to the root, which withdraws them afterwards
  ([teardown](hypercall-interface.md#tearing-down-a-child)).

## Design rationale

- **Root-allocated child RAM**, as in OpenVMM's other backends: Linux does the allocation and placement, the VMM
  reaches guest memory directly, and hv needs no allocator for guest RAM. The root and its devices can always reach
  child memory, which matches the trust model.
- **Long-term pinning:** a frame can't move or be reclaimed while a child's EPT maps it.
- **Deposits** let hv's metadata grow with the number of partitions without reserving memory at boot.

## Open points

- The boot-time pool's share for split tables, and how hv sizes it at boot (`hv-early`, `hypercall-core`).

Related: [root partition](root-partition.md), [partitions and the world switch](partitions-and-world-switch.md),
[verification](verification.md).
