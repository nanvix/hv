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

hv builds its own 4-level tables at boot with `hv_paging::hv::build`, from a layout that it derives from the
validated BootInfo and the linker's symbols:

| Part | Where | Mapping |
|---|---|---|
| Image | Its link addresses, from `0xffffffff80000000` | Code R X, constants R, data and bss R W; global |
| Other segments | Fixed addresses, such as the AP trampoline at its identity address, and stacks between unmapped guard pages | As each segment says |
| Direct map | Physical address `pa` at `0xffff_8000_0000_0000 + pa`, for the first 64 TiB: RAM without the image's frames, and the MMIO that hv drives | R W, not executable, not global; WB for RAM, UC for MMIO |

Every mapping is supervisor-only. Segments use 4 KiB pages unless their addresses allow larger ones, and the
direct map uses 1 GiB and 2 MiB pages wherever its ranges allow, with 4 KiB pages at their edges. Memory types
go through IA32_PAT, which hv sets to its power-up default (`hv::PAT`) before it loads the tables: entry 0 is WB
and entry 3 UC.

What's verified:
- `check` accepts exactly the layouts that `build` can map, and that keep W^X across aliases:
  - aligned segments in one half of the canonical addresses, outside the direct map, that don't overlap, with
    frames below MAXPHYADDR;
  - sorted, disjoint ranges below MAXPHYADDR and the direct map's end;
  - no frame of an executable segment that another segment or the direct map maps writable.

  hv isn't verified, so `build` checks its layout itself.
- `build` returns tables whose view maps exactly the layout (`hv::spec::maps`), in frames that a verified
  allocator hands out from an arena that hv sets aside at boot (`hv::frames_needed` sizes it; tested).
- For any physical memory that holds the tables, hv-hwspec's walk of them, in 4-level paging with NXE, finds
  the layout's translation at every canonical address, or none (`hv::proofs::lemma_hw`). So:
  - every translation is supervisor-only, none is both writable and executable, and only hv's code is
    executable (`lemma_protections`);
  - no frame is executable at one address and writable at another (`lemma_no_writable_alias`).
- The trusted part is `hv_paging::mem::DirectMem`, which reads and writes the tables' frames through raw
  pointers ([trusted base](../TRUSTED.md)).

## The root's EPT

The root's EPT is an identity map, built at boot with `hv_ept::root::build` from runs of frames: every frame
that the root may reach, each run with the EPT memory type that the host's physical-type map gives it. Each
frame maps at its own guest-physical address, readable, writable, and executable, with IPAT clear, so the
root's PAT combines with the EPT memory type as it would with MTRRs. The tables are 4-level, below 256 TiB, and
use 1 GiB and 2 MiB pages wherever the processor and the runs allow.

What's verified: `check` accepts exactly the runs that `build` can map (aligned, sorted, disjoint, below
MAXPHYADDR and 256 TiB, with a memory type that EPT defines), and `build` returns tables whose view maps
exactly the runs' frames onto themselves (`hv_ept::root::spec::identity`). Through hv-hwspec's EPT walk,
hardware translates as the view says (`hv_paging::ept::proofs::lemma_walk`).

`hv_ept::root::RootEpt` keeps the tables as deposits and withdrawals change them. A deposit hides a frame:
`hide` splits the large page around it down to 4 KiB, with tables from hv's own memory, never the pool, and
unmaps its page, which leaves an absent entry, its slot, in the last table. A withdrawal reveals it: `reveal`
maps the page back into its slot, so it needs no memory and can't fail. Both keep `RootEpt`'s invariant: a
hidden frame reaches nothing, every other frame reaches itself with its memory type, and every hidden frame
keeps its slot. Neither invalidates what processors cache; their callers do.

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
multiple of 512, as one 2 MiB leaf. On processors that iTLB multihit affects (CVE-2018-12207), a large page is
instead one table of 512 4 KiB leaves, each with the mapping's rights, which the page's map adds and its unmap
gives back. Either way, the large page's leaves carry the EPT's software mark (bit 11, which the processor
ignores), which tells them from 4 KiB pages. A large page is one whole mapping. It's protected and unmapped
whole, never split, so unmapping it needs no memory, and a 4 KiB unmap or protect can't touch a frame inside it.
Every page is write-back. The child's PAT combines with that type only on processors that self-snoop; elsewhere
IPAT is set and every access is write-back, because a child's uncached alias of the root's write-back mapping
wouldn't stay coherent ([ABI](../abi.md), "Memory").

The tables are child metadata in hv's pool. A mapping takes every table that it needs from the pool before it
links any, so a mapping that runs out of pool frames changes nothing, and an unmapping gives back the tables
that it leaves empty. A table thus leaves the EPT only in an unmapping, and the hypercall that unmaps
invalidates the partition's translations (below) before the pool can hand the frame out again: processors may
cache a pointer to a table even when none of its entries is present. So an address space that maps nothing holds
only its root table, which deleting the partition returns, and no call does more than a fixed amount of work.
What's verified: the address space's view, guest frame to host frame and rights, changes exactly as each call
says; no table but the root is ever empty between calls; a mapping that fails changes no table; and the pool's
accounting changes only by the tables that come and go. Both forms of a large page translate every guest-physical
address alike through hardware's walk, to the same host address with the same rights and memory type; only the
size of what a processor caches differs (`hv_ept::child::ChildEpt::lemma_backings`). No call invalidates what
processors cache: the partition's generation and the shootdown do (below).

A child's VP tells whether an EPT violation is spurious, because a call widened the rights meanwhile, with
`hv_ept::child::allows`: a walk of the EPT that takes no lock and loads one entry per level. It answers as the EPT
stood at its last load, for three reasons. Each entry changes in one store. A table is linked once it's cleared or
filled, and unlinked only once it's empty. And the walking CPU withholds its shootdown refresh, so no call that
unlinked a table can finish its wait, and let the pool hand the table out again, before the walk ends.

## The frame ownership table

The table covers all RAM, and every frame is in exactly one state. It's the core verified invariant.

| State | Meaning | Reachable by |
|---|---|---|
| `Hv` | hv's image and the memory reserved for it at boot | hv only |
| `HvPool` | Pages the root deposited, which hold hv metadata | hv only |
| `Root` | The root's RAM | The root (identity EPT) and its devices (VT-d) |
| `Shared(Root, P)` | Root RAM mapped into child P | The root, its devices, and child P |
| `Reserved` / MMIO | Firmware regions (RMRRs, ACPI) and MMIO | The root through its identity mappings, except the IOMMU registers |

```mermaid
stateDiagram-v2
    direction LR
    state "Shared(Root, P)" as Shared
    state "Reserved / MMIO" as Reserved
    [*] --> Hv: boot, hv image and reserved memory
    [*] --> Reserved: boot, RMRR, ACPI, and MMIO ranges
    [*] --> Root: boot, all other RAM
    Root --> HvPool: deposit
    HvPool --> Root: withdraw, unused pages only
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
- hv never allocates from `Reserved` memory; only `Root` RAM can be deposited or mapped into a child.
- Frames are conserved: none appear or vanish. The `lifecycle-churn` scenario checks this at run time too.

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
    Note over H: under the partition's mapping lock:<br/>every frame must be Root RAM,<br/>then write the EPT entries
    H-->>D: success, and the frames are now Shared(Root, P)
    D-->>V: done
```

## Unmap and TLB shootdown

Unmapping (verified, T4) follows a protocol after which no CPU or IOTLB can use a stale translation:

```mermaid
sequenceDiagram
    autonumber
    participant D as hvdrv
    participant H as hv, calling CPU
    participant R as CPUs running P's VPs
    participant I as Other CPUs
    D->>H: unmap a GPA range of P
    Note over H: take P's mapping lock
    Note over H: clear the EPT entries,<br/>bump P's EPT generation
    H->>R: mailbox request and NMI kick
    Note over R: leave the child, INVEPT for P
    R-->>H: ack
    Note over I: compare P's generation at their next<br/>dispatch of P, and INVEPT if it moved
    Note over H: the frames return to Root, release the lock
    H-->>D: success
    D->>D: unpin the frames
```

Why it's safe: a dispatch publishes which CPU runs the VP before it reads the partition's EPT generation, and an
unmap bumps the generation before it looks for running CPUs. So either the unmap sees a CPU and kicks it, or that
CPU sees the new generation and flushes before it enters the child. An idle CPU's stale entries are tagged with P's
EPT and can't be used outside P, and EPT and VPID tags are reused only after every CPU has invalidated them (T4).
Process teardown follows the same path.

## Deposits and withdrawals

hv's metadata (EPT tables, VMCSs, VP state) comes from a boot-time pool plus pages the root deposits.

```mermaid
sequenceDiagram
    participant D as hvdrv deposit allocator
    participant H as hv
    participant O as Every other CPU
    participant IO as VT-d
    D->>H: deposit pages
    Note over H: every page must be Root RAM
    Note over H: remove the pages from the identity EPT,<br/>bump the root's EPT generation
    H->>O: mailbox request and NMI kick
    O-->>H: ack after INVEPT
    H->>IO: remove the pages from the root domain,<br/>invalidate the IOTLB with drain
    IO-->>H: done
    Note over H: the pages become HvPool
    H-->>D: success
```

- Deposits come only from a dedicated `hvdrv` allocator: pages that were never DMA-mapped, and that stay allocated
  until they're withdrawn. That keeps the root's own drivers correct; the IOTLB drain is what keeps hv safe from
  any DMA still in flight.
- A withdrawal returns unused `HvPool` pages: hv maps them back into the identity EPT and the root domain.
- Deleting a partition returns its metadata pages to the pool, not to the root.

## Design rationale

- **Root-allocated child RAM**, as in OpenVMM's other backends: Linux does the allocation and placement, the VMM
  reaches guest memory directly, and hv needs no allocator for guest RAM. The root and its devices can always reach
  child memory, which matches the trust model.
- **Long-term pinning:** a frame can't move or be reclaimed while a child's EPT maps it.
- **Deposits** let hv's metadata grow with the number of partitions without reserving memory at boot.

## Open points

- Whether a frame may be mapped at several GPAs of the same child (`spec-model`, `hv-abi-v0`).
- How the tag-reuse rule is enforced, for example by flushing every CPU before an EPT or VPID tag is reused
  (`ept-manager`, `world-switch`).
- Whether hv scrubs pages on withdrawal (`hypercall-core`).
- How an exhausted pool is reported, so the root can deposit and retry (`hv-abi-v0`).

Related: [root partition](root-partition.md), [partitions and the world switch](partitions-and-world-switch.md),
[verification](verification.md).
