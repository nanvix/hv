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

## The frame ownership table

The table has a 2-byte entry for every frame up to the end of the memory map, or up to 4 GiB if the map ends below
that, and every frame above is `Reserved`. Every frame is in exactly one state, and the table is the core verified
invariant.

| State | Meaning | Reachable by |
|---|---|---|
| `Hv` | hv's image and the memory reserved for it at boot | hv only |
| `HvPool` | Pages the root deposited, each free or holding one partition's metadata | hv only |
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
- A frame maps into a child at most once: a map call takes only `Root` frames, so a `Shared` frame can't be mapped
  again, at another GPA or into another child.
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

hv's metadata (EPT tables, VMCSs, VP state) comes from two places. What hv needs for itself and for the root comes
from a boot-time pool. Every child's metadata comes only from pages that the root deposits, so creating children
never uses up the memory that hv reserved at boot. When the deposited pages run out, the call fails with an
insufficient-memory status. A simple call then has no effect, and a rep call keeps the reps it completed. The root
deposits more pages and retries, a rep call from the rep that failed: a map call that started over would find its
first frames already `Shared`.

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
- A withdrawal returns unused `HvPool` pages, which hv chooses: hv maps them back into the identity EPT and the root
  domain.
- Deleting a partition frees exactly the pool pages that held its metadata. They stay in the pool, not with the
  root.

## Design rationale

- **Root-allocated child RAM**, as in OpenVMM's other backends: Linux does the allocation and placement, the VMM
  reaches guest memory directly, and hv needs no allocator for guest RAM. The root and its devices can always reach
  child memory, which matches the trust model.
- **Long-term pinning:** a frame can't move or be reclaimed while a child's EPT maps it.
- **Deposits** let hv's metadata grow with the number of partitions without reserving memory at boot.

## Open points

- How the tag-reuse rule is enforced, for example by flushing every CPU before an EPT or VPID tag is reused
  (`ept-manager`, `world-switch`).
- Whether hv scrubs pages on withdrawal (`hypercall-core`).
- The memory types of child mappings (`ept-manager`).

Related: [root partition](root-partition.md), [partitions and the world switch](partitions-and-world-switch.md),
[verification](verification.md).
