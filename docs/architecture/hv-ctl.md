# The hv-ctl device

Plan: §4.6 ("Child interrupts, stage B") and the `vlapic-hv` entry in §9.4: "hv → root notifications through a
virtual hv-ctl PCI device with MSI-X".

**Status:** designed, and approved provisionally on 2026-12-06 (the orchestrator, for the owner's review). On `main`:
the device's verified model, which takes the root's reads and writes, raises entries, and sends what waits once its
gates open; the rule for what hv sends; the MOV decoder that the glue is to use; and the device's frames, which hv
takes at boot and the root's e820 map accounts for ([below](#verified-trusted-and-t3)). hv presents no device yet:
the root's ACPI view of it and the glue that routes the root's accesses to the model come after stage B's first cut,
in which a halted VP wakes when the sending VP's DispatchVp returns "interrupted"; hv-ctl then spares the sender that
return.

**hv-ctl** is a virtual PCI function that hv presents to the root. It has no DMA and no registers but its
configuration space and an MSI-X table, and it exists for one purpose: so that hv can interrupt the root with
vectors that the root's kernel allocated, through the PCI and MSI-X interfaces that Linux already has. `hvdrv`
binds to it, allocates one MSI-X vector per root CPU, and hv raises an entry when it has news for the root, such as
a halted child VP that the [vLAPIC](vlapic.md) woke.

## Where it appears

hv puts the device on a **PCI segment of its own**, which the root's ACPI view describes, rather than on a slot of
segment 0:

- **Segment S, bus 0, device 0, function 0,** where S is FFFFh, or the highest number below it that the firmware's
  MCFG doesn't list. Numbering from the top keeps clear of the segments that firmware numbers up from 0, among them
  any that only its AML names, as a hot-added host bridge's `_SEG` and `_CBA` do, which hv can't see without
  evaluating AML: that's a known limit. The segment has no other function.
- **Its configuration space is ECAM only.** The root's ACPI view gains an MCFG entry for segment S, bus 0 to 0, and
  an SSDT with a host bridge for it: `PNP0A08` (with `PNP0A03` as its `_CID`), `_SEG` S, `_BBN` 0, a `_CRS` with bus 0
  and one memory window, the device's register window ([below](#its-registers)), and an `_OSC`, which the next point
  explains. Linux scans the segment through the MCFG entry, as it scans a second root complex. The SSDT's devices
  have string `_UID`s: Linux compares `_UID`s as strings, so a non-numeric string can't repeat one of the firmware's
  integer `_UID`s, which hv can't evaluate.
- **Its bridge's `_OSC` grants every PCIe feature that the OS asks to control,** by returning the capabilities that the
  OS passes it. hv keeps none of those features on this bridge, and the segment has none: its one function is a
  conventional endpoint, and it has no port, so the grant starts no hot-plug, PME, AER, or DPC service in Linux.
  - **Why it's there.** Without it, the root would lose more than this segment. Where the `_OSC` of any host bridge
    fails or is missing, Linux gives up ASPM on every device of the machine: drivers can't turn it off for a device
    that it breaks, and nobody can change its policy. That holds for a conventional bridge too, so `PNP0A03` alone
    wouldn't do. The PCI Firmware Specification requires an `_OSC` of a bridge that originates a PCI Express
    hierarchy, as `PNP0A08` says (r3.0, reprinted in ACPI 6.1, §6.2.11.3).
  - **What it leaves out.** The specification asks the method to flag a UUID or a revision that it doesn't know. This
    one doesn't, since its answer doesn't depend on them. On a `PNP0A08` bridge, Linux, FreeBSD, and OpenBSD pass
    only the PCI host bridge's UUID, at revision 1.
- **The addresses are hv's frames.** The segment's ECAM range, 1 MByte for bus 0 and 1-MByte-aligned, and the
  register window, 8 KBytes and 8-KByte-aligned, are frames of hv's boot pool, which are `Hv` like all of hv's
  memory. So they're absent from the root's NPT or EPT and from the identity DMA domain, as every hv frame is (T2),
  never RAM in the root's e820 map, and decoded by no device. hv takes them after the IOMMU drivers' own
  allocations, and before it builds the root's ACPI view. hvloader's pool reserve adds them explicitly: 2 MBytes and
  16 KBytes, with the alignment. Addresses outside RAM wouldn't do, since hv can't tell a free MMIO range from one
  that a device decodes.
- **The ECAM range lies below 4 GBytes.** Linux ignores an MCFG entry above 4 GBytes unless the table's revision is
  at least 1 and the firmware's BIOS date is 2010 or later, and one ignored entry discards every entry, segment 0's
  included. So hv takes the ECAM range from boot-pool frames below 4 GBytes, and presents no device if it has none
  there. The root's MCFG has revision 1 or later either way. hvloader places its reserve below 4 GBytes where it
  fits, and higher only where it doesn't: the firmware fills an allocation's range from the top, so the reserve
  would otherwise land above 4 GBytes on any machine with memory there. The root then has the reserve's size less
  memory below 4 GBytes, which its DMA32 zone can spare on machines that run hv.
- **The ECAM range is reserved twice.** Once ACPI is up, Linux accepts an MCFG range only if a motherboard resource
  (`PNP0C02`) reserves it, as the PCI Firmware Specification requires (r3.3, §4.1.2), or the EFI memory map calls it
  memory-mapped I/O. One unreserved range makes Linux stop using ECAM on every segment, segment 0's included. So the
  SSDT also has a `PNP0C02` device whose `_CRS` is the ECAM range. On firmware dated before 2016, Linux also checks
  the range against e820 before ACPI is up, and the root's e820 map reserves it, as it does all of hv's frames.
- **The register window is left out of the e820 map entirely.** Linux clips a host bridge's windows to exclude e820
  reservations, which would leave the bridge no window. hv-boot gains a verified step that omits a range from the map.
  The EFI memory map that mirrors the e820 map leaves the window out too, and reserves the ECAM range, so the two
  maps agree.
- **Why not segment 0.** A free slot on segment 0 would need a scan for an unused device number, and an ACPI
  namespace that names no device at that address, since Linux would otherwise attach that device's AML (power
  methods among it) to hv-ctl. It would make the configuration ports exit on every platform, Intel's included, and
  its BAR would have to follow wherever the root assigns it, inside a window that hv can't read without evaluating
  AML. A segment of its own needs none of that, and nothing on segment 0 changes.

**Its identity.** Vendor 1414h (Microsoft's) and device 6876h ("hv"), hv-abi's `hvctl::VENDOR_ID` and
`hvctl::DEVICE_ID`. hv-ctl keeps this pair for now, and the owner arranges an assigned device ID before the first
release (owner, 2026-12-22; [#2097](https://github.com/nanvix/hv/issues/2097)). Revision 01h; class code 088000h (a
generic system peripheral, "other"), so that no driver but `hvdrv` binds it; the subsystem IDs repeat the vendor and
device IDs. `hvdrv` binds by class, vendor, and device, so a new pair changes one line on each side. hv bumps the
revision when the contract changes incompatibly.

## Its configuration space

hv synthesizes a type 0 header of 256 bytes, and the ECAM offsets from 100h to FFFh read 0, so the device has no
extended capabilities:

| Offset | Register | Reads | Writes |
|---|---|---|---|
| 00h | Vendor and device ID | the IDs above | ignored |
| 04h | Command | Memory Space Enable (bit 1), Bus Master Enable (bit 2), and INTx Disable (bit 10) as written; every other bit 0 | those three bits kept |
| 06h | Status | Capabilities List (bit 4) set, every other bit 0 | ignored |
| 08h | Revision and class | 01h, then 088000h | ignored |
| 0Ch | Cache line size, latency timer, header type, BIST | the cache line size as written, then 0, 00h (single function), 0 | the cache line size kept |
| 10h, 14h | BAR0, a 64-bit, non-prefetchable memory BAR of 8 KBytes | its address as written, with bits 12:0 reading 4h (64-bit memory) | address bits kept, so a write of all ones reads back the size |
| 18h to 24h | BAR2 to BAR5 | 0 | ignored |
| 28h, 2Ch, 30h | CardBus CIS, subsystem IDs, expansion ROM | 0, the IDs above, 0 | ignored |
| 34h | Capabilities pointer | 40h | ignored |
| 3Ch | Interrupt line, pin, Min_Gnt, Max_Lat | the line as written, pin 0 (no INTx), 0, 0 | the line kept |
| 40h | MSI-X: ID 11h, next 00h, Message Control | Table Size N - 1, Function Mask (bit 14) and MSI-X Enable (bit 15) as written | those two bits kept |
| 44h, 48h | MSI-X table and PBA offsets | 0000_0000h (BAR0, offset 0) and 0000_1000h (BAR0, offset 1000h) | ignored |
| Any other | | 0 | ignored |

Accesses are 1, 2, or 4 bytes, naturally aligned, as PCI's configuration accesses are. hv reads and writes the
bytes of a register that an access covers, so Linux's byte and word accesses work as on hardware. hv refuses any
other size or alignment, with #GP in the root ([below](#how-the-roots-accesses-reach-the-emulation)). Any other
ECAM page of the segment, a function that doesn't exist, reads all ones and ignores writes, as on hardware.

## Its registers

**BAR0 holds the MSI-X table and the pending bit array (PBA)** in two pages: the table's N entries of 16 bytes from
offset 0, and the PBA's N bits from offset 1000h. N is the number of processors that the root's MADT lists, at most
255, since every root x2APIC ID is below 255 ([root partition](root-partition.md#the-lapic-contract)), so that
`hvdrv` can give each root CPU an entry of its own. Every other offset reads 0 and ignores writes.

- **The window is fixed.** The bridge's `_CRS` window is exactly BAR0's size, at an 8-KByte-aligned address that hv
  chose, and BAR0 holds that address at reset, so Linux claims it where it is. hv decodes BAR0 only while it holds
  the window's address and Memory Space Enable is set. Until then the window reads all ones and ignores writes, as an
  address that nothing decodes does. A BAR moved elsewhere decodes nothing, and the root's accesses at the new address
  reach whatever the identity map has there, as for any unused address.
- **The table:** each entry's Message Address (low and high) and Message Data are read and written as stored. Bit 0
  of its Vector Control masks the entry, and Vector Control's other bits are reserved: they read 0 and ignore
  writes. Reset leaves every entry masked, as the specification requires, with its address and data 0.
- **The PBA** is read-only: writes are ignored. Its bit k is set while entry k has a message pending.
- **Accesses** are 4 or 8 bytes, naturally aligned, as MSI-X requires. hv refuses any other with #GP.

## How the root's accesses reach the emulation

The root reaches the device only through its segment's ECAM range and its register window, both of them hv's frames,
so every access faults: an EPT violation under VMX, a nested page fault under SVM. hv emulates the faulting
instruction:

1. It takes the faulting address from the exit, and the instruction from the root's code, through the root's page
   tables, with hv-vp's verified instruction fetch, under both backends (`hvctl::serve`), which reads the root's
   memory through its identity tables where a leaf is write-back, as a child's fetch reads its own (`RootMemory`).
   The fetch reads each word once, through hv-guest's memo, so its walk and bytes are the fetch model's for one
   memory, the memo's: each word as of its one read. That's per word, not a snapshot: where another root vCPU
   rewrites an instruction that spans two words, the bytes can join the old first word to the new second, which the
   SDM's rules for cross-modifying code (Vol. 3A, "Handling Self- and Cross-Modifying Code") leave the root to
   synchronize. hv then decodes and completes those bytes, or raises #GP, on the root's own state. The SVM backend
   uses no decode assists, so it never takes the VMCB's instruction bytes, on hardware either
   ([SVM backend](svm-backend.md)). It emulates only a data access whose final translation faulted: VMX's exit
   qualification and SVM's EXITINFO1 each tell that apart from a fault on a page-table walk or on an instruction
   fetch, as hv's exit decoding already does, and such a fault at these ranges stays a root failure, as at any of
   hv's frames. So does one that SVM reports with a reserved bit, whose address the processor refuses.
2. hv's verified MOV decoder, which the vLAPIC's xAPIC page is to use too ([vLAPIC](vlapic.md#the-assists-in-order)),
   decodes it, from the bytes and the root's CPU mode: a load or a store of 1, 2, 4, or 8 bytes, between memory and
   a general-purpose register or an immediate, and its length. The address is the exit's, not the decoder's. The
   root's other vCPUs may change the bytes after the exit, so what hv completes is a MOV that the root could have
   run itself, at the address that faulted. hv raises #GP in the root for an instruction that the decoder can't
   decode, or whose direction, load or store, isn't the exit's.
3. The verified device model completes the access, under the device's lock: the configuration space for an ECAM
   address, BAR0's registers for one in the window. A load's value goes into the register as the decoder says,
   and RIP moves past the instruction. After a store, the model sends what the store let out
   ([delivery](#delivery)).

```mermaid
sequenceDiagram
    autonumber
    participant R as A root vCPU
    participant G as hv's glue
    participant M as The MOV decoder
    participant D as The device model
    participant T as The root vCPU that an entry names
    R->>G: a MOV at the ECAM range or the register window,<br/>an EPT violation or a nested page fault
    G->>M: the instruction's bytes, from the root's code, and its CPU mode
    M-->>G: a load or a store, its size, its operand, and its length
    alt no MOV, or a direction that isn't the exit's
        G->>R: #GP
    else a size or alignment that the range doesn't take
        G->>D: the access, under the device's lock
        D-->>G: refused, with nothing changed
        G->>R: #GP
    else a load
        G->>D: read, under the device's lock
        D-->>G: the bytes, or all ones where nothing decodes the address
        G->>R: the value in the MOV's register, and RIP past the MOV
    else a store
        G->>D: write, under the device's lock
        Note over D: the new state, then each pending entry that<br/>nothing masks any more, in order, read now
        D-->>G: each message that may now go
        G->>T: a fixed IPI through the x2APIC ICR,<br/>or nothing, for a message that the rule refuses
        G->>R: RIP past the MOV
    end
```

The glue is on `main` (`hv/src/hvctl.rs`), over the decoder, the emulation step, and the device model, and the root's
ACPI view presents the device (`hvctl::PRESENTED`, [#2068](https://github.com/nanvix/hv/issues/2068)): in a
root-azurelinux run, Linux finds the HVCT bridge on segment 0xffff, takes control of its PCIe features, enumerates the
device, and sizes BAR0. Three cases stay root failures, or #GP, by design:

- **An exit that interrupted an event's delivery.** Its access is the delivery's, such as a push to a stack in the
  device's ranges, not the instruction at RIP's, so hv doesn't emulate it, and the root fails.
- **32-bit PAE paging,** whose PDPTEs the fetch doesn't read: hv never runs the root in it, and the root fails.
- **The MTRRs off.** The fetch reads only through write-back leaves, and every leaf is uncacheable while the root's
  MTRRs are off, so the fetch gets no bytes and the root gets #GP. Linux touches no configuration space while it
  programs its MTRRs.

**How this fits with root failures.** hv checks the faulting address against the device's two ranges first, the
segment's ECAM range and the register window. Inside them, it emulates the access, or raises #GP in the root for one
that the emulation refuses. Outside them, an EPT violation or a nested page fault stays a root failure, as the
[root partition's intercepts](root-partition.md#intercepts) have it: both ranges are hv's frames, so no access to them
was legal before, and an access to any other hv frame is as fatal as ever.

## Delivery

**hv raises entry k** (`raise`) when it has news for the root on k, under the device's lock:

- While MSI-X Enable is set, Bus Master Enable is set, and neither the Function Mask nor entry k's mask is set, hv
  sends entry k's message now.
- Otherwise hv sets k's pending bit. Whenever a write leaves all four of those conditions true for an entry whose
  bit is set, hv sends its message and clears the bit, as the specification's pending bits work: opening one gate
  while another stays closed sends nothing.
- Messages are edge-triggered, so raising k while its interrupt is still pending in the target's LAPIC coalesces
  with it. The root's handler must look for all the news on k, not for one item.

Each entry's pending bit follows these rules, with the four conditions as its gates:

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Clear: reset
    Clear --> Clear: a raise with every gate open, which sends the message now
    Clear --> Pending: a raise with a gate closed, which sets the bit
    Pending --> Pending: a raise, or a write that leaves a gate closed
    Pending --> Clear: a write that opens the last gate, which sends the message, read then
```

**A message is an IPI from hv, never an injected event.** The root uses the physical LAPIC
([root partition](root-partition.md#the-lapic-contract)), and an event injected at VM entry would bypass the LAPIC's
IRR and ISR, so the root's EOI would retire some other interrupt. So hv writes the physical x2APIC ICR, as the
root's own ICR writes do:

- **What hv accepts:** an entry whose Message Address is 0000_0000_FEEx_xxxxh in the compatibility format: physical
  destination mode (bit 2 clear), the redirection hint (bit 3) ignored, and bits 11:4 clear, so an 8-bit destination
  without extended destination IDs, which hv doesn't offer. Its Message Data must name fixed or lowest-priority
  delivery, edge-triggered, with a vector from 16 to 255, the vectors that a LAPIC accepts. hv ignores the address's
  bits 1:0 and the data's other bits, which a fixed, edge-triggered message doesn't use.
- **hv reads the entry when it sends,** not when it's written: Linux masks an entry, rewrites its address, and
  unmasks it when it moves a vector to another CPU.
- **Where it goes:** the destination ID in address bits 19:12 must be the x2APIC ID of a root vCPU in hv's table of
  root CPUs. hv sends a fixed IPI with the vector to that CPU, in physical destination mode; a lowest-priority
  message goes to its one destination too. Destination FFh names the vCPU whose x2APIC ID is FFh, if the root has
  one, rather than every CPU, as it would in xAPIC's physical mode: hv's IPI is an x2APIC one, whose only broadcast
  is FFFF_FFFFh, so hv-ctl never broadcasts.
- **Anything else sends nothing,** and hv counts it, logging the count at each power of two: a destination that
  isn't a root vCPU's x2APIC ID, and any other format or delivery mode. hv-ctl fails closed, so it never sends an
  interrupt that the root couldn't send itself through its ICR, nor to a CPU but its own vCPUs.
- The IPI reaches the root wherever the CPU is: in the root it's taken natively, since the root runs with
  external-interrupt exiting off; in a child it forces an exit, and hv returns to the root with it pending; in hv it
  waits in the LAPIC until hv next enters the root.

When hv raises which entry is the [vLAPIC](vlapic.md)'s contract with `hvdrv`, which keeps the device generic:

- A VP that halts returns from DispatchVp; `hvdrv` adds it to the sleepers of entry k, the root CPU that its thread
  sleeps on, writes k into the VP's run page, fences, and sleeps only if hv hasn't set the run page's `woken` flag.
  `hvdrv` aims entry k's vector at CPU k, as a vector that Linux moves to another CPU, rather than shuts down, when
  CPU k goes offline.
- When another VP's IPI gives the halted VP its first deliverable event, hv sets `woken`, fences, reads k, and raises
  k once, if k is below N.
- The root's handler for k wakes the VPs registered on k whose flag is set, through the same `hvdrv` function that
  stage B's first cut calls when a sending VP's DispatchVp returns "interrupted", so hv-ctl only changes who calls it.
  Wakes that the root causes itself, such as `AssertInterrupt` or `hvdrv`'s timer, need no notification.

## Verified, trusted, and T3

- **Verified,** all on `main`:
  - the device model: the configuration space, BAR0's decoding, the MSI-X table and PBA, `raise` with the unmasking
    rule, and the sending of what waits after each write, each read and write proven against a specification of
    this page's tables;
  - that a message that hv sends is a fixed IPI, with the entry's vector, to a root vCPU that the entry names, and
    that hv sends nothing while the entry is masked;
  - the root's ACPI view: its MCFG entry and its SSDT, built from a byte-level specification like the rest of the
    view (hv-acpi), which hv presents (`hvctl::PRESENTED`);
  - the root's e820 map: the ECAM range reserved and the window left out (hv-boot);
  - the MOV decoder, beside the guest page-table walker (hv-guest), against hv-hwspec's model of MOV's memory forms,
    which the orchestrator approved provisionally on 2026-12-06, pending the owner's review;
  - the emulation step (hv-vp's `root::hvctl`): which nested faults are the device's, a data access whose final
    translation faulted at one of its ranges; the decode in the root's CPU mode; the #GP for what it doesn't serve;
    and, for what it serves, the device's read or write, the loaded value's write-back, and RIP's advance, against
    a specification of what the root sees after each access.
- **Trusted,** as routine glue and thin wrappers, in `docs/TRUSTED.md`'s rows for hv's hv-ctl frames and glue, its
  root partition, its root fetch port, and its root kernel loader: the glue that hands the root's faults to the
  emulation step and fetches the instruction's bytes through the root's write-back leaves; the device's lock; and
  the ICR write that sends an IPI, which hv's kicks already use, with hv-smp's verified fixed-IPI ICR value. What to
  send, and whether, stays the verified model's decision.
- **T3:** the root's NPT and EPT don't change: the device's addresses are hv's frames, which T2 already keeps out
  of the root's reach. What the root gains is an emulated device whose only effect outside its own state is an
  interrupt that the root could send itself. The proposal is that T3's statement gains no conjunct, and its
  documentation says that the root's accesses to hv's frames at the hv-ctl addresses are emulated rather than
  fatal (spec-model's call).

## Under VMX and SVM

Nothing in the device depends on the backend. Its accesses arrive as EPT violations or nested page faults on the
same addresses, the instruction is decoded the same way, and its messages are x2APIC ICR writes on both vendors.
The device uses no configuration port, so it changes nothing in the root's port policy on either.

## Open points

- An assigned device ID, which the owner arranges before the first release: hv-ctl keeps 1414h:6876h until then
  ([#2097](https://github.com/nanvix/hv/issues/2097)).
- The parts still to come, once stage B's first cut is in
  ([#2050](https://github.com/nanvix/hv/issues/2050)):
  - callers of `hvctl::raise`, which nothing calls until the vLAPIC's wake-ups land (`vlapic-hv`);
  - the run page's k and `woken` flag, which the contract above names; until hv writes them, `hvdrv`'s handler for
    entry k wakes every VP whose thread sleeps on CPU k ([hvdrv](../hvdrv.md#hv-ctl));
  - T3's documentation (`spec-model`).

  The verified device model, the frames from hv's boot pool with hvloader's reserve and the step that omits the
  register window from the e820 map and its EFI mirror, the root's ACPI view's MCFG entry and SSDT
  ([#2067](https://github.com/nanvix/hv/issues/2067)), the MOV decoder, and the glue, with the device in the root's
  ACPI view ([#2068](https://github.com/nanvix/hv/issues/2068)), are on `main`.
- The stage B rules for when hv raises which entry (`vlapic-hv`).
