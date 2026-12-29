# Theorem coverage

This page is a snapshot. On 2026-12-24, each item was checked against its statement, at main `e5967626` or later
(#3018), and the whole page was read again at `40f58547` (#3108), with what merged since, up to #3197. It goes stale
as pull requests merge, and where it disagrees with the status table in [PLAN.md](PLAN.md) §9.1,
the plan wins.

T1–T10 are hv's top-level theorems, stated over hv-spec's abstract model
([the theorems](architecture/verification.md#the-theorems-and-where-theyre-proven)). For each one, this page says
how far its proof reaches from hv's code today: what main proves, and what is still an obligation, a trusted item, or
an approved assumption. It's the entry point for reviewing the theorems. What's in review isn't here, since each open
issue shows its pull requests. Each line's owners checked their rows, and owners are named by workstream
([PLAN.md](PLAN.md) §9.4).

**"Proved on main" means that a statement says it:** a contract, a lemma, or an invariant that Verus checks.
Each section's table names that statement, with any premise that nothing discharges, and a new item comes in the same
way. Only the table counts: "On main" tells how it came about, with its models, definitions, and glue. What verified
code does without a contract that says so, what's trusted, and what only review or tests cover stand under "Not proved",
"Trusted", and "Open". Each point under "Not proved" names its open issue, most of them under #3020, or says why no
theorem rests on it.

hv's records, the model, and the processor's registers are three different things: a proof about one says nothing of
another, unless a statement links them or the link is trusted.

## How a theorem reaches hv's code

A theorem holds of hv, and not only of the model, once four links hold:

1. **The model.** hv-spec proves the theorem of every state that the model's steps reach. Its global invariant
   holds in every initial state and after every step, and it implies T1–T5 and T10. T4's tag-reuse rule and T6 hold
   for every step. T7 and T8 are stated as obligations on the implementation, and T9 has no predicate: Verus checks
   it of each verified crate.
2. **The hardware views.** What the hardware reads, read through hv-hwspec's models, is what the model's maps say:
   hv-mm's frame table, the EPTs of hv-paging and hv-ept, hv-iommu's VT-d tables, and hv-shootdown's account of
   what the CPUs may cache.
3. **The transitions.** Each handler performs one of the model's transitions: hv-hypercall and hv-partition for
   hypercalls, hv-partition for the root's intercepts, and hv-virt, hv-vmx, and hv-vp for exits, event injection,
   VM entry, and the world switch. A handler reaches other components through ports, contracts that those
   components' proofs discharge.
4. **The composition.** hv's wiring, which is trusted ([TRUSTED.md](TRUSTED.md), "hv wiring"), connects each port to
   the verified component behind it. It also has to hand the boot inputs to hv-mm, which builds the model's initial
   frame table from them or refuses to start (main's boot does, through `FrameTable::from_platform`; see "Boot inputs
   and the initial state"), and it holds the locks that the proofs assume.

```mermaid
flowchart LR
    subgraph IMPL["Implementation crates"]
        direction TB
        VIEWS["Hardware views<br/>hv-mm: frame table<br/>hv-paging, hv-ept: EPTs<br/>hv-iommu: VT-d<br/>hv-shootdown: CPU caches"]
        STEPS["Transitions<br/>hv-hypercall, hv-partition: hypercalls<br/>hv-virt, hv-vmx, hv-vp: exits,<br/>injection, VM entry, world switch"]
    end
    HW["hv-hwspec<br/>owner-approved hardware models"]
    GLUE["hv wiring, trusted<br/>port adapters, boot inputs, locks"]
    subgraph SPEC["hv-spec"]
        direction TB
        INV["Global invariant<br/>holds initially, kept by every step"]
        TH["T1–T5, T10 from the invariant<br/>T4's reuse rule and T6 for every step<br/>T7 and T8 as obligations"]
        INV --> TH
    end
    VIEWS -- "equal the model's maps" --> SPEC
    STEPS -- "each is a model step" --> SPEC
    VIEWS -. "read through" .-> HW
    STEPS -. "read through" .-> HW
    GLUE -. "composes" .-> IMPL
```

The first link is on main for every theorem. The fourth isn't proved: no theorem says yet that hv's execution as a
whole is a run of the model's steps ([across the theorems](#across-the-theorems)).

## Status at a glance

| Theorem | Proved on main | Deferred to v2 | Open |
|---|---|---|---|
| [T1, T10](#t1-and-t10-children-and-their-memory) | One owner per frame; children's EPTs, and their NPTs under SVM (M8), as the hardware walks them; the partition calls; map, unmap, and protect, with large pages; failed maps; where hv finds a child's memory, without the table's lock and with it; T1 and T10 at every boundary of a VM instruction, in hv-intrinsics' model of the hardware (#2196) | — | T4's gaps; that hv's steps between its VM instructions keep the machine's invariant, which is trusted |
| [T2](#t2-hv-integrity) | hv's frames never change after boot, and only root RAM is deposited or shared; the root's EPT or NPT, and the root's DMA through VT-d's or AMD-Vi's identity domain, reach none of them; deposits, withdrawals, hides, and the drain; the boot frame table, from what boot reads of the platform; that hv takes every IOMMU and every reserved region that the DMAR or the IVRS lists, and the IOMMUs' bring-up, on both vendors; that hv's check of the DMAR passes only where that lists each of the processor's own VT-d units that has a device there (#3122); that no access of the root's to the SMI command port goes out as the root made it (#3123), and that hv sends no SMI for the root's IPIs (#3217); that before hv starts the root, it has sent every other processor an INIT, and each one that the MADT marks as enabled runs hv; that no guest's tables reach hv's frames, and that hv keeps its guests' tables and filters, its VMCBs, and the hardware's regions in its own, at every boundary of a VM instruction, in hv-intrinsics' model of the hardware | — | That the firmware started no processor that the MADT doesn't mark as enabled (#3146); that the root runs on its own tables ([T4](#t4-unmap-and-tlb-safety)), the firmware's word on its SMI handlers (#3121), that no register that a handler changes is one that hv goes on with (#3123), the boot inputs' raw reads, and that hv's steps between its VM instructions keep the machine's invariant, are trusted |
| [T3](#t3-root-confinement) | The root's EPT or NPT, with its memory types; the root policies for CPUID, MSRs, ports, control registers, and MTRRs, and that they confine the root in the model, on each backend; that hv takes every sleep register that the FADT names; what the root's VP sees of each exit, and that hv's dispatcher makes an MSR or port access for it only as the policies answer; the ICR's confinement; that the processor runs the root with hv's block, under SVM as the block is at the VMRUN: its intercepts, its filters, and the tables that it names, and that a guest then exits where its intercepts and filters say, by hv-hwspec's models, and a child at each access to a port; in hv's block, CR0.NW and CR0.NE kept hv's, with CR4.CET where the root's CPUID view hides CET, and EFER.SVME under SVM; the lock bits' check, which fails closed, and the one of the features with which an Intel processor writes memory by itself (#3158); the root's DMA, as in T2; hidden PCI functions, in the ports' decision and in their ECAM pages; the virtualized IOMMU's regions; where a guest's writes land, over provisionally approved hardware models and a trace of the CPUs' writes; that the tables of every guest but a child reach only the root's frames and those shared with children, at every boundary of a VM instruction, in hv-intrinsics' model of the hardware | The test machine (#2053); runs on AMD hardware (#2073); ENCLS on a processor that offers ENCLS exiting (#2111) | That the platform's only sleep registers are the FADT's, where it has them (#3085), and that hv's steps between its VM instructions keep the machine's invariant, are trusted |
| [T4](#t4-unmap-and-tlb-safety) | The shootdown protocol: an unmap returns once every CPU shows the new generation, or another partition; coverage, the quarantine, and the pool side; the assembly, and T4 next to T7; what a CPU may cache while hv changes a table (O1), and that a flush follows its generation (O2), for EPT and NPT; guests' and devices' writes; the IOMMUs' caches, drains, and DMA in flight, for VT-d and AMD-Vi; the machine's invariant (`system_ok`), from the start of the run loop and through each hold of the table's lock, while other CPUs run children, over traces that trusted rows vouch for; SVM's ASID pool; that a flush in hv's record of the CPUs' tags is one that the processor made, or under SVM, one of the pool's; that a stale VP enters with its tag flushed, in that record, and each VP's own VPID; that each entry uses up its CPU's latest check of what it caches, and that a child's VP enters on the child's own tables, and only while the child has it; that a guest reaches through what its CPU caches for it only frames that it may reach, at every boundary of a VM instruction, in hv-intrinsics' model of the hardware | — | Review of boot's order; that the flush rule is the right one for a VP's VPID, which stays argued by decision (#2602); that the root runs on its own tables, that a CPU's check is of the partition that it then enters, what changes the model's state, what changes memory while no CPU holds the table's lock, and that hv's steps between its VM instructions keep the machine's invariant, are trusted |
| [T5](#t5-interrupt-isolation) | Which event hv injects, and when: one that the guest can take, in order, and the one that the model injects; AssertInterrupt and AssertVirtualInterrupt; the slot's event words and their snapshot, and that a stage A VP's run takes the event that it injects from them and gives back to them the events that an exit displaces, writes them only as its steps ask (#3292), and that its dispatch gives them the run page's event; under SVM, what became of an injected event, given KVM's rule where no intercept makes it certain, and the blocking of NMIs, as hv-hwspec's model of event delivery says; the vLAPIC and its timer, against hv-hwspec's models of the local APIC, which are trusted; what a stage B VP's run does to the VP's APIC and events at each hold, exit and return, as the model's steps, given T7's premises (#2231), and that by its steps, it gives back the events that an exit displaces, and no other, but a PIC vector for which its run page has no room, and writes the VP's APIC side, and sends the VP's IPIs, only as its steps ask (#3292); what an IPI does to each of its receivers, as the model's step, given that its sender runs in the model's state then (#3135); that each guest exits at NMIs, a child at external interrupts too, and every guest at its writes of the x2APIC ICR, at every boundary of a VM instruction, in hv-intrinsics' model of the hardware | — | T7's premises for stage B (#2820); that hv's steps between its VM instructions keep the machine's invariant, which is trusted |
| [T6](#t6-cpu-state-isolation) | T6 over a child's view, in the model (owner-approved); hv's choice of a partition's identifier, of a refusal's reason, and of where a rep call stops, as functions of that view; what a child's control block gives hv; on either backend, who has to switch each register on hv's list of those that a child reaches; that each guest finds its own registers as it enters, in the bits that its mode has: under VMX, CR2, DR0 to DR3, DR6, the general registers, IA32_SPEC_CTRL, and the ones that VM transitions switch, and under SVM, all that hv-svm switches; that each entry of a child in a dispatch finds these, but for DR6, and under SVM, RIP, RFLAGS, and IA32_DEBUGCTL, as the block in hv's record of the VP has them, and that at the child's own exit, that block has what it left, but for hv's bits of CR0 and CR4; that a child in a dispatch finds its own values in the registers that hv switches itself, too, and the root its own again after it, given what hv's glue says of loading them; that what a child finds and leaves in all of these is what hv-spec's VP has there, but for the same bits; the children's MSR filter, and hv's decisions at the exits that reach past a child's registers; the choice of each CPU's mitigations, and of the CPUs that may run children, and that each run of a guest gets the ones that its CPU chose; that the processor enters a child with its control block, under SVM as T3 has it; that a child's record holds its VP's registers in the model, and what hv plans next from them; the exits that hv handles itself as the model's `handled_effect`, given the backends' report of them (#2232); on both backends, that the exit that hv handles, forwards, or shuts a VP down on is the one that the processor reported (`Processor::took`, #3027); under SVM, which exits hv-svm's run may take back into the guest without a report, and exactly which guest goes in at each VMRUN of a run, and which one the run leaves (`processor::chain::Chain`, #3167, #3026), by the instruction that hv-svm fetched for that (#3287), that the MOV that hv serves at a child's access to its xAPIC page is one that it fetched at the VP's RIP after the exit (#3304), and that a VMRUN finds nothing in the TLB from before hv changed the guest's paging registers, where hv has to flush for that (`Block::asid_suits`, #3209) | — | That hv-spec's VP has what a child finds in DR6, and under SVM, in RIP, RFLAGS, and IA32_DEBUGCTL; that a record can have what the CPU holds of a VP's XSAVE state and MSRs at each exit; the root's exits, opaque in the model (#2788); InsufficientMemory's inputs, argued, not proven; that on Intel's CPUs, the bits of a general register that a guest's mode doesn't have hold nothing of another partition's, is assumed |
| [T7](#t7-hypercall-correctness) | Every call but DispatchVp as a step of the model, or, for a finalized AssertVirtualInterrupt, as the sequence of its holds, over hv's copies of the root's pages (`lemma_t7`); the VP records, their directory and the VP port, shut-down VPs included; that the CPUs can load every parked VP's record; fast paths 0, 1, 3, 4, and 5: what hv answers in the VP's registers, and the frames and the stores of their pages; what DispatchVp's checks of a VP's registers decide, what a refusal leaves of the VP, and what the VMM's inputs make of it; that a stage A VP's dispatch is the model's DispatchVp, given the glue's reading of the run page (`lemma_dispatch_a`), and a stage B VP's, given also the glue's model of its APIC side (`lemma_dispatch_b`); that the status of a dispatch's refusal is one that hv-spec explains (`lemma_status`); what a child's run does to its VP, as the model's steps, one after the other, given the premises that the section lists (#2231, #3034), for the exit that the processor reported, which T6 proves (#3027), with the registers that a stage B VP's vLAPIC access completes (#2784); the windows that each entry of a run opens for the VMM, and that the run (`child::run`) forwards the exits of those windows that an entry reports, and no other window's (#3292); that the run forwards, serves, or refuses an MSR's access or a VMCALL by what its host answered of it, which the run's log has (#3292); its look before each entry for what has to end it (#3213); and that the outcome that DispatchVp has for the root is the one of hv-spec's return (#3031) | — | DispatchVp's return to the root where hv shuts down a VP whose XSAVE area XRSTORS wouldn't take, which has no step by decision; that a dispatch saw the VP's own records; what hv reads and writes of the root's and the children's pages (#3033); a flush's marks, and what the ends of its wait mean (#2820); that a run goes by what its host answers of a nested fault (`Host::spurious`, `Host::malformed`); fast path 2 (#2385) |
| [T8](#t8-vm-entry-validity) | The entry checks, exact by hv-hwspec's models of VMX's and SVM's, to which hv-svm adds refusals of its own, and that every block passes them before hv enters it, the root's under SVM by its run loop, which is trusted; that hv-vmx rechecks its shadow of the VMCS and writes every field that the checks read, by its own record of the writes, without which it makes no entry, and that the shadow is its block's own; the checks' split into hv's controls and the guest's state; that what the root's CR0 mode switches leave passes them, and under VMX, that real-mode states do, a new child VP's among them; the root's signals; completion's single-step trap; what an entry of a child keeps; that hv's run knows of each NMI that an exit consumed, and of each machine check's exit, one that hv gives up included; the set of states that the model lets DispatchVp enter, as hv-vp defines it, and DispatchVp's check of a VP | Option B's VMCS model and the writes that it saves (#2084); SVM on AMD hardware (#2073) | What DispatchVp's contract leaves to its code: that it saw the VP's own records, and that the run checks for 32-bit PAE paging before each entry (#3032); that completing the root's instructions keeps its state valid, which is liveness, and which the CR0 mode switches take as a premise, with CR3 below 4 GiB under SVM |
| [T9](#t9-panic-and-ub-freedom) | No overflow, out-of-bounds access, failed assertion, or panic in the verified crates' code but their trusted items, given that hv's glue meets its preconditions; every function's proof within rlimit 10 (#2416) | — | Trusted code by review only |

## T1 and T10: children and their memory

| What's proved | The statement |
|---|---|
| Each frame has one owner, and each share, unshare, deposit, withdraw, take, and release is the model's | hv-mm `Frames::share`, `unshare`, `deposit`, `withdraw`, `take`, `release`, with `frames::refinement` |
| A child's tables, as the hardware walks them, translate as the child's address space does, for EPT and NPT and for both large-page backings, given that memory holds them as hv wrote them (H1, T4), and for NPT, that hv itself runs with 4-level paging and EFER.NXE | hv-ept `child::Child::map`, `map_large`, `unmap`, `protect`; `child::proofs::lemma_translated`, `lemma_backings`; hv-paging `ept::proofs::lemma_walk`, `npt::proofs::lemma_walk` |
| A failed map leaves a child's tables as they were | hv-ept `child::Child::map`, `map_large` |
| Without a lock, hv finds a child's guest address where the child's address space maps it, and a nested fault's access allowed where that space allows it, given that at one moment the child's tables held what the walk loaded, which the rows "hv's child fetch port" and "hv's DispatchVp glue" vouch for | hv-ept `child::lookup_in`, `child::fault_in`; `child::Child::lemma_lookup_in`, `lemma_fault_in` |
| Each word of a child's page tables that TranslateGva's walk asks for is loaded at the host address where the child's address space maps it, with read access, given that hv's load reads the word at its address, which the row of `DirectRam::load_ram` says | hv-partition `guest::SpaceMemory::read` (`SpaceMemory::gave`), `ports::HostRam::load_ram` (`ports::spec::readable_at`) |
| The partition calls, and the memory calls for pages of either size, are steps of the model | hv-partition `Partitions::create_partition`, `finalize_partition`, `delete_partition`, `get_property`, `set_property`, `map_gpa`, `unmap_gpa`, `protect_gpa`, `query_gpa`, `map_large_rep`, `unmap_large_rep`, `protect_large_rep` |
| T1 and T10 hold in every state that the model's steps reach | hv-spec `theorems::proofs::lemma_inv_t1`, `lemma_inv_t10`; `system::proofs::lemma_init`, `lemma_next` |
| T1 and T10 hold at every boundary of a VM instruction, in hv-intrinsics' model of the hardware: each instruction's wrapper requires that the isolation theorems that the model takes in hold (`State::inv`: T1, T2, T3, T4, T5, and T10), and that the instruction keeps them after whatever steps the hardware and hv take meanwhile without the hardware's token, and each call meets that, given the premises that `docs/TRUSTED.md` names ("The machine", and "hv's steps without the hardware's token") | hv-intrinsics `hardware::State::inv`, `t1`, `t10`; the wrappers `hardware::vmxon`, `vmxoff`, `vmclear`, `vmptrld`, `vmread`, `vmwrite`, `vmlaunch`, `vmresume`, `invept`, `invvpid`, `vmrun_guest`, `vmsave`, `clgi`; `hardware::machine::start`, `Core`, `Handle` (`machine::holds`) |

- **On main.** hv-mm proves that its frame table is the model's frame map, with one owner per frame, so a shared
  frame names exactly one child, and that each share, unshare, deposit, withdraw, take, and release is the model's
  frame change. hv-paging and hv-ept prove that a child's EPT, as the hardware walks it, translates as the child's
  address space does, for both large-page backings. hv-partition's partition table refines the model's children,
  and the partition calls, MapGpaPages, UnmapGpaPages, ProtectGpaPages, and QueryGpa refine their transitions
  (#484, #485, #486, #488, #489, #490, #491), so T1 and T10 follow for them from the invariant. The children's
  large mappings refine the model's, and MapGpaPages, ProtectGpaPages, and UnmapGpaPages handle large pages
  (#523, #532, #537, #540). A failed map leaves a child's tables as they were (#746). hv-paging's EPT format is an
  instance of a nested-paging format trait, which names what hv-ept's managers take from a format: a page's rights,
  memory type, use of the guest's PAT, and mark (`hv_paging::nested`, #1344, svm-backend); AMD's NPT is the other
  (#1357). hv-ept's children's address spaces are generic over that trait, with EPT's instance (`ChildEpt`) and its
  contract unchanged (#1350), and so are the root's identity tables (#1354), svm-backend, so that AMD's NPT reuses
  them (M8, [across the theorems](#across-the-theorems)). It does: hv's adapter for the children's address spaces
  takes both formats (`Space<F: ChildFormat>`, #1606, with NPT's instance in #1859), and under SVM the partition
  table holds the children's NPTs (#1916) and children (#1972), so the calls above carry the same proofs there.
  Each entry of a child's VP runs on its own child's tables ([T4](#t4-unmap-and-tlb-safety)'s table).
  T1 and T10 also hold at every boundary of a VM instruction, in hv-intrinsics' model of the hardware, though a
  hypercall or an exit that hv handles isn't atomic, and other CPUs run children meanwhile (#2196). Each wrapper of a VM
  instruction requires that the isolation theorems that the model takes in hold (`State::inv`: T1, T2, T3, T4, T5, and
  T10), and that the instruction keeps them after whatever steps the hardware and hv take meanwhile without the
  hardware's token (`State::env_then`). hv executes them only through `hardware::machine`, whose atomic invariant around
  the token keeps `State::safe`: the theorems, with what keeps them across those steps. Ghost labels say whom hv keeps
  each frame for, as hv-spec's frame states do (`Labels::frames`: hv itself, the root partition, or a child that hv
  shares it with), and which roots are its children's. T1 says that no frame is reachable through two children's tables,
  and T10 that a child's tables reach only frames that hv shares with it. Each guest runs with controls that the model
  takes in, on a root that its CPU leases; each root's walks read only the frames that hold the tables, and land only in
  frames that the guest may reach (`Labels::allowed`), which hold none of the tables; no guest writes those frames, the
  hardware owns none of them, and no VMCB of hv's holds one. The callers in hv-vmx, hv-svm, and hv's glue pass each
  instruction the regions that they gave the hardware (`Receipt`) and the VMCBs that they claimed (`Claim`), and end
  both as hv-vp retires a VP's block (`Blocks::retire`): hv-vmx takes the VMCS's region back, and hv-svm ends the VMCB's
  claim. Under SVM, a VMRUN that flushes nothing runs its guest on what its CPU caches under the guest's ASID, so the
  machine commits the CPU to that ASID, with the guest's nested root, for the VMRUN (`Labels::committed`), on the
  trusted word (`Hardware::stands`) that what it caches there came from walks of the guest's tables since it last
  flushed them. The model leaves out devices and DMA, interrupt routes, the x2APIC's registers but the ICR, the xAPIC,
  posted interrupts and AVIC, what confines the root but the ICR's intercept, the pages that hv hides, and when hv may
  reuse tags (T4's generations): for those, the theorems hold only at the grain of hv-spec's steps. hv-spec's
  `lemma_next` stays: it proves T1 and T10 at the model's steps, which are coarser.
- **Open.** Stale translations are T4's. A call's input, and the instructions that hv fetches, hv reads at the address
  that `lookup_in` finds (above), which trusted rows vouch for. T1 and T10 quantify
  over children only, and a partition's DMA reaches only through domains that it owns, so their DMA sides concern
  children's devices, which v0 doesn't give: in v0 they hold vacuously. The root's devices may reach child RAM by design
  (owner decision); T2 keeps them from hv's frames, and T3 within what the root may reach. The adapters from
  hv-partition's ports to hv-ept are trusted wiring, approved as routine. The isolation theorems at the VM instructions
  take it on trust that hv's stores and label edits between them, its edits of the tables and its changes to whom it
  keeps frames for among them, keep `State::safe` (its writes to its registers and MSRs, and its IPIs, keep it by proof:
  `isolation::proofs::lemma_hv_reg_step`), and so do the machine's other premises
  ([TRUSTED.md](TRUSTED.md#the-machine)), hv-svm's ASIDs among them (`Hardware::stands`), and what the callers of the VM
  entries vouch for of the guests that they enter: proving hv-mm's, hv-ept's, and hv-partition's statements over
  hv-intrinsics' model would discharge the first, and linking hv-hwspec's model of the SVM TLB, against which
  `hv_svm::asid::proofs` proves the ASIDs' scheme, to the token's caches would discharge `stands`. hv's NMI handler
  opens the machine's invariant for its INVEPT even where the code that it interrupts holds it open, which Verus's masks
  don't see; [TRUSTED.md](TRUSTED.md#the-machine) argues that that's sound, given that the NMI path reaches the machine
  only there.

## T2: hv integrity

| What's proved | The statement |
|---|---|
| In every state that the model's steps reach, no address space and no DMA domain gives access to a frame of hv's, and hv's tables are the model's, given that the root's start as the model says, which trusted glue meets | hv-spec `theorems::proofs::lemma_inv_t2`; hv-partition `Partitions::refines`, `Partitions::new` (`root_space`, `root_domain`) |
| hv's frames and the reserved ranges never change after boot, and only root RAM is deposited or shared | hv-mm `frames::spec::stable`, `deposited`, `moved` |
| In the boot frame table, hv's ranges and the IOMMUs' register windows are hv's, as boot names them, but for the page of all ones, which boot takes out of hv's pool (T3). That page and the RMRRs are reserved | hv-mm `FrameTable::from_platform`, `boot_iommu` |
| The root's EPT or NPT is the identity over the runs that it's given, and a hidden frame leaves it | hv-ept `root::Root::new`, `root::spec::identity`, `Root::hide` |
| Deposits and withdrawals are steps of the model | hv-partition `Partitions::deposit_memory`, `withdraw_memory` |
| hv starts the root only once every enabled processor in the MADT is online in hv, and in VMX operation or with SVM on, and only if none can be turned on later, by what trusted glue reads of the MADT and of each CPU; otherwise it refuses to start | hv-smp `startup::check` (`spec::all_in_hv`); hv-acpi `MadtEntry::enabled_processor`, `comes_later` |
| Before hv starts an AP or the root, it has sent one INIT to every processor but the bootstrap processor, listed or not, through trusted glue that writes the ICR | hv-smp `startup::init_others` (`Icr::is_init_to_others`), whose token `Icr::startup` and `startup::check` take |
| With nothing cached, and given that memory holds the tables as hv wrote them (H1's analog for the IOMMUs, T4), the root's DMA through VT-d's or AMD-Vi's tables reaches only frames that the domain maps, each at its own address, and a request with a PASID none | hv-iommu `dma::lemma_outcome`, `amdvi::platform::proofs::lemma_outcome`; hv-hwspec `vtd::proofs::lemma_pasid_blocked`, `amdvi::proofs::lemma_pasid_blocked` |
| A hide takes a frame out of the domain, and a drain has every IOMMU drop what it cached | hv-iommu `Iommu::hide`, `drain`; `AmdVi::hide`, `drain` |
| hv takes every unit and every RMRR that the DMAR lists, or every IOMMU and every IVMD that the IVRS lists, or it refuses to start, as it does for an IVRS block of a type that it doesn't know. It reads types 50h and 51h, which AMD's specification doesn't define, as IVMDs, as AMD's own firmware code writes them (#3047) | hv-iommu `dmar::take`, `amdvi::ivrs::take` (`spec::taken`, of each) |
| hv's comparison of the DMAR with the registers that place the processor's own units passes only where the DMAR lists each one that has a device there, and it's on, at a base of its own: the default one, the graphics', the imaging unit's, and, on the 11th generation, each Thunderbolt port's. Where the imaging unit's register says that its unit is off, that's the unit that names the device in the DMAR (#3122) | hv-boot `locks::units::check` (`spec::complete`), hv-iommu `dmar::unit_of` |
| hv's check of the firmware's word on its SMI handlers passes only where the firmware lists a WSMT, and each one that it lists has all three flags (#3121) | hv-acpi `wsmt::promises`, `wsmt::check`, `wsmt::proofs::lemma_vouched` |
| No access of the root's to the FADT's SMI command port goes out as the root issued it, nor by the configuration lock: hv drops it, raises #GP, or has its glue make it (#3123) | hv-partition `root::proofs::lemma_smi_command`; hv-vp `root::Platform::smi`'s precondition |
| hv sends no SMI for the root's IPIs (#3217) | hv-vp `icr::write`, `icr::proofs::lemma_kind` |
| VT-d's bring-up: each unit that it's given translates with hv's tables, which map none of hv's frames, and its takeover turns off the protected memory regions that firmware may have left on | hv-iommu `boot::start`, `boot::hv_runs`, `drhd::check`, `unit::Unit::start`; hv-mm `FrameTable::domain_bound` |
| AMD-Vi's: the same, and the domain leaves out the page of all ones and the HyperTransport range | hv-iommu `amdvi::platform::start`, `amdvi::dte::build`, `amdvi::io_table::proofs::lemma_walk`, `amdvi::command::domain_pages`, `amdvi::queue::invalidate` |
| At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, no guest's tables, as the hardware walks them, reach a frame that hv keeps for itself, and hv keeps for itself the frames of its guests' tables and filters, its VMCBs, and the regions that the hardware owns, given the premises that T1's row names | hv-intrinsics `hardware::State::t2`, in `State::inv` ([T1](#t1-and-t10-children-and-their-memory)) |

- **On main.** hv-mm: hv's frames and the reserved ranges never change after boot, and only root RAM is deposited
  or shared. hv-ept: the root's EPT is the identity over the runs it's given, and maps nothing else but the hidden
  functions' ECAM pages, read-only onto the page of all ones (T3), and hiding a frame unmaps only that frame.
  hv-partition: the ports for the root's EPT and identity domain, the root's memory as the model's, and WithdrawMemory
  and DepositMemory, which refine their transitions (#492, #493, #494). The refinement leaves the IOTLBs to the drain,
  and the dispatcher knows which frames are the root's RAM (#495, #497). hv-iommu's identity domain: DMA through the
  tables reaches exactly the identity of the mapped frames, never hv's (#374, #392, #397), and a request with a PASID,
  which legacy mode blocks, reaches nothing (VT-d Table 30's RTA.2, `vtd::proofs::lemma_pasid_blocked`, #2395), and
  hiding a frame takes it out of the domain (#399, #409). The units, the tables, and the domain tied into hv-iommu's
  `Iommu`, with the drain after a hide (#415), and the checks on the DMAR's units before hv takes any of them over,
  verified to accept exactly the valid lists (#422), vtd-iommu. The DMAR's windows decoded into frames (#1105), and the
  boot table built from the DMAR's records in verified code, so that the glue only copies their fields, refusing an RMRR
  that shares a frame with a remapping unit's registers (#1106), frame-ownership. VT-d's bring-up at boot in verified
  code, vtd-iommu: the root's identity domain maps every frame that hv doesn't keep below the bound that hv's boot gives
  it, and none past it, the lowest of the frame table's limit, the addresses that both the units and the domain's tables
  translate, and the end of the memory that the platform describes: the first 4 GiB, the memory map's RAM and hv
  regions, and the RMRRs (#450, #1234), which hv-mm computes in verified code, as it does the deposit pool's size
  (`FrameTable::domain_bound`, `frames::pool_size`, #1367, frame-ownership). `boot::start` takes every unit over with
  it, each of which fits (#451). hv gives a unit no root table, queue, or status word at or above the host address
  width, whose bits there a unit ignores, so the unit uses hv's pages and no others (#515), and the takeover
  turns off the protected memory regions that firmware may have left on, once translation is on (#424, #3035). hv's
  boot glue, which is trusted, brings VT-d up with them, over hv's frame table (#544). The boot table built from the
  platform's description: the memory map's kinds, hv's ranges from the validated layout, the physical-address limit from
  CPUID, and the DMAR's records (#1142), with hv's ranges and the units' registers proved hv's, but for the page of all
  ones (T3), which is reserved, as the RMRRs are, and the root's frames RAM in the map (#1143), and hv's boot glue
  builds its frame table with it (#1235), frame-ownership. Trusted glue takes the root EPT's runs from the frame table
  at boot (#607), and wraps the root's EPT as the partition table's `RootEpt` port (`RootSpace`), which the hookup
  (#749) hands to `Partitions::new`, over a frame table whose physical-address limit boot caps at the width of the
  root's EPT (#680), or under SVM of its NPT (#2953), root-vmx. A
  QEMU scenario aims QEMU's edu device's DMA at a page that the root deposited into hv's pool, and checks that VT-d
  blocks the read and the write, that hv logs both faults, and that the page takes DMA again once the root withdraws it
  (`root-dma-isolation`, #863), root-linux-boot. hv-iommu takes the DMAR in verified code, which copies the units, their
  registers, and the RMRRs out of the DMAR that hv-acpi's parser accepted, so hv's glue only logs its refusal
  (`dmar::take`, #1448), and which the bare-metal replay runs too. The units and the RMRRs that it returns are proved to
  be all of the table's (#3023), and the units valid, at most 1024, and on the entry identity map; and `boot::start`'s
  checks of the units
  before the takeover run over their decoded capabilities, for the replay to run (#1474), vtd-iommu. On AMD's platforms,
  the identity domain, generic over the IOMMU's table format (#1833), has an AMD-Vi instance that leaves out hv's
  frames, the page of all ones, and the HyperTransport range (#1834, #1838); hv-iommu takes the IOMMUs from the IVRS
  that hv-acpi's verified parser accepted (`ivrs::take`, #1848), with a like proof, for at most 512 IOMMUs, and brings
  them up over that domain (`platform::start`,
  #1861, #1870), and the root runs over it in production since A8d (#2037), vtd-iommu
  ([across the theorems](#across-the-theorems)). Both bring-ups take the frame table, leave out exactly its frames of
  hv's below the bound, and keep that bound for the root's domain, in verified code (`boot::hv_runs`, #2336). At every
  boundary of a VM instruction, in hv-intrinsics' model of the hardware, no guest's tables, as the hardware walks them,
  reach a frame that hv keeps for itself, by hv's ghost labels (`Labels::frames`), and hv keeps for itself the frames of
  its guests' tables and filters, its VMCBs, and the regions that the hardware owns, which no guest writes then
  (`State::t2`, with [T1](#t1-and-t10-children-and-their-memory)).
- **Not proved.**
  - On AMD's platforms, that each device's entry has the SysMgt that the IVRS gives it, which decides what the IOMMU
    does with the device's system management messages. Only the bound is proved, 0 to 3 (hv-iommu `amdvi::sysmgt::of`),
    and none of these values lets a device reach memory but through the domain. Unit tests and the `amdvi-ivrs` fuzz
    target check the rest.
  - That VT-d's `boot::start` checks every unit before it takes the first, which review and tests cover. If it went
    wrong, hv would stop.
  - That a unit's protected memory regions turn off as the manual says, which hv-iommu's model assumes (`regs::spec`).
    QEMU's unit has none, so no run has shown it. A region left on would only block DMA.
  - **That no processor runs but those that the MADT marks as enabled (#3146).** hv starts the root only once each of
    these runs hv, and sends any others an INIT alone (above). If the firmware started one without marking it, it then
    waits for a start-up IPI, which a device of the root's may send, or, with its local APIC off, is still in the
    firmware's loop. Either way, the root could have it run its own code outside hv. The model and these proofs know
    only the CPUs on hv's list.
- **Trusted.** That the root runs on its own EPT or NPT, by its run loop ([T4](#t4-unmap-and-tlb-safety)). hv-iommu's
  mapped frames are tied to the model's frame states by hv's root-domain adapters, which are trusted wiring: VT-d's, on
  main since #678 (hypercall-core), and AMD-Vi's, since A8d (#2037). The boot inputs come from trusted wiring (hv-early,
  vtd-iommu), which now only reads the raw fields: the memory map's descriptors in BootInfo, of which hv-mm leaves out
  what reaches past the frame table's end and holds no memory (`platform::needed`, #2972), the DMAR's bytes, which
  hv-acpi parses and hv-iommu takes (#1448), the IVRS's on AMD's platforms, which hv-acpi parses and hv-iommu takes too
  (`ivrs::take`), and CPUID 80000008H:EAX, capped at the width of the root's EPT (#680) or NPT (#2953) by the glue, plus
  the glue's call. hv's glue also hands over what `take` returned: it brings up every unit or IOMMU, and gives the frame
  table every RMRR or IVMD (docs/TRUSTED.md, "hv's VT-d bring-up", "hv's AMD-Vi bring-up", and "hv's frame-table glue").
  hv-hwspec's models of VT-d and AMD-Vi, hv-iommu's wrappers of the units' registers, and hv-boot's model of which units
  the processors have and where they are (`locks::units`), are trusted too. Every theorem takes it that no processor
  runs code but the model's CPUs, which are those on hv's list. hv checks that at boot for the processors that the MADT
  marks as enabled (`startup::check`, #3107), and takes the firmware's word that no other one can run code, now or later
  ([threat model](threat-model.md#assumptions)). hv checks the chipset's lock bits at boot, which keep the root from
  changing how memory decodes, and refuses a host bridge that its table doesn't list (T3). SMM is in no model. That no
  SMI handler reaches hv's memory for the root is what the firmware's WSMT promises, and hv's glue refuses to start
  where it doesn't, unless `unsafe_unlocked_platform` lets it. That a handler does nothing else for the root that hv
  keeps it from is assumed ([threat model](threat-model.md#assumptions)). A handler may also change any processor's
  registers. That none of them is one that hv goes on with rests on hv's glue, which makes the root's accesses to the
  SMI command port while every CPU's registers are in memory (docs/TRUSTED.md, "hv's holds for the SMI command port"),
  and on what the threat model assumes of the handlers there. T2 at the VM instructions rests on the machine's premises,
  as T1's does ([T1](#t1-and-t10-children-and-their-memory)).

## T3: root confinement

| What's proved | The statement |
|---|---|
| The root's address space is its EPT's, or its NPT's | hv-partition `Partitions::refines`; hv-spec `theorems::proofs::lemma_inv_t3` |
| The root policies decide as their specifications say | hv-partition `root::cpuid::view`, `root::msr::handle`, `root::io::handle`, `root::mtrr::Mtrrs`, `root::exits::decide`, and `root::cr` |
| The intercepts that the policies describe confine the root, on each backend, given that the FADT's PM1 control registers are the platform's only sleep registers, and stay where it has them (trusted, below), that the port policy has each of them and the FADT's SMI command port, and that it hides each IOMMU that is a PCI function | hv-partition `root::proofs::lemma_confines`, `lemma_policed`, `lemma_answers`, `lemma_config_hidden`; hv-spec `intercepts::spec::confines` |
| The PM1 control registers, the SMI command port, and S5's sleep types that hv takes are the ones that the FADT and its DSDT give, and hv refuses one that the port policy can't police. It takes each one that the FADT names, those that ACPI has an operating system ignore too: the ones on a hardware-reduced platform, and a PM1 register's older field, which has to name the newer one's register. A sleep control register that the FADT names is the first or second byte of PM1a's control register, whose sleep type for S5 is also its own, or hv refuses it. On a hardware-reduced platform, hv refuses any | hv-acpi `sleep::controls::find` |
| Each table that hv takes is the first with its signature that the firmware's root table lists, the XSDT where the RSDP gives one, and hv does without one only if the root table lists none. hv doesn't do without a MADT or a FADT, and the FADT, the DMAR, and the IVRS that it takes are the only ones that the root table lists, as is the MCFG beside an IVRS | hv-acpi `lookup::tables`, `root_view::find`, `root_view::single` |
| hv answers each MSR access of the root's that exits as that description says, given that the IA32_XSS states which hv's glue passes in are ones that the root's CPUID shows | hv-partition `root::proofs::lemma_handled` |
| A run keeps the intercepts, the filters, and the bits of CR0 and CR4 that hv owns, in hv's block | hv-virt `Processor::enter` (`guest::spec::ran`) |
| Under SVM, by hv-hwspec's model of what a VMCB's intercepts catch, the VMCB that an entry of a block has to have (`block::entry::spec::at_vmrun`, which each VMRUN requires, below) makes the guest exit by the block's intercepts and no other of hv-virt's, by those that every VMCB sets, by SMIs if it's a child and only then (#3123), at IRET where hv waits for the end of NMI blocking, and at each access to CR0 and CR4 that hv's ownership of their bits needs, so that no write of the guest's changes a bit that hv owns; during a step, by physical interrupts and every exception too | hv-svm `intercepts::proofs::exits::lemma_vmrun`, `lemma_owned_kept` |
| hv-svm's decoder finds an instruction exactly where the bytes start with one that hv-hwspec's model covers | hv-svm `decode::decode` |
| Under SVM, each VMRUN of a block, the root's or a child's, finds the VMCB that hv composed from that block, which passed the entry checks: the block's intercepts and nested root, hv's intercepts for its own bits of CR0 and CR4, and INVLPGB's where the CPU has it. It also names the maps of the block's own filter, since each entry is with a canonical block (below). And at each VMRUN of a `Processor::enter` whose guest runs, the block has the controls with which hv called it, but for the event that this VMRUN injects: the same intercepts, windows, filter, nested root, and TSC offset, and the same bits of CR0 and CR4 as hv's own, with hv's values | hv-svm `Block::run_raw`'s precondition (`block::run::spec::Prepared::of`, `block::entry::spec::at_vmrun`), `Block::is_canonical`; `Processor::enter` (`block::run::regs::ran_own`, in `processor::spec::ends`), by the processor's record of its runs (`Cpu::spec_runs`), which the trusted `Block::run_raw` keeps |
| Under VMX, each VM entry of a block, the root's or a child's, finds the VMCS that hv wrote from that block's own shadow, which passed the entry checks: the block's intercepts and nested root, and the masks and read shadows for hv's own bits of CR0 and CR4, with this CPU's host state and the controls with which the block enters on it. Where the block is in canonical form, it also names the bitmaps of the block's own filter | hv-vmx's `Processor::enter` (`processor::spec::entry_ran`, `readied`), by the processor's record of its runs (`run::Run`), which the trusted `RegFile::enter_checked` keeps; `Block::is_canonical` |
| Each exit leaves the root's VP as `root::spec::step` says | hv-vp `root::handle` |
| hv's dispatcher of the root's exits makes an MSR or port access only where the root's policies pass it, given that hv's glue hands it the root's own policies, and does no more than what it's handed: the access itself, or at the configuration ports what `root::io::config` says (trusted). The ICR's writes, which the policies give to hv's emulation, have a row of their own below | hv-vp `root::handle`, by what each operation of `root::Platform` requires; the compiler keeps the dispatcher to those (`forbid(unsafe_code)`) |
| The port policy passes no write that the description refuses: a sleep request but S5's, or the S4BIOS request at the SMI command port, given that the policy has each PM1 control register that hv takes from the FADT | hv-partition `root::proofs::lemma_refused` |
| The root's ICR sends no physical INIT, SIPI, or SMI, and its IPIs reach only the CPUs that it's given | hv-vp `icr::write`, `icr::proofs::lemma_kind`, `lemma_confined` |
| The root's MTRR writes change its tables' memory types, and AMD's TOP_MEM2 default is in them | hv-partition `Partitions::retype_root`; hv-ept `mtrr::run_at`, `mtrr_type_at` |
| In hv's block, the root's CR0.NW stays clear and CR0.NE hv's, as do CR4.CET where the root's CPUID view hides CET, and EFER.SVME under SVM | hv-partition `root::cr::proofs::lemma_cr0_nw`, `lemma_cr0_write_exits`, `root::exits::proofs::lemma_cr4_exits`; hv-svm `filter::spec::guarded`, `block::spec::canonical_save` |
| The locks' checks pass only where the host bridge's locks are closed, as hv read them, and SMRR covers TSEG | hv-boot `locks::check_known`, `check_closed`, `check_smrr` |
| The check of the features with which an Intel processor writes memory by itself passes only where Processor Trace, the hardware feedback interface, PEBS, and Remote Action Requests are off, as hv read their registers on that CPU (#3158) | hv-boot `locks::check_writers` |
| A hidden function's ECAM pages read as the page of all ones, in the root's tables | hv-ept `root::Root::new`; hv-partition `Partitions::new` (`ones_ok`) |
| hv finds every enabled region of a virtualized IOMMU on its capability list, or refuses the list, and what its glue then hands to the frame table is hv's | hv-iommu `amdvi::viommu::find`, `units`; hv-mm `FrameTable::from_platform` |
| By the VMCS that hv writes, every leaf of a guest's ENCLS exits, the root's or a child's, where the processor allows ENCLS exiting | hv-vmx `vmcs::proofs::lemma_encls`, `run::proofs::lemma_encls_exits` |
| By hv-hwspec's models of the processor's lookups, a guest's MSR and port accesses exit exactly where its block's filter says, under the controls with which hv enters a canonical block, given that physical memory holds the filter's bitmaps, or its permission maps (trusted, below); under SVM, IA32_EFER's accesses and IA32_DEBUGCTL's writes always exit, too | hv-vmx `processor::proofs::exits::lemma_filter_exits`; hv-svm `block::entry::proofs::exits::lemma_filter_exits` |
| Each entry is with a canonical block: hv-vp proves it of a child's, and the root's is, given that its run loop, trusted glue, takes it from `Block::new` and changes it only through the functions that keep it so: the setters, `load`, `enter`, and the handling of its exits and signals | each backend's `Block::new`; hv-virt `Processor::enter`'s contract, `Processor::load`, `ControlBlock`; hv-vp `root::handle`, `complete`, `raise_gp`, `raise_ud`, `hvctl::access`, `signal::apply`, `latch::park`; for a child, `record::spec::settled` |
| Under every filter that hv gives a child, each access to a port exits, whatever the port and the access's size, and every child's control block has such a filter. With the rows above on the processor's lookups and on canonical blocks, no child reaches a port of the machine's by itself, neither a device's nor a sleep register. hv hands each of these accesses to the child's VMM | hv-vp `switch::proofs::lemma_ports_exit`; `record::spec::child_exits`, in `Record::wf`; hv-virt `exit::route` |
| Under VMX, by hv-hwspec's model, a guest exits at physical interrupts, NMIs, exceptions, HLT, MWAIT, MONITOR, PAUSE, WBINVD, RDPMC and CR8's accesses exactly where its block's intercepts say, and once it can take an interrupt or an NMI exactly where its block asks for that window, under the controls and exception fields with which hv enters a canonical block, with posted interrupts off, on a processor that allows these intercepts, and at none of the other instructions that have an exiting control, but ENCLS. A physical interrupt that makes it exit stays pending | hv-vmx `processor::proofs::exits::lemma_intercepts_exit`, `lemma_no_other_exits`; `Processor::lemma_apic_unvirtualized` |
| What a guest writes lands only where its translations let it, over a trace of the CPUs' writes | hv-partition `partition::o1::writes`, `lemma_cpus_wrote` |
| The root's view of the ACPI tables is the one that hv-acpi's specification gives | hv-acpi `root_view::build` (`is_view`) |
| At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, the tables of each of hv's guests that isn't a child, the root partition's among them, as the hardware walks them, reach only frames that hv keeps for the root partition or shares with a child, and every guest's writes of the x2APIC ICR exit ([T5](#t5-interrupt-isolation)), given the premises that T1's row names | hv-intrinsics `hardware::State::t3`, in `State::inv` ([T1](#t1-and-t10-children-and-their-memory)) |

- **On main.** The root EPT, as in T2, whose view hv-partition's root ports make the model's root address space (#492,
  #493). hv-partition's root policies: the CPUID view, the default-deny MSR table, I/O, control registers, MTRR
  virtualization, and the exit decisions, with the verified retype that the root's MTRR writes go through (#558), which
  the run loop's MTRR arm, trusted glue, calls for each of them, under the partition table's lock (#758, root-vmx), and
  hv-partition's decision, with its words, when hv refuses to start over the bootstrap processor's MTRRs
  (`mtrr::Refusal`, #1455, frame-ownership). A test pins that the CPUID view, and the capability MSRs that hv answers,
  show Intel's features and performance counters exactly where the MSR table serves them (#2893, baremetal-laptop).
  hv-virt's controls for those policies, which a run keeps: intercept filters, CR0 and CR4 ownership, and the
  instructions that guests execute natively (#233); hv-vmx's encoding of the filters as VMX bitmaps (#342), proved
  against hv-hwspec's model (#3064); and hv-vp's root exit dispatcher: what the root's VP sees of each exit (#506), and
  that hv's dispatcher makes an MSR or port access for it only as the policies answer (#3022). hv-acpi's root ACPI view,
  proved against its own byte-level specification, and hv's boot lookup of the firmware's tables, with its refusal
  lines, in verified hv-acpi (`lookup::tables`, #1419, acpi-root-view), whose searches are proved exact
  (`root_view::find`), and so is what it returns of them (#3023). The intercepts' share of T3 in the model (#1074,
  acpi-root-view): hv-spec's platform records the root's intercepts, and the invariant and T3 require that they confine
  the root: default-deny MSRs; no write that reaches the APIC base, VMX and SMX, microcode loads, the MSRs that point
  the processor at memory outside the EPT (debug store, PEBS, Processor Trace, hardware feedback), or the range and
  memory-encryption registers (SMRRs, PRMRRs, TME); the MTRRs shadowed, so that the root's writes change its EPT's
  memory types instead; no branch-trace store or Processor Trace state; IA32_MISC_ENABLE's bits 18, 22, and 34 kept;
  CR4.VMXE, SMXE and UINTR owned; CR0.NW kept clear on the processor (#1287, spec-model, over #1277's ownership of it,
  root-vmx); VMX instructions and GETSEC refused, and ENCLS too where the processor allows ENCLS exiting, which hv-vmx's
  VMCSs then set, a child's too (#3194), with an all-ones ENCLS-exiting bitmap, proved to make every leaf exit
  (`vmcs::proofs::lemma_encls`, `run::proofs::lemma_encls_exits`), while hv decides its exit as the VMX instructions'
  (#2400); INVD as WBINVD; the ICR emulated; sleep policed; and, where hv hides PCI functions, the configuration ports
  policed, with every IOMMU that is a PCI function among the hidden ones (#1740, acpi-root-view, with spec-model's
  conjunct), whose accesses hv's glue, which is trusted, completes under one lock with CONFIG_ADDRESS as hv holds it,
  through the root's dispatcher (#1748, acpi-root-view; #1756, root-vmx), and boot fills the hidden functions from the
  IVRS (A8d, #2037), whose hiding amdvi-boot checks at run time (#2123). The statement is per backend (#1451,
  spec-model, provisionally approved on 2026-12-04): under VMX as above, and under SVM with EFER.SVME and CR4.CET kept
  hv's (CR4.CET's since #1643, acpi-root-view, with spec-model's conjunct) and the SVM instructions and INVLPGB refused
  in place of VMX's and SMX's, while the sealed MSRs include AMD's that place SMRAM, decide what is DRAM or MMIO, belong
  to SVM, SEV, or SNP, load microcode, or override what CPUID reports (all four of those since #2810), and the root
  changes no bit that hv pins in IA32_MISC_ENABLE, HWCR, or AMD's speculation controls. hv-svm keeps EFER.SVME hv's: the
  MSRPM intercepts every access to IA32_EFER whatever the policy says (`filter::spec::guarded`), and hv-svm completes
  those that the policy lets run natively against the guest's own EFER, whose SVME is clear while the VMCB's stays set,
  faulting where hv-hwspec's `svm::efer` model says (`exits::msr::complete`, whose contract `exits::insn::complete`
  passes on, #3057, and `Block::route` keeps whether the access faults, #3027; #1592, #1619), so the root sees its own
  bit. root-smoke's guest checks that under SVM, with the SVM instructions and INVLPGB raising #UD (#1621,
  acpi-root-view). The root's NPT takes AMD's TOP_MEM2 write-back default into the types of the root's memory
  (hv-hwspec's SVM-only `svm::mtrr`, #1540, in hv-ept's MTRR map, #1543, from SYSCFG and TOP_MEM2 as boot reads them,
  #1876), and hv's glue, which is trusted here, refuses to start only where firmware asks for that default in a way that
  hv-ept's map can't type: with TOP_MEM2 disabled, which leaves the memory's type undefined, or unreadable
  (`npt::tom2_undefined`), root-vmx. hv-partition's root policies described in those terms, with proofs that the
  description meets them and that the MSR and port policies answer as each handling says (#1104), acpi-root-view. That
  proof takes the FADT's PM1 registers for the platform's only sleep registers (`pm1_only`), and that the policy has
  each of them (`polices`, #3023). hv refuses to start where the FADT names a sleep register that is neither a PM1
  control register in I/O space nor the first or second byte of PM1a's, where the policy polices it too (#608, #3046);
  that the platform has no other one is trusted (below). It polices firmware's S4BIOS request at the FADT's SMI command
  port, if it names one (#1269), acpi-root-view. hv-acpi decides in verified code which sleep registers and SMI command
  ports boot refuses, and finds the DSDT's `\_S5_`, with a contract that states what `lemma_confines` takes of the
  platform, so that the glue only copies its result (`sleep::controls::find`, #1373, #3023), acpi-root-view. The
  intercept filter, with boot's refusal of the sleep registers and SMI command ports that hv doesn't police: a sleep
  control register that isn't one of those two bytes, or any on a hardware-reduced platform, a PM1 control register
  outside I/O space or past its first port's bit 0, or a PM1_CNT_LEN below 2 (#608), and a PM1 control register or an
  SMI command port at an I/O address past FFFFh (#1268), root-vmx; the verified port policy also polices the S4BIOS
  request at the SMI command port (`io::Config.smi`, #608). One root VMCS per root CPU that runs guests, which trusted
  glue builds with the root's EPT and filter (#610), root-vmx. hv-vp's ICR emulation sends no physical INIT or SIPI,
  which it delivers as signals to root vCPUs instead, and its IPIs reach only CPUs that run root vCPUs (`ipi_confined`,
  #1135), acpi-root-view, since the ICR's table of root CPUs (`sipi::root_cpus`, trusted glue) holds only the CPUs with
  the root role that run guests (`Role::Root` and the backend's `runs_guests`), which are those that run root vCPUs
  (#610). hv-partition's port policy hides hv's serial console's UART on whichever COM port hv.toml picks, not only COM1
  (`io::Config.console`, #1266, owner-confirmed), root-vmx. hv owns the root's CR0.NW: a MOV to CR0 that changes it
  exits, the root reads back its own, and the CR0 that hv puts into its block never has it (`lemma_cr0_nw`, #1277),
  root-vmx, which T3's intercepts now state (`cr0_clear`, #1287, spec-model), and hv's boot glue, which is trusted,
  clears CR0.CD and NW before the APs copy its CR0 (#1289), root-vmx. hv owns the root's CR0.NE on both backends, with a
  read shadow that keeps it set, so a MOV to CR0 that clears it exits and raises #GP, and owns CR4.CET where the root's
  CPUID view hides CET, as under SVM in v0, so a write that sets it exits and raises #GP too (`cr4_mask`, #1631),
  root-vmx. The VT-d side, as in T2 (#544), vtd-iommu. The lock bits' boot check, which the invariant's `locked` needs,
  so that the root can't change how memory decodes or bypass the IOMMUs: once BootInfo is validated and the boot pool is
  up, before ACPI, the frame table, VT-d, and the APs, hv's glue reads the host bridge's locks (trusted), and hv refuses
  to start while one is open or while it doesn't know the host bridge (#1257), over hv-boot's verified check of their
  values (#1254), and a lock MSR that the processor lacks counts as open (#1262), vtd-iommu, with hv-boot's verified
  checks deciding each refusal, and its words, which the bare-metal replay prints too (`check_known`, `check_closed`,
  `check_smrr`, #1401, vtd-iommu). hv-boot's table of the host bridges that hv accepts (`locks::table`, `known`, #1264,
  vtd-iommu), a hardware model that the owner approved on 2026-12-04, lists 21 host bridges: the 11th generation's UP3,
  UP4, and H35 lines, the 12th generation's S and H lines, and the 13th and 14th generations' S lines, all with
  IA_UNTRUSTED. It requires 12 locks on each: MSR_BIOS_DONE's IA_UNTRUSTED and package bits, which make the host
  bridge's memory-map registers read-only outside SMM, and also MCHBAR, PCIEXBAR, and the VT-d windows, which have no
  lock bit; SMRR valid; and the lock bits of GGC, PAVPC, DPR, PAM0, TOM, TOUUD, BDSM, BGSM, TSEGMB, and TOLUD. SMRR must
  also cover TSEG, from TSEGMB's base to BGSM's, through hv-boot's verified `smrr_range` and `smrr_covers`, and each
  AP's SMRR must match the bootstrap processor's, or the AP stays offline and hv refuses to start (#1265, vtd-iommu;
  trusted glue). The owner reads the datasheets' "OS" column as outside SMM once IA_UNTRUSTED is set. On a listed host
  bridge, `locked` is checked; any other one hv refuses without the development-only override
  (`unsafe_unlocked_platform`), under which each refusal becomes a warning. Under the override, which every QEMU
  scenario sets but `platform-locks`, which leaves it unset to check the refusal, the lock bits are an assumption about
  the platform. At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, the tables of each guest
  that isn't a child, as the hardware walks them, reach only frames that hv keeps for the root partition or shares with
  a child (`State::t3`, with [T1](#t1-and-t10-children-and-their-memory)), and every guest's writes of the x2APIC ICR
  exit ([T5](#t5-interrupt-isolation)).
- **Not proved.**
  - That hv does make the access that the policies pass, and the root's own rather than another one that they pass, is
    code, too, which unit tests and the `root-exits` fuzz target cover, and so is that hv executes WBINVD for the
    root's INVD: a precondition can't say that a call happens. A mistake there would give the root nothing that it
    can't do itself, and without the WBINVD, the INVD would do nothing.
- **Trusted.** hv's glue for the root: its run loop, which builds the root's control blocks, gives the dispatcher the
  root's policies, changes the blocks only through functions that keep them canonical (above), and sends the root's MTRR
  writes to the retype; the accesses that the dispatcher hands over; the reads of the host bridge's locks, of each AP's
  SMRR, and of SYSCFG and TOP_MEM2; the configuration ports; the ICR's table of root CPUs; the root EPT's runs at boot
  (#607), and the adapter from hv-partition's root port to hv-ept (#680); and the port policy, into which it copies what
  `sleep::controls::find` returns. That physical memory holds the filters' bitmaps and permission maps, the children's
  too, as hv filled them once at boot. The models: hv-hwspec's, and hv-boot's table of the host bridges. And that the
  platform has no other way to sleep than PM1's control registers and the S4BIOS request at the SMI command port, and
  that their ports are where the FADT has them, and nowhere else: at other ports, hv would pass the root's sleep
  requests, and the platform would wake up without hv. That no software moves them is what the firmware's WSMT promises,
  and hv's glue refuses to start where it doesn't, unless `unsafe_unlocked_platform` lets it. hv doesn't check that they
  have no second place when it starts ([threat model](threat-model.md#assumptions), #3085). T3 at the VM instructions
  rests on the machine's premises, as T1's does ([T1](#t1-and-t10-children-and-their-memory)).
- **Open.**
  - v0's bare metal supports only the families with IA_UNTRUSTED (owner, 2026-12-04): no 6th to 10th generation, so
    the root policy that would deny the root's writes to their VT-d windows, MCHBAR, and PCIEXBAR isn't needed. The
    test machine isn't named yet (#2053); the plan for it tests the lock bits there
    ([validation on hardware](#across-the-theorems)).
  - The hardware's side of T3's statement over translations: every write that the processor makes for a guest, its
    walks' A/D updates included, lands only on a frame that the guest's translations let it write. hv-hwspec states it
    for EPT (`guest_writes`, #1472) and for NPT (#1441, with its walks' writes in #1454, and the nested walks over hv's
    NPTs writing nothing in #1427), all on main under the orchestrator's provisional approval, pending the owner's
    review (see the hardware models under the assumptions). The cache model names each backend's relation for one such
    write (`writes`, with `lemma_writes`) and shows that what a guest may write doesn't depend on memory outside hv's
    tables (`lemma_may_write_kept`). So hv-partition derives `guests_wrote`, over the cache model's `may_write`, from a
    trace of the CPUs' write steps, each judged at the memory of its time (`cpus_wrote`, `lemma_cpus_wrote`, #2384), and
    `lemma_system_writes` takes a trace of memory's changes (`memory_steps`): hardware's writes, and any that miss every
    table of the EPTs, the NPTs and the IOMMUs. So the models are what's left to trust, with the trusted row that says
    that memory changes in no other way (hv's run loop through a hold, its clause (5), #3153). Walks that resume below
    cached entries are `svm::tlb`'s: a cached guest entry is a `LinearCached` mapping, which `svm_may_access` gates
    (#1454's scope), and the nested walks' writes, resumed ones included, are #1826's (`npt_walk_may_write`), on main
    too. On VMX, `guest_writes` holds while Intel PT doesn't trace, neither BTS nor PEBS runs, and the hardware feedback
    interface and Remote Action Requests are off. hv starts only where firmware left PT, PEBS, the interface, and those
    requests off on every CPU (`locks::check_writers`, #3158), unless the development-only `unsafe_unlocked_platform`
    lets it, and it turns BTS off itself. It keeps all of them from guests: the root's MSRs for them are sealed (above),
    and its IA32_XSS keeps PT's state clear; a child never sees PT, reaches natively only the MSRs on T6's list of those
    that a world switch has to switch, and keeps its IA32_DEBUGCTL at 0 (T6).
  - Under SVM, a run on AMD's hardware. What T3's SVM side asks of hv is on main (above): EFER.SVME kept hv's, which
    svm-root-smoke checks under TCG in CI and under nested SVM in the KVM lane, and the root's memory types under
    AMD's TOP_MEM2 default, whose override never applies under QEMU or WHPX. Both wait for a run on an AMD machine,
    with the checks that only bare-metal AMD can make (#2073).
  - On AMD's platforms, the IOMMUs' own PCI functions. T3's statement requires that hv hide them, and hv-partition's
    decision for the configuration ports, the root's dispatcher's path to it, and hv's glue for them are on main
    (above). Their ECAM pages map, in the root's space, to one read-only page of all ones, a frame of hv's boot
    memory that the frame table reserves (#1727): the model's root space has it (#1798, spec-model), hv-ept's root
    tables keep read-only aliases and look them up (#1768, #1769, #1778, #1823), hv-mm's frame table reserves the
    frame (#1758, #1797, frame-ownership), and the root's QueryGpa reads the root's EPT (#1831), root-vmx. Boot fills
    the hidden functions and the pages from the IVRS, and `Partitions::new` checks the frame and the pages at run time
    (A8d, #2037). amdvi-boot checks at run time that the root finds no function at an IOMMU's DeviceID through the
    ports, reads all ones at its ECAM page, and faults on a write there (#2123). Under QEMU, the root could still
    move ECAM off that page through q35's PCIEXBAR, which the ports reach and nothing locks: hv accepts that only
    under the development-only `unsafe_unlocked_platform` override, which the QEMU scenarios that run a root set.
    The virtualized IOMMU's two MMIO regions, where firmware enabled them, are hv's frames, as the register windows
    are, so neither the root's tables nor the identity domain map them: hv-iommu's verified `viommu` walks the
    function's capability list, proved to take every one of the IOMMU's vendor-specific blocks on it or refuse the
    list, and gives the frame table the enabled regions, and the bring-up refuses an IOMMU that reports the vIOMMU
    without such a block (#2125). The glue's reads of the configuration ports, which the proof takes to see one
    configuration space, and hv's readings of where the Enable bits lie and of what a clear one means are trusted
    (TRUSTED.md's AMD-Vi bring-up and hold rows). What stays open is a run on an AMD machine
    ([validation on hardware](#across-the-theorems)). amdvi-boot also checks at run time that hv drops the root's
    configuration writes to an IOMMU's function, which the verified port policy proves (`lemma_config_hidden`): hv
    reads the function's command register back itself after the root wrote it another value through the ports, and
    finds its old value (#2138).
  - ENCLS, the root's and a child's, on a processor that offers ENCLS exiting and has SGX1, where every leaf should
    exit to hv and raise #UD: a physical check, deferred to v2 (#2111). The nested setups that hv's tests use give hv
    no ENCLS exit to see: KVM reflects none to a guest without SGX, and raises #UD itself.
  - The ACPI view doesn't enforce T3. The firmware ranges are the frame table's reserved frames, taken from the
    DMAR and the memory map (#544, vtd-iommu), and the view's copying is proved relative to a trusted memory
    accessor. hv refuses to boot on an invalid firmware table (owner decision, ACPI strict).

## T4: unmap and TLB safety

Some premises of these rows have nothing yet that discharges them. The rows on what the CPUs hold and cache take each
CPU to be inside the partition that it runs (trusted, below). The rows on O1, on a hold, and on `system_ok` take a fill
to read hv's tables as hv wrote them (H1), and so for the IOMMUs. The rows on a hold take its two timeline premises, and
the traces that trusted rows vouch for (below). And the row on `system_ok` takes two of its own: that no CPU caches
anything at the start, which under VMX an INVEPT of all contexts makes so (the last row), and at a hold's end, how each
CPU inside the partition that hv-spec has it run got there. And it takes the trace of memory's changes while no CPU
holds the lock, over each stretch in which only memory changes: fills and the run loop's steps are steps of their own.
For both, a trusted row vouches (hv's run loop through a hold, below).

| What's proved | The statement |
|---|---|
| An unmap, a protect, and a deposit return only once every CPU's word shows the new generation or another partition, a deposit also once every IOMMU has completed the drain, and DeletePartition only once every CPU has left the child and purged its TLB | hv-partition `Partitions::end_reps`, `delete_partition` (`refines`, with its `quiet`); hv-shootdown `partition`'s `wait`, `retire`; hv-iommu `Iommu::drain`, `AmdVi::drain` |
| The shootdown protocol refines the model's CPU caches, and every pair in a CPU's TLB is at its last flush (O2) | hv-shootdown `protocol::ShootdownProtocol`; `refinement::proofs::lemma_inv_tlbs`, `lemma_caches` |
| A CPU shows a generation only after its processor's port dropped what it cached under the partition's root | hv-shootdown `cpu::Dispatcher::refresh`, `adopt`, `covers` |
| A table that an unmap drops stays in quarantine until its flush, and the pool takes only frames that no CPU and no IOMMU can still reach | hv-partition `partition::spec::caches_safe`, `pool_hidden`; `partition::o1::release::lemma_release_ok`, `lemma_pool_side`, `lemma_covered` |
| The caches that the CPUs hold meet the model's cache invariant, and T4 next to T7 | hv-partition `Partitions::lemma_t4`, `lemma_t4_o1`; hv-hypercall `handler::Model::lemma_t4` |
| Fills, evictions, and hv's changes to a table keep what a CPU caches of it within the cache model's bounds (O1), for EPT and NPT | hv-paging `cache::CacheModel`, `cache::trace::lemma_trace`; hv-svm `asid::cache::NptCache`; hv-partition `partition::o1::caches::lemma_o1_reads` |
| Guests' and devices' writes miss hv's tables, over a trace of them, and any write that misses them all, whoever makes it, keeps `system_ok` | hv-partition `lemma_cpus_wrote`, `lemma_device_write`, `lemma_devices_writes`, `lemma_missed_writes`, `lemma_system_writes` |
| Fills, evictions, hides, and reveals keep what an IOMMU caches, and so where its DMA reaches, within the domain and the frames hidden since the last drain | hv-iommu `cache::cache_ok`, `amdvi::cache::cache_ok`, `lemma_dma_reach`, `lemma_cache_kept` |
| Every call of the table keeps what a hold keeps | hv-partition `partition::o1::call::kept`, `lemma_settled_kept` |
| At a hold's end, each CPU's and each IOMMU's caches are within these bounds again, from its trace through the hold | hv-partition `partition::o1::hold`: `lemma_hold_tags`, `lemma_hold_pair`, `lemma_hold_cpus`, `lemma_unit_hold`, `lemma_units_hold`, `lemma_memory_hold` |
| The IOMMUs' DMA in flight reaches none of the pool's frames after the drain | hv-partition `Partitions::lemma_pending_write`, with `lemma_pending_hold` and `lemma_complete` |
| `system_ok`, the machine's invariant between calls, holds at the run loop's start, and each step of the hardware and of the run loop, and each hold, keeps it | hv-partition `partition::o1::system::lemma_system_start`, `lemma_system_boot`, `lemma_system_fill`; `partition::o1::steps::lemma_system_publish`, `lemma_system_enter`, `lemma_system_unlocked`; `partition::o1::hold::system::lemma_system_hold`, `lemma_running_hold` |
| The table's own view, in which no child's VP runs, and the machine's state agree in all that the table's lock guards, whatever VPs the other CPUs enter, run and park: every step that doesn't need the lock keeps that, and so do the steps of the lock's holder, taken from both, given its call's contract: a VMCALL's, from a CPU that runs the root at CPL 0, the root's MTRR write's, and a child's write of its pages' MSRs. hv-spec allows the machine each VMCALL that needs the lock, with the outcome that T7 has, given for a DeleteVp and a SetVpState that the VP whose slot the call holds is idle there | hv-spec `system::lock::proofs::lemma_step_alike`, `lemma_runs_alike`; hv-hypercall `vmcall::proofs::lock::lemma_alike`; hv-partition `partition::proofs::lemma_retyped_alike`, `lemma_page_write_alike` |
| A whole hold of the table's lock keeps `system_ok`, while the other CPUs enter children, run them, and park them. Its premises are the row above's for the holder's step, that what else happens meanwhile leaves what the lock guards as it is and keeps hv-spec's invariant, as the steps that don't need the lock do, how each CPU inside the partition that hv-spec has it run got there (it stayed, or entered it), and what `lemma_system_hold` takes: the call's contract, the protocol's state, the EPT pointers, and each CPU's and each IOMMU's trace. The next VMCALL starts from the view that the hold left, with its root VP as the machine has it. While no CPU holds the lock, a step that changes hv-spec's state alone keeps `system_ok`, too, if it leaves what the lock guards as it is and keeps hv-spec's invariant. What changes memory, a cache, or the protocol's state then is a step of its own (the rows above). If hv-spec's step switches a CPU, as DispatchVp's step and the exit that ends its dispatch do, the protocol mustn't have the CPU inside the partition that it switches to | hv-partition `Partitions::lemma_runs_alike`, `lemma_next_call`, `lemma_system_call`, `lemma_system_unlocked` |
| From boot's takeover to the run loop's start, the IOMMUs' caches come within these bounds | hv-partition `partition::o1::takeover::lemma_units_start`, `lemma_memory_start` |
| SVM's ASID pool gives a VMRUN an ASID and a flush under which no stale translation is used | hv-svm `asid::Pool`, `asid::proofs` |
| Each entry of a partition, the root's or a child's, uses up a check, the latest of the CPU that enters, that what it caches under the block's nested root is current, given that hv's trusted glue gives the check's token only where the check passed, or before the protocol starts, that it makes one slot for each CPU, which each of the CPU's checks borrows until its entry, and that the root's loop, which is glue too, hands `enter` the token of a check of its block's root. Each VMLAUNCH, VMRESUME, and VMRUN uses up one of its own, those that a run makes again by itself included, and runs on the nested root that the check was of | hv-virt `Processor::enter`, `flush::{Refreshed, CheckSlot, Loan}`; hv-vp `child::Host::refresh`; hv-vmx `run::Prepared::ok`, which `run::soft::RegFile::enter_checked` requires; hv-svm `processor::Reentry::reenter`, and `Block::run_raw`'s precondition |
| At each entry of a child's VP, the block's nested root is the root of the VP's own child's tables, and the child has that VP: CreateVp takes a token of that root for this VP from the child's address space, the VP's record keeps it until DeleteVp gives it back, as a CreateVp that fails does at once, and the CPU's check before the entry asks for it, with the partition that the dispatch runs a VP of; given that only CreateVp takes one, and just one for each VP, from the address space that the partition table keeps for the child, as its code does, and that the child keeps its root table while it has a VP, as each call's contract (`kept`) and `Vps::close` say, piece by piece | hv-partition `ports::NestedRoot`, `Vps::create`, `Vps::delete`; hv-vp `Record::rooted`, `Record::parked_under`, `child::Host::refresh` |
| Under SVM, each VMRUN has an ASID that the CPU's pool gave for the VMCB's nested root, and the pool's TLB_CONTROL, as the pool stands then, by a permit of its own that `Cpu::hold_events` (CLGI), `Cpu::take_flush_request`, and `Cpu::assign` filled in, in this order. And `Cpu::exited` tells the pool of a flush of every ASID only by the record of a VMRUN that ran with TLB_CONTROL 1 and passed VMRUN's checks | hv-svm `Block::run_raw`'s precondition (`block::run::spec::Prepared::of`), `cpu::Permit`; `Cpu::exited`, `cpu::Vmrun` |
| Under SVM, where hv's record of a processor's tags drops one, the pool has retired the ASIDs that stand for it, and where the record drops them all, or starts empty, the next VMRUN flushes every ASID | hv-svm `Runner::retire`, `Runner::new`, and `Processor::flush` for `Runner` (`asid::Pool::flushed`) |
| In hv's record of the tags, a VP enters with its tag dropped wherever the flush rule finds it stale, by the mark that the dispatch took, by the record that it found, and by the VP that ran on the CPU last, and after a latched INIT | hv-vp `dispatch::flush_stale`, `Binding::stale`, and `dispatch::run_held`'s preconditions and assertions; the setters `vps::regs::set`, `activate`, `vps::xsave::set_state` |
| Each VP keeps its own VPID for its life, and no two VP indices of a partition share one, under VMX | hv-vp `vps::regs::build`, `tags::proofs::lemma_own_apart`, `lemma_child_apart`, `Record::parked_under` |
| Under VMX, hv's record of the EPT roots and VPIDs under which a processor may cache translations starts empty only with an INVEPT of all contexts that succeeded, before the processor's first entry, and drops a tag only with an INVEPT or INVVPID for it that succeeded. By hv-hwspec's model of the two, what the processor caches then stays under the record's tags, given that a partition's tag is an EPT root's address | hv-vmx `cpu::cached`: `drop_all`, `flush`, `executed`, `proofs::lemma_drop_all_within`, `lemma_flush_within`; `cpu::enter`, `Processor::flush` |
| At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, each guest that a processor runs reaches, through what the processor caches for it as well as through its tables, only frames that it may reach (`Labels::allowed`): a child, those that hv shares with it, and another guest, those that hv doesn't keep for itself, given the premises that T1's row names, hv-svm's ASIDs among them (`Hardware::stands`) | hv-intrinsics `hardware::State::t4`, `State::cached_ok`, in `State::inv` ([T1](#t1-and-t10-children-and-their-memory)) |

- **On main.** hv-shootdown's protocol (generations, lazy flushes, acknowledged NMI kicks, and retirement before an
  identifier's reuse) refines the model's CPU caches. A CPU's generation covers what it may read from an EPT's
  memories, older generations included. The assembly lemma (#862) gives the model's cache invariant, and puts what
  the CPUs really cache within it, when no unmap or retirement is in progress, the model's CPUs, generations, and
  address spaces agree with the protocol's, every IOTLB entry is current, and coverage and reads hold. hv-paging's
  edits go through memories that translate each address as before or after them. hv-smp proves the mailbox's
  handoff (an acknowledgment shows only that the target took a request) and the ticket lock's mutual exclusion;
  its NMI kicks are meant to bound how long a shootdown waits, which isn't proved. T4 doesn't rest on them. hv-virt:
  flushing a partition's tag is the model's flush, and its control-block and processor traits keep an exact record of
  the tags (#194; below). Each CPU's dispatcher flushes a partition under the nested root that it enters the partition
  with, which under VMX is INVEPT of that root's context alone, by trusted glue, and the flush drops every translation
  that the processor caches of the partition, as the dispatcher's flush step requires (`Dispatcher::covers`,
  `Dispatcher::flush`); hv-vp's child run proves that this root is its VP's block's (`Host::refresh`, #2375,
  perf-hardening), and its own child's (above). What isn't proved of the entries is below.
  hv-partition takes the generations from the protocol (#496). hv-paging says what each change to a
  page table keeps for hardware that walks it (#887, #889, #902), relates hardware's walks to any memory of hv's EPT
  tables, and says what a processor may cache of an EPT while hv changes it, which fills and hv's changes keep
  (#908, #909, #913, #914): O1's table side. hv-ept says what the root EPT's memories translate, frame by frame
  (#859), and its address-space calls carry hv-paging's guarantee: every call that changes a child's EPT or the
  root's keeps each walk's tables, or drops an empty one (#928), and a table that an unmap drops stays out of the
  EPT's later memories, reading as not present, until a call that takes frames runs (#953). A walk of one of an
  EPT's memories translates as hv-ept's translations of that memory say, which the coverage below is about (#940).
  hv-partition keeps the tables that an unmap unlinks free until its invalidation (#846, O3), its port says what
  CPUs may read from a child's EPT (#831), and what CPUs may read of the children's EPTs and of the root's stays
  covered by their generations (#856, #918). hv-shootdown names its protocol's invariant for other crates (#944).
  - The pool side (#932), guest-pt-walker: the table records the root's generation at its last invalidation, and its
    invariant says that nothing a CPU running the root may read of the root's EPT, from that generation on,
    translates to a pool frame that holds metadata, and that no IOTLB caches such a frame. MapGpaPages reps carry out
    the pending invalidation before they take pool frames, and take none while a deposit's drain is pending. It also
    proves the withdraw direction: a frame that the root may access holds no metadata, is no child's table, and isn't
    quarantined.
  - The assembly, hypercall-core. The EPT ports say what each change keeps for hardware that walks it (#960), and
    hv-partition's `lemma_t4` gives the model's cache invariant for the caches that the CPUs really hold (#962).
    It needs the table's refinement, with its per-generation coverage; the protocol's state, which a ghost view of
    the shootdown port relates to the model's; current IOTLB entries, which hv-iommu's cache invariant and drain
    give; and the reads that O1 and O2 give. No trusted assumption is added. hv-hypercall states T4 next to T7 from
    the assembly's one fact, with the partition table's implementation of it (#956).
  - O1, hardware reads: a walk may read its levels at different times, or from paging-structure caches, which
    hv-hwspec's TLB model covers. Its lift to the EPTs, ept-manager: a whole call's changes keep what a processor
    may cache (#955), where each EPT's discipline starts (#1004), what each CPU really caches meets the assembly's
    reads premise under hypotheses that the table must instantiate (#971), maps and every root EPT call drop no
    table, so the root needs no quarantine (#1001), writes to frames that hold no table keep what fills read
    (#1032), and hv-ept says which frames hold the root EPT's tables (#1065). verification.md and composition.md
    say which of the fill hypotheses are proved (#1002, #1048). O2, a flush follows its generation's publication, on
    the protocol's side: every pair in a CPU's TLB is at its last flush of the pair's partition (#984).
  - O1 applied to the partition table, CPU by CPU: what each CPU really caches stays within hv-paging's model
    through every step (#986, ept-manager), with #986's hypotheses taken from the table's invariant: each EPT's
    history disciplined from every generation's start (#1010), what each CPU may use within the reads premise
    (#1016), distinct partitions' EPT roots distinct, which `Partitions::new` checks for the root's (#1023), and
    quarantined tables kept out of their EPT until released (#1030), hypercall-core; and every table that a call
    drops joins the quarantine (#1169, #1170), ept-manager. So every premise that the per-CPU lemmas take of the
    EPTs comes from the table's invariant.
  - Guests' writes between calls miss the tables, so they keep the fill facts (#1047), and the root EPT's tables are
    in hv's own memory: its port names them and their reserve, which `Partitions::new` checks are hv's (#1079),
    ept-manager.
  - Devices' writes: the IOMMUs' tables are in hv's own memory (#1086), devices' writes between calls miss every
    table (#1087), and guests' and devices' writes together keep every table and each IOMMU's caches within bounds
    (`memory_ok`, #1089), as do the IOMMUs' own fills, evictions, drains, hides, reveals, and fault reads, through
    the lemmas that the IOMMU port forwards (#1171), ept-manager. hv-iommu's cache invariant: what the units' caches
    may hold between drains (#436), fills keep it, and DMA through such caches reaches only allowed frames (#437),
    and hides and reveals keep it (#443), as does every write of the tables (#807); and the lemmas that the IOMMU
    port forwards: the memory of the units' tables and where DMA through a unit's caches can reach (#1094), and how
    fills, evictions, drains, hides, reveals, and fault reads keep that bound (#1095, #1176), vtd-iommu. The port is
    generic over the IOMMU's vendor (#2015): each IOMMU's registers and caches are the vendor's, and the hardware's
    steps that these statements name, DMA's reach, fills, evictions, the drain's invalidation, and boot's takeover,
    are the port's relations, which the port takes from the vendor's model, an instance of hv-hwspec's IOMMU model
    trait in hv-iommu, over which hv-iommu's lemmas hold (#2014 stated VT-d's; since #2057, both vendors' models
    state once the bindings that the glue's rows listed, and docs/TRUSTED.md lists them), so the statements say what
    they said for VT-d; AMD-Vi keeps the registers that its model reads as ghost state (#2013), and its glue binds the
    port to it since A8d (#2037), iommu-port. hv-iommu's AMD-Vi side gives the port the same lemmas, for every value
    of the registers that hv doesn't program: its cache invariant, what each IOMMU's caches may hold over tables like
    hv's (`amdvi::cache::cache_ok`, `tables_ok`), which holds from an IOMMU's bring-up on and which fills, evictions,
    and drains keep (#1997); DMA through such caches reaches only the frames that the identity domain maps and those
    hidden since the last drain (`AmdVi::lemma_dma_reach`, #2001); hides and reveals keep the caches so through each
    of their table writes (`AmdVi::lemma_cache_kept`, `lemma_write`, #2002); and the port's tables lemma and
    `dma_ok`'s steps (`AmdVi::lemma_tables`, `lemma_dma_framed`, `lemma_dma_fill`, `lemma_dma_evict`,
    `lemma_dma_global`, `lemma_dma_drain`, `lemma_dma_kept`, `lemma_dma_same`, #2003), svm-backend. A call that
    reveals frames drains before it returns where the vendor needs it, as AMD-Vi does, since an AMD IOMMU may keep the
    walk that faulted on a hidden frame (`Iommu::REVEAL_DRAINS`, #2016): a rep that reveals leaves a drain pending
    (`Root::reveal_to_devices`), no rep of the pool's loses one that was pending before, and `end_reps` makes it
    (#3035). It matters to the root's DMA, not to T4.
  - The run loop's induction, ept-manager: `system_ok`, an invariant of the machine between calls, which every
    hardware step between calls keeps (#1188), relaxed for a CPU that is between two partitions (#1199), and kept by
    the run loop's protocol steps (#1206), by purges, and by the calls that change no EPT (#1207). hv-hypercall's
    `Model::kept`, a reflexive and transitive relation between two states that every component call keeps and that
    `handle` chains over one hold of the lock, through which the calls that change an EPT are to reach it (#1220,
    hypercall-core). hv-partition's `Model::kept`: what one hold of the table's lock keeps of the table, or equality
    (`o1::call::kept`, #1270, owner-confirmed on 2026-12-04), which every call of the partition table keeps
    (#1273), hypercall-core. That includes the lock's holds outside VMCALLs: the DMA-fault drain (`next_fault`), the
    root's MTRR writes (`retype_root`), and DispatchVp's parking of a shut-down VP (`park_shut`, #1028). hv-iommu
    counts the drains that succeed, as verified ghost state, and keeps `kept_by` across drains and fault reads, the
    IOMMU's side of `kept`'s domain conjunct (#1280), vtd-iommu. `system_ok`'s CPU clause also says that a CPU caches
    only mappings tagged with the roots of partitions that it holds pairs of, so a new partition's root, from the
    pool, is clean (#1276), and its new conjunct `settled` says that no table has left a partition's EPT since its
    current generation began (#1291), ept-manager.
  - A hold of the table's lock, ept-manager. What a processor caches while hv changes an EPT, change after change: for a
    trace of fills and evictions, each fill reading the memory current then, possibly in another partition's context,
    hv-paging's `lemma_trace` keeps `tlb_ok` from the call's first memory to its last, with the tables dropped meanwhile
    dead, and `lemma_trace_split` cuts a trace at a flush (#1274). This gives the fill fact (H1) a precise form; it
    stays a hypothesis. One CPU's trace through a hold of the table's lock, with the hold's two timeline premises, and
    its tags kept paired (`o1::hold`, #1281), and what a CPU caches of a kept partition at a hold's end
    (`lemma_hold_pair`, #1285), with a smaller dead set at the hold's end (#1291). One CPU's `cpu_ok` at the end of a
    hold that changes EPTs (`lemma_hold_cpu`, #1293), and every CPU's (`cpus_ok`, `lemma_hold_cpus`, #1303), given that
    each CPU holds no pair of a partition that the hold created, that at each fill it runs a partition of the table at
    the hold's start or end, which the run loop's glue gives as a trusted row (below), and that each EPT is `settled` at
    the hold's end. `kept`'s clauses for each EPT's drops (#1292), on its domain conjunct (#1286), hypercall-core, over
    the IOMMU port's drain count (#1284), ept-manager, give that for the partitions that a hold keeps, through
    `lemma_settled_kept`, and `kept`'s clause for the children that a hold creates gives it for them (#1307),
    hypercall-core. The IOMMUs' half of `memory_ok` at a hold's end: through per-IOMMU traces of fills, evictions,
    writes, hides, reveals, fault reads, and drains, their caches stay within the bound of the domain that they see
    (`o1::hold::units`, `lemma_units_hold`), and the hold keeps `memory_ok` given H1 and its IOMMU analog at its end
    (`Partitions::lemma_memory_hold`, #1305), vtd-iommu. The traces take a hide or a reveal one of hv's writes to the
    domain's tables at a time, partway through which each IOMMU's caches stay within the frames that the new domain lets
    DMA reach (`unit_at`, over the port's `memory_after` and `dma_within`, which forward hv-iommu's history and
    `lemma_write`, #2387), vtd-iommu. The traces list each IOMMU's DMA in flight too: a request that it admits is to a
    frame that DMA may reach, and the drain's invalidation drains it (the port's `lemma_admits_covered`), so one that
    completes writes such a frame, translated or stale, or one that isn't RAM (`lemma_pending_hold`, `lemma_complete`),
    and none of hv's RAM between calls, so the pool takes a hidden frame only after the drain
    (`Partitions::lemma_pending_write`, #932, #2387), vtd-iommu. `system_ok` at a hold's end, from each EPT's `settled`,
    every CPU's `cpus_ok` (#1303), #1305's `memory_ok`, and the running clause as a premise (`lemma_system_hold`,
    #1315), and the induction's base: `system_ok` at the run loop's start, where no CPU caches anything, with the root's
    EPT `settled` from `Partitions::new` (`lemma_system_start`, #1316), ept-manager. The adapters to hv-ept's root EPT
    (#680, root-vmx) and to the root's identity domain (#678, hypercall-core, and over AMD-Vi since A8d, #2037), trusted
    glue whose approved TRUSTED.md rows assume that hv-ept's and hv-iommu's contracts give the ports', the items of
    #1079, #1086, #1171, and #1284 included (#1308). The root partition's half of T4 rests on them. Helpers that build
    what `lemma_system_hold` takes of each CPU's trace, step by step: the hold's timeline from the tables and the tables
    that the hold dropped (`o1::hold::build`, #1320), ept-manager. Each IOMMU's caches are within bounds once it
    completes boot's global IOTLB invalidation (`Iommu::lemma_dma_global`, #1319), vtd-iommu, and each AMD IOMMU's once
    it completes boot's INVALIDATE_IOMMU_ALL (`AmdVi::lemma_dma_global`, #2003). Each IOMMU's caches from boot's
    takeover of it to the run loop's start (#1321), vtd-iommu: the port forwards `lemma_dma_global`; `o1::takeover`
    traces each IOMMU from its global context-cache invalidation, through a window of fills, evictions, and writes, to
    its global IOTLB invalidation, then on with #1305's traces (`lemma_units_start`); `Partitions::lemma_memory_start`
    gives the `memory_ok` that `lemma_system_start` takes, from H1 and its IOMMU analog at the start and a takeover
    trace of each IOMMU (`taken`); `Partitions::new` keeps its identity domain; and the IOMMU adapter's TRUSTED.md row
    gains the forwarded lemma. The base from boot's state (#1324), ept-manager: hv-shootdown's `start_state` with
    `lemma_start_state` (`protocol_ok`), hv-vp's `Table::new` giving the port `start_state`'s view (`agrees`), `new`'s
    `mem_ok` on the EPT side, and `lemma_system_base`, `system_ok` at the start. The composition accounts for the base's
    premises from boot's state, in `main`'s order (#1533), world-switch; review of that order stays open, and H1 and its
    IOMMU analog at the start stay hypotheses. A listed CPU that never runs a guest uses nothing that it cached before
    hv, either. Each one enters VMX operation with an INVEPT of all contexts (hv-vmx `cpu::enter`), which drops all of
    it, or enables SVM (`startup::check`, #3107), under which only a VMRUN could use it, and a CPU's first one flushes
    every ASID. The running clause's hv-spec side at a hold's end: the run loop may take each CPU inside the partition
    that it runs to be the protocol's (`settle`), and the table runs that state, which keeps hv-spec's invariant
    (`lemma_settle`, over hv-shootdown's per-CPU `cpu_tlbs_ok`, #1544), world-switch. hv-spec's state there is the
    table's view, which keeps every child VP `Idle` and as the lock holder last read it, with what the dispatches run
    and ran laid over it: their VPs `Running`, their CPUs in the child, and each VP's registers, activity, events, and
    window request theirs, as are the marks that a child's remote flush leaves until the marked VPs enter, and the
    flushes that wait, the table keeping their run pages and CPUID tables (`runs`, which `unrun` undoes, #2438). The
    table runs every state that agrees with one that it runs in what its lock guards (`lemma_runs_alike`), so a call's
    state leads to that one (hv-spec, `system::lock`). hv-spec takes DispatchVp's step by the dispatch's first
    `shootdown::enter`, and the exit that ends the dispatch (`exit::to_root` or `exit::halt_stop`) after that enter and
    by its park, where its slot is released, both where hv decides them (`lemma_system_unlocked`). From either to the
    CPU's next `shootdown::enter`, hv-spec and the protocol have the CPU in different partitions, and the running clause
    asks nothing of its context (`running_ok`), as #1199 relaxed it between two partitions (#2438, #3054). The running
    clause's assembly at a hold's end, from hv-spec's state that the call and the other CPUs' VP switches and parks
    give, settled to the protocol's view (`lemma_running_hold`, #1563, #2438), world-switch. Trusted rows vouch for each
    CPU's trace through a hold, naming `o1::hold::build`'s steps (hv's caches through a hold, #1534, world-switch), and
    for each IOMMU's, naming `o1::hold::units`' `unit_step` and `traced` (hv's IOMMUs through a hold, #1535, vtd-iommu,
    and hv's AMD IOMMUs through a hold since A8d, #2037): the traces stay assumptions of the proofs. Part of the run
    loop's glue (#2233), world-switch: a trusted row (hv's run loop through a hold) states that hv-spec's CPUs are the
    listed ones, of which only the protocol's members that run guests make steps, the rest staying in `init`'s root VP
    outside every partition, as the 2026-12-05 ruling asked; and which hv-spec steps the root's MTRR holds take, which
    `lemma_system_hold` takes as a VMCALL's, since each keeps `kept` (#1273): an MTRR write's two `Invalidate` steps of
    the root, which keep hv-spec's invariant (hv-partition's `lemma_retyped_run`), and an MTRR read's none. The rows of
    the root partition and of the DispatchVp glue link the block that a CPU enters to its partition's EPT root: the
    root's run loop enters the CPU's own root vCPU, whose nested root is the root EPT's, and DispatchVp's `refresh`
    enters the dispatched VP of the child that it names, whose nested root is that child's EPT root (above), which the
    child keeps while it lives. The rows on the traces also vouch for the caches' steps while no CPU holds the lock,
    each of which has a lemma of its own, and for the CPUs' caches being empty when the run loop starts (#3179).
  - At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, each guest reaches, through what its
    processor caches for it as well as through its tables, only frames that it may: a child, those that hv shares with
    it, and another guest, those that hv doesn't keep for itself (`State::t4`, with
    [T1](#t1-and-t10-children-and-their-memory)). What each processor caches under the EPTRTA of the EPT that it leases,
    and under SVM, under its guest's ASID and the one that hv commits it to for a VMRUN, resumes only walks that read
    the tables and land in such frames too (`State::cached_ok`), which hv's shootdowns keep so until no guest may use
    what an edit drops (the machine's premises).
- **Not proved.**
  - What no contract says of an entry is review's: that hv's glue makes no second slot for a CPU's checks, of which the
    trust report shows every maker (`check_slot`, in [TRUSTED.md](TRUSTED.md#restricted-names)), as it shows that only
    hv-svm's run takes a check back from a loan of one (`callers_check`); and under SVM, that `Cpu::hold_events`
    executes CLGI, and that `Cpu::take_flush_request` clears the CPU's request.
  - That a stale mark is the one that the target's next dispatch takes: `Directory::mark_stale` and `take_stale` have no
    contract (#2820). At worst, a VP would use its own old translations.
- **Trusted.** Each entry uses up a check of its block's nested root, and runs on that root (above). That this is the
  root of the partition's own tables is proved for a child (above). For the root, it's its run loop's word. For both,
  that the check was of that same partition is glue's, too, since the protocol's ghost state has the partition that a
  CPU is inside. The rows that vouch for this: hv's EPT invalidation glue, hv's caches through a hold, hv's root
  partition, and hv's DispatchVp glue. Then the rows that vouch for each CPU's and each IOMMU's trace through a hold,
  and for the run loop's steps: hv's caches through a hold, hv's IOMMUs through a hold, hv's AMD IOMMUs through a hold,
  and hv's run loop through a hold. The last one says what changes hv-spec's state, during a hold or not, how each CPU
  came to be in its partition at a hold's end (#3054), and what changes memory while no CPU holds the lock (#3153): only
  writes that a model allows, or that miss every table of the EPTs, the NPTs and the IOMMUs. For guests' writes and
  their walks', hv-partition derives it from the hardware models: over a trace of the CPUs' write steps, each one CPU's
  write as its model relates it, which may change several words, from its first memory to its last (`lemma_cpus_wrote`),
  and over a trace that includes devices' writes, and any that miss every table, step by step (`lemma_system_writes`).
  Which VPs run at a hold's end, and in what state, follows from hv-spec's steps. INVEPT of a root's context, in hv's
  EPT invalidation glue, and the adapters to hv-ept and hv-iommu. And hv-hwspec's models of the TLBs and the IOMMUs. The
  rows on the caches speak of the time while no CPU holds the lock, too (#3179). T4 at the VM instructions rests on the
  machine's premises, as T1's does ([T1](#t1-and-t10-children-and-their-memory)), hv-svm's ASIDs among them
  (`Hardware::stands`).
- **Open.**
  - What else the run loop's induction takes, world-switch. H1 and the two timeline premises stay hypotheses. What other
    CPUs' fills read during a call needs no software walk of a child's EPT by hv to span an acknowledgment of an unmap's
    wait, which the walk's shootdown hold-off gives (`shootdown::withheld`, #929, world-switch). The IOMMUs' caches and
    DMA in flight at takeover, which each unit's trace through a hold takes at its start (`unit_ok` and `pending_ok`,
    premises of `lemma_pending_hold` and `lemma_complete`), rest on boot's traces, the units' in-order completion of the
    queue's descriptors, `Regs::new`'s handover assumption, and the threat model's boot-time DMA assumption until every
    unit translates with hv's tables ([composition](composition.md#tlb-fills)).
  - VPIDs: hv-spec has no guest-linear translations, so the rule for flushing a VP's VPID is checked against the
    interface's model only. hv-virt's `Processor::linear` tracks, exactly as `cached` does for nested roots, the VP tags
    under which each CPU may cache guest-linear translations, which hv-vmx, hv-svm, and the tests' mock keep;
    hv-hwspec's `vpids_within` lemmas tie it to VMX's combined mappings through fills, evictions, INVVPID, and INVEPT,
    and hv-vmx's `lemma_flush_within` ties what its flushes execute to the same model (the table's last row). Under VMX,
    CreateVp gives each VP a tag of its own, `tags::own_vp_tag(p, i)`, a formula that gives no two VP indices of a
    partition the same tag (`tags::proofs::lemma_own_apart`), and SVM's VPs share the children's tag;
    `vps::regs::build`'s contract names the tag that CreateVp gives each VP, its slot's for good
    (`directory::slot::Slot::tag`), which no other VP index of its partition takes as its own
    (`tags::proofs::lemma_child_apart`). hv-vp's dispatch flushes the VP's tag where the VP ran elsewhere since its last
    run on the CPU, its registers were set, or a remote TLB flush marked it stale, and under the shared tag also where
    another VP ran on the CPU last (`Binding::stale`, with the mark that the dispatch takes from the VP directory,
    `Directory::take_stale`, as hv-spec's `fresh` drops the VP from `stale`; the flush that marks it, kicks its CPU and
    waits, `Directory::flush`, states why its wait for each target ended, #2789, and that those ends are hv-spec's
    `flushed` is argued across CPUs, #2820), and also where a stage B VP's latched INIT applied, even on the same CPU,
    since INIT leaves the VP's record with no CPU whose translations are current (`latch::latch_hold`, #2229).
    `dispatch` and `run_held`, its run, prove that the VP enters with its tag dropped from `linear` in each of these
    cases, by the mark that the dispatch took and the record that it found (#3035), and after a latched INIT (`inited
    ==> stale`, since hv-spec's `init_applied` doesn't mark the VP stale). Each of the rule's conditions forces the
    flush in `flush_stale`'s contract, so dropping one there fails verification. The shared tag's condition, another
    VP's run since, is the guests' correctness rather than T4's isolation: a partition's VPs share its EPT, so a VP that
    skipped that flush would see another VP's guest-linear translations. The run's own flush of the VP's tag drops the
    tag from `linear`. For a CR0 write that switches paging, and a CR4 write that exits and changes the register,
    `child::handle_exit`'s contract says so (`child::spec::paging_flushed`). For the root's, `root::handle` says that
    the flush is due (`Next::Flush`), and the root's run loop, which is trusted, makes it (`hv/src/root.rs`); under SVM,
    nothing rests on that, since the block gives up its ASID with the write (T6). For a flush call that names the
    caller, `child::settle_exit`'s does, but that the call asks for it is tested code. A VP keeps its tag for its life,
    which is proven: each VP slot has its VP's tag for good, CreateVp gives a new VP its slot's tag, and the slots'
    run-owner protocol parks and hands out a VP's record only under it (`directory::Records::parked`), which
    DispatchVp's run keeps through each iteration of its loop (`Record::keeps_areas`) and asserts of each entry: the
    loop hands the helpers that enter the VP the tag that the run started with (`child::enter_run`), which their
    preconditions check against the block, and the last asserts it of the block that it enters (`child::enter_planned`).
    The calls that set a VP's registers or its XSAVE state, or make it active, leave its record with no CPU whose
    translations under its tag are current for it (`last_cpu` none), which their contracts name (`vps::regs::set`, for
    every register but hv's own PIC origin, which is no paging state, `regs::activate`, and `xsave::set_state`), as an
    INIT's does (`latch::latch_hold`): dropping one of their stores fails verification. The VP port's other writes reach
    no paging state, and keep it: the TSC, which sets the partition's offset, the partition's page MSRs, and a finalized
    stage B VP's APIC registers, which its vLAPIC holds. That `Binding::stale` is the right rule stays argued, not
    proven (#2602): that a CPU's translations under a VP's own tag are that VP's, that a CPU's binding names the last VP
    that entered under the shared tag there, and that nothing else enters under a tag between two dispatches. No model
    in hv names which VP's entries cached what: `Processor::linear` is a set of tags, and hv-hwspec's combined mappings
    carry a VPID and an EPTRTA but no VP, so the model can't tell two VPs under one VPID apart. Proving the three would
    take a per-CPU ghost record of the VP whose entries cached each CPU's translations under each tag and nested root,
    kept through the slots' run-owner protocol against every VP's record, with a premise that live partitions' nested
    roots differ, which the VP directory doesn't hold: an estimated 900 to 1,300 lines, sized from the files that it
    would change (the protocol, the slots, the dispatch, the VP port, and the glue's bindings), at a high risk to the
    `vps` module's proof margins (#2487). Even that record would leave the glue between dispatches as a premise: hv's
    glue, which isn't verified, keeps one binding per CPU, which only that CPU's dispatches use, enters a child's VP
    only through DispatchVp's run, and enters only the root's block between dispatches, under the root's own VPID
    ([composition](composition.md#the-child-run-loop-dispatchvp), by review). And it could show that a CPU's
    translations under a VP's tag are the VP's own, never that they're current, since hv-hwspec leaves a guest's linear
    mappings to the guest. So the three stay argued. When a VP's own tag passes to another VP, each CPU drops its old
    translations under the tag and the nested root before the new VP uses them there: a VP created again in its slot
    flushes the tag on each CPU at its first dispatch there, since its new record's `last_cpu` is none (each is proven:
    the flush where `last_cpu` doesn't name the CPU, by `flush_stale`'s contract, and the new record's `last_cpu`, which
    `build`'s contract names; that nothing but a dispatch on a CPU sets `last_cpu` to that CPU in between is part of the
    per-record relation that stays argued above), and another partition's VPs use theirs only under their own nested
    root, which hv reuses only after the retire protocol has purged it from every CPU, as for any EPT root. So no CPU
    uses a cached translation under a reused VPID before it has invalidated it, as T4 says. A mistake in the flush rule
    could confuse only one partition's VPs about their own memory, never break isolation, since the EPT root keeps
    partitions apart, those whose VPs share VPIDs included (world-switch).
  - That a shootdown's wait ends rests on NMI delivery and trusted kick glue; liveness is out of scope.

## T5: interrupt isolation

| What's proved | The statement |
|---|---|
| hv injects only an event that the guest can take: a delivery to redo first, then an NMI, then the interrupt, with a debug exception ahead of a fresh injection | hv-virt `event::plan` |
| A fresh injection's event is the one that the model's injection step takes | hv-virt `event::proofs`: `lemma_plan_injects_first`, `lemma_plan_injects_pending`; stage B: `lemma_plan_injects_first_b` |
| What blocks an event in hv is what blocks it in the model | hv-vp `switch::inject::lemma_record_agrees`; stage B: `switch::stage_b::lemma_record_agrees_b` |
| An exit that cuts an NMI's delivery short leaves NMIs unblocked | hv-virt `Processor::enter`, which both backends implement |
| An NMI that the guest took, or one that blocked NMIs at the entry, still blocks them at the exit, unless the exit cuts its delivery short or an IRET of the guest's may have ended the blocking (`Processor::iret_ran`): under SVM, an IRET that hv stepped the guest over | hv-virt `Processor::enter`, which both backends implement; hv-svm `processor::spec::ran_on`, with `block::exit::spec::holds_nmi` for each exit's route |
| Under SVM, an exit reports the injection that the guest didn't take, an injected NMI that it took blocks NMIs, the interrupt window opens when the guest can take an interrupt, and an injection returns to the RIP that its entry loaded, as hv-hwspec's model of event delivery says, given KVM's rule for the events that no intercept makes certain (`kvm_premise`) | hv-svm `block::events::proofs`: `lemma_untaken_intercepted`, `lemma_untaken_exact`, `lemma_untaken_sound`, `lemma_untaken_complete`, `lemma_nmi_blocked_taken`, `lemma_window_rule`, `lemma_return_rule` |
| AssertInterrupt and AssertVirtualInterrupt are steps of the model, and refuse what it refuses | hv-partition `Partitions::assert_interrupt`, `Partitions::virtual_interrupt_call` |
| A slot's event words stand for its events, and each entry of a stage A VP is planned from a snapshot of them. An event that the plan injects fresh was one of them, and the run takes it from the slot in one write, by which no other leaves, and which found no event that the VP can take and that goes first: after taking an interrupt, the run reads the words again, and if one came in, gives the interrupt back and plans anew (#3293) | hv-vp `directory::events::EventWords`, `Slot::snapshot`, `Slot::reread`; `Planned::ok`, which `Host::planned` requires, with `HeldBus::snapshot`, `HeldBus::take`, `HeldBus::reread`, and `switch::inject::lemma_first_taken` |
| A dispatch takes an event from its VP's slot, or gives it one, in one write, by which only that event leaves the slot's events, or joins them. While it has the words' seal, no other write clears any, so its first take after a snapshot still finds every event of the snapshot | hv-vp `Slot::take`, `Slot::give`, `Slot::snapshot` |
| The vLAPIC does what hv-hwspec's models of the local APIC say | hv-vlapic `Vlapic::rdmsr`, `wrmsr`, `xapic_read`, `xapic_write`, `send`, `accept`, `set_apic_base`, `expire`, `expire_count`, `set_tsc_deadline`, `lint`, `pulse`, `pending`, `dispatch`, `undispatch`, `assert_fixed`, `set_cr8`; `ipi::resolve`, `Registers::raise_error`, `VectorSet`, `Counter` |
| Every hold of a stage B VP's APIC side leaves its vLAPIC tied to its pending events, which come only from its VMM or its partition's VPs | hv-vp `apic::LocalPred` (`inv`) |
| A plan, a delivery, a take-back, an access, a halt, and a latched INIT or SIPI change that side as their specifications say | hv-vp `apic::plan::plan_take`, `apic::send::pend`, `apic::untake`, `apic::access::apply`, `apic::halt::hold`; `dispatch::latch::latch_hold` |
| An IPI's receivers are VPs of the sender's partition that it addresses, and for the lowest priority one of them. That the send delivers to no other VP is its code | hv-vp `Directory::send_ipi`, whose `sent` names the receivers |
| What an IPI does to each of its receivers is the model's `Ipi` step, of the kind that the ICR names: a fixed or lowest-priority interrupt, an NMI, an INIT, or a SIPI, whatever the receiver does at that moment, given that the sender runs in the model's state then (docs/composition.md), and that the model's receiver has the APIC side that the delivery found. The lemmas on the receiver's own holds take the same relation, and the step keeps it | hv-vp `directory::ipi::model`: `lemma_sent`, `lemma_delivered`, `lemma_kind`, `lemma_models_kept` |
| A stage B VP's entries are planned from its APIC side, and its holds are the model's steps on the VP, those that serve an access to its vLAPIC with the registers that its completion writes (#2784); the limits of the VP's CPUID table (`limits_ok`), and for a HLT, its IA32_DEBUGCTL of 0 (`child_guest`), are the run's statements | hv-vp `PlannedB::ok`, which `Host::planned_b` requires; `child::accessed`, `child::halting`; `switch::stage_b`: `lemma_expire_b`, `lemma_inject_b`, `lemma_early_b`, `lemma_late_b`, `lemma_access_b`, `lemma_page_loaded`, `lemma_page_stored`, `lemma_untake_b`, `lemma_pic_back_b`, `lemma_pic_b`, `lemma_halted_b`; `switch::latch::lemma_latched_ok` |
| By its steps, a VP's run gives back, at an exit, the NMI and the external interrupts that the exit displaces, and no other: to a stage A VP's slot, in one write of its event words each, or to a stage B VP's APIC side, or, if it's the PIC's, to the run page. A PIC vector is lost where the VMM left another one there. And a stage B VP's run redoes no NMI or external interrupt but the one that the exit cut short, or that its entry held back, marked as the PIC's exactly where it is | hv-vp `child::steps::none_lost`, which each exit's step says beside the delivery to redo (`Step::ok`); `child::Given::ok`, `Untaken::ok`, `PicBack::ok` |
| A dispatch that runs a stage A VP gives its slot the event that the run page asks for, in one write, as AssertInterrupt would, and a VP's run starts with the pending exception event that it took as the delivery to redo | hv-vp `dispatch::spec::injected`, `dispatch::take_injection`; `dispatch::spec::started`, `child::take_event` |
| A dispatch's holds of its VP's own side are of its own slot's side | hv-vp `child::HeldBus`; `Slot::park`, which requires the side's seal back |
| In the model, the VMM's interrupt pends only at VPs that it names, and a VP has at most one PIC event | hv-spec `hypercall::interrupt::proofs`: `lemma_receivers_named`, `lemma_delivered`; `invariant::inv_pic` |
| At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, each guest that a processor runs takes NMIs only by exits, and a child takes external interrupts only by exits too, and the guest's writes of the x2APIC ICR exit, so that it sends no IPI but through hv. Each VM entry gets this of the controls that it runs under from hv-virt's intercepts, which `Processor::enter` requires, and from its filter, whose MSR bitmap or MSR permission map always intercepts the ICR's writes, given the premises that T1's row names, with the word of the code that calls the entry on whether the guest is a child and on what its filter's word for the ICR holds | hv-intrinsics `hardware::State::t5`, `State::interrupts_ok`, in `State::inv` ([T1](#t1-and-t10-children-and-their-memory)); `hardware::machine::interrupts_ready`, `svm_interrupts_ready`; hv-vmx `filter::spec::icr_exits`, which `Filter::inv` includes, `filter::proofs::lemma_icr_word`, `processor::proofs::exits::lemma_interrupts_exit`, `run::spec::interrupts_exit`, and `run::run`; hv-svm `filter::spec::icr_exits`, `filter::proofs::lemma_icr_exits`, `block::run::spec::interrupts_exit`, `block::run::Prepared::of`, `block::run::proofs::lemma_prepared_controls`, and `Cpu::vmrun_guest` |

- **On main.** hv-virt's injection planning injects only an event that the guest can take: an interrupted delivery
  first, then an NMI, then the interrupt. A fresh injection's event is the one that the model's injection step takes, in
  the ABI's order (#222), virt-arch-abstraction. A debug exception that the entry delivers first, the processor's trap
  of the guest's last instruction, goes ahead of hv's fresh injections, which wait for it, but not of a delivery (#1954,
  world-switch). AssertInterrupt's refinement (#645), hypercall-core. The child loop's premises, spec-model: hv-spec
  defines when a VP can take an event (#1071), and hv-virt derives the injection hook's premises from three facts that
  the child loop can supply: a snapshot of the asserted events stands for the model's pending events, the highest of
  them, and what blocks events agrees (#1078). The vLAPIC, vlapic-hv, against hv-hwspec's models of the local APIC,
  which are trusted: M1 of how it handles fixed interrupts (#827), and M2a, M2b, and M3 (#832, #836, #878). hv-vlapic's
  sets of interrupt vectors (#828), and the vLAPIC's fixed interrupts, registers, reads, writes, and accesses are
  verified against them (#829, #842, #852, #868, #870). The vLAPIC's IPIs: which of the partition's VPs an ICR write
  addresses and which of them receive it (#890), with the sender's errors and each receiver's take of the IPI (#896);
  and hv-hwspec's model of power-up, INIT, and mode switches (#897), which the owner approved on 2026-12-03, with the
  vLAPIC's registers across them (#926) and IA32_APIC_BASE, with the interface that each mode offers (#930); and its
  timer in TSC-deadline mode (#938), on hv-hwspec's model of that timer (#933), which the owner approved on 2026-12-03,
  and in its one-shot and periodic modes (`Counter`, `Vlapic::expire_count`, #2803), vlapic-hv. The vLAPIC's LINT pins
  and error interrupt (#1177), and its local interrupts and IPIs' sends and receipts, with the error interrupt raised
  after each operation that can detect an error (#1178), on hv-hwspec's model of the local APIC's local interrupts
  (#1156), and its injection interface, CR8, and the VMM's fixed interrupts (#1179), vlapic-hv. An exit that cuts an
  NMI's delivery short leaves NMIs unblocked: hv-virt's `Processor::enter` promises it, and hv-vmx keeps the promise
  (#785, virt-arch-abstraction, with vmx-enable's hv-vmx lines from #802, which it supersedes). What blocks a child's
  events in hv-vp agrees with the model's (#1099), which gives the third of #1078's facts, and the VP slot's event
  words, kept as a VerusSync protocol (#1149, #1150), with what a read of them reports (#1201), spec-model. A read of
  the slot's event words as they all were at one time (#1202), and their ghost view, which ties them to the events that
  they stand for (#1215), spec-model: with #1201, they give #1078's other two facts, given that the slot's events are
  the model VP's, which the DispatchVp glue's TRUSTED row says (with the call site), and that no write clears the words
  while the dispatching CPU reads them, which the words' seal proves (#3030): a write that clears bits needs the seal,
  and the dispatch holds it. The snapshot's call site in hv-vp's child loop (#1570, world-switch): before each entry,
  the run proves that it planned the entry from the slot's snapshot (`HeldBus::snapshot`), whose words stand for the
  slot's ghost events and show them, with blocking that agrees with hv-spec's of the record's view, and that its
  injection is `plan`'s choice from them, but for an interrupt that the record's CR8 holds back (`Host::planned`,
  `Planned::ok`, #2701), `lemma_plan_injects_first`'s premises at the VP's level. The DispatchVp glue row links the
  slot's events to the model VP's, which AssertInterrupt and DispatchVp's injection add as the VMM's (approved on
  2026-12-05). From the same link, a stage A VP's run that ends at an entry that ran nothing, refused or gated, leaves
  its record as the model's `Yield`, or `EntryRefused`, leaves the VP right after the `Inject` of the event that the
  plan took fresh (`switch::unplanned::lemma_late_a`, `switch::refused::lemma_refused_a`, T7, #2783). The run takes that
  event from the slot in one write (`HeldBus::take`), at which hv-spec's `Inject` comes: after taking an interrupt, the
  run reads each word once more (`HeldBus::reread`), and if an event came in that the VP can take and that goes first,
  it gives the interrupt back and plans anew, so the write found none (`Planned::ok`,
  `switch::follows::planned::lemma_since`), and the same event, asserted again before it, goes with the first in both
  (#3293). The run gives back to the slot, in one write each, the events that an exit displaces, each a step of the
  run's (`child::Given`) and hv-spec's `Untake` (`switch::follows::planned::lemma_given`); the dispatch gives the slot
  the event that the run page asks for (`dispatch::spec::injected`, #3030). A stage A VP's run writes the slot's event
  words only as its steps ask: `child::Last` logs each take and give, with the event that it wrote (`Write`), and the
  run ends with the dispatch's give of the run page's event, if any (`given_writes`), and then the writes that its
  steps ask for (`Steps::writes`), each interrupt that a plan took and gave back among them, as a take, from words that
  had it, and a give of the same event (`Planned::writes`, #3292). A stage B VP's run writes its APIC side only as its
  steps ask, too: each hold of the side goes through the run's `HeldBus`, whose methods log each that writes it with
  the entries of the side's history that it found and left (`Write::Side`), and each IPI that the VP sends with its
  ICR (`Write::Send`), and the log ends as the run's steps ask (`Step::writes`, #3292). A plan's hold that plans
  nothing, for a VP that isn't active or has an INIT or SIPI latched, writes back the side that it found
  (`apic::plan::plan_take`), and the log leaves it out. Stage B, in which hv keeps each child VP's
  local APIC itself (M6, under #2025), vlapic-hv and spec-model: its design, ABI, and hv-abi's encodings are on main
  (#1815, #1819, #1837), and so is its model in hv-spec, a stage B VP's APIC registers and state (S2a, #1856, #1872,
  #1895, #1896), its events, injection, halts, latched INIT and SIPI, and deliveries (S2b, #1852, #1862, #1877, #1887,
  #1897, #1901, #1911, #1938), the routing of its exits (S5, #1933, #2117), its own accesses to its vLAPIC (S8b-0,
  #1975, #1989), its timer's expiry (S9-0, #1996), and an event that an exit displaces pending again (S6, #1970).
  hv-vlapic says whether the vLAPIC accepts the PIC's interrupts (`accepts_pic`, #1842), and reports and restores its
  APIC state (#1847, #1854, #1875, #1892). In hv-vp, a stage B VP's APIC side sits behind a lock in its slot, with the
  history of its writes (`apic::history`, S7b, #1953, #1987), its vLAPIC tied to its pending events (`tied`, #2004),
  which come only from its VMM or its partition's VPs (`sourced`, #2162); a child's accesses to the local APIC's MSRs
  always exit, and the CPU virtualizes none of its APIC (S8a, #1922, #1928, #1929). A dispatch plans the VP's entry from
  its side and takes what the plan injects in one hold (`apic::plan::plan_take`, #2005, #2006), from what hv-spec's
  model of the VP holds (`switch::stage_b`, `Record::view_b`), which gives hv-virt's `lemma_plan_injects_first_b` its
  premises (#2007). A sender delivers under the receiver's lock (`apic::send::pend`, #2008, #2009), a displaced
  injection goes back to the side (`apic::untake`, #2010), and the run reaches its VP's side through its APIC bus
  (`HeldBus::side`, #1995, #2011, #2302). On main too, all through the side's lock: the VP's accesses to its vLAPIC's
  MSRs and CR8 (`apic::access::apply`, S8b, #1957, #2020, #2021); injection and the timer (S9, #2023, #2101, #2103);
  halts, whose decision is hv-spec's (`exit::halt_decision`, S10, #2107, #2114, #2115, #2118); IPIs, resolved within the
  sender's partition, with their receipts (`Directory::send_ipi`, S11, #2126, #2131, #2145, #2146, #2186 to #2188,
  #2190), each of which is hv-spec's step at that receiver (`directory::ipi::model`, #3135); INIT and SIPI, latched and
  applied at the VP's next dispatch (`dispatch::latch::latch_hold`, S12, #2220, #2221, #2223 to #2229, #2239, #2241);
  and the VP calls for a stage B VP's APIC (S13, #2158, #2160 to #2163, #2165 to #2168, #2170 to #2177, and S13c, #2181
  to #2184, #2189, #2194, #2197, #2200 to #2209, #2211 to #2214, #2216 to #2218). S14, stage B's AssertInterrupt and
  AssertVirtualInterrupt, is on main too (#2049): hv decodes AssertVirtualInterrupt (0303h), and the partition table
  runs it and returns its wake set. For example, the routing of the VMM's interrupts to a stage B VP in setup through
  the VP port and the partition table (#2270, #2273), and a finalized child's scan, which runs under the table's hold
  (#2286), visits its receivers in index order (#2248), and delivers to each within that receiver's own hold
  (`Slot::assert_at`, #2583), matching the VMM's destination in the receiver's mode (`Vlapic::is_destination`, #2237),
  are on main, and calls reach both at run time since S15f turned stage B on (#2638). In the model, stage B's
  destination-based call, AssertVirtualInterrupt, pends the VMM's interrupt only at VPs of the partition that it names,
  its exact receivers among them, as hv-hwspec's IPI destinations and receivers allow, with the error interrupts that a
  pulse raises the receiver's own (`hypercall::interrupt`, `lemma_delivered`, #2045). The model keeps each VP's PIC
  events to one at most, with an external interrupt's vector (`invariant::inv_pic`, #2278): DispatchVp's input makes the
  run page's vector a stage B VP's only one, an `Untake` puts it back only as the only one, and no other step adds one.
  hv's run gives the vector back only to a run page that holds none or the same one (hv-vp's `Pic::handled` ensures it,
  #2313). So in every state that the model reaches, the vector of a VP's one PIC event, if any, stands for it alone
  (hv-virt's `lemma_pic_alone`, with `pic_vector`), as the finalized scan's step at each receiver needs. The PIC's
  vector that hv keeps for a stage B VP stands for the model's one PIC event, which meets `inv_pic`'s clause for the VP
  (`switch::stage_b::pic::lemma_pic_b`, #2672). That an idle VP's vector is the one that its last dispatch left in the
  run page, not the page's current one, is the composition's, stated in docs/composition.md and not proven, since the VP
  port's views hold no PIC event (#2635). A dispatch holds the slot that its APIC bus names, and the bus that it hands
  its run is checked against its claim on the slot (hv-vp's `child::HeldBus`, #2195, vlapic-hv), and can't outlive the
  claim: it borrows the seal of the slot's APIC side, which the slot takes back as it parks the VP, and parking a VP
  shut needs the side's mark, which the dispatch never gets, since `Slot::create` gives it to its caller, and its only
  production caller is the VP port's CreateVp (#2301). The dispatch's own holds of the VP's APIC side
  (`latch::latch_hold`, `shown_cr8`, `run_page_deadline`, and `finish_run`'s `apic::shut::unhalt`) and the run's steps
  reach the side, and send the VP's ICRs, only through that `HeldBus`, whose methods hand them the held slot's side and
  send within the bus's partition, and never the bus itself, whose fields are private (#2302): so every hold of the VP's
  own side in the dispatch is of that slot's side, and the VP's ICRs reach only VPs of its partition, whose sides a send
  holds only to find its targets and deliver to them. S15, stage B's glue and enablement (#2050), split into S15a to
  S15f (#2633 to #2638): hv-vp maps a stage B VP's holds to hv-spec's steps on the VP's model (`Record::view_b`,
  `switch::stage_b`), vlapic-hv. Its timer's expiry is `Step::Expire` (`lemma_expire_b`, #2647), from the side that the
  plan's, the halt decision's or the latch hold found (#2654); the plan's take is `Inject`, with the NMI's, the PIC
  vector's and the vLAPIC vector's cases and the stutter, and a run that ends before its entry, since hvdrv's timer
  would miss the vLAPIC's deadline, is `Yield` right after it (`lemma_inject_b`, `lemma_early_b`, #2657), S15a (#2633).
  The VP's accesses to its vLAPIC are `Exit::Apic` (`lemma_access_b`, #2664); its take-backs are `Untake`, the PIC's
  give-back too where the run page held none or the same vector, and its drop no step, and a displaced redo goes back as
  the PIC's exactly when the VP's PIC origin is set (`lemma_untake_b`, `lemma_pic_back_b`, `lemma_origin_b`, #2665),
  S15b (#2634). These are on the model's side; hv-spec defines `exit::injected`, and a run that ends before its entry,
  or at an entry that ran nothing, leaves its record and run page as the model's `Yield` leaves the VP (`lemma_late_b`,
  #2231), or its `EntryRefused`, where hv's checks refused the entry (`switch::refused::lemma_refused_b`, #3031).
  hv-spec defines `exit::saved`, and hv's completion of a HLT leaves the VP's model as it says (`switch::stage_b::hlt`,
  #2231), so the run's HLT is `StageBHlt` (`switch::stage_b::halted`, #2231). T7 has the run's other steps (#2231): its
  returns, its exits' handling of the PIC's vectors, and the activity that DispatchVp checks a VP in. S15f (#2638) turns
  stage B on: hv's glue passes the partition table at boot that the platform runs stage B partitions, and discovery's
  features leaf reports it, from one constant (docs/TRUSTED.md, "hv's hypercall glue" and "hv's root policies"); the
  root payloads' `stage_b` case runs a stage B child, nested, on the KVM lane's VMX and SVM jobs (#2636). The partition
  table keeps each child's stage (#2183), which CreatePartition takes from its stage B flag where the platform runs
  stage B partitions, a setting that the table takes at boot (#2637), and hv's platform runs them since S15f (#2638).
  The stage B scenarios have landed (S20, #2051), and OpenVMM picks stage B for its children by default (S18d, #2052).
  At every boundary of a VM instruction, in hv-intrinsics' model of the hardware, each guest that a processor runs takes
  NMIs only by exits, and a child its external interrupts too, and its writes of the x2APIC ICR exit, so that it sends
  no IPI but through hv (`State::t5`, with [T1](#t1-and-t10-children-and-their-memory)). Each VM entry requires this of
  the controls that it runs under, which hv-vmx and hv-svm prove from the intercepts that hv-virt's `Processor::enter`
  requires, and from their filters, whose MSR bitmaps and MSR permission maps intercept the ICR's writes, as
  `Filter::new` requires.
- **Not proved.**
  - That each hold of a stage B VP's lock in its run finds the APIC side that hv-spec's steps left, which other CPUs'
    deliveries write, too: [composition](composition.md#transitions-and-the-abstraction) argues it (#2820).
  - That an IPI's receivers get their kicks: tests check it. A lost kick would only delay an event, and liveness is out
    of scope.
- **Trusted.** Under VMX, that an NMI that the guest took blocks the next until its IRET: the processor tracks the
  blocking, and hv reads it from the VMCS, so hv-vmx's `Processor::iret_ran` always holds. hv-hwspec's models of the
  local APIC, against which the vLAPIC is proved, and a fact from the DispatchVp glue's row: the slot's events are the
  model VP's, with the event that a stage A VP's plan holds between a take and the give that puts it back
  (`child::plan_a`), which only the plan, holding the slot's claim and seal, reads meanwhile, and all of them are its
  VMM's (`without_pic`). T5 at the VM instructions rests on the machine's premises, as T1's does
  ([T1](#t1-and-t10-children-and-their-memory)), and on the word of the code that calls each entry, which hv-intrinsics
  can't check: that the guest is one of hv's children exactly where its nested root is a child's, and that the word that
  it gives for its filter's bit for the ICR's writes is the one in memory, in frames that hv labels as its guests'
  filters (docs/TRUSTED.md: `CpuRegFile::enter_checked`'s row, and under SVM, the rows of `vmrun_guest`'s uses among the
  restricted names). The callers of each backend's `Filter::new` and `Filter::split` vouch that its MSR bitmap or MSR
  permission map intercepts the ICR's writes, as the root's and the children's MSR policies, which fill them, have those
  writes exit.
- **Open.** T7's premises, on which stage B's steps rest (#2820).

## T6: CPU-state isolation

| What's proved | The statement |
|---|---|
| In the model, T6 holds of every step, over a child's view | hv-spec `theorems::proofs::t6`: `lemma_t6`, `lemma_t6_unobserved`, `lemma_t6_returned`, `lemma_t6_scan_returned` |
| A new partition's identifier, a refused call's reason, where a rep call stops, and a child's mapped pages and pool frames in Stats follow from the child's view, the step's inputs, and the resource channels | the contracts of hv-partition's `create_partition` (`lowest_unused`), `map_gpa` and `map_large_rep` (`map_reason`), `create_vp` (`create_vp_reason`), `set_vp_cpuid` (`cpuid_reason`) and `partition_counts`, and of hv-hypercall's `rep::run` (`clocked`) |
| hv enters a child only with a control block that gives hv the exits and the bits of CR0 and CR4 that it needs, with CR4.MCE set, without which a machine check might not exit, and that says which of those bits hv owns, and T3's table says that the processor makes a guest exit by its block's intercepts | hv-virt `Guest::child_owned` and `Intercepts::child_safe`, which `Processor::enter` requires and hv-vp's `Record::wf` keeps; `ControlBlock::cr_ownership`, `nested_root` |
| On either backend, each register that hv-vp lists as one that a child reaches without an exit (`switch::spec::reachable`), and each MSR that the children's filter lets through, is the backend's to switch (hv-virt's `ControlBlock::switches`) or hv-vp's, and the backend leaves hv-vp's alone (`untouched`). A backend's claim takes what the processor's transitions switch from hv-hwspec's model, for any controls that hv enters with, and has a list of what its own code switches. VMLOAD and VMSAVE count among SVM's transitions, though the trampoline has to run them. So this says who has to switch a register, and the rows below, that they do | hv-vp `switch::proofs::lemma_switched`, `lemma_disjoint`; for the MSRs, `lemma_filter_switched`, and `lemma_switched_msrs` for the array that hv-vp's switch goes through; the claims: `ControlBlock::lemma_switches`, which hv-vmx and hv-svm prove |
| Under VMX, a guest that enters finds in CR2, DR0 to DR3, DR6, and the general registers but RSP what's due to it: what it left there, or what hv has set in its block since. Of a general register, that's the part that its mode has (below). What it leaves is due to it next, and what's due to every other guest stays as it was, given that each CPU runs one root vCPU, which docs/TRUSTED.md's row "hv's root partition" vouches for. So it finds what it left however many entries other guests had in between, and a child also on another processor, if that one fixes the same bits of DR6. If hv changed its mode meanwhile, that's about the bits of a general register that both modes have. A gated entry leaves the same due, and so does a block that hv puts back, but for the root's CR2 and debug registers, which stay as the root left them. This takes the contracts of the trusted `CpuRegFile`, which say what the MOVs, the entry and exit stubs, and the VM entry do to these registers | hv-vmx's `Processor::enter` (`processor::spec::soft_switched`, over `run::soft_spec`'s `due`, `ran`, `waits`, and `put_back`), `load`, `clear`, and `flush` (`soft_kept`, `soft_held`), `Block::set_reg` (`soft_assigned`), and the block's other setters (`soft_same`); `run::soft::proofs::lemma_own_again`, `lemma_own_elsewhere`, `lemma_unswitched` |
| Under VMX, a guest that enters finds what's due to it by hv-virt's view of its block, before any event that the entry injects, in each register that VM entries load and VM exits save: RSP, RIP, RFLAGS, CR0, CR3, CR4, DR7, the segment and descriptor-table registers, the SYSENTER MSRs, IA32_FS_BASE, IA32_GS_BASE, IA32_DEBUGCTL, IA32_PAT, and IA32_EFER. What it leaves there is due to it next, in the mode in which it exited, but for the bits of CR0 and CR4 that hv owns, which stay hv's. Where the guest didn't run, or hv puts the block back, after an unsupported exit or an entry that a machine check failed, hv-virt sees the same guest in it as before the entry. Only the event that the entry was to inject is out of it, which the exit reports as interrupted, and if that's an NMI, NMIs may be unblocked. It's this run's exit whose registers hv hands back, not an earlier one's. hv hands back the rest of the guest state that this exit saved, too: all 64 bits of RSP, whatever the guest's mode has of them, the activity state, the pending debug exceptions, and what blocks events, but for blocking by an NMI whose delivery the exit cut short. Of RSP, the guest finds and leaves the part that its mode has (below). Of CR0, this leaves out ET, NW, CD, and the reserved bits, which a VM entry doesn't load, and of an unusable segment, it says only its selector, that it's unusable, and SS's DPL. This takes the contracts of two trusted functions: what a VM entry and a VM exit do with the VMCS's guest-state fields (`CpuRegFile`), and what VMREAD gives (`run::read_field`) | hv-vmx's `Processor::enter` (`processor::spec::fields_switched`, over `run::fields::due`, for `vmcs::spec::transitions_switch`'s registers, and `handed_back`; and `recorded`), `run::run` (`run::fields::ran` and `holds_left`); `run::fields::lemma_view` |
| Under SVM, the guest of each VMRUN finds what's due to it in every register that hv-svm switches (`ControlBlock::switches`), IA32_SPEC_CTRL among them where hv switches that MSR, but for the four that hv-svm itself changes around a run: RIP, RFLAGS, DR6, and IA32_DEBUGCTL. In the first three of these, it finds what hv composed the VMRUN with, and right after the exit, hv's block holds what it left there, but for the RIP of an intercepted #DF, which the APM leaves undefined, and for RFLAGS.VM where the processor ignores it. In IA32_DEBUGCTL, it finds its own value, but for BTF in a step. BTF is the only bit that a guest's value may set. Right after the exit, the block holds BTF as the guest left it, or, after a step, the guest's own. What only that block has of the guest's view is then as it was at the entry: the pending debug exceptions, EFER.SVME, the SYSENTER MSRs' upper bits, and the segments' attribute bits 11:8. And the bits that it has, but that no register holds, have hv's own values: RFLAGS's fixed bits, the segments' attribute bits that the processor doesn't give back, and bits 63:32 of ES's, CS's, SS's, and DS's bases, but not the fixed bits of CR0, DR6, and DR7, which hv keeps as the processor saved them. What hv does to the four registers and to the pending debug exceptions from there on, as it handles the exit, the next row says. Of a general register, that's the part that its mode has (below). It finds them before the VMRUN delivers the event that it injects, if any. One `Processor::enter` makes one VMRUN, several, or none. The first finds what the guest's block holds for it, and each later one what the one before it left; and the block then holds what the last one left. After each of them, unless hv gets its exit, hv-svm may do one thing for the guest: complete one of its instructions, as hv-hwspec's models of them say, or hand it the page fault that ended the VMRUN, with that fault's address in CR2. Where hv gives up on what the last one left, with a triple fault or an unsupported exit, the block may instead hold what that one found, and where there was none, what it held before. The processor's record of its runs has each VMRUN whose guest ran, so none is missing. Of LSTAR, CSTAR, and KernelGsBase, this speaks only where they hold canonical addresses, as the APM does of VMLOAD, and WRMSR gives them no others. This takes the contracts of the trusted `Block::run_raw`, which say what the VMRUN does with the block and the processor's registers, by hv-hwspec's model of VMRUN, #VMEXIT, VMLOAD, and VMSAVE, and of `DebugRegs` | hv-svm's `Processor::enter` (`processor::spec::ends`, over `block::run::regs`'s `held`, `due`, `ran_own`, `finds_composed`, `continues`, and `ended`), `Runner::enter_once` (`processor::spec::holds_exit`, and `block::run::regs`'s `finds_debugctl` and `keeps_debugctl`), `Block::run` (`ran_on_own`, `ran_debugctl`), `Block::settle` (`settles`), `Block::route` (`exit::spec::reported` and `taken_back`, from which `block::run::regs::proofs::lemma_routed` proves `followed`); `block::run::regs::proofs::lemma_view` |
| Under SVM, exactly which guest goes in at each VMRUN of one `Processor::enter`, RIP, RFLAGS, DR6, and IA32_DEBUGCTL included, follows from the exit before it: the first is the one with which the `enter` started, each later one is the one that the exit before it gives, and the `enter` leaves the one that its last exit gives, or, where it ends without the next VMRUN, the one that was to go in. Where hv-svm gives up on an exit, or a VMRUN breaks, that's the one that went in last, and where the gate holds the first one back, the one with which the `enter` started. In each of these, the guest no longer has its planned event, which hv-svm then reports. With its last exit, an `enter` reports what that exit gives, with the event whose delivery it cut short, by EXITINTINFO, and if that's an NMI, NMIs are unblocked. Around its VMRUNs, hv-svm does this to the four registers, and nothing else. For a software event that it injects, it moves RIP past the event's instruction, and back if the exit cut the delivery short. It steps a guest only over the IRET at which it exited, and over the instruction in its interrupt shadow, for its NMI window. For such a step, it sets TF and clears DR6.BS, and puts both back afterwards, but for what the instruction itself loads into TF, and for a single-step trap of the guest's own; and the step runs without BTF, which the guest has back afterwards. It delivers a pending #DB, with its conditions in DR6. And it completes the instruction that the exit names, with RIP past it and RFLAGS.RF clear, and with a single-step #DB pending if TF is set and BTF isn't; a WRMSR may write IA32_DEBUGCTL. Where the exit's fields don't name the instruction that hv-svm completes or reports, it reads that from the bytes at RIP, as it does the one that it steps over, and the length of the guest's own INT n, INT3, or INTO whose delivery an exit cut short. If the bytes don't hold the instruction that raised such an event, hv-svm gives up on the exit. They are the bytes that hv-svm fetched at this guest's RIP after the processor's last VMRUN, as the guest's own fetch would: each word that it read, the guest's page tables included, is one that hv's port returned to this processor then, for the guest's nested root. What another processor writes there later doesn't change them. This leaves open where the bytes stop: by the code, at the first word that the port refuses. An instruction that's cut off there doesn't decode, so hv-svm gives up on it, too, unless it only steps over it. For that, three bytes after the prefixes are enough, since the processor fetches the instruction itself. The record of a run doesn't have whether the entry kicked its own CPU, whose guest it is, and which bits of IA32_EFER the guest may set. So of those, this says only that some give the next guest, and `Block::route`'s contract says which | hv-svm's `Processor::enter` (`processor::chain::Chain::closes`, over `follows`, `gives`, `tells`, and `enters_as`, with the bytes by `At::decodes` and `At::fetched`), `fetch::fetch` (`fetch::spec::fetched_at`), `Runner::enter_once` (`processor::spec::holds_exit`, and `block::run::regs`'s `finds_debugctl` and `keeps_debugctl`), `Block::route` (`exit::spec::taken_back` and `reported`) |
| hv-virt's interface says of a child's registers what the two backends' contracts say (the rows above on VMX and SVM, and of IA32_SPEC_CTRL under VMX, the one on the CPU's mitigations below), in each register that the backend switches, IA32_SPEC_CTRL among them where hv switches that MSR, but for DR6, and under SVM, for RIP, RFLAGS, and IA32_DEBUGCTL, too. The first run that an entry makes finds what the child's block has for it, of LSTAR, CSTAR, and KernelGsBase under SVM only where that's a canonical address. Each later one finds what the one before it left, or what hv made of that: one of the guest's instructions completed, or its page fault handed to it. An exit that hv can't make itself (`Exit::may_be_made`) is the last run's, and the block then has just what that one left, but for the bits of CR0 and CR4 that hv owns. At one that hv may make itself, it has that, or what hv made of it. And where hv gives up on the last one, it has that, or what it found. An entry that makes no run changes none of these registers | hv-virt's `Processor::enter` (`own`), `Processor::lemma_own` (over `exact`, `loads`, `goes_on`, `takes`, and `left`), `lemma_exact`, `lemma_held`, and `ControlBlock::held`; hv-vmx's `processor::proofs::lemma_own`, hv-svm's `block::run::regs::proofs::lemma_own` |
| On either backend, an entry passes on what the CPU holds in the registers that hv switches itself around a child's runs and the backend leaves alone: XCR0, the XSAVE components that a child may have, IA32_TSC_AUX, and IA32_XSS, and under VMX, the SYSCALL MSRs and IA32_KERNEL_GS_BASE. The first run that the entry makes finds there what the CPU held when hv made the call, each later one finds what the one before it left, and the CPU then holds what the last one left. If the entry makes no run, the CPU holds the same as before. Of XCR0 and IA32_XSS, it always does: only XSETBV, which exits, leaves another value in the first, and a child's block has its writes of the second exit, too (T3). A token says what the CPU holds there, which no verified code can make or change, nor make untrue: hv-intrinsics' functions that write these registers don't let verified code do so, and the trust report keeps the ones that run a guest to the two backends' entries, which take the token along. That hv's other code writes them only beside the token is by review (below) | hv-virt's `held::Held`, `held::software`, and `held::keeps`, `Processor::enter` (`passes`), and `Processor::lemma_passes`; hv-intrinsics' `cpu::xsetbv`, `cpu::xrstor`, and `msr::switched`; hv-vmx's `run::soft_spec::passes` and `writes_exit`, over `RegFile::enter_checked`; hv-svm's `block::run::regs::passes` and `unwritten`, over `Block::run_raw` |
| In a dispatch, a child's VP runs on its own registers, in what the row on hv-virt's interface says of a block (`Processor::lemma_own`), and with its exceptions. An entry's first run finds what the block in hv's record of the VP has, and at an exit of the VP's own, that block then has what the entry's last run left. Under SVM, it has the SYSCALL MSRs and KernelGsBase, too, which come from the record's own list, and go back there (the next row). What hv changes in the record between two entries, the run's steps say (T7). The runs of guests that the CPU makes in the dispatch are exactly the ones of the entries that these steps have, in their order. So hv makes no entry that the steps leave out, and none of another VP, and the steps have no exit of the VP's own that no run of it made. This doesn't speak of a run that a machine check ended, which stops hv | hv-vp's `child::run` and `dispatch::dispatch` (`child::runs::on_own` and `all_on_own`, `dispatch::ran::on_own`), over `child::steps::Steps::entries` |
| In a dispatch, a child's VP also runs on its own values in the registers that hv switches itself around its runs: XCR0, the XSAVE components that a child may have, and `switch::SWITCHED_MSRS`, but for the five of these MSRs that VMLOAD loads under SVM. As the dispatch's run begins, the CPU holds what hv's record of the VP has for each. Every entry's first run finds there what the last run before it left, but for XCR0 and IA32_XSS, in which it finds what the record has: the VP leaves both as it finds them, and where an exit of its own asks for another value, hv sets that in the CPU and in the record alike. After the last run, the record has what the CPU held in all of these, but for the components that the VP's CPUID doesn't enable. Those five go from the record into the VP's block before the run, and back from there after it. And the CPU then holds what it held before the dispatch, the root's. This stands on the contracts of the four functions of hv's glue that write these registers, which are trusted (below) | hv-vp's `child::Host::enter`, `leave`, `xsetbv`, and `clear_xss`, in the words of `switch::held` (`switched_in`, `stands`, `given_back`); `child::own::handle` and `child::run` (`child::runs::ran_own`, `switch::held::Switched`); `dispatch::dispatch` (`dispatch::ran::Ran::ok`, `on_own`) |
| So a child runs on its own registers, and they're the ones that hv-spec's VP has, in each register that a child reaches without an exit (`switch::spec::reachable`), all along a dispatch's run. Where hv enters the VP, the entry's first run finds what hv-spec's VP has there, in the state to which T7 has it follow the run. At the exit, hv-spec's `Run` takes that VP to what the entry's last run left. Both leave out the bits of CR0 and CR4 that hv owns, which a run finds as hv sets them (`record::spec::reg_of`). At an exit that hv may have made itself, `Run` takes the VP to what that run left, or to what hv made of it, or, where hv gave up on the run, to what the run found. After an entry without a run, it takes it to what it had. Under SVM, a later run of the same entry goes on from the one before it. The row on hv-virt's interface says what hv may make of it. And every run of a guest that the CPU makes for the dispatch is one of these. Of a general register, that's the part that its mode has (below). hv-spec's VP has no IA32_SPEC_CTRL and no IA32_DEBUGCTL: a child finds what hv's record has for the first, where it reaches the MSR (below), and under VMX, 0 in the second. It speaks of no register that the two rows above leave out: DR6, and under SVM, RIP, RFLAGS, IA32_DEBUGCTL, and an LSTAR, a CSTAR, or an IA32_KERNEL_GS_BASE that isn't canonical; and the XSAVE components that the VP's CPUID hides. It has one premise: that a record can have what the CPU held in the XSAVE components and the MSRs after each of the VP's runs to an exit (`mirrors`, below), such as T7 takes. So it counts on XSAVEC being able to store that. And it says nothing of a run that a machine check ended. The root finds its own again after the dispatch: what hv switches itself by the row above, and what the backend switches by the rows on VMX and SVM, which speak of every guest | hv-vp's `switch::finds::run::lemma_finds` and `lemma_all`; `lemma_state` and `lemma_run_to`, for T7's states and steps (`switch::follows::spec::at`, `Leg::takes`); over `switch::finds::own`, `finds`, `leaves`, `ends`, `stays`, `goes_on`, and `lemma_told` |
| Every child's control block has the children's filter, and T3's table says that the processor exits exactly where a block's filter says | hv-vp `record::spec::child_exits`, in `Record::wf`; hv-vmx `Bitmaps::fill`, `Block::new`; hv-svm `Maps::fill`; each backend's `lemma_filter_exits` |
| A child reaches IA32_SPEC_CTRL without an exit only on a CPU that switches the MSR at its entries. Where the children's filter lets them reach it, a dispatch refuses any other CPU before it looks at the VP, and each entry of a child asks for this again. That the filter that the dispatch asks for (`Blocks::child_filter`) is the one that the children's bitmaps or permission maps hold is the word of hv's glue, which makes it and each CPU's mitigations from one value, so that no dispatch is refused for it | hv-vp `dispatch::dispatch` (`Refusal::Cpu`), by `vps::Blocks::filter`, which every parked record's block has (`Record::parkable`), and `switch::proofs::lemma_spec_ctrl_apart`; hv-virt's `Processor::enter`, which requires it, and `Processor::spec_ctrl_switched` |
| At an exit that reaches past a child's registers, hv takes only a value that the VP's CPUID and the CPU allow, and at a MOV to CR4 only enables whose features hv offers children and the CPU has, whatever the VP's CPUID says (docs/abi.md, "Registers") | hv-vp `child::own::handle` (`own::spec::effect`); `exits::xsetbv`, `mov_to_cr0`, `mov_to_cr4`, `pred_cmd`, `loadable`, `msrs_loadable` |
| Where a child's WRMSR to IA32_PRED_CMD asks for an IBPB, and hv serves that exit, hv calls the function that issues it, once, before the child runs on, and calls it for nothing else in the child's run. An IBPB leaves nothing in a register, so the run keeps a log of these calls, which no verified code can make anew. The log has the run's entries, too, each by the check whose token it uses up (`Host::refresh`). It also has the run's calls that tell hv's glue of each entry (`Host::entering`), of each exit that reached the processor (`Host::exited`), and of each NMI's exit, one that the backend gave up included (`Host::nmi`). Before each entry's check, it has a look of the entry's own for what ends the run, which found nothing: the opening of the CPU's entry gate, which found it open already, or opened it and found nothing owed to the root on the CPU (`Host::reopen`), and then no flush's mark on the VP (`HeldBus::is_stale`), so the run follows the gate's order (#3213). At each exit, it has the host's answers to what decides where the exit goes, before anything else there: whether the partition's MSR policy covers an MSR (`Host::covered`), the hypercall MSR's mirror (`Host::page_read`), and whether the partition's hypercall policy lists a VMCALL's code (`Host::fast_call`), and it has the read of a page's MSR that a child's RDMSR of one asks for (#3292). It has exactly the calls that the run's steps ask for, in their order. That hv made each entry in which the VP ran, the CPU's own record shows (above). That the function issues the IBPB is trusted (below) | hv-vp `Host::ibpb`, `Host::refresh`, `Host::entering`, `Host::exited`, `Host::nmi`, `Host::reopen`, `HeldBus::is_stale`, `Host::covered`, `Host::page_read`, `Host::fast_call`, `child::steps::entered`, `child::steps::looked`, `child::steps::Asked::calls`, `child::spec::served_calls`, `child::own::handle` (`own::spec::calls`), `child::run` and `dispatch::dispatch` (`child::calls::Calls`, `child::steps::Steps::calls`) |
| hv chooses the mitigations that each CPU's enumeration calls for, and the CPUs that its checks let run children are the model's, given that boot's record takes them from the same enumerations (`Enumerations::of`) | hv-vp `mitigation`: `Enumerated::choose`, `SpecCtrl::shared`, `fits`, `covers`, `Enumerated::runs_children`; `dispatch::cpus::proofs::lemma_child_cpus`, `lemma_unavailable` |
| Each run of a guest gets what its CPU's mitigations ask, as they were when hv called `Processor::enter`, which hv's glue handed over (`Cpu::set_mitigations`): the switch of IA32_SPEC_CTRL between hv's value and the VP's, and for a child only, the others. hv wrote its own value to the MSR as it took the mitigations. The CPU's entries count on that write, wherever they leave the MSR alone, until the trampoline first writes hv's value back. A child's block counts as a child's at every entry, and the root's never does. Under SVM, that and the VP's value are the block's at its VMRUN, as T3 has it. Where hv switches IA32_SPEC_CTRL, the guest finds its block's value there, and the block then keeps the one that it left, for the VP's next run, or its own from before, where hv puts it back (under SVM, by the row on its registers, above). What the trampoline does with its `Switch` is trusted (below) | hv-vmx's `Processor::enter` (`processor::spec::entry_ran`, `run_of`), `Cpu::switch`; hv-svm `Block::run_raw`'s precondition (`block::run::spec::switched`, in `Prepared::of`), `Runner::switch_for`, `cpu::Setting`; in both, `cpu::spec::switch`, `Cpu::set_mitigations` (`cpu::spec::wrote`) |
| On AMD's CPUs, by hv-hwspec's models of speculation, with the mitigations that hv chooses, and where hv names no gap (`Enumerated::gaps`, `srso_window`): a guest's training steers no indirect branch of hv's after the trampoline; a child's training mistargets none of hv's steps after the exit's IBPB; no return of hv's after the trampoline goes where the child, or its training, pushed; a child can't infer through TSA what the host left; and hv's steps after the trampoline don't run ahead of its LFENCE. Given that the CPU is as hv enumerated it, and keeps the settings that hv wrote and read back (`mitigation::spec::runs`), that hv's IA32_SPEC_CTRL sets IBRS only where the CPU can hold it, as `SpecCtrl::shared` ensures of the CPUs that have the MSR (#3053), and that the trampoline runs the steps that its row in TRUSTED.md gives | hv-vp `mitigation::proofs`: `lemma_branch_target`, `lemma_btc`, `lemma_return`, `lemma_srso`, `lemma_tsa`, `lemma_lfence`, `lemma_gaps` |
| On the same terms, after DispatchVp's IBPB at a partition change, the first guest's training steers no indirect branch of the next guest's and mistargets none of its steps, and no return of the next guest's goes where a child, or its training, pushed | hv-vp `mitigation::proofs`: `lemma_change_steer`, `lemma_change_btc`, `lemma_change_return`, `lemma_change_srso` |
| A child's record holds its VP's registers in the model, given `record::spec::determined`, which every parked record has, and a running one at each of its entries and exits: hv owns its bits of CR0 and CR4, and they are as hv sets them. Records with the same view plan the same, as a record's invariant has its event to redo well formed (`redo_wf`): a software event's length is below 16, which a run keeps, as each backend hands back an event of such a length if the one that went in had one | hv-vp `switch::view::lemma_loaded`; `switch::alike::lemma_same_view`, `lemma_same_plan`; stage B: `switch::stage_b::lemma_same_plan_b`; hv-vp `Record::wf`, which a child's run (`child::finish_exit` and the other exit handlers) and `vps::regs::write` keep; hv-virt `Processor::enter`'s `len_fits` postcondition, proved by hv-vmx's `exits::decode` and hv-svm's `processor::enter` |
| hv owns a child's CR0.PG, and a MOV to CR0 that switches paging, or one to CR4 that exits, leaves the registers that hv-hwspec's model gives. hv then drops what the CPU holds of the VP's guest-linear translations, at least where the MOV would | hv-vp `child_exits`, `exits::mov_to_cr0`, `mov_to_cr4`, `switch::cr_exit::lemma_cr0_written`, `lemma_cr4_written`; `child::handle_exit` (`child::spec::paging_flushed`) |
| Under SVM, once hv has changed a guest's CR0, CR3, CR4, or IA32_EFER in a way for which the APM has a VMM flush, or a processor flushes by itself, the guest's next entry takes a fresh ASID, under which the processor caches nothing by hv-hwspec's model. So the guest finds nothing in the TLB that it cached before the change. That's so whatever hv changed them for, be it a guest's write that it completes, a VMM's call, or an INIT. If the gate holds that entry back, the entry after it keeps the ASID, which no VMRUN has used: that's by construction, not proved | hv-svm `Block::is_canonical` (`flush_due`, `asid_suits`), which every entry needs, `asid::spec::must_flush`; `Block::write`, `Block::put_back`, `Block::run` (`spec_suits`); `asid::Pool::assign` (`unused`), `Cpu::assign`, `Runner::prepare_entry` (`cpu::Permit::fresh`, `asid::Tag::of`); `asid::proofs::lemma_fresh` |
| A child's IA32_DEBUGCTL stays 0 | hv-vp `record::spec::determined`, which the run's loop keeps; `exits::write_debugctl`, `switch::msr_exit::lemma_debugctl`; hv-virt `Processor::enter` |
| A child's CPUID, its control-register accesses, and its accesses to reference time's MSRs are answered as the model answers them, given what the glue reads of the TSC | hv-vp `exits::cpuid::lemma_cpuid_result`, `switch::cpuid::lemma_cpuid_return`; `switch::cr_exit::lemma_cr8_read`, `lemma_cr8_written`, `lemma_cr0_written`, `lemma_cr_refused`; `child::read_only_value`, `switch::answered::lemma_own_regs`; hv-partition `Partitions::write_page_msr` |
| A finalized AssertVirtualInterrupt's return follows from the VPs as its scan's visits find them | hv-spec `lemma_t6_scan_returned`, `interrupt::scan::reads::lemma_execution_scan`; hv-hypercall `lemma_t7` |
| At an exit that hv handles itself, it leaves the registers that the model gives, given the backend's report of the exit; two facts of a parked record that the run keeps (`features_hosted`, `limits_ok`) are its statements | hv-vp `switch::effected::lemma_effected_regs`, `child::handled_itself`, `record::Record::parkable`; for an exception, `switch::reflect_exit::lemma_injected_regs`, `lemma_shutdown_regs` |

- **On main.** T6's statement over the child's view, which the owner approved on 2026-12-03 (#994, spec-model), as
  three facts proved for every step: every step acts alike on states that the child can't tell apart; every step
  that it doesn't take part in keeps its view; and what hv returns for a call on its behalf doesn't depend on other
  partitions' registers. T6 as first stated, that two states that differ only in the registers of VPs outside a
  child still differ only there after the same step, stays as a lemma about the model. The obligation that it
  leaves hv can't be met: it asks that hv's choices in every step ignore other partitions' registers, yet hv's
  choices in another partition's steps, such as the event that it injects there, that partition's exits, and the
  outcome of GetVpState or DispatchVp on its VPs, depend on that partition's registers, as they should. The
  restatement asks only that the choices in the steps that the child takes part in depend on its view and the
  step's inputs. What a child observes of a state, its view (`theorems::observe`, #981): its partition, with its
  VPs' architectural state, activities, run states, pending events, CPUID tables, and run pages, and its address
  space, phase, properties, MSR and hypercall policies, hypercall page, and remote flushes (#1162, #1163, #1164);
  the CPUs that run its VPs; its device domains and their devices; the interrupt routes to its VPs; and the
  platform. The proofs over that view (#983, #985, #988, #993), which cover the hypercall page's and the remote
  flushes' steps too (#1163, #1164), and the VP index's and reference time's (#2348). hv's own
  choices as functions of the child's view, the step's inputs, and the resource channels below, spec-model: a new
  partition's identifier, from the identifiers in use, and a refused map's reason, which also reads the frame table
  and the VPs' run pages (#979); of the Stats counts, the mapped pages, which are the child's address space, and the
  pool frames, which hold its tables and its VPs' records (#1019, #1020, #1021); and where a rep call stops to continue
  later, which the clock's answers decide, besides the reps' own results, which the call's inputs, the child's view, and
  the resource channels decide (#1024); and CreateVp's and SetVpCpuid's refusal reasons, in the implementation's order
  of checks (#997). The values that each VP register takes (#801, world-switch), and the CPU-support model behind the
  CPUID policy (#812, #823, hv-abi-v0 and hypercall-core), which offers children IBRS and IBPB again now that hv
  decides their IA32_PRED_CMD (#1304, #839), and LA57 (#864), hv-abi-v0. What a child's block must give hv,
  virt-arch-abstraction: hv owns CR0's CD and NW and CR4's KL, CET, PKS, UINTR, and FRED (#646), and CR4.MCE, which it
  keeps set (#3183), CR8 accesses exit
  (#591), and a block reports which bits of CR0 and CR4 hv owns, with what the guest reads of them, and its nested
  root (#766), so that the register calls and DispatchVp's register page report what the child reads. hv-virt's docs
  say which instructions a child runs natively, and why they reach only its own state (#655): the user-wait
  instructions raise #UD, which turning user wait off in children's blocks gives (#651, vmx-enable), and XSAVES and
  XRSTORS run under the child's own IA32_XSS, which the world switch has to load (#636), with #651's all-ones
  XSS-exiting bitmap as a backstop, which every canonical block of a child's has (`Block::is_canonical`, #3053), and so
  does each of its entries (`processor::spec::entry_ran`, #3025): by hv-hwspec's model, a child's XSAVES and XRSTORS
  exit wherever they name a component that IA32_XSS enables, should it ever hold the root's value
  (`block::proofs::lemma_xsaves_exits`). hv-vp's split of the registers that it lists as those that a child reaches
  without an exit, on either backend: which ones the processor's transitions switch, by hv-hwspec's models of them,
  which the backend's own code, and which hv-vp (#636, #3028). That they do isn't part of it (below). Each CPU's choice
  of speculation mitigations (#638),
  world-switch. The children's intercept filter, which every child's control block shares: a child reaches natively only
  the MSRs on the split's list, IA32_XSS excepted (#1302); and hv's decisions at the exits that reach past a child's
  registers: XSETBV within the components that the VP's CPUID enables, a MOV to CR0 whose CR0 never sets CD or NW
  (#1296), and IA32_PRED_CMD as IBPB, with addresses checked for the CPU's width (#1304), world-switch. Each CPU's
  speculation mitigations, which hv-vp's verified `mitigation` module chooses, and trusted glue applies, the
  branch-history clear in hv's NMI entry included. IA32_SPEC_CTRL is switched wherever a CPU has the MSR: a CPU that
  lacks it where another has it, or a late one that has it where hv leaves the MSR alone, runs no guest
  (`SpecCtrl::shared`, `SpecCtrl::fits`, #728), world-switch. The module reads AMD's enumeration too, CPUID
  80000008H:EBX's IBPB and IA32_SPEC_CTRL controls, which `choose`, `SpecCtrl`, and `same_controls` take with Intel's,
  and which Intel's processors leave clear (#1341), world-switch. On AMD, hv's choice of its own IA32_SPEC_CTRL value is
  one that every CPU with the MSR can hold (`SpecCtrl::shared`, #1391), and it sets IBRS exactly where they all can
  (#3053), vp-regs. The SVM glue that loads it, and AMD's other mitigations, are M8's
  ([across the theorems](#across-the-theorems)). The map from a parked VP's record to hv-spec's model of the VP
  (`Record::view`, #912), a definition that the VP port's reads of the record agree with (`record::spec::lemma_view`),
  world-switch. A child's record holds its VP's value in the model for every register that the child reaches, but for
  IA32_SPEC_CTRL and IA32_DEBUGCTL, which the ABI doesn't name and which take the VP's own values, given that hv keeps
  its bits of CR0 and CR4 as in every parked record (`record::spec::determined`; `switch::view::lemma_loaded`, #1013),
  spec-model. So two such records with the same view hold
  the same values, and hv plans their next entries from the same delivery to redo, blocking, and task priority, so the
  event that hv injects follows from injection planning's guarantees (#222) from inputs that are the child's view
  (#1014). A child's IA32_SPEC_CTRL value never reaches a CPU that lacks one of its bits: DispatchVp runs children only
  on the CPUs whose IA32_SPEC_CTRL controls are the boot CPU's (`Enumerated::same_controls`, #1341) and, on AMD on bare
  metal, that are at or above v0's floor, Zen 2 (`Enumerated::runs_children`, #1497, vp-regs), and whose offered
  speculation facts are too (#1587, #1622, vp-regs), which each CPU records as it applies its mitigations
  (`mitigation::runs_children`, #1325), and the glue, which is trusted, checks before every run (#774), world-switch, as
  the owner confirmed on 2026-12-04. hv owns a child's PG too, which
  #1025 adds to hv's CR0 bits, and emulates every paging switch, as the owner
  confirmed on 2026-12-03 (#1025); a child's IA32_DEBUGCTL stays 0, its LBR and BTF writes ignored, since hv switches no
  LBR stack and a child's view has no DEBUGCTL (#1249, under the owner-confirmed rule of 2026-12-04, 12:55Z); and the
  exits that hv handles itself in verified code: a child's CPUID, answered as the model's `exit::cpuid_result` from the
  VP's table and the bits that follow its registers (#1083), and its control-register accesses, MOVs to and from CR0,
  CR4, and CR8, which hv-vp's run handles as hv-hwspec's model of the instructions says, with #1025's emulation of
  paging switches (#1283), world-switch, and its reads of the VP index's, the TSC frequency's, and the reference
  counter's MSRs, answered as hv-spec's `time::time_value` where the run's inputs are the model's
  (`child::read_only_value`, #2349), and its accesses to the reference TSC MSR, whose write the partition table takes as
  `time::tsc_page_write_valid` says (#2350, #2351), hyperv-enlightenments. In the model, AssertVirtualInterrupt's
  choices, its receivers with their lowest-priority pick, what each takes, and its wake set, read only the VPs of the
  partition that it names, and its effect follows its output (`lemma_observed_interrupts`, `lemma_agree_delivered`,
  #2045). After finalization the call is a scan of the partition's VPs, one hold at a time (T7), with no single state's
  output for `t6_returned` to compare, so T6 states its return over the scan (`t6_scan_returned`, #2260): two scans that
  start in states that the child can't tell apart, and whose visits find its view alike as far as both run, visit the
  same VPs in the same order and equally far, hold them alike, and return the same wake set and empty-destination flag,
  whatever receipts each took. A scan visits its partition's members in ascending index order and skips none below the
  last that it visits, so which VPs it visits follows from the membership, and where a lowest-priority scan stops from
  the VPs as its visits found them. Each hold is the visited VP as its visit found it, a receiver's drop follows from
  the receiver alone, and T7's `execution` returns what its scan gives (`interrupt::scan::reads`).
  `lemma_t6_scan_two_vps` shows that the clause applies: for any two states that meet the lemma's premises, which it
  assumes rather than builds (hv's invariant, the root calling, a valid NMI that names both of a finalized child's VPs,
  0 and 1, VP 0 halted, and states that differ only in other partitions' registers), it gives two scans that meet the
  clause's premises and wake VP 0. The new clause awaits the owner's review with T1–T10's statements (#2100). hv's
  finalized return is T7's `execution` with the holds that hv took (hv-hypercall's `lemma_t7`, #2049), so the clause
  holds of hv's return too (#2635). The exits that a child makes and hv handles itself, refined to the model's
  `exit::handled_effect` (#2232, world-switch), on which DispatchVp's T7 (#2231) rests for their registers. Its inputs
  are the exit, its report, the VP's registers, its CPUID view, its partition's policy, the platform's backend, and
  whether the VP is the root's, which T6's `lemma_t6_handled` shows two agreeing states share. For a child,
  `exit::handled::child_effect` defines the exceptions that hv raises (#UD, and #GP for RDPMC), the instructions that it
  completes (INVD, WBINVD, PAUSE), and the exits that only interrupt the VP, and `exit::handled::reflect::reflected`
  defines the exceptions that hv reflects, as hv-virt's `reflect::reflection` decides them: the delivery's records, a
  double fault, or a shutdown with no pending interruption (`reflect::proofs::lemma_shutdown`). `exit::handled::msr`
  defines XSETBV and the MSRs that hv serves itself (DEBUGCTL, SPEC_CTRL, XSS, PRED_CMD, MTRRCAP, SYSCFG, and the
  MTRRs), accepting a write by SetVpRegisters' rules over the VP's CPUID view (`msr::proofs::lemma_xsetbv_valid`).
  `exit::handled::cr` defines the CR accesses that exit: CR8's for a stage A VP, and MOV to CR0 and CR4 by hv-hwspec's
  `cr` model, for CR4 with the features that hv offers children and its CPUs have (`cr::child_cr4_features`), so that hv
  refuses each bit whose feature it hides, which no CPUID table allows either (`cr::proofs::lemma_cr4_settable`,
  `lemma_refused_disallowed`). hv-vp's `switch::effected` proves that the registers that hv's run leaves for each such
  exit (`child::Exited::effected`) are the ones that `handled_effect` gives (`lemma_effected_regs`), over the record and
  over its stage B model, from the lemmas of `switch::msr_exit`, `xsave_exit`, `cr_exit` and `handled` below;
  `switch::reflect_exit` proves the reflected exceptions' (below), and `switch::answered` the exits that take steps of
  their own.
  The proof takes the backend's report of the exit as hv-spec reads it, in VMX's format (#2232): the exit's basic
  exit reason and, where the exit has them, its qualification's fields, its interruption information and error code,
  and its guest-physical and guest-linear addresses (hv-virt's `Exit::described`). **The exit that hv handles,
  forwards, or shuts a VP down on is the one that the processor reported, on both backends (#3027).** hv-virt's
  `Processor::enter` ensures three things of the exit that it returns and of the report that it leaves in the block:
  - the exit is the one that the report describes (`Exit::described`);
  - the report is the processor's, by a predicate that each backend defines (`Processor::took`, below);
  - an unsupported exit, on which hv shuts a child's VP down, has a reason: no exit that the block allows fits the
    report (hv-virt's `exit::spec::unfit`), as a task switch's doesn't under VMX, since hv-virt has no exit for it,
    or the backend gave the run up for one of the reasons that it lists (`Processor::gave_up`, below).

  hv-vp's run takes all three wherever it acts on the exit (hv-virt's `processor::returned`, against the block that ran
  to it): the run's exits that hv handles, forwards, or shuts a VP down on (`child::finish_exit`, `handle_exit`), a
  stage B VP's access to its vLAPIC (`child::vlapic_access`), the held-back entry and the machine check that stop the
  run (`child::enter_run`), and a forwarded exit, a shutdown, and an exit after which the run goes on without a step of
  the model's, for the proofs (`child::exited`, `shut_down`, `went_on`), so that the run can't swap the exit for another
  after the entry, an unsupported or a held-back one among them (#3027). It states `described` of the report wherever
  else it acts on the exit: a stage B VP's HLT (`child::halting`), the exits that hv handles itself
  (`child::handled_itself`, `reflected_shut`, #2787), and a stage B VP's access to its vLAPIC, which also names its
  exit: a nested fault at the page's address, in its direction, of a read or a write rather than a fetch, by the
  instruction rather than an event's delivery, an access to an APIC MSR, or a MOV of CR8 with its register
  (`child::accessed`, `Accessed::named`). At an access to its xAPIC page, the MOV that hv serves is the one that it
  fetched at the VP's RIP after this exit: the step's bytes are made of words that hv-vp's port read on the CPU that
  runs the VP, after the runs of guests that the CPU had made by this exit (`child::spec::page_op`, over
  `child::fetch::spec::fetched_at` and `word`, and `child::steps::dated`, #3304). The backends' predicates:
  - **VMX.** The report is the values that VMREADs of the VM-exit information fields gave, each from its own
    (`processor::spec::took`, from `run::spec::read`, on hv-intrinsics' `vmx::gave`, which only a VMREAD of that field
    ensures, #3045). The guest state that the decoder reads is what VMREADs gave, too, and the block then holds it as
    hv-virt sees it (`processor::spec::holds_read`, from `run::spec::read_back`, #3169). Both are what this run's exit
    left in the VMCS, by the processor's own record of the run (`processor::spec::recorded`, over `run::Run::saved`,
    #3026). In that state, hv puts back the bits of CR0 and CR4 that it owns, and drops blocking by NMI exactly where
    the exit cut an NMI's delivery short. CR2, DR0 to DR3, DR6, and the general registers but RSP don't come from a
    VMREAD, but from the processor itself (above). The decoder proves `described` from the report for every exit that it
    decodes (`exits::exit`, `msr`, `port_io`, #3051), and `took` keeps what it proves that `described` leaves open: a
    nested fault is never `reserved`, with a linear address exactly where the qualification's bit 7 says that one is
    valid, an MSR exit's MSR is the one that the saved ECX names, and an LMSW's source is in the qualification's bits
    31:16 (`exits::decode`); a decoded exit is never a held-back one or one that the decoder declines, has the exit
    reason that the processor reported, and is unsupported where the IDT-vectoring information is valid but names no
    event that the decoder reads. It calls an exit unsupported only where no exit that the block allows fits the report,
    or where it declines it, as a failed entry, a delivery that it can't read, or ENCLS or the preemption timer with
    their controls off (`exits::declined`, #3109). `enter` keeps the reason for every other unsupported exit, with its
    evidence (`processor::Gave`, `processor::spec::gave`, #3116): an access to a control register that the block allows
    but hv doesn't take, with the reason and LMSW source that the decoder read; a shadow that fails the entry checks or
    uses a field that `run::run` doesn't write; a saved state that isn't in hv-virt's form or fails the checks; or a
    child's run that set a bit of its IA32_DEBUGCTL, halted it, or shut it down. For the last three, `enter` puts the
    block back and gives the unsupported exit whose payload is `u32::MAX`, with the exit reason of the exit that the
    processor took, or 0 where no exit reached it. An exit that reports a machine check during the entry is that machine
    check, never an unsupported exit, and keeps only its basic exit reason, since the entry left the guest as it was; an
    exit with any other reason ran the guest (`Exit::entered`). An NMI's exit, and a machine check's, is reported as
    one, or the processor says that it gave it up (`processor::spec::said`, #3184), so that hv's run acts on it all the
    same.
  - **SVM.** The report is the exit that the VMCB's fields decode to, not the one that hv decoded
    (`processor::spec::took`, #3098): the exit that `Block::route` routed last in this run, from EXITCODE, EXITINFO1,
    EXITINFO2, and DR6 by `exits::decode`'s contract, against hv-hwspec's `svm::exit`, or from the instruction at RIP by
    `insn::complete`'s, which says which access or call it completed and what it wrote (`insn::spec::step`, whose `kind`
    ties each exit code to the instruction, #3057). The block keeps what it read of the exit (`block::exit::Routed`,
    `block::exit::spec::exited`, `source`, `found`), and which exit ends the entry's step rather than being the step's
    own (`stepped`, #3070). Or the exit is one that hv-svm makes itself (`processor::spec::made`): the NMI window at an
    entry, the #DB that the entry would raise, hv's NMI after a route that enters again, the gate's hold before the
    run's first VMRUN, and the exits where the run gives up (`processor::spec::gave_up`). The first two are for the
    guest that the run's start, or its last route back into the guest, left (`Routed::guest`), once the entry has taken
    a pending #DB (`processor::spec::at_entry`, `debug_taken`). The window is only for an entry that goes ahead, with no
    #DB to report instead (`enters`). So neither takes the place of an exit that `route` reports; the window doesn't go
    ahead of a pending #DB; and the #DB was pending, with the conditions that its detection leaves in DR6. The run
    clears the route at its start, and records how far it got in the block (`block::exit::End`), each reason only with
    its evidence (#3119): an exit that it gives up on has the code of the exit that `route` routed last, which `route`
    put back (`Refusal::Route`), or which the run refused for the state that the route left, which fails the entry
    checks (`Checks`) or loses what a child's guest keeps (`Kept`), or as a reported exit that didn't enter
    (`NotEntered`), with that evidence on `Runner::give_up`'s contract, since the put-back discards that state; a broken
    VMRUN's has the code in the VMCB and what broke it (`End::Broken`, `processor::spec::broke`): the code, the VP's
    IA32_SPEC_CTRL that it left, or the bits of CR0 and CR4 that hv owns; one that ends the run once it has taken a
    pending #DB needs the block to fail the checks then (`End::Debug`); and hv's NMI and the gate's hold need the run to
    have been held (`End::Held`), which only the gate's `Ran::Gated` and hv's wiring's `Reentry::reenter` record, the
    gate's hold only with no route back into the guest (`reentered`), so that a hold at a reentry reports hv's NMI
    rather than discarding what the guest ran. `Processor::gave_up` adds the unsupported exit that `exits::decode` found
    and `route` reported. `route`'s own `PutBack` has no finer reason: it is the safe side, where the exit pipeline
    doesn't take the exit. An exit that `route` reports leaves the block with exactly the guest that the exit left, once
    what hv-svm's entry did to RIP, RFLAGS.TF, and DR6.BS is undone (`block::exit::spec::exited`), but for the blocking
    of NMIs, which ends where the exit cut an NMI's delivery short (`reported`, #3201). An exit that `route` takes back
    into the guest without a report is one that hv finishes itself, and `route` says exactly which guest goes back in
    (`block::exit::spec::taken_back`, #3167). It's hv's own: the NMI by which hv kicks its own CPU for an NMI window,
    IRET's while hv tracks a blocked NMI, or one that only a step of hv's caught. Or it's an SMI's, which only a child
    takes, or that of an instruction that hv completes, or that raises an exception or an event for the next entry to
    deliver. `route` plans one event at most for that entry: the one whose delivery the exit cut short, the exception
    that the step caught, or what the instruction raises. The run then goes in with exactly the guest that `route` left,
    or that it started with, once it has taken a pending #DB, and with no step but one that it armed on that guest
    (`processor::spec::goes_in`, which `Runner::enter_route` requires). By the VMRUN's own record, that's the guest and
    the step of each VMRUN whose exit the run then routes (`processor::spec::exited_from`, which `Runner::after_exit`
    requires). An exit that the run gives up on keeps its code, so the processor says where it was a machine check's
    (`processor::spec::gave_up_on`, #3184).

  Some of it holds by construction. hv-vmx's `Invalid`, `Unfit`, and `Unkept` name states that the code records, so
  `gave` says that some such state failed its check, not that it was this run's. hv-svm's `End::Held` comes from control
  flow, since the gate isn't modeled. Only `Block::route` and the run's start write hv-svm's record of its run
  (`block::exit::Routed`), but for its `end`, which the run writes where it stops (`Block::set_end`). That's a review
  fact, since a false record of anything but the exit would verify. A false report wouldn't: what an `enter` reports
  with its last exit is what that exit gives, with the bytes that hv-svm fetched for it (`processor::chain::tells`,
  #3287). The exit in the record is proved to be the one of the last VMRUN that this `Processor::enter` made, whose own
  record has the VMCB's control area as the VMRUN left it (hv-virt's `Run::exit`): the exit that `route` read last, with
  its EXITCODE, EXITINFO1, EXITINFO2, and EXITINTINFO and the interrupt shadow, or, where a VMRUN broke, the code in
  `End::Broken` (`processor::spec::recorded`, #3026). Only VMEXIT_INVALID there rests on the code: a VMRUN that the
  processor refused is no run, so no record has it. By T8, hv makes no VMRUN that hv-hwspec's checks refuse. That VMREAD
  and VMRUN do what they name is trusted (below).

  hv-spec's exit itself is hv-virt's `model_exit`'s (`switch::effected::modeled`). Of the record's facts that the
  proof takes, the run states `child_guest`, `determined` and `child_exits` (`child::handled_itself`); the two others,
  on the XSAVE components that the child may enable (`features_hosted`) and on the CPUID table's limits (`limits_ok`),
  hold of every parked record (`Record::parkable`, `vps::spec::entry_wf`), the run's loop keeps them, since a run
  keeps the record's limits and CPUID entries (`Record::keeps_areas`), and the run states them too.
- **Not proved.**
  - **Of a few registers, that a child finds what hv-spec's VP has.** In DR6, and under SVM, in RIP, RFLAGS, and
    IA32_DEBUGCTL, a backend's `Processor::enter` says what its guest finds, but hv-virt's interface doesn't (above), so
    neither does the row on hv-spec's VP. And on an AMD CPU, a dispatch may zero x87's error pointers, the addresses of
    its last instruction and operand, and that instruction's opcode, for the VP and for the root, since XSAVEC may store
    zeros for them where no #MF is pending. That a VP finds none of the root's there rests on the CPU: an AMD CPU's
    XRSTOR always loads them only where CPUID Fn8000_0008_EBX[2] is 1, as from Zen 2 on, and hv runs no children on
    older ones on bare metal (`Enumerated::below_floor`).
  - That a record can have what the CPU holds of a VP after each of its runs to an exit, in the XSAVE components and in
    the MSRs that hv switches itself, but for IA32_XSS, as XSAVEC and RDMSR would store it there
    (`switch::finds::run::mirrors`). hv-spec's VP has registers all the time, so the row on it takes such a record, as T7
    does. hv makes one only where the run ends (`child::Host::leave`, trusted).
  - What a guest finds in the bits of its general registers that its mode doesn't have: the contracts say nothing of
    them (hv-hwspec's `regs::gpr_held`). So what this page says of a guest's own registers is about the bits that its
    mode has. Outside 64-bit mode, both manuals leave bits 63:32 of each register undefined. Outside IA-32e mode,
    Intel's leaves all of R8 to R15 undefined, and of XMM8 to XMM15. Intel's also says that R8 to R15 are preserved in
    compatibility mode, so a 64-bit kernel may count on all of them while its 32-bit code runs, and there the contracts
    claim only their low halves. hv's own part is proved in those bits, too: hv hands over the guest's own value of each
    register, all 64 bits of it, and keeps all 64 that it gets back (`given` and `taken` in the record of each run; each
    backend's `Processor::enter`; and for hv-vmx's RSP, which the VMCS holds, `run::Prepared::ok` at the entry and
    `run::fields::holds_left` at the exit). So no other partition's value is in a register as the guest enters. That
    none shows up in the undefined bits later is AMD's word (they "are not a function of the data left by any previously
    running process", APM Vol. 1 §3.1.2.4), and an assumption for Intel's CPUs. The same goes for the vector registers
    that only 64-bit mode has, XMM8 to XMM15 with their wider parts, and ZMM16 to ZMM31: what hv's token for the
    processor says of them (`held::Held`, above) is what the processor holds at the entry and at the exit.
  - What stands at the two ends of the mitigations, which #3025's contracts leave as it was. That hv's glue hands each
    CPU the mitigations that hv-vp chose, and that the trampoline does what its `Switch` says, is trusted. So is that
    the MSR still holds hv's IA32_SPEC_CTRL as a run starts, on which the entry counts: that hv wrote it there first is
    proved (above), but that each exit writes it back is the trampoline's part, and that nothing else of hv's leaves
    another value there is `set_mitigations`' safety condition.
  - Stats' count of a child's interrupts that named no VP, which has no contract, and which the model leaves open: no
    theorem speaks of it, and its tests cover it.
- **Trusted.** The DispatchVp glue's switch of XCR0, the XSAVE components, and the software-switched MSRs, which does
  what its contracts say (`child::Host`, `switch::held`), with IBPB both ways (approved); the general registers and the
  mitigations across VM entries and exits, IA32_SPEC_CTRL's switch among them, in both backends' entry and exit stubs,
  with every path out of hv-vmx's fenced (#665, #1309); what the MOVs of CR2, DR0 to DR3, and DR6 do, and what a VM
  entry and a VM exit do to these registers, the general ones, and the ones with guest-state fields, under VMX
  (`CpuRegFile`, #3017, #3026), whose fields hv then reads as this run's exit left them (`run::read_field`), and the
  MOVs of DR0 to DR3 and a VMRUN under SVM (hv-svm's `DebugRegs` and `Block::run_raw`, #3026); and that VMREAD, VMWRITE,
  VMLOAD, and VMSAVE do what they name. That nothing but the switch writes CR2, DR0 to DR3, or DR6 under VMX, or DR0 to
  DR3 under SVM, while hv runs guests is a review fact, whose names the trust report confines (#3076). No such check
  covers the others.
- **Assumed.** All CPUs share 5-level paging and their CPUID features. The XSAVE layout of the state that hv switches
  for children is checked instead: a CPU that enumerates it differently from the boot CPU runs no children
  (`world::xsave_same`, #774). Microarchitectural channels are out of scope: against them, SMT stays off unless
  `hv.toml` enables it, so partitions never run at once on two threads of one core, and with SMT on, the root's core
  scheduling separates them instead, with a cookie for each partition's VMM, which leaves the gaps that the
  [threat model](threat-model.md#residual-risks-and-known-limitations) lists. On Intel's CPUs, the bits of a general
  register that a guest's mode doesn't have hold nothing of another partition's (above).
- **Open.**
  - The root's exits are one opaque function (`root_effect`, #2788), though `Exit::RootIntercept` carries the CPU's
    answers that hv-vp's `root::spec::step` reads (`exit::Observed`), as free inputs.
  - Resource channels: the pool, the identifier table, the frame table, and the frames of VPs' run pages carry the
    root's decisions, never register state, and lie outside T6, like timing. In the model, a call may fail with
    InsufficientMemory only if it's valid and `needs_memory` (a rep: `rep_valid` and `rep_needs_memory`), and
    `returns_alike` covers validity, so the model's side is proven. Which of those calls hv fails is argued, not
    proven, and stays so: decided provisionally on 2026-12-17, for the owner's review (#2235). The argument is that
    each InsufficientMemory path in hv-partition reads only the inputs below, and none reads a VP's registers:
    - CreatePartition (`create_partition`): the pool, for the new address space's root table (`AddressSpace::new`).
    - CreateVp (`create_vp`): the pool's free frames, four of which hv-vp's `take_frames` takes, each retried once
      if it's frame 0 or at or above 2^40 (`take_one`); and the VP's directory slot, which the call has already
      found empty.
    - SetVpCpuid (`set_vp_cpuid`): no pool frame, but the VP's CPUID table, which the merged entries may overflow,
      and the XSAVE area that the merged components need, which may not fit its page (hv-vp's `xsave::set_cpuid` and
      `table_limits`). That is the VP's CPUID table in the child's view, the call's entries, and the CPU's XSAVE
      layout.
    - MapGpaPages' reps (`map_gpa`, `map_large_rep`):
      - A pending IOTLB drain (`root.drain`). A deposit sets it, and `end_reps` clears it, so hv's dispatcher never
        finds it set here.
      - The pool, for the tables that hv-ept's `Child::map` or `map_large` adds. Which tables those are follows from
        the child's address space and the guest frame, and, for a large page, from whether the child's tables take
        2 MiB leaves (`large_leaves`, from `ChildFormat::params`). Without them, a large page takes one more table,
        of 512 4 KiB leaves. Under VMX that flag comes from the platform: every CPU must support 2 MiB EPT pages and
        enumerate PSCHANGE_MC_NO (`vmx::large_leaves`). Under SVM it always holds.
      - hv-ept's reach bound: `Child::map` and `map_large` fail with `NoMemory` for a host frame at or above
        2^MAXPHYADDR of the child's tables. hv-partition's checks keep the frames below the frame table's limit, and
        fail with Access otherwise (`frame >= table.frames()`, and `limit - frame < LARGE_PAGE` for a large page).
        But its `AddressSpace` port doesn't relate the tables' bound to that limit, so no proof excludes the case.
        hv's glue does: boot stops if the frame table reaches past the root's tables' width (`root::ept::identity`),
        and a child's tables take the width that the CPUs share (`ChildFormat::params`). Under the assumption above that
        all CPUs share their CPUID features, that is the boot CPU's width.
    - DepositMemory's reps (`deposit_memory`): the tables that hiding the frame needs in the root's EPT (hv-ept's
      `Root::hide`) and in the identity domains (hv-iommu's `Iommu::hide`). These come from what's left of hv's boot
      pool, which hands each frame out once (`vtd::PoolFrames`). The pool's capacity matters too (`Frames::deposit`).

    The contracts allow more than this today. hv-paging's `FrameAlloc` has no free count, so its `alloc` may return
    `None` however many frames are left. Every layer above it inherits that freedom, from `PageTable::map` through
    hv-ept's and hv-iommu's managers to hv-partition's ports: each promises only that a failure leaves the mappings
    unchanged. The hides keep more: hv-ept's `Root::hide` and hv-iommu's `Domain::hide` keep any split that they made
    before running out, with its tables' frames, so a failed deposit can change what's left of the boot pool for
    later hides. So the argument says what can influence the outcome, not when a call must succeed. Proving it would
    take an exact failure condition at every layer: about 4 to 6 pull requests across hv-paging, hv-ept, hv-iommu,
    hv-partition, and hv, for a channel that T6 leaves out. If it's ever needed, for example for liveness (a deposit
    of k frames lets a map succeed), the first step is a free count on `FrameAlloc`, whose `alloc` returns `None`
    exactly when the count is 0.

## T7: hypercall correctness

| What's proved | The statement |
|---|---|
| A completed call but DispatchVp is one step of the model, over hv's copy of the input page, or, for a finalized child's AssertVirtualInterrupt, the sequence of its holds | hv-hypercall `vmcall::handle` (`vmcall::spec::handled`, `ran`, `scan_ran`), `vmcall::proofs::lemma_t7` |
| Each call but DispatchVp is decoded as the model decodes it, its status is one that the model explains, and hv's copy of its output page holds the model's encoding, but for Stats and LogRead, whose bytes the model leaves open | hv-hypercall `vmcall::spec::handled`, `wrote`, and `encodes` for RAX and RCX; hv-spec `abi::explain::proofs::lemma_explains`, `lemma_rep_explains` |
| A rep call that stops at its time bound took a step, and continues with another | hv-hypercall `rep::run` (`clocked`) |
| Stats' bytes for hv, for a child, and for the frame table are the counts of the model's state: its children, the pool's frames and its free ones; the child's VPs, mapped pages, and pool frames; and the frames of each class. A Stats that succeeds returns its scope's layout's length: 32 bytes for hv, a child and a VP, 16 per exit reason and for the other exits, and 56 for the frame table. Under SVM, each exit is counted at the VMX reason of its kind | hv-hypercall `call::diag::run` (`call::spec::stats_output`), `DiagCalls::hv_stats`, `frame_stats`, `partition_stats` (`handler::spec::hv_counted`, `frames_counted`, `partition_counted`); hv-partition `Partitions::counts`, `census`, `partition_counts`; hv-vp `stats::svm_reason` (`stats::spec::vmx_reason`) |
| The partition, memory, VP, register, state, CPUID and policy calls change hv's table as the model's calls change its state, and fail as they do | the contracts of hv-partition's `Partitions`, and of its forwarders in `dispatch`, by hv-hypercall's `handler::spec::simple_ok`, `simple_failed`, `rep_ok`, `rep_failed`, `vp_single`, `vp_scanned` |
| hv takes for a child only the CPUID tables, MSR policies and register values that the model allows, and it can handle every child's MSR policy | hv-vp `vps::policy::check`, `handles`, `default`, `vps::policy::cpuid::supported`, `allowed`; hv-spec `lemma_handleable_msrs`, `lemma_supported_allowed`, `invariant::inv` |
| The DMA fault drain returns a fault that an IOMMU recorded, and clears that record and no other: under VT-d, the fault that a unit's fault-recording register held, whose F bit it clears; under AMD-Vi, the event in the entry at the head of an IOMMU's log, which joins the entries that it took, with that head, and past which it moves the head, which it writes, once, to that IOMMU's head pointer register, and to no other's. If it returns no fault, it clears no record, and moves and writes no head; nothing says that a drain that returns nothing had nothing to return | hv-partition `Partitions::next_fault` (`Iommu::took`); hv-iommu `Iommu::next_fault` (`Iommu::took`), `Unit::take_fault`, `fault::take_fault` (`fault::spec::took`); `AmdVi::next_fault` (`AmdVi::took`), `events::take` (`Log::took`), through `Log::entry`, which alone makes the entry that a log holds, and `Log::advance`, which alone moves a log's head |
| One CPU at a time runs a VP, and the VP port refines the model's VPs | hv-vp `directory::slot` (`RunProtocol`), `impl Vps for Children` (`vps::spec::inv`) |
| The VP directory holds each partition's TSC offset and synthetic MSRs as the table's last write left them, the values that it gave and the others as they were, so they're the VP port's own whenever the table's lock is free | hv-vp `Directory::set_words` (`directory::written`), `directory::count` (`CountProtocol::words`), `vps::spec::writers_wf` |
| A VP that shut down stays parked shut until a call holds or deletes it | hv-partition `ports::vps::parked_shut`, `from_child`; hv-vp `Slot::park_shut`, `hold_shut`, `LocalHistory::sealed_clean` |
| TranslateGva's result is the model's, for the memory that its walk read: each word a value that a load gave at the host address where the child's address space maps it, read through the walk's memo (below), and each word that the walk needs and the child can read among them: in PAE mode the PDPTEs, even when the walk stops at them, and past PDPTEs that pass, each word that the translation reads | hv-guest `memo::walk`, `memo::read_by`, `memo::proofs::lemma_read_by`; hv-partition `guest::read_through`, `SpaceMemory::gave`, `Partitions::translate_gva`; hv-vp `vps::translate::translate_gva`, `vps::translate::proofs::lemma_read_through`, `lemma_pdpt_unreadable`, `lemma_refused`, `lemma_walked`; hv-spec `translate::vp_gva`, `translate::read_all`, `translate::vp_read_all` |
| The bytes that hv makes of a VP's registers for its register page show them in that page's layout, which hv-partition defines after docs/abi.md, and those of its state for GetVpState are the model's encoding | hv-vp `vps::page::encode`, by hv-partition's `partition::vp::page::shows`; hv-vp `vps::xsave::write`; hv-partition `got_pages` |
| Every parked VP's record is one that hv can check and the CPUs can load, and a dispatch leaves it so | hv-vp `Record::parkable`, which `Slot::park` requires; `child::run` keeps it checkable, and `dispatch::finish_run` makes it parkable again |
| DispatchVp's checks of a VP's registers fail exactly where the model's `state_valid` does, for a record whose invariant holds (`Record::wf`, which has its event to redo well formed, `redo_wf`) | hv-vp `lemma_refused`; stage B: `switch::stage_b::valid::lemma_refused_b`, `lemma_expire_valid`; hv-partition `spec::represents` |
| A dispatch that holds a stage A VP refuses it exactly where hv-spec's `valid` refuses DispatchVp, and the record with the latches applied, from which a VP that it runs starts once it takes its pending event, has the VP that hv-spec's DispatchVp enters, given the glue's reading of the run page where the dispatch reads it (`dispatch::spec::reads`, `read_as`), but for the register page's values, which the dispatch checks itself as hv-spec does (`values_valid`), and that the call's registers spare the VP's deliveries, as hv-spec's decode's do (`spares_deliveries`); a refusal gives the reason why the call isn't valid (`refused_as`) | hv-vp `dispatch::model::lemma_dispatch_a`, `lemma_values`, and `lemma_page_spares`, from `dispatch::values_ok`, `dispatch::spec::refusal` and `made`, `inputs::lemma_taken_regs` |
| So does a dispatch that holds a stage B VP, whose latches it applies to the APIC side that it saw (`dispatch::Seen::side`, `dispatch::latch::spec::latched_as`), given also that the model's APIC side is that side | hv-vp `dispatch::model::lemma_dispatch_b`, `lemma_take_b`; `dispatch::latch::latch_hold`; `switch::stage_b::valid::lemma_refused_b` |
| The status of a dispatch's refusal of a child's VP (`dispatch::status`) is one that hv-spec's DispatchVp explains, for the reason that the refusal gives, given for inputs that the glue finds invalid that its status is INVALID_PARAMETER, as hv-spec's for them (`bad_as`) | hv-vp `dispatch::model::lemma_status`, `refused_as` |
| A refused dispatch leaves the VP's view as it was, and the VMM's inputs make of a VP that runs what hv-spec's `take_inputs` says | hv-vp `inputs::lemma_restored_view`, `lemma_taken_view`; `Refused::ok`, which `Host::unchanged` requires |
| In the model, DispatchVp fails with FEATURE_UNAVAILABLE on exactly the CPUs on which one of the two checks of hv's DispatchVp glue fails, since boot's record takes the CPUs that can run children from these checks (`Enumerations::of`) | hv-vp `dispatch::cpus::proofs::lemma_child_cpus`, `lemma_unavailable` |
| SetVpState drops, replaces, or keeps a VP's latched INIT and SIPI as the model says, and once a VMM has written the saved ones back, the VP starts as it would have | hv-spec `lemma_set_state_latches`, `abi::latched::proofs::lemma_restored`; hv-partition's `Vps::set_apic`, `set_apic_state` |
| AssertVirtualInterrupt's scan is one step of the model for each VP that it visits, and gives what the rule for setup gives if nothing changes meanwhile | hv-spec `hypercall::interrupt::scan::proofs::lemma_execution`, `lemma_stable_results`, `lemma_stable_effect`; hv-partition `Partitions::virtual_interrupt_call` |
| Fast paths: a child's calls and MSR accesses leave the VP's registers as the model does, given the glue's word on what hv reads of the host | hv-vp `child::call::proofs::lemma_call_agrees`, `switch::answered::lemma_own_regs`, `lemma_own_msr`; `switch::msr_exit::lemma_mtrr_read`, `lemma_mtrr_written` |
| Fast paths' pages: hv's writes go to no other frame, and leave the page that hv-spec says, with some scale in the reference TSC page | hv-partition `Vps::write_hypercall_page`, `set_page_msrs`, by `ports::spec::hypercall_frame`, `tsc_frame`; hv-spec `abi::pages::proofs::lemma_hypercall_stores`, `lemma_tsc_stores` |
| A child's run returns its steps: each starts from the record, and the run page's PIC vector, where the one before it ended, and holds its fact: at every exit, what hv left of the VP there. A lemma below takes each. And the run ends with its last step's stop, which is the exit's own where hv forwards it, and the one that hv's work for the exit calls for, once it's done: a stage B VP's HLT, or an EOI that its vLAPIC broadcasts | hv-vp `child::run`, `child::steps::Steps::ends`, `Step::ok`, `Own`, `finished`, `child::handed` |
| A dispatch hands on its run's steps: they start from the record that its checks left, once loaded, and the run page's vector, and end at the record that it hands back or parks, but for what the host saves, and the vector that the run page gets; and it reports the run's stop, or a shutdown for a VP whose XSAVE area hv lost, since XRSTORS wouldn't take it | hv-vp `dispatch::dispatch`, `end_run`, `dispatch::ran::Ran::ok`, `loaded`, `saved`, `reported` |
| At each entry, the plan that the run enters opens the windows that hv's own events need and the windows that the VMM asked for, which the run reads for each entry through a call in its log (`Host::asked`; [T6](#t6-cpu-state-isolation) has the log). It opens the VMM's interrupt window where the VMM asked for one and, for a stage A VP, the VP's CR8 is below the class that the VMM asked for, or the VMM asked for none; for a stage B VP, where the vLAPIC accepts the PIC's interrupts and the run page's vector has gone. It opens the VMM's NMI window where the VMM asked for one. Neither opens while the entry holds back a delivery that it doesn't inject. The block that the run hands the processor holds the plan's windows (`enter_planned`). That the call returns the run page's windows is trusted (below) | hv-vp `child::steps::opens`, `child::steps::opening`, `apic::plan::spec::windowed`, `Host::asked`, `child::plan_entry`, `child::before_entry`, `child::enter_run`, `child::enter_planned` |
| The run (`child::run`) forwards a window's exit that an entry reports exactly where the entry opened that window for the VMM, and passes over any other window's exit. Where hv waits for the same window for an event of its own, the window is hv's: its event goes first, and the VMM gets no exit of that window from this entry; if the run enters again, it plans anew. But a stage B VP's interrupt window is the VMM's even then, since the VMM asks for it only for its PIC, whose vectors go before the vLAPIC's | hv-vp `child::steps::theirs`, `Did::vmms`, `ran`, and `Step::ok` for `Step::Passed` and `Step::Forwarded`; `child::open_windows`, `child::hands_window`, `child::vmm::lemma_handles` |
| hv-spec goes along with a child's run: whatever the other CPUs, the root, and the devices do in between, it has steps of its own for each of the run's, and wherever they lead, the VP is as the run has it, with the XSAVE area and the switched MSRs that the CPU holds in place of its record's old ones, in stage A with its pending events, less the one that a plan takes and with each one that goes back, and in stage B with the APIC side that the run's hold left. That's given the grounds on which hv forwards an exit or serves it itself, as the host told the run, with what hv read of the host as the model has it (the row on what hv-spec allows, below), that hv-spec lets hv refuse an entry that hv's checks refused (the row on that, below), that a VP whose call hv serves waits for no flush already, and that hv-spec has steps for hv's wait at a call that flushes (#2820); for a stage A VP, that its pending events are the ones that a plan's take found in its slot, or, where a plan takes none, that the ones that hv read there are pending (T5); and for a stage B VP, that each hold of its lock found the side that hv-spec's steps left (#2820), that hv-spec's VP may make the vLAPIC access that hv served, and that hv read the window that its VMM asks for as the model has it. Where hv stops the machine, hv-spec has no step | hv-vp `switch::follows::lemma_run`, `switch::follows::spec::follows`, `Leg::takes`, `Leg::given`; `switch::follows::tail::lemma_tail`; `switch::follows::live` |
| A run that ends before an entry, at one that the backend held back, or at one of its two bounds, leaves the VP as `Yield` does | hv-vp `switch::unplanned::lemma_unplanned_a`, `lemma_unplanned_b`, `lemma_late_a`; `switch::stage_b::early::lemma_late_b` |
| These bounds are 64 exits that hv handled itself, and a second NMI's exit in a row: the run goes on after neither | hv-vp `child::at_bound`, `child::second_kick`, and the invariant of `child::run`'s loop |
| An NMI's exit that the backend reports as one never goes to the VMM. hv serves the NMI, by a call that the run's log has ([T6](#t6-cpu-state-isolation)), and the exit changes nothing of the VP's record but its delivery to redo, to the one that the exit cut short, or else the one that the entry held back, and its PIC mark. An NMI's exit that the backend gave up shuts the VP down, and hv serves that NMI, too | hv-virt `exit::route`, `Processor::enter` (`gave_up_on`); hv-vp `child::leads`, `child::handle_exit`, `child::steps::Step::Passed`, `child::steps::entered` |
| A run whose entry hv's checks refused leaves the VP as `EntryRefused` does, and hv-spec allows it: the platform can't enter the VP in its state, or the VP has a pending interruption | hv-vp `child::enter_planned`, `child::turned_away`, `record::spec::admitted`; `switch::refused::lemma_refused_a`, `lemma_refused_b`, `lemma_refusable`, `lemma_admits` |
| A forwarded exit, a stage A VP's HLT among them (from a record whose IA32_DEBUGCTL is 0, as the run states), and a shutdown, leave it as `to_root` does | hv-vp `switch::exited::lemma_exited_a`, `lemma_exited_b`, `lemma_hlt_a`; `switch::shut::lemma_shut_a`, `lemma_shut_b` |
| hv-spec allows each exit that hv forwards, or serves itself as `child::serves_itself` has it (so none of a stage B VP's HLT and accesses to its vLAPIC), but a call that flushes, given that what the host answered the run of an MSR or a VMCALL, which the run's log has, is the partition's (`switch::follows::spec::answered_by`), and what it told the run of a nested fault (three rows of [composition](composition.md#the-child-run-loop-dispatchvp)), that what hv read of the host to answer one is the model's, and that a VP whose call hv serves waits for no flush already (#2820) | hv-vp `switch::forwarded::lemma_forwarded`, `grounds`, and `switch::exited::lemma_hlt_a` for a stage A VP's HLT; `switch::serving::lemma_handled`, `lemma_answered`, `grounds`, `unwaiting`; `switch::follows::told::lemma_forwarded_grounds`, `lemma_serving_grounds`, from the run's log (#3292); for an exception that hv reflects, `switch::follows::served::lemma_injected`, `switch::follows::stage_b::exits::lemma_injected`; hv-virt `lemma_route` |
| DispatchVp gives the root in RDX the outcome of hv-spec's return, for each stop with which it ends (#3031): an exit that hv forwards, given what the host told the run, a stage A VP's HLT, a shutdown, an entry that hv refuses, hv's own return, a stage B VP's EOI for its VMM and its HLT, and a stage B VP that the dispatch finds asleep and doesn't wake | hv-vp `child::Stop::outcome`, `switch::returned`; hv's glue writes it (docs/TRUSTED.md) |
| A stage B VP's HLT leaves it as `StageBHlt` does, from a record whose IA32_DEBUGCTL is 0, as the run states, and so does the end of its exit, whether the VP sleeps or wakes | hv-vp `switch::stage_b::halted::lemma_halted_b`, `child::halting`; `lemma_finished_hlt_b`, `child::steps::finished` |
| An exit that hv serves itself leaves the VP as `handled` or the exit's own step does, and never goes to the VMM, from a record with `features_hosted` and `limits_ok`, as the run states | hv-vp `switch::served::lemma_served_a`, `lemma_served_b`; `switch::own::lemma_answered_a`, `lemma_answered_b`; for a reflected exception, `switch::reflected::lemma_reflected_a`, `lemma_reflected_b`, `lemma_injected_a`, `lemma_injected_b`; `child::handle_exit` |
| A flush, once hv waited, leaves the VP as `fast_call`, other CPUs' steps, and `FlushDone` do, given that the ends of the wait are the model's (#2820) | hv-vp `switch::flushed::lemma_flushed_a`, `lemma_flushed_b`, and `Directory::flush` for why each wait ended; hv-spec `system::proofs::elsewhere::lemma_runs_stay` |
| hv decodes the delivery that an exit cut short, and its instruction's length, as hv-spec does | hv-virt `Processor::enter` (`ExitInfo::reports`); hv-vmx `exits::event`; hv-svm `block::events::interrupted` |

The rows on a refusal hold where hv's code states the step. Those on a child's run hold of the steps that the run
returns, under the premises that stand below, under "Not proved", "Trusted", and "Open".

- **On main.** The ABI's semantics in the model, with the VMCALL's whole length, so that hv resumes the root past a
  prefixed VMCALL (#872); the ABI's encodings, the decoding of every call, the statuses that explain failures, and that
  pool moves keep them, but for a withdraw's reps (#245, #316, #326, #327, #334, #345), the outputs, the CPUID bits that
  follow a VP's registers, the handleable MSRs, and the supported leaves (#351, #725, #805, #812), with the features
  that children may see taken from hv-abi's constants (#1134), hv-abi-v0; the XSAVE state's encoding and decoding for
  GetVpState and SetVpState (#702), hypercall-core; the partition and memory calls listed under T1 and T2, and
  CreatePartition's refusal of a full table with NO_RESOURCES (#854), with the cap that discovery's limits leaf reports
  (#608), which the root payloads check under hv (#779); and the guest page-table walker behind TranslateGva (#826,
  #841). The dispatcher's core: hv-hypercall's call table, the control word and page checks, the decoding of the
  partition, memory, and diagnostics calls, the handler traits, the result, and the rep loop, which runs a rep call's
  reps up to its time bound (#375 to #382), and the specification of one execution of the root's VMCALL (#383),
  hypercall-core. The dispatcher itself (#386, #390, #408, #589, #755, #609): the calls it currently implements refine
  one hypercall step, for hv's copy of the input page, and for some values of what the handlers read elsewhere (a VP's
  XSAVE state, a child's memory, the TSC), up to the pool frames that the handlers take and return and to what other
  CPUs do meanwhile, whose runs go from the root's return from the model's state after the call to its return from the
  state that the components hold after it, as T7's last step has them (`lemma_t7`). The step is the one for the call
  that hv-spec decodes from the root's registers and hv's copy of its input page, which is what hv read of the frame
  that RDX names, and hv copies the call's output alone to the root, to the frame that R8 names, if the call has an
  output page: `vmcall::handle` ensures `vmcall::spec::copied`, over hv's ghost log of its copies to the root's pages,
  on the hypercall glue's word that its copies read and reach those frames ([TRUSTED](TRUSTED.md), "hv's hypercall
  glue"), and `lemma_t7` keeps the call (#3033). Where a VP call finds its VP
  running, the components' view lags behind the model's state only in the VPs that other CPUs run, and keeps the
  invariant, so hv-spec reverses the runs from it (`env::runs_lag`, #2629). T7 instead
  requires a sequence for a successful finalized 0303h: one `InterruptVisit` at each visited VP's hold, then
  `InterruptReturn` to the root. There is no common linearization point for those visits. The dispatcher's
  contract has that form too: `VpCalls::vp_call` may return such a call's receivers' holds, with hv-spec's
  execution of the call (`vmcall::spec::scan_ran`), from whose end other CPUs' runs reach the state that the
  components hold after it, and `handle` returns the holds, which `lemma_t7` makes T7's sequence. A finalized
  child's 0303h takes that form: hv-hypercall decodes the call, and the dispatcher hands it to the table's
  method (`Partitions::virtual_interrupt_call`), which returns the VP port's holds (#2049). The single-step proof
  includes continuing rep calls, whose every
  execution is a step, and memory outputs, whose bytes in hv's output page match hv-spec's encoding, and the failure
  output of a malformed call, hypercall-core. The first VP calls: the VP directory's port, through which the table
  refines the children's VPs, so that maps and deposits refuse a VP's run page and DeletePartition a child that has VPs;
  CreateVp, DeleteVp, GetVpRegisters, SetVpRegisters, AssertInterrupt, and SetMsrPolicy; the hold on a finalized
  child's VP; and the directory's TSC offsets and register writes (#586, #594, #599, #602, #618, #619, #628, #642,
  #643, #645, #650), hypercall-core. GetSupportedCpuid and SetVpCpuid, through the VP directory's CPUID port (#661,
  #662), and TranslateGva, whose walk through the child's EPT changes nothing (#663), hypercall-core; the memory
  calls' adapter, which hands their reps to the table with the statuses that hv-spec's explanations name (#611),
  hypercall-core. hv-hwspec defines the words that each guest page walk reads (#1091), and the walker never fills
  a memo that has room for a walk's five words, so an unreadable word that TranslateGva reports is one that it read
  (#1100), guest-pt-walker. An instruction fetch through a memo returns the fetch model's bytes for the memo's memory,
  which, by its code, reads each word once, and a memo takes a live reader's readability, which an unmap can race, from
  that read too (#2066), guest-pt-walker; hv-svm's fetch, its PDPTE loads included, and hv-vp's `child::fetch`
  read through one, so their bytes are the model's for the memo's memory, and their ports promise nothing about
  what they read (#2066). hv-svm's names each word that it returned, with the processor that read it, and how many runs
  of guests that had made by then, so that `Processor::enter` says which bytes hv-svm decoded (#3287). A walk reads at
  most one word that holds 0 (#1140), and a walk that
  reports no unreadable word read only words that the child could read (#1194), vp-regs, as TranslateGva's result
  needs. The diagnostics calls' statuses and the lengths of their outputs, proved one call per function, so that the
  dispatcher's proof stays within its budget as hv-spec's state grows (#1113), hypercall-core. Stats' scopes, its exits
  scope and frame census among them, in the model (#949 and #1063, hv-abi-v0, which #1108 carried) and served by the
  dispatcher (#1108), with the sum of the table's census for the glue (#1123), hypercall-core. The values of the
  hv-wide counts, of a child's VPs, mapped pages, and pool frames, and of the census are the model's state's (#3036);
  the other counters' values are code and tests (#674, #686, #942; below). The table's drain of the root domain's DMA
  faults changes nothing else of
  the table (#775), nor of the units (#778, vtd-iommu). The dispatcher's decoding of CreateVp, AssertInterrupt, and
  SetMsrPolicy, with its forwarders fitted to the VP calls (#675, #676), and of SetVpCpuid and
  GetSupportedCpuid (#683), hypercall-core. hv-vp's run-owner protocol for the children's VPs, their slots, and their
  directory (#593, #595, #596), and its run of a child's VP until hv returns the CPU to the root (#620), which keeps the
  VP's record one that hv can check, and its hold, run, and park of a child's VP for DispatchVp (#632), with
  the list of the registers that it switches between partitions (#636), each CPU's mitigations (#638), the directory's
  CPUs bounded (#682), and a shut-down VP parked behind a token that only its holder redeems (#1196), world-switch. The
  run also opens the windows that the VMM asks for, runs the VP again after a nested fault that the partition's
  tables no longer cause (#626), and tells the host of each entry and exit (#1197). A QEMU scenario runs a child's VP
  through that dispatch on every CPU in turn, so the VP migrates (`child-smoke`, #647), world-switch.
  - The other VP calls, hypercall-core: the caller's CPU named in the VP holds (#699); the decoding of DeleteVp and
    TranslateGva (#700), GetVpRegisters and SetVpRegisters (#709, #715), and GetVpState and SetVpState (#791, #792);
    a VP's register page and XSAVE state under its hold (#707, #787 to #790); `VpCalls` for the partition table
    (#793); and the register page rewritten after every call that changes a VP's state, by the calls' code (#1085). The
    dispatcher's GET_VP_STATE states the bytes for the root pages that the input lists, from the start of the first:
    hv-spec's `abi::encode::state_pages` for the call that the inputs decode to, the XSAVE state (`Vps::write_state`,
    `xsave_state`) or a stage B VP's `APIC` state (`dwords(state_of(..))`), and nothing when the call fails
    (`got_pages`, #2219). That it writes them, and that the other root pages keep their bytes, isn't proven, since the
    model leaves memory contents out: it rests on the table's GET_VP_STATE writing root memory once, through the VP
    port's `write_state` or `write_root`, at the first page that the call lists, by its code, which is reviewed.
    hv-hypercall's `VpCalls::vp_call` doesn't carry the bytes, so `vmcall::handle`'s contract doesn't state them. The
    shut-down VPs' clause: hv-partition's port contract for them (#1028), with the model's clause (#883, spec-model),
    whose stage B form lets IPIs change a shut-down VP's vLAPIC registers and add pending events, or drop a latched SIPI
    as an INIT latches, and keeps its other registers (#2159). hv-vp's VP port shows the events' bound through a dirty
    bit on the VP's APIC side, which every write but a delivery sets and the port's holds clear as they mark the side,
    and hv-partition's stage B calls show it from the port's contract (#2185). The clause gives such a VP no new PIC
    event, as an IPI adds none, and hv-partition shows it from the port's views, whose events come from the VMM or the
    partition's VPs (`from_child`, #2278). A shut-down VP's side stays clean from the port's hold on, by the seal of its
    history (`LocalHistory::sealed_clean`, `vps::spec::entry_wf`, #2293), so it changes only by what other VPs deliver
    to it: a dispatch writes another VP's side only to deliver its VP's IPIs, which leave the side as clean as it was,
    and its other writes are all of the side of the slot that it holds, the one that its APIC bus names (#2195), which
    its `HeldBus` keeps them to (#2302). TranslateGva's result in the model: hv-hwspec's linear translation in the VP's
    paging mode, through the words that the child can read; a present PDPTE with a reserved bit, which MOV to CR3
    refuses, fails it; and hv-partition's TranslateGva and the dispatcher proving their output against it, for the
    memory that the walk read (below, #3033), through the VP's register page (#707), where a reserved dirty bit fails
    the call (#1111, vp-regs).
  - The enlightenments' fast paths (M7 step 2, designed in #1117; docs/abi.md, "Enlightenment fast paths"): hv-abi's
    fast-path leaf, the fast paths' calls and MSRs, the hypercall MSR's layout, and SetHypercallPolicy (#1136), the
    hypercall page's registers (#1138), and the remote flushes' inputs, failures (#1154), and TLFS encoding (#1184),
    hv-abi-v0. In the model: SetHypercallPolicy, with the fast-path rules of the MSR policy and of finalization, and
    the hypercall page's state (#1162), a child's hypercall page, with the TLFS's #UD for its VMCALLs while hv keeps
    the page (#1163), the page's registers in GetVpState and SetVpState (#1182), and the remote flushes, which hv
    handles itself: a flush marks the cached translations of the VPs that it reaches stale, and hv resumes the caller
    once none of them can still use one cached before it (#1164), spec-model, routed by a child's TLFS call code
    (#1166, hv-abi-v0), and the decoding of the page's register names for a child whose page hv keeps (#1190,
    hv-abi-v0). Every child's MSR policy is one that hv can handle, an invariant of the model (#1223, spec-model).
    SetHypercallPolicy decoded and served, taking no code while hv has no fast path with hypercalls (#1165, with
    #1208), and the decoding of a child's remote flushes and fast returns (#1187), hv-abi-v0 and hypercall-core. hv
    has fast path 0, the hypercall page (#1991): SetMsrPolicy takes its MSRs whole (#1962), discovery's leaves reach
    the fast-path leaf (#1969), GetVpRegisters and SetVpRegisters name, read, and set the page's registers (#1853,
    #1883, #1886), the partition table takes a child's WRMSR of its MSRs (#1894), and DispatchVp's run handles a
    child's accesses to them (#1898) and raises #UD for a VMCALL that the TLFS refuses (#1902), hyperv-enlightenments.
    The VP index and reference time, fast paths 3 and 4 (#2058): hv-abi's four MSRs, the reference TSC page's MSR,
    layout, and register, and the fast paths' bits (#2347); in the model, a child's accesses to the four MSRs, whose
    exit carries the host's TSC as an input, the TSC page's MSR among the partition's synthetic MSRs, the lemmas that
    the counter agrees with the page's formula and is monotone in the guest's TSC, never going backward while the
    offset stays the same, except when the guest's TSC wraps at 2^64, and only as far as the guest's TSC itself
    doesn't go backward, and that the scale fits in 64 bits wherever hv has fast path 4, which needs a TSC faster than
    10 MHz (`inv_platform`, `exit::time::proofs`, #2348), spec-model. hv has both since #2363, fast path 4 where the
    TSC runs faster than 10 MHz: SetMsrPolicy takes each one's MSRs whole, and only where hv has it (#2362), the table
    writes the TSC offset and the synthetic MSRs in one window of the VP directory's count (#2357, #2359; that it stores
    each value: #3036), and the root payloads' `reference_time` case runs a child with both under hv (#2364),
    hyperv-enlightenments. The MTRRs, fast path 5 (#2457): hv-abi's 30 MSRs, `IA32_MTRRCAP`, the MTRRs, and `SYSCFG`,
    which no new child's policy holds, and the fast path's bit; in the model, the fast path's MSRs, which SetMsrPolicy
    takes whole, and only where hv has the fast path (`fast_path::fast_msrs`, `lemma_msr_policy_valid`),
    hyperv-enlightenments. hv has it: DispatchVp's run answers the 30 MSRs (#2460), they're among the handleable ones
    and out of a new child's policy (`default_msrs`, `vps::policy::default`), the run's `child::mtrr::answered` names
    exactly them (`child::mtrr::proofs::lemma_answered`), and discovery reports the bit (#2457); the root payloads'
    `child_mtrr` case runs a child with it under hv (#2457), hyperv-enlightenments.
  - The glue's pieces, which are trusted ([TRUSTED.md](TRUSTED.md)), with the verified ones that they connect: the root
    VMCALL glue, which hands a root VMCALL to the verified dispatcher and applies the
    result (#679), and the adapters for children's EPTs and the root's identity domain
    (#678), hypercall-core; the root EPT's adapter (#680), root-vmx; and the VP records' state, the slots' events, and
    the partitions' MSR policy (#1298), hv's directory of the children's VPs over its pool's frames (#1299), and the
    partition table's shootdown port, verified over hv-shootdown's protocol (#691), with hv's side of the EPT
    invalidation protocol: the port's shared parts and per-CPU dispatchers, and the kicks, purges, and INVEPT that it
    needs (#701), world-switch. Each CPU's dispatcher keeps the nested root of the block that it enters each
    partition with, which hv-vp's child run proves is its VP's block's (`Host::refresh`), and its flush of a
    partition, INVEPT of that root's context alone, drops every translation that its processor caches of the
    partition, as the dispatcher's flush step requires (`Dispatcher::covers`, `Dispatcher::flush`, #2375,
    perf-hardening). The VP port's first layers: the blocks that hv's glue implements, with a child VP's
    control block that hv-vp builds and verifies on two trusted primitives (#821), and the policy: the MSR policy
    words, the single register values, what CPUID hv offers and accepts for a child, and the register check (#845,
    #847, #857, #858), hypercall-core. The VP port's register layers: where a VP's registers sit in its record, their
    formats, reads, writes, and sets, a new VP's record in the reset state, and its XSAVE state: SET_VP_STATE's checks
    and write, the XSAVE area's size, GET_VP_STATE's write and a VP's PKRU, and SetVpCpuid's merge of a VP's CPUID
    table with its limits (#865, #867, #1279, #873, #875, #882, #888, #891, #898, #903, #905, #907), vp-regs. The VP
    port's TranslateGva, vp-regs: a child's memory as the walk reads it, only where the child can read
    (`guest::SpaceMemory`, #1290), at the host address that its space gives (T1's table); the VP's paging registers,
    with the register page's dirty fields in place of its own, and the paging features of hv's CPUs (#1294); the walk's
    steps (#1297); and the walk, whose result is the model's `translate::vp_gva` for the words that it read (#1300),
    each a value that a load gave at the host address where the child's space maps it (#3033), which hv-partition's
    TranslateGva calls the port for (#1111), with tests of the walk in 4-level, 32-bit, 5-level, PAE, and unpaged
    modes, and of the registers that it reads from a VP's record (#1301).
    The VP port's register page, whose bytes, from a VP's record, are verified to show the VP's view (`vps::page`,
    #1310), the port's state over hv's VP directory, with its invariant (`Children`, `vps::spec::inv`, #1311), its frame
    helpers, which take a VP's four pool frames and give them back, passing over a frame 0 that the root deposited
    (#1387), and its entry readers, with the proofs of the invariant's steps (#1312,
    #1313), and its implementation, `impl Vps for Children`, verified with no trusted items, so that every VP call
    that the table serves runs on hv-vp's records (#1314), hypercall-core. The port parks a shut-down VP's claim with
    `park_shut`, keeping #1196's token, and redeems it with `hold_shut` when a call holds or deletes the VP (#1314).
    hv's blocks glue, which the port builds a child VP's control block on, and through which it reads and writes root
    pages, answers CPUID, and reads the TSC and host RAM (`world::Frames`, #1358), hypercall-core. A child's HLT
    always exits, so a parked VP is never halted, which DispatchVp's third stage uses (#1322, which superseded
    #1247), world-switch.
  - The hookup (#749), which starts the partition table, with the VP port and the root's EPT, and serves every call
    but DispatchVp from the root over the glue (#678, #679, #1358), hypercall-core. The root payloads run against it
    under hv: their `translate` case checks TranslateGva end to end, through a VP's page tables in its child's memory
    (#1370), hypercall-core, and their `translate_long` case that the walk honours the VP's PKRU, which SetVpState
    gives it, where the CPUs have protection keys (#2378), child-tests.
  - DispatchVp (#774, with #748's dispatch hooks), world-switch: the glue runs a child's VP on the calling CPU through
    hv-vp's verified dispatch, over the VP records' state (#1298) and hv's directory of the children's VPs (#1299),
    with the shootdown port's glue (#701) and each CPU's mitigations (#728). It refuses as hv checks: the partition,
    its phase, and the VP's index, then FEATURE_UNAVAILABLE on a CPU that can't run children
    (`mitigation::runs_children`, `world::xsave_same`), then the VP's slot. A VP's pending exception event is delivered
    at its next entry, once the dispatch, by its code, has checked that VM entry takes it (#881), as the ABI says
    (#885). A dispatch whose run ends in a triple fault, or that finds its VP's record already shut down, keeps its
    claim, and the glue hands it to the port's `park_shut` under the table's lock; a parked VP stops reporting Running,
    since the port's contract promises that a hold or a deletion of a VP parked shut succeeds (`parked_shut`, #1463),
    hypercall-core. Where children can't run on the platform at all, the table holds the root's slot alone and
    discovery reports a cap of 1, so CreatePartition fails with NO_RESOURCES (#1435), hypercall-core.
  - SetVpCpuid refuses a table that would report protection keys without XSAVE's PKRU component (`pkru_saved`, #1610),
    hypercall-core. The root payloads' `world` case checks the refusal under hv, and that a VP whose table has them
    keeps its PKRU across dispatches, with XCR0[9] set and clear, where the CPUs have protection keys: on the KVM
    lane's Xeon 6975P-C runners (child-tests).
  - SetVpCpuid takes leaf 1's TSC-deadline mode (CPUID.01H:ECX[24]) in a stage B partition, on every host, since the
    timer is hv's own local APIC's, and refuses it with CPUID_FEATURE_VALIDATION_ERROR in stage A; GetSupportedCpuid
    never reports it (`hypercall::vp::cpuid_allowed_in`, hv-abi's `LEAF_1_APIC`, #2685). The VP port's check takes it
    whatever the stage, and hv-partition's SetVpCpuid refuses it in a stage A child. The root payloads' `stage_b`
    case checks that hv takes it, where hv runs stage B partitions.
  - In a stage B partition, the model's SetVpState drops a VP's latched INIT and SIPI when it writes the VP's internal
    activity state, even to its current activity, or its `APIC` state, replaces them when it writes their own register,
    hv-abi's `LATCHED_INIT_SIPI` (#2806), and keeps them through every other write, `ApicBase`'s included
    (`abi::latched::write`, `lemma_set_state_latches`, #2042). Once a VMM saved that register, and wrote it back after
    the VP's other state, in the call that writes the activity or in a later one, the VP's next dispatch starts it as
    before (`abi::latched::proofs::lemma_restored`). hv-partition refines the
    call in stage A, where nothing latches, and a stage B VP's SetVpRegisters, XSAVE state, and `APIC` state (#2159).
    hv's VP port changes the latches that a VP's APIC side keeps, once INIT and SIPI latch there (#2046), in those same
    writes: the internal activity state's and their own register's (`Vps::set_apic`), and the `APIC` state's
    (`Vps::set_apic_state`).
    They update the claimed record's side in setup (#2049) or the held VP's side under its lock (#2048, #2159).
  - hv-partition's table keeps each child's stage, which CreatePartition takes from its stage B flag where the
    platform runs stage B partitions, a setting that the table takes at boot, and refuses with INVALID_PARAMETER
    elsewhere, as hv-spec's decoding does; its proofs hold either way (#2637), and hv's platform runs them since
    S15f (#2638). FinalizePartition
    refuses a stage B child whose VPs share an APIC ID, and GetVpRegisters reads the registers that a stage B VP's APIC
    side holds from there (`Vps::get_apic`): IA32_APIC_BASE and `InitialApicId`, and IA32_TSC_DEADLINE, CR8, and the
    internal activity state as hv-spec derives them (#2159). FinalizePartition moves each stage B VP's APIC side from
    its record into its slot as the model has the VP after the call: the VP port proves that its write of the side is
    in the slot's history and holds the VP's registers as the model reads them, its pending events and its activity,
    and keeps the write's entry (`Vps::handed`, #2294); that no other write of the side comes between CreateVp and the
    child's phase change in the VP directory, at the end of the port's part of FinalizePartition, is by protocol, not
    proven. The table's SetVpRegisters of a stage B VP
    (`Partitions::set_apic_registers`) writes those registers there (`Vps::set_apic`), in their order, through the
    model's stage B fold, all or none, and the others to the VP's record; it takes `InitialApicId` only in setup, and
    the side's write of the internal activity state sets the VP's activity (#2159). The dispatcher's SetVpRegisters
    hands a stage B VP's call to it (`set_apic_registers_call`), which runs as hv-spec's stage B decoding says
    (`decode::vp::folded`): `InitialApicId` fails a finalized child's call with INVALID_PARTITION_STATE, and a value
    that the fold refuses fails the call with INVALID_REGISTER_VALUE (#2159). Both register calls name a stage B VP's
    PIC origin, hv's own register (#2102): GetVpRegisters reads it as the VP's view holds it, and SetVpRegisters checks
    each of its pairs against the pending interruption as the call's earlier pairs left it (`decode::vp::apic_entry`),
    then writes the origin that the pairs leave after the record's other registers. GetVpState and SetVpState take a
    stage B VP's XSAVE state as a stage A VP's, since it names no register that the APIC side holds or derives (#2159).
    The table's GetVpState and SetVpState of a held stage B VP's `APIC` state (`Partitions::get_vp_apic_state`,
    `set_vp_apic_state`) read it through the VP port (`Vps::get_apic_state`) into the first page that the call
    lists, as the model encodes it (`abi::encode::dwords`), and write it as the model's SetVpState of the state's
    registers over the register page's fields: the call checks the fields, then one port call checks the state and
    writes it only if both pass (`Vps::set_apic_state`), so that a state that the VP can't hold fails first, as the
    model decodes it. The dispatcher's GET_VP_STATE and SET_VP_STATE hand them a stage B child's VP's `APIC` state,
    as hv-spec's `decode::vp::apic_state_call` decodes the calls, and fail with FEATURE_UNAVAILABLE for any other VP
    (#2159). In setup both calls act on the claimed record's side at the incoming state, without refreshing the
    VP: GetVpState returns `state_of(pre.vp(v), tsc)`, at the host's TSC that the VP port read, and SetVpState
    validates against that VP at such a TSC and replaces its APIC state and pending events only after the register
    page also passes (#2049).
  - Stage B AssertVirtualInterrupt (0303h): setup uses the exclusively held partition state (#2045).
    After finalization, `handles` supplies the actual receiver holds; `scan::spec::execution` pairs each with
    one system step in ascending index order. Other CPUs may run between holds. Lowest priority stops at the
    first observed enabled match; if there is none, the first disabled match drops the vector in its original hold. The return encodes
    the receivers observed halted that did not drop their receipt; it does not reread their activity. The
    empty-destination flag is true only when no VP matched, not when every receipt was dropped. Stable
    observations agree with the setup rule (`lemma_stable_results`, `lemma_stable_effect`). Failed calls
    and VP-addressed `AssertInterrupt` still take one step. hv decodes the call, and the dispatcher hands it to the
    table's method, which returns the scan's wake set and holds, which `lemma_t7` makes T7's sequence (#2049); the
    Stats block's count of the call's empty destinations is on main, as code (#2252): the call's deliveries add to it,
    in setup and after finalization, which calls reach since S15f turned stage B on (#2638). The owner ratified the
    scoped T7 statement on 2026-12-22 (#2100).
  - DispatchVp's chain, world-switch, as the code of the dispatch and of the run has it where no statement is named: a
    child resumes after a spurious EPT violation (#929); under SVM, a nested fault with a reserved bit that no entry of
    the child's tables sets goes to the VMM even where the child's space allows the access, since the processor refuses
    the address (#2925), as hv-spec's `Exit::Mmio` has it (`refused`, #2901); a dispatch takes the
    register page's fields only for a run, and puts back what they replaced when it refuses (`inputs::take`,
    `restore`, #943); a GPA intercept is told from an unmapped GPA (#959), from one walk of the child's tables since
    #2325 (hv-ept's `child::fault_in`, whose answer the glue takes, and T1's table says what it is); a VP
    in 32-bit PAE paging mode is refused (#976); hv emulates a child's MOV to CR0 that switches paging (#1025), answers
    a child's CPUID in verified code (#1083), gives a memory message the guest-linear address behind the fault (#1224),
    which is tested, and handles a child's IA32_DEBUGCTL writes where its MSR policy holds the register (#1249), which
    `lemma_route`'s premise, `covered` as the policy's membership, needs, and its control-register accesses in verified
    code (#1283). It answers a child's RDMSR of the VP index's, the TSC frequency's and the reference counter's MSRs
    where its MSR policy holds them, in verified code (#2349): the value is `child::read_only_value` of the VP's index
    and of the host's TSC, the partition's offset and the TSC's frequency as the run reads them, which is hv-spec's
    `time::time_value` where those are the model's. That they are rests on DispatchVp's glue: `Host::tsc`,
    `Host::tsc_offset`, and `Host::frequency`, the `ensures` of `tsc_frequency`. It also answers a child's RDMSR and
    WRMSR of the reference TSC MSR, whose write the partition table takes under its lock as hv-spec's
    `time::tsc_page_write_valid` says, after the port writes the reference TSC page (#2350, #2351), and
    GetVpRegisters and SetVpRegisters name, read and set its register, `HvRegisterReferenceTsc`, for a child
    whose MSR policy holds reference time's MSRs, in both stages, as hv-spec's `vp::kept_register`, `page_regs`
    and `page_regs_valid` say (#2360, #2361). Where hv writes one of the two pages, it writes the frame that the child
    maps with write access at the guest page that the page's MSR names, in the model's address space of the child:
    `page_target` and `tsc_target` return that frame, and SetVpRegisters' path carries it, in both stages, to
    `regs::write_page_regs` (`targets_mapped`, #2341). The VP port's writers, `write_hypercall_page` and
    `set_page_msrs`, require that frame, of the address space and the MSR value that their ghost arguments name
    (`ports::spec::hypercall_frame`, `ports::spec::tsc_frame`), so the WRMSR's handling and `write_page_regs` hand
    them no other frame (#2370); that those arguments are the call's child's address space and MSR value is
    review's, in the glue's trusted row. What hv stores in each page is proved too (#2388): hv-vp's
    writers in `vps::pages` store the hypercall page, hv-abi's `tlfs::hypercall_code` (hv-abi-verus's verified copy)
    with the CPU's hypercall instruction and then INT3s to the page's end, and the reference TSC page, its sequence,
    its scale and an offset of 0 (`tlfs::ReferenceTscPage`), the invalid sequence first and the new one last, word
    by word through the glue's one trusted 8-byte store, `Blocks::write_root_word`. Each store adds to the writer's
    evidence, hv-partition's `ports::Stores`, which nothing else adds to, so a writer that dropped or reordered a
    store, or added one through its evidence, wouldn't verify. That each writer stores through one evidence only, and
    that nothing else writes the page meanwhile (another `Stores` for it, or `Blocks::write_root`), is review's, in
    the glue's trusted row: the model has no history of the root's memory. hv-spec's `abi::pages` names the stores
    (`hypercall_stores`, `tsc_stores`) and proves the page that they leave, whatever it held before
    (`pages::proofs`), and the VP port's `write_hypercall_page` and `set_page_msrs` ensure them. Their callers return
    that evidence: hv-partition's `write_page_msr` ensures that it returns a `Stores` exactly where the WRMSR places
    a page anew (`spec::page_placed`), with the hypercall page's stores, or the reference TSC page's at the scale for
    the platform's TSC frequency, into the frame that the child maps there (`spec::page_stored`), and
    `regs::write_page_regs` ensures the same of each page that SetVpRegisters places, so a WRMSR or SetVpRegisters
    that places a page and stores nothing, or a reference TSC page with another scale (the scale of 0, say), wouldn't
    verify (#3033). These stores go through the VP port's `Stores`, into a frame of the root's RAM that the child
    maps, and not through the root's pages that the dispatcher copies a VMCALL's input and output through
    (`RootPages`), so the dispatcher's log of its copies (#3033) holds none of them. The model's state doesn't hold
    the pages, since the child maps each writable and may overwrite it. The instruction rests on the glue's
    `hypercall_instruction`, in the glue's trusted row, and the scale on the partition table's `tsc_hz`, which
    `Partitions`' refinement makes the platform's `tsc_frequency`. It answers a
    child's RDMSR and WRMSR of its MTRRs, IA32_MTRRCAP, and SYSCFG where its MSR policy holds them, in verified code
    (`child::mtrr::access`): an MTRR reads the VP's register of its TLFS name (`vps::regs::proofs::lemma_mtrr_name`),
    which GetVpRegisters reads, and a write takes the values that SetVpRegisters takes, hv-spec's
    `registers::mtrr_valid` by the VP's limits (`vps::policy::lemma_mtrr_allowed`), or raises #GP; in the model, each
    access is a handled exit, with an effect on the VP's own state alone. A policy holds those MSRs where its VMM opts
    into fast path 5, as the fork does for every child (#2457).
    `lemma_route` covers a child's accesses to the hypercall page's MSRs, hv-spec's `page_access`, and the VMCALLs
    that hv refuses itself, `VmcallRefused`, so it no longer assumes that no child's MSR policy holds the page's MSRs
    (#1959), and its accesses to the VP index's and reference time's MSRs, `time::time_access`, at the host's TSC that
    the exit carries (#2348). It says that the model lets the VP take an exit that hv forwards or handles itself, on
    premises about MSRs, nested faults, and VMCALLs, which rest on the glue's word
    ([composition](composition.md#the-child-run-loop-dispatchvp)), and that the run goes by an MSR's and a VMCALL's
    answers is proved (`switch::follows::told`, #3292), and in stage B, about hv's decision at a HLT
    and the result of an access to the vLAPIC. The refinement's first stages, on the map from a parked VP's
    record to the model's VP (#912): #980 relates a dispatch's inputs to the model's VP view, which covers the rest of
    the chain: a refused DispatchVp changes no VP state (#943, #980), and what the VMM's inputs make of the VP (#980).
  - The model's refusal of DispatchVp on a CPU that can't run children: DispatchVp runs a VP only on the CPUs in
    `Platform::child_cpus`, and fails with FEATURE_UNAVAILABLE on the others (`hypercall::unavailable`, #1499),
    spec-model, as the orchestrator decided on 2026-12-05. The model reads DispatchVp's run-page inputs where hv
    does, after its checks of the partition, the CPU, the VP, and the VP's pending events: ill-formed inputs fail
    the call with INVALID_PARAMETER beside the refusals that come before them, not in their place (`inputs_wf`),
    spec-model. The model's enterable states also leave out DispatchVp's other refusals of the VP's registers: a
    pending interruption together with a pending event 0, a first delivery that VM entry couldn't make, and values of
    the MSRs that hv switches in software that the CPUs wouldn't load, while XCR0 and the XSAVE state stay loadable
    (`Platform::enterable`), as hv-vp's record invariant proves (#1741). hv-vp's enterable states, which the
    refinement gives as the model's, leave out the first two as well (#1529), and the MSRs' values too, which hv-vp's
    dispatch now checks itself (`exits::msrs_loadable`, `msrs_ok`, #1694), world-switch. That the dispatch makes
    these checks is in its contracts: `dispatch::invalid` refuses exactly where one of them fails
    (`dispatch::spec::checks_fail`), a stage B VP's latch hold hands the run only a record that passes them,
    `Host::enter`, which loads the switched MSRs with WRMSR, requires values that the CPUs take (`msrs_take`), and
    `child::enter_planned` enters no block in 32-bit PAE paging, so dropping a check fails verification (#3032).
  - DispatchVp's refinement, its third stage's first steps, world-switch: for a record that hv can check
    (`checkable`), whose delivery to redo reads back from its pending interruption (`redo_wf`, which the record's
    invariant gives), DispatchVp's checks, for 32-bit PAE paging, of the entry, for both-pending events, and for a first delivery
    that VM entry can't make, fail exactly where its view leaves hv-vp's enterable states (`enterable`, #1233, #1529);
    and a child's run keeps a checkable record checkable (#1510), which builds on what hv-virt promises of a child's run
    and of its block's registers (#1282, vmx-enable), on a child's HLT always exiting (#1322), and on the frame that the
    host's handlers keep to: hv-vp's run handles a child's control-register accesses in verified code, and the glue
    changes only general registers, and XCR0 and IA32_XSS in the record, and completes the instruction
    (`child::spec::handled`,
    #1283). Every register write (`kept`) and DispatchVp's whole path, through the run, keep a checkable record
    checkable too (stage 3b-2a, #1557), and CreateVp's `build` makes a new VP's record checkable, so every parked
    record is checkable from CreateVp on (`Record::idle`, stage 3b-2b, #1659). That rests on the new block's facts, as
    the orchestrator ruled on 2026-12-05: a canonical block with no guest timer and a filter that every CPU can use,
    from hv's blocks glue (`Blocks::fresh`, as hv-vmx's verified `Block::new` gives them); every child's VP tag
    within the CPUs' tags (`Blocks::forced`, from the directory's boot check); and a nested root that is aligned and
    below the CPUs' physical-address width (`Vps::nested_bound`), which `Partitions::new` ties to the address spaces'
    bound (#1632). After each run, hv-vp's dispatch checks that XRSTORS takes the VP's XSAVE header and MXCSR for its
    components, and ends a run that leaves one that it wouldn't take as a shutdown, unless a machine check or a reset
    ended it, which keeps that stop (#1707, world-switch), and a record that the VP port holds has its entry's limits
    (#1715, vp-calls). The VP port's writers keep a VP's XSAVE state loadable (`xstate_ok`) and its components within
    the CPUs' (`features_hosted`, #1728, vp-calls), and so every parked VP's XCR0 and XSAVE area are ones that the
    CPUs load (`Record::parkable`), which DispatchVp keeps through each run, and of which `Host::enter` requires what's
    about that area (`xstate_ok`, `features_hosted`), so the glue no longer reads the area's header before the switch
    (#1741, world-switch); `exits::loadable`'s check of XCR0, CR0, and CR4, which, by the invariant, shouldn't fail,
    stays as defense in depth for the trusted Host contract (orchestrator, 2026-12-06). The partition table's refinement
    pins the model's enterable states to the VP port's set (`Vps::enterable`), which hv-vp defines once, when the port
    starts, from the backend's processor, the children's entry capabilities, and the switched MSRs' rules that the VP
    directory keeps (#1770, #1810, world-switch), so DispatchVp's checks of a VP's registers fail exactly where
    hv-spec's `state_valid` does (`lemma_refused`). That the dispatch makes them is in its contracts (above). That the
    entry capabilities are the children's shared ones stays a premise of the hypercall glue's trusted row.
  - For a stage B VP, S15c (#2635), vlapic-hv: DispatchVp's checks read none of the vLAPIC's registers, since hv-vp's
    enterable states hold equally of register maps that differ only in the vLAPIC's names
    (`switch::stage_b::valid::lemma_enterable_apart`). So hv-spec's timer expiry, which comes after hv's checks of the
    VP's state in hv and before DispatchVp's in the model, can't change their outcome (`lemma_expire_valid`), and hv's
    checks of a stage B VP's record decide the same for the VP's model in the same activity (`lemma_view_b_enterable`,
    #2672), which is the one that hv-spec's DispatchVp checks in (`entry_activity`, active in a stage B partition):
    a stage B VP's control block never waits for a SIPI (`Record::wf`), since no child's run leaves it waiting unless
    it was (hv-virt's `Processor::enter`, which both backends check in the state that the exit saved), and the
    dispatch refuses a VP that shut down first, as DispatchVp does, so hv checks the record in the active state
    (`lemma_refused_b`, #2231). The dispatch's read of the TPR's class, which the register page and the exit message
    show as the VP's CR8, comes at or after the last entry of the side's history that the dispatch's holds before it,
    its latch hold and its run's, found or wrote: `Host::shown` requires it (`Shown::ok`), so a dispatch that read the
    CR8 before its run wouldn't verify (#2679). That the entry that the dispatch hands the hook is its run's last rests
    on the code that threads it.
  - For a stage B VP's run that ends before its entry, since hvdrv's timer would miss the vLAPIC's deadline, the
    run's record and the PIC's vector that it returns hold the VP as hv-spec's `Yield` right after the plan hold's
    `Inject` leaves it: the run states what it leaves at that return (hv-vp's `child::Late`, `child::yielded`), and
    `switch::stage_b::early::lemma_late_b` proves it the model's, with hv-spec's `exit::injected`, now defined,
    queuing the injected event as the VP's pending interruption, marked the PIC's exactly for the PIC's event
    (`switch::stage_b::inject::lemma_queued`, #2231). An entry that ran nothing, one that the entry checks refused or
    that the backend held back (`Exit::Gated`), leaves the VP the same way: it changes only the block's plan and TSC
    offset (`child::replanned`, `child::enter_planned`), which the VP's model doesn't read
    (`switch::stage_b::early::lemma_replanned_view`), and gives the plan's injection back as interrupted, which the
    run requeues with the PIC mark of the plan (`child::requeue`, from `child::enter_run`).
  - A stage A VP's entry that ran nothing, refused or gated, leaves the VP the same way: the run states what it
    leaves (`child::Late::ok_a`, `child::yielded_a`, from `child::requeue`), and `switch::unplanned::lemma_late_a`
    proves that the VP is then as hv-spec's `Yield` leaves it, right after the `Inject` of the event that the plan took
    fresh, which hv-virt's `lemma_plan_injects_first` gives, or after nothing for a redelivery or a plan that took
    nothing. The record's delivery to redo queues the event as `exit::injected` does (`lemma_queued`, for a stage A VP's
    event, never the PIC's), and the block's new plan and TSC offset, and the record's PIC mark, are none of what its
    view reads (`lemma_replanned_view_a`). The fresh injection rests on T5's links in the DispatchVp glue
    (docs/TRUSTED.md): the slot's ghost events are the model VP's, and none of them is the PIC's, since a stage A VP's
    events come from its VMM alone (#2783).
  - Where hv's checks refused that entry, the return is hv-spec's `Exit::EntryRefused`: it leaves the VP as `Yield`
    does, and the root reads `EXIT`, with a message for the VMM (#3031). hv-spec allows it only for a VP that the
    platform can't enter in its state, or that has a pending interruption (`exit::refusable`). The run says which
    (`child::turned_away`): if the VP that it returns has no delivery to redo, the guest's state isn't one that its
    checks admit on the run's CPU (`record::spec::admitted`, from `child::enter_planned`). `switch::refused` proves the
    exit hv-spec's in both stages (`lemma_refused_a`, `lemma_refused_b`, `lemma_refusable`), on a platform with the
    enterable set that the refinement gives it (`lemma_admits`). If the VP has a delivery to redo, the run says nothing
    of its checks: that they refused the entry, and whether for the state or the injection, is its code
    (`child::enter_planned`).
  - A run that returns the CPU to the root before it plans an entry leaves the record and the run page's PIC vector as
    its iteration found them. It returns so for something that hv owes the root on that CPU (`Host::reopen`), another
    VP's TLB flush (`HeldBus::is_stale`), a partition that's closing (`Host::refresh`), or a stage B VP whose plan finds
    no APIC side, a VP that isn't active there, or a latched INIT or SIPI (`apic::plan::plan_take`). A run that returns
    at one of its two bounds (`child::at_bound`), 64 exits that hv handled itself or a second NMI's exit in a row
    (`child::second_kick`), leaves both as the last exit's handling left them. The run states it at each of these
    returns (`child::unplanned`), before a plan from `plan_entry`'s and `plan_b`'s ensures (#2892). `switch::unplanned`
    proves that this leaves the VP as hv-spec's `Exit::Yield` does: the record holds the VP as `to_root` leaves it, its
    view in stage A (`lemma_unplanned_a`), and in stage B its model with that APIC side and vector, PIC mark included
    (`lemma_unplanned_b`, #2231).
  - An exit's handling takes the PIC's vectors as the entry's plan left them (`child::pic_from`, which `plan_entry`
    ensures and `handle_exit`, `halt_exit` and `finish_exit` require): the carried one is the PIC's vector of the
    record's delivery to redo once the plan's injection is in (`switch::stage_b::early::lemma_late_carries`), so the
    take-backs of one exit and `Pic::handled` name the same carried vector, #2665's first premise. hv's serving of an
    xAPIC page access (`child::page`) takes nothing back: a fault that cut a delivery short goes to `handle_exit`.
  - For a stage B VP's HLT, hv-spec defines `exit::saved`: an event whose delivery the exit cut short
    (`exit::cut_short`) becomes the VP's pending interruption, and a HLT completes as hv completes every instruction
    that it emulates (`abi::past_vmcall`). hv-vp proves that hv's completion of the HLT (`root::complete`) leaves the
    VP's model as `exit::saved` does, and that hv's halt decision on that record is the model's HLT step's
    (`switch::stage_b::hlt`, `lemma_hlt_saved`, `lemma_hlt_decision`, #2231). `child::halt_exit` states the record
    that it decides from (`child::Halting`, `child::halting`): the exit's, with the delivery to redo that `keep`
    leaves, which `exit::saved` puts back, completed. `switch::stage_b::halted::lemma_halted_b` proves that this is
    hv-spec's `Exit::StageBHlt`: the record holds the model's halted VP (`exit::hlt_vp`), hv's decision is the
    model's, and the step leaves the VP as the record's model, active on its CPU if it wakes, and otherwise idle with
    no window request, for the backend's report of the exit (`child::Halting::report`), as for the forwarded exits
    below.
  - For a run that returns the CPU to the root after an exit that hv forwards (`child::forwarded`: the VMM's exits, and
    the external interrupts), the run changes only the record's delivery to redo, to the one that the exit cut short, or
    else the one that the entry held back, and its PIC mark: the run states it at that return (`child::Exited`,
    `child::exited`), from `handle_exit`'s and `keep`'s ensures. The exception is a stage B VP's access to its xAPIC
    page that hv takes back (`child::page`): hv completes the MOV, or has the VP make it again. If the run then returns,
    for a receiver that the access woke, or an EOI that the vLAPIC broadcast, it states no `Exited`, as
    `child::finish_exit` says. After a nested fault that the tables no longer cause, or an exit that hv passes over
    (`child::passed`: an NMI's, one of hv's own windows', or an INIT's), the run goes on instead, but at its two bounds.
    The exit leaves the VP in the same way, which the run states, too (`child::went_on`), and is no step of the model's
    ([composition](composition.md#transitions-and-the-abstraction)). For the forwarded exits, `switch::exited` proves
    that the record then holds the VP as hv-spec's `to_root` leaves it, from the registers that the VP ran to the exit
    with, the record's own, which `env::run` allows: its view in stage A (`lemma_exited_a`), and in stage B its model
    with the APIC side and the run page's vector that the run leaves (`lemma_exited_b`). The model's step takes the
    report of the exit that the backend leaves in the control block (`child::Exited::report`, hv-virt's
    `ControlBlock::exit_report`), and the run states, from `Processor::enter`'s ensures, that the delivery that this
    report's exit cut short (`exit::cut_short`) and its instruction's length are the ones that hv redoes and completes
    (`switch::exited::reports`, #2770): hv-vmx's `exits::event` decodes the IDT-vectoring information as `cut_short`
    does, and hv-svm's `block::events::interrupted` decodes EXITINTINFO so, each backend keeping a report that it ties
    to that decode (#2776, #2777, #2779, #2780). A stage A VP's HLT goes to the root too, but hv completes it first: the
    run states that at the return (`child::Exited::halted`, `child::halted_out`), and `lemma_hlt_a` proves that the
    record then holds the VP as `to_root` leaves it after hv-spec's `Exit::Hlt`, which `exit::saved` completes as well,
    from a guest whose IA32_DEBUGCTL is 0 (`record::spec::child_guest`, #3031). And hv-spec allows each of these exits
    (`exit::exit`): the HLT by `lemma_hlt_a`, and the others by `switch::forwarded::lemma_forwarded`, given what the
    host told the run of three of them: that the partition's policy doesn't cover the MSR, that the VP's space doesn't
    allow the access of the nested fault, and that the VMCALL isn't one for hv to answer (`grounds`).
    [Composition](composition.md#the-child-run-loop-dispatchvp) has a row for each. The run's log has the host's answers of
    the MSR and the VMCALL, from which `switch::follows::told` proves their grounds (#3292).
  - For a run that returns the CPU to the root after an exit that shuts the VP down (`child::shuts`: a triple
    fault, or an exit that hv doesn't support, which hv-virt maps to hv-spec's `Exit::TripleFault`), the run also
    keeps the delivery that the exit cut short, sets the guest's activity to a shutdown, and changes nothing else:
    the run states it at that return (`child::Exited::shut`, `child::shut_down`), from `handle_exit`'s ensures.
    `switch::shut` proves that the record then holds the VP as `to_root` leaves it after a triple fault: its view
    in stage A (`lemma_shut_a`), and in stage B its model with the APIC side and the run page's vector that the run
    leaves, shut down (`lemma_shut_b`), for the backend's report of the exit, as for the forwarded exits.
  - For an exit that hv serves itself (`child::serves_itself`: an exit that the route has hv handle, other than a
    stage B VP's HLT and vLAPIC accesses, which take steps of their own), whether the VP then runs again or the run
    yields the CPU to the root (hv-virt's `exit::spec::yielded`), the run keeps what the record's view holds besides
    the VP's registers: its activity, the CPUID table's entries that it sees, and its run page (`child::steady`). The
    run states it right after the handling (`child::Exited::served`, `child::handled_itself`), from `handle_exit`'s
    ensures and each exit kind's handling's. `switch::served` proves that the record then holds the VP as hv-spec's
    `exit::handled` leaves it, running, for the exits that the model handles so (`exit::exit`'s fall-through, not
    CPUID, the hypercall page's and reference time's MSRs, or the fast calls, whose steps are their own), and as
    `to_root` leaves it after the yield: its view in stage A (`lemma_served_a`), and in stage B its model with the
    APIC side and the run page's vector after the `Untake` steps of the deliveries that a raised or reflected
    exception displaced (`lemma_served_b`). It rests on a premise about the registers: the record's are the ones
    that hv-spec's `exit::handled_effect` gives, which hv-spec defines for a child's exits and leaves opaque for the
    rest (#2788), and which `switch::effected` proves below, from the backend's report that the run states (#2787). No such exit ends
    the run for the VMM (`Handled::Vmm`): `handle_exit` proves
    that a served exit (`child::serves_itself`) returns no `Stop::Exit`, since the child's block lets it make only the
    exits that its record's invariant allows
    (`record::spec::child_exits`: hv's exact masks of CR0 and CR4, CR4's shadow 0 but for MCE, and the children's filter,
    `switch::children_filter`), and `route` has hv handle only an MSR that a policy can hold or that the vLAPIC takes
    (`child::handles`, `child::vmm`). It rests on the glue's `Host::covered`, whose `ensures` says that the host
    covers only such MSRs (`child::spec::handleable`, [TRUSTED.md](TRUSTED.md)), on hv-vp's `child::own::handle`,
    which leaves none of the exits that it handles to the VMM (`host_handles`), and on the glue's `Blocks::fresh`,
    whose `ensures` gives every child's block the children's filter.
  - For a reflected exception that shuts the VP down (`Reflection::Shutdown`: a #DF, or a #MC on top of a #MC, in
    the delivery that the exit cut short), the run takes two of the model's steps for the one exit, as hv-virt's
    `exit::spec::yielded` does: `exit::handled`, and then `to_root` for `Exit::TripleFault` with a report of its own
    that cuts nothing short (`switch::reflected::uncut`), so that `exit::saved` keeps the registers that `handled`
    left. The run clears the record's delivery to redo, sets the guest's activity to a shutdown, and keeps the rest
    of the record's view but the registers (`child::Exited::reflected`, from `handle_exit`'s ensures).
    `switch::reflected` proves that the record then holds the VP as the two steps leave it, shut down: its view in
    stage A (`lemma_reflected_a`), and in stage B its model with the APIC side and the run page's vector after the
    `Untake` step of the delivery that the entry held back (`lemma_reflected_b`). For a child's exception exit,
    `handled_effect` is hv-spec's `exit::handled::reflect::reflected`, which `switch::reflect_exit` proves of the
    record (#2232): the delivery that an exit cut short, as the backend reports it (`ExitInfo::reports`), is an
    exception exactly where `reflect::first` decodes one (`lemma_first`), so hv-spec's reflection shuts the VP down
    too, and leaves the record's registers, with no pending interruption and no PIC origin (`lemma_shutdown_regs`,
    from `reflect::proofs::lemma_shutdown`), given that the backend's report decodes as the exception that hv
    reflects (hv-virt's `Exit::described`: the basic reason, the vector, its kind, its error code, and a hardware
    #DB's or #PF's qualification), which the run states (`child::reflected_shut`, #2787).
  - For a reflected exception that hv injects (`Reflection::Inject`), `handle_exit` records the state that the
    delivery records in the guest and makes the injection the record's delivery to redo, and changes nothing else
    but the delivery's PIC mark (`child::reflected_on`, `child::Exited::injected`, which `handled_itself` requires
    of every served exception exit). `switch::reflect_exit::lemma_injected_regs` proves the record's registers then
    the ones that hv-spec's `reflected` gives: a double fault (`reflect::double`) with a #PF's CR2 only, and
    otherwise the delivery (`reflect::delivered`) with its RFLAGS.RF, DR6, DR7.GD and CR2, given the same report,
    which the run states (`child::handled_itself`). `switch::reflected` turns this into `served`'s premise for the exit (`lemma_injected_a`,
    `lemma_injected_b`), given that the model's VP holds the registers of the record that the VP ran with.
  - `switch::handled` proves three register results that hv's handlers for the exits that it serves itself
    (`child::Handled`) share, each as one of hv-spec's helpers for `exit::handled_effect` and each under its own
    premises, over the registers that the record holds and over its stage B model with any APIC side and PIC vector.
    hv-spec's `redo` leaves unchanged registers that already hold the delivery that the exit cut short
    (`switch::exited::cut_held`; `lemma_redo`, `lemma_cut_held_b`); that hv's `child::keep` gives such registers is
    `switch::exited::lemma_held_saved`'s, given the backend's report. Completing the instruction
    (`stage_b::hlt::completes`, with IA32_DEBUGCTL at 0) from such registers is `completed` (`lemma_completed`).
    Raising a fault, with RFLAGS.RF set and the error code dropped in real mode, is `raised` (`lemma_raised`), given
    that hv owns no CR0.PE, so that the child reads the PE that hv checks. These aren't every ending: the reflected
    shutdown above clears the delivery instead. `switch::msr_exit` composes them with the writes of hv's handlers
    for the RDMSRs and WRMSRs that `child::msr_exit` answers itself, against hv-spec's `msr_effect`: a WRMSR to
    IA32_DEBUGCTL that hv accepts is `msr_written` (`lemma_debugctl`), as is one to an MTRR that SetVpRegisters
    would take, with the MTRR set (`lemma_mtrr_written`), and the accesses that hv refuses with #GP(0), a WRMSR to
    IA32_XSS of a value other than 0 among them, are `msr_refused` (`lemma_refused`), each under `serves`'s premises
    and given the record that the handler leaves. `switch::xsave_exit` does the same for exits that `own::handle`
    answers: an XSETBV that hv-vp's `exits::xsetbv` takes sets XCR0 and completes, and one that it refuses raises
    #GP(0), each as hv-spec's `xsetbv_effect` (`lemma_xsetbv`, `lemma_xsetbv_refused`), given a CPU that supports in
    XCR0 every component that the VP's CPUID enables; an RDMSR of IA32_XSS is `msr_read` of the record's value
    (`lemma_xss_read`), and a WRMSR of 0 sets it, as `msr_written` (`lemma_xss_written`). These lemmas are about the
    record: that the CPU's registers follow, and that hv issues the IBPB, [T6](#t6-cpu-state-isolation) proves. hv
    takes a child's IBPB where the children's CPUID announces it (`exits::ibpb_announced`, hv-spec's `has_ibpb`) and the
    CPU that serves the exit has it. An RDMSR of an MTRR, IA32_MTRRCAP or SYSCFG that hv answers is `msr_read` of the
    MTRR's value in the record, of `MTRR_CAP`, or of 0 (`lemma_mtrr_read`), given the records that the handler
    goes through. A WRMSR of 0 or 1 to IA32_PRED_CMD that hv takes is `msr_written` (`lemma_pred_cmd`), and
    its other accesses to it are `msr_refused` (`lemma_refused`), given that the CPU that serves the exit
    has IBPB where the children's CPUID announces it. `switch::cr_exit` does the same for `child::cr_access`,
    against hv-spec's `cr_effect`: a MOV from CR8 writes the record's task priority to the general register and
    completes (`lemma_cr8_read`), a MOV to CR8 of a value below 16 sets it and completes (`lemma_cr8_written`), a
    MOV to CR0 where the processor doesn't fault completes and then sets CR0, as the child reads it, and IA32_EFER
    (`lemma_cr0_written`), one to CR4 completes and then sets CR4, as the child reads it (`lemma_cr4_written`), the
    accesses that hv refuses with #GP(0), a MOV to CR8 of 16 or more, and to CR0 or CR4 where the processor faults,
    for CR4 without the features that hv hides, are `raised` (`lemma_cr_refused`), and the accesses that hv leaves to
    the VMM are `redo` (`lemma_cr_vmm`). hv decides a MOV to CR0 or CR4 from CR0 and CR4 as the child runs with them,
    and hv-spec from them as the child reads them; under `record::spec::determined`, the bits that `mov_to_cr0_faults`
    and `mov_to_cr4_faults` read agree. The lemmas take the records that the handler goes through, which
    `switch::effected` takes from what the run states, and a stage B VP's accesses to CR8 are its vLAPIC's, so CR8's
    lemmas hold over the record's registers alone. For those, `lemma_cr8_answered` ties a MOV from CR8 that hv answers
    to hv-spec's `cr8_read`, over the record's registers and its stage B model, and `lemma_cr8_source` a MOV to CR8's
    operand to `cr8_source`. `switch::effected` composes these lemmas with what the run states of
    each exit that hv handles itself (`child::Exited::effected`): the record that the handler leaves
    (`child::serves`), lifted to the one that the exit left, gives the registers that `handled_effect` gives, over
    the record and over its stage B model but for a stage B VP's CR8 access (`lemma_effected_regs`), for hv-spec's
    exit as hv-virt's `model_exit` gives it, with the arguments for which `route` has hv handle it (`modeled`), given
    that the backend's report gives its exit reason and qualification (`Exit::described`, #2787), and the record's facts
    that the run's other lemmas take: `child_guest`, `determined` and `child_exits`, which the run states
    (`child::handled_itself`), and `features_hosted` and `limits_ok`, which every parked record has
    (`Record::parkable`), and which the run's loop keeps and states too (`child::run`, `child::handled_itself`).
  - The exits that hv serves itself and that hv-spec gives steps of their own take those steps: CPUID
    (`exit::cpuid_return`), an access to the hypercall page's MSRs (`exit::page_access`) or to the VP index's and
    reference time's (`exit::time::time_access`), a fast call that hv refuses (`exit::flush::fast_call`), and a
    flush, which hv completes in the run, as `fast_call` and then `FlushDone` (`exit::flush::flush_done`), with the
    other CPUs' steps in between while its targets stop. `switch::own` proves that each changes the VP only in its
    registers (`lemma_own_step`, `lemma_flush_done`). The steps in between are any that the caller's VP doesn't take
    (hv-spec's `system::elsewhere`): the other CPUs', the root's calls, and the devices', the platform's, the caches'
    and the pool's. hv-spec proves from its step relation that every run of them keeps the caller's CPU in its mode
    and its VP but for its registers and pending events, which an IPI or an interrupt may change
    (`system::stays`, `system::proofs::elsewhere::lemma_runs_stay`, #2775). So the flush as a whole keeps the VP but
    for those (`lemma_flush_steps`), and the record then holds the VP as the steps leave it, and as `to_root` leaves
    it after the yield (`switch::flushed::lemma_flushed_a`, `lemma_flushed_b`, through `lemma_answered_a` and
    `lemma_answered_b`, which `switch::served` takes for `handled`): in stage A with the events that the VP's slot
    keeps, and in stage B given that the APIC side and the run page's vector hold the VP's events as the steps in
    between leave them at the wait's end. The caller's own two steps keep its events (`lemma_flush_events`), and
    its CPU writes no APIC side during the wait, so what's left is that the deliveries that reach the side
    meanwhile are those steps' receipts. `Directory::flush` states why its wait for each target ended, from the reads
    that ended it (`directory::flush::spec`); that it marks its targets first is its code (below). That those ends are
    `FlushDone`'s `flushed`, and the deliveries' receipts, are argued premises
    ([composition](composition.md#transitions-and-the-abstraction), #2820). These steps also rest on the same kind of
    premise about the registers: the record's are the ones that the step gives, which hv-spec defines on
    `exit::handled`'s helpers: `cpuid_return` and `msr_read` write the result to EAX to EDX or to EDX:EAX and complete
    the instruction (`handled::completed`), `msr_written` completes it, and `msr_refused` raises #GP(0)
    (`handled::raised`); and `exit::flush::fast_return` defines them for the fast calls. hv-vp answers CPUID in verified
    code (`child::cpuid_exit`): it completes with the results that `exits::cpuid::answer` reads from the VP's table and
    registers, which `exits::cpuid::lemma_cpuid_result` ties to hv-spec's `exit::cpuid_result`, in EAX to EDX
    (`child::spec::with_cpuid`). `switch::synthetic` ties hv-vp's handlers of the synthetic MSRs
    (`child::synthetic_exit`) to these functions, over the record's registers and its
    stage B model: an RDMSR that hv answers with a value in EDX:EAX and completes (`child::spec::msr_answered`) is
    `msr_read` of that value (`lemma_msr_read`), a WRMSR that it completes is `msr_written` (`lemma_msr_written`),
    and its #GP(0) is `msr_refused` (`lemma_msr_refused`), each on `switch::handled`'s lemmas. `switch::fast` ties
    hv's return from a call that it serves in the run to `fast_return`: a result that it writes to RAX, or to
    EDX:EAX outside 64-bit mode, before it completes the VMCALL (`child::spec::call_answered`, which
    `child::spec::call_returned` gives) is `fast_return` of the call's status and reps (`lemma_fast_return`).
    `switch::cpuid` ties hv's CPUID answer to `cpuid_return`: results that it writes to EAX to EDX before it
    completes the instruction (`child::spec::cpuid_answered`, which `child::cpuid_exit` gives) are `cpuid_return`
    of those results
    (`lemma_cpuid_return`), and hv's results are `cpuid_result` of a VP with the record's CPUID table and the
    registers that `abi::cpuid::dynamic` reads (`lemma_child_cpuid`), which the delivery to redo and the vLAPIC's
    registers leave alone (`lemma_dynamic_kept`). The run states, right after the handling, how hv answered such an
    exit (`child::Exited::answered`, `child::handled_itself`), from `handle_exit`'s ensures and each handler's
    (`child::serves`): from the record that the exit left (`Exited::at`), CPUID with the results above, an RDMSR of
    a synthetic MSR with the value that hv read of the host in EDX:EAX, a WRMSR completed where the partition took its
    value and refused with #GP(0) otherwise (`child::refused`), from what hv read (`child::HostRead`), and a
    call from the block's registers and the XMMs that the CPU holds (`call::spec::of_guest`) with `child_call`'s
    status and reps of them and of the input that hv read (`child::spec::call_returned`). `switch::answered`
    proves from these that the record then holds the registers that the step gives, from the ones that it held as the
    exit left it, its view's in stage A and its model's in stage B (`lemma_own_regs`), and, for a flush, the ones that
    `FlushDone` gives, which the backend reports as the call's exit (`lemma_flush_regs`): the register premise of
    `lemma_answered_a`, `lemma_answered_b`, `lemma_flushed_a` and `lemma_flushed_b` (#2774). It does so under
    narrower premises that it names, which hv's handlers don't state of the model: that hv's exit is the model's,
    with CPUID's leaf and subleaf in EAX and ECX, and that what hv read of the host to answer a synthetic MSR is the
    model's (`read_as`): the page's MSR for an RDMSR, whether the partition takes a WRMSR's value exactly where hv-spec
    does (`page_write_valid`, `time::tsc_page_write_valid`), and the VP's index, the host's TSC, the TSC offset and
    the frequency, and, for a call, the input that hv read, and the XMMs that it read, which are the ones that the
    CPU holds (`switch::follows::live`), on the word of hv's DispatchVp glue (docs/TRUSTED.md), all in
    `answered_as`. From these it proves that an RDMSR reads the model's value, the page's MSR or `time::time_value`
    (`lemma_time_value`), that hv refuses a WRMSR exactly when hv-spec does (`lemma_own_msr`), and that the call that
    hv decodes is hv-spec's `child_call` of the VP's registers (`lemma_decoded`, `call::proofs::lemma_call_agrees`).
    It also takes, for a stage B VP, that the caller's registers at a flush's call and wait's end are the ones that
    the record held as the exit left it, with its APIC side as each leaves it, which its receipts may change (#2820's
    receipts). Only the glue's word and that stage B premise stay open of #2938's. hv-spec proves that the steps
    while hv waits keep the flush's reps, and a stage A VP's
    registers (`system::keeps_wait`, #2938), so a stage A flush's registers need only the ones that the VP held at the
    exit, as the other own steps' do. The run states at each such exit that a child's IA32_DEBUGCTL is 0 and hv owns
    no CR0.PE (`record::spec::child_guest`, `child::handled_itself`): it runs only DispatchVp's checkable records
    (`record::spec::checkable`), whose control block `determined` holds both (`record::proofs::lemma_child_guest`),
    and keeps them so. `switch::msr_exit`'s `serves` takes the same.
  - So each hold, exit and return of a child's run is the model's step for the VP (#2231), world-switch, by the run's
    own steps, given four premises, and, for a stage A VP, T5's links in the glue (#2783). At each, a lemma of `switch`
    proves the record that the run leaves the VP as the model's steps leave it: before a plan, or at one of the run's
    two bounds (`unplanned`), or before a VP's entry (`lemma_late_a`, `lemma_late_b`), `Yield`; at an entry that hv's
    checks refused (`refused`), `EntryRefused`; after a forwarded exit (`exited`) or one that shuts the VP down
    (`shut`), `to_root`; after a stage B HLT (`halted`), `StageBHlt`; after an exit that hv serves itself, `handled`
    (`served`) or the exit's own step (`own`), then `to_root` at a yield, or, for a reflected exception that shuts the
    VP down (`reflected`), `handled` and then `to_root`; and a stage B VP's access to its vLAPIC that hv serves is
    `Exit::Apic` as far as the vLAPIC goes (`child::accessed`, `lemma_access_b`). No exit that hv serves itself ends the
    run for the VMM, and hv checks a stage B VP's record in the activity in which DispatchVp checks its model. All of it
    is for the exit that hv decoded, which is the one that the processor reported: [T6](#t6-cpu-state-isolation) proves
    it of `Processor::enter` on both backends (`Processor::took`, #3027). The premises, of which two have an issue under
    #2033, are:
    - the registers that hv-spec's `exit::handled_effect` gives the exits that it handles, which the model defines
      for a child's exits and leaves opaque for the rest (#2788), and which `switch::effected` proves for a child's
      exits that hv handles itself, from the backend's report of their exit reason and qualification as hv-spec
      reads them, which `Processor::enter` ensures and the run states (`child::handled_itself`, #2787);
    - the narrower premises under which `switch::answered` proves the registers of the exits that take steps of
      their own (above), which rest on the word of hv's DispatchVp glue since #2938, but for a stage B flush's, which
      is #2820's;
    - the cross-CPU part of a flush: that its wait's ends, which `Directory::flush` states, are `flushed`, and that
      the deliveries that reach a stage B VP's APIC side during the wait are the model's receipts, so that the side
      holds the events that the steps in between leave (the events premise of `switch::flushed::lemma_flushed_b`),
      both argued in [composition](composition.md#transitions-and-the-abstraction) (#2820).
  - DispatchVp's refusal on a CPU that can't run children: the glue (#774) refuses with FEATURE_UNAVAILABLE where
    the calling CPU may not run children by hv-vp's `Enumerated::runs_children` against the boot CPU's record
    (`mitigation::runs_children`), or where its enumeration of the state that hv switches for children isn't the
    boot CPU's (`world::xsave_same`). `dispatch::cpus` states the CPUs on which both checks pass
    (`Enumerations::runs_children`), which boot's record takes as those that can run children (hv-partition's
    `Boot::runs_children`), and proves that the model's set is then exactly the CPUs that run guests and pass both
    (`lemma_child_cpus`), and that the model refuses DispatchVp on a CPU that runs guests exactly where a check fails
    there (`lemma_unavailable`, #2231). The glue's calls of the checks, and the enumerations that it records, stay
    trusted (docs/TRUSTED.md). The glue's other refusal, where hv has no XSAVE switch for children (`world::xsave`),
    meets no child: the table holds the root's slot alone there (#1435, on main), so DispatchVp answers
    INVALID_PARTITION_ID before it reaches that refusal, which stays as defense in depth. Nor does any CPU meet the one
    that hv-vp's dispatch makes itself, where a CPU doesn't switch IA32_SPEC_CTRL though the children reach it
    (`Refusal::Cpu`, T6): hv makes the children's filter and each CPU's mitigations from one value. So the model has
    neither.
- **Not proved.**
  - **What hv-spec needs to go along with a child's run.** `child::run` returns its own steps, each with the fact that
    hv's proofs have of it, `dispatch` hands them on, and `switch::follows::lemma_run` takes hv-spec's steps along that
    list (above). What it needs of hv-spec's state, it names (`Leg::given`). For an exit that hv forwards or serves
    itself, that's the grounds on which hv does so (`switch::forwarded::grounds`, `switch::serving::grounds`): hv's
    DispatchVp glue vouches for what it answers the run, which the run's log has, as the partition's (`Leg::answered`),
    and `switch::follows::told` proves the grounds from it, but a nested fault's, which `Leg::given` names (#3292). For
    an entry that hv's checks refused, it's that hv-spec lets hv refuse the VP,
    which `switch::refused::lemma_refusable` proves from what the run says of those checks, on a platform with the
    enterable set that the refinement gives it (above). The rest is open: that hv-spec has steps for hv's wait at a call
    that flushes, and that a VP whose call hv serves waits for no flush already (#2820), that hv-spec's VP may make the
    vLAPIC access that hv served, and that each hold of a stage B VP's lock found the APIC side that hv-spec's steps left, which
    [composition](composition.md#transitions-and-the-abstraction) argues (#2820). For a stage A VP's plan, it also takes
    that the VP's pending events are the ones that the plan's take found in its slot, or, where it takes none, that the
    ones that hv read there are pending, on the word of hv's DispatchVp glue ([T5](#t5-interrupt-isolation)). At a stage
    B VP's HLT, it takes that hv read the window that the VMM asks for as the model has it, on the glue's word, too. The
    list has the steps in the middle of an exit, too: a stage B VP's access to its vLAPIC and its halt, and the events
    that go back, of which a run loses none but a PIC vector for which its run page has no room (`none_lost`). A run
    writes a stage B VP's APIC side, and a stage A VP's slot's event words, only as its steps ask (`Steps::writes`,
    [T5](#t5-interrupt-isolation), #3292). hv has two cases without a step: an interrupt that a plan takes from the slot
    and gives back (`child::plan_a`), which hv-spec doesn't see, and a write of the side for an IPI that the VP sends
    itself (`HeldBus::send_ipi`), whose step is the receiver's (#3135). The run's log has each IPI that it sends, right
    after the access to the ICR that asked for it, and no other (`Write::Send`, #3292). The list doesn't say why hv
    leaves an access to a page that the vLAPIC claims to the VMM. hv-spec's delivery of an IPI (`Step::Ipi`) asks for no
    such access either: that hv sends no other is in the contract of hv's send (`Directory::send_ipi`). Where hv's work
    for an exit ends the run, at a HLT after which a stage B VP sleeps and at an EOI for the VMM, hv-spec's VP is idle
    from there on. What the run returns is still that VP, given that the exit cut no delivery short (`tail::lemma_tail`,
    `lemma_returned`). Processors report none for such an exit, but no contract says so. hv switches a VP's XSAVE area
    and some of its MSRs in software, so while the VP runs, the CPU has them, and the run's record has the ones from
    before the run. The lemma takes what the CPU holds in their place, whatever it is (`follows::live`). That the host
    loads it before the run, and saves it after the run, which makes the record that the dispatch parks
    (`lemma_live_shown`), the contracts of hv's DispatchVp glue say (`child::Host::enter`, `leave`), and that it reads a
    call's XMMs from there is its word (`xmm`). It's trusted for both (T6). In between, each run of the VP finds there
    what the CPU holds, the CPU then holds what that run left, and hv changes none of it (T6, `child::runs::ran_own`).
    So where the lemma takes a record of what the CPU held at each exit, its VP has the registers on which the CPU ran
    the VP (T6, `switch::finds::run::lemma_finds`).
  - **What two of DispatchVp's returns leave.** Where
    `dispatch::finish_run` makes the run a shutdown, since XRSTORS wouldn't take the XSAVE area that it left, the
    dispatch says so (`dispatch::ran::Ran::lost`). That's an exception by decision: hv-spec has no step for it, since no
    processor writes such an area. And after a stage B VP's access to its vLAPIC, as
    when its IPI wakes a halted VP, the run's steps say what hv leaves of the VP, whether the run then ends or goes on:
    what the access left, but for the delivery to redo, its PIC mark, and a fault's #GP(0) (`child::steps::finished`).
    The model leaves the same: the vLAPIC as `lemma_access_b` has it, and the other registers as the access's
    completion writes them (`switch::follows::stage_b::regs::lemma_access_ended`, #2784).
  - **What DispatchVp's contract leaves open (#3032).** `lemma_refused` says what the checks of
    a VP's registers decide. That the dispatch makes each one is in its contracts: `dispatch::invalid` refuses exactly
    where one fails (`dispatch::spec::checks_fail`), and `Host::enter` requires switched MSRs that the CPUs take
    (`msrs_take`). `dispatch::dispatch` says, for the proofs, what it saw of the VP (`dispatch::Seen`): it refuses the
    VP exactly as `dispatch::spec::refusal` says, in the order that it checks, from the record with the VMM's inputs
    taken (`dispatch::spec::made`), and a VP that it runs starts from the record with its latches applied and its
    pending event taken as the delivery to redo (`dispatch::spec::started`). That `Seen` holds the VP's own records,
    and the host's answer, rests on the code that threads them, as `dispatch`'s ghost code takes them, which is
    code and review. `child::enter_planned` enters no block in 32-bit PAE paging, and the status of each refusal,
    `dispatch::status`, is one that hv-spec explains for the reason that the refusal gives
    (`dispatch::model::lemma_status`, `refused_as`), given the glue's word on the status that it chose for invalid
    inputs (`bad_as`). The processor's own entry checks
    are proved to come before each entry: `Processor::enter` requires what `Processor::check` found. For a stage A VP,
    `dispatch::model::lemma_dispatch_a` names the dispatch's call as hv-spec's DispatchVp: `dispatch::spec::refusal`
    is none exactly where hv-spec's `valid` allows the call, and the record with the latches applied, from which the run
    starts once it takes the pending event, has the model of the VP that hv-spec's DispatchVp enters (`take_inputs`,
    `apply_latches`), given that the glue read the run page as hv-spec's decode does where the dispatch reads it
    (`dispatch::spec::reads`, `read_as`), but for the register page's values, which the dispatch checks itself through
    `policy::check`'s contract (`dispatch::values_ok`, `dispatch::model::lemma_values`, #3317), that the call's
    registers hold none that the check of the deliveries reads, as hv-spec's decode's never do (`spares_deliveries`,
    `lemma_page_spares`), and that the record that it found is well formed (`Record::wf`), as every parked record is.
    `dispatch::model::lemma_dispatch_b` says the same for a stage B VP, whose latches the dispatch applies in its hold to the APIC side that it saw (`dispatch::Seen::side`,
    `dispatch::latch::spec::latched_as`), given also that the model's APIC side is that side, which the glue vouches
    for. Neither lemma says yet that hv's decision that the VP sleeps (`Seen::sleeps`) is hv-spec's `sleeps`, nor how
    hv-spec gets from the VP that its DispatchVp enters to the run's first point, where hv took the pending event and
    loaded the record (`switch::follows::lemma_run`): one `Run` would do, which lets a running VP's registers be any.
    A VP that sleeps is parked with the record that the end of its run saved (`dispatch::end_run`,
    `dispatch::ran::saved`), but `dispatch` doesn't say that the stop that it reports for one is its decision's
    (`child::stop_of`), which host tests check.
  - **What hv reads and writes of the root's and the children's pages (#3033).** A call's step is proved for hv's copies
    of the root's pages, and so is that the dispatcher copies them in and out (`RootPages::copy_in`, `copy_out`), on the
    hypercall glue's word that its copies read and reach those frames. Also proved: that turning a fast path's page on
    writes it, and that TranslateGva's result is the model's for the words that its walk read, at the host addresses
    that the child's space gives, with each word that the walk needs and the child can read among them
    (`translate::vp_read_all`); for the loads themselves, it rests on `DirectRam::load_ram`'s row (T1's table). It's
    code that a call that changes a VP's state rewrites its register page.
  - **A child's flush (#2820).** `Directory::flush` says why its wait for each target ended. It's code that it marks the
    targets stale before it waits, that a kicked target's run ends at the mark (`HeldBus::is_stale`), that the target's
    next dispatch takes it, and that the run calls it for each flush call that it answers. What the ends of the wait
    mean for the model is argued. T7 also says nothing of a call made while a flush waits, or while a mark that it left
    stands: the table's view of a child has neither, and `runs_settle` lets no other CPU's run change them.
  - **How long one of the root's interrupts waits while a child runs.** The run's two bounds count exits. That the
    interrupt usually waits through two NMIs' exits at most is argued (`child::at_bound`), and [perf.md](perf.md) has
    measurements. No theorem rests on it, and liveness is out of scope.
  - **What T6 leaves open holds here too:** the rows on a child's run are about hv's record of the VP. That the
    processor runs the VP with that record's registers, [T6](#t6-cpu-state-isolation) proves of all but a few of them,
    and that the exit that hv handles is the one that the processor reported (#3027).
  - **Stats' diagnostic counters.** A child's interrupts that named no VP, which the directory keeps in an atomic
    counter that no proof reads, the VPs' own counters, the exits scope, and the log's bytes: no theorem speaks of them,
    the model leaves their values open, and their tests cover them.
- **Trusted.** The calling CPU is a model CPU in root mode, by the root run loop's glue (root-vmx); that it's at CPL 0
  is proved. hv's hypercall glue (approved): it holds the lock from the table's first use to the VMCALL's end, copies
  root frames only after the table says the root reaches them, reads each input once, copies to the frames that its
  ghost values name (`RootPages::read`, `Model::copies`), applies the result as the verified return says, starts the
  table once, takes the table's refined state as the ghost pre-state, and passes Stats the table's verified counts and
  census, each number in the field of its name; and after LogRead and Stats, it logs up to 64 recorded DMA faults
  through the table's verified fault drain. hv's DispatchVp glue: what hv
  reads of the host for a child's exits, the windows that the VMM asks for in the run page, and T5's links between a
  slot's events and the model's. hv's VP directory and blocks glue, and its EPT invalidation glue, as
  [TRUSTED.md](TRUSTED.md) has them.
- **Open.**
  - The premises of the run's steps (above), under #2033: the cross-CPU part of a flush wait's end and of a stage B
    VP's events and registers during it (#2820).
  - The fast path that hv doesn't have yet: the IPI fast path, fast path 2, which needs hv's own APICs (stage B,
    #2025; #2385). Fast paths 0, 1, 3, 4, and 5 are hv's (above); the fork opts its HV#1 children into 0, 1, 3, and 4
    (#2059, #2369), and every child into 5 (#2457).

## T8: VM-entry validity

| What's proved | The statement |
|---|---|
| The entry checks decide exactly what hv-hwspec's models of VMX's and SVM's decide. Under SVM, a block must also have a view that the VMCB can hold, no #DB pending in an interrupt shadow that an entry would deliver, and an IA32_SPEC_CTRL within its bits | hv-vmx `checks::vm_entry_checks_pass`, `Vmcs::check`; hv-svm `checks::vmrun_checks_pass`, `Block::check`, `block::entry::spec::valid` |
| Under SVM, the VMCB that hv-svm composes for an entry (`at_vmrun`) passes VMRUN's checks exactly where the one that the block's check reads (`entered`) does, given an ASID that the CPU has, and a TLB_CONTROL of 0 or 1 | hv-svm `Block::compose`, `block::entry::proofs::lemma_composed_checks` |
| A child's VP enters only with a block that passed them. So does the root, given that its run loop, trusted glue, checks first, as `enter` requires; under VMX, `run` checks again | hv-virt `Processor::enter`, `Processor::check`; hv-vp `child::enter_planned`; hv-svm `Runner::enter_once` |
| hv-vmx's `run` rechecks its shadow of the VMCS, and its record of the writes has every field that the checks read, with the shadow's values | hv-vmx `run::run`, `run::record::write_fields`, `run::proofs::lemma_entered_passes` |
| Under VMX, T8 holds of every entry that hv makes, the root's, the children's, and the APs' alike: the step that enters requires hv's record of its writes, which has every field of a shadow that passes the checks, and uses it up. The entry finds that shadow's values in every field that hv writes, the EPT pointer and hv's bits of CR0 and CR4 among them | hv-vmx `run::soft::RegFile::enter_checked`, which requires `run::Prepared::ok`; `run::proofs::lemma_t8`, `lemma_prepared_passes` |
| Under SVM, T8 holds of the VMRUNs that hv makes, the root's, the children's, and the APs' alike, those that a run makes again by itself among them: each finds a VMCB that passes VMRUN's checks, given for the root that its run loop, trusted glue, checks first, as `enter` requires | hv-svm `block::run::proofs::lemma_t8`, over `Block::run_raw`'s precondition (`block::run::spec::Prepared::of`) |
| The checks split into those of hv's controls, which pass on every CPU that hv lets run guests, and those of the guest's state, for a canonical block with well-formed controls and no injection, outside 32-bit PAE paging mode | hv-virt `Processor::lemma_valid_splits`, `lemma_controls_ok`, as each backend proves them |
| A write of a register to hv-vmx's block changes that register of its view and no other, and the checks decide a canonical block's guest state as they decide its view, outside 32-bit PAE paging mode | hv-vmx `block::spec::assigned`, `processor::proofs::lemma_guest_view` |
| Under VMX, a canonical block in real mode, with no breakpoint pending, passes the checks of the guest's state, given values of IA32_PAT, the SYSENTER MSRs, and IA32_DEBUGCTL that the checks accept. A new child VP's block is in real mode, with CR4.MCE set (hv-virt's `child_fixed`), and so is a root's vCPU after INIT and a SIPI, with the bit clear, given that a vCPU which waits for its SIPI is as INIT left it, since the run loop, trusted glue, doesn't enter it | hv-vmx `block::proofs::lemma_view_passes`; hv-vp `vps::regs::build`, `signal::proofs::lemma_entered` |
| A take of a CPU's latch gives the summary of the signals since the last one, which leaves the vCPU as the signals would, one after another. INIT and a SIPI leave the states that hv-hwspec's model gives, but for CR0.NE, which stays set, and CS's attributes under SVM | hv-vp `signal::latch::Taker::take`, `signal::apply`; `signal::proofs::lemma_summary`, `lemma_after_init_is_init`, `lemma_after_sipi_is_sipi` |
| hv-vmx's check for the CPUs that run guests passes only one whose entry capabilities are the bootstrap processor's, once both have narrowed their IA32_DEBUGCTL bits to ones that both have | hv-vmx `caps::Caps::same_entry_caps`, `narrow_debugctl`, `caps::proofs::lemma_narrowed` |
| A completed instruction leaves RFLAGS.RF clear, and pending the single-step trap that the processor would raise | hv-vp `root::complete` |
| A MOV to CR0 or LMSW that hv applies for the root leaves a state that the checks accept, given that the completed instruction's state is one, and under SVM, that CR3 is below 4 GiB | hv-vp `root::proofs::lemma_cr0_accepted`, `lemma_cr0_valid`; hv-virt `Processor::lemma_cr0_switch` |
| An entry of a child leaves it in the activity that it had, or active, so an active child never comes back halted or shut down, and gives its IA32_DEBUGCTL no new bit | hv-virt `Processor::enter` |
| hv's run knows of each NMI that an exit consumed, and of each machine check's exit: the backend reports the exit as one, or says that it gave it up. SVM's exits consume no NMI | hv-vmx `processor::spec::said`, hv-svm `processor::spec::gave_up_on`, both through `Processor::took`; hv-virt `Processor::given_up` |
| The states that the model lets DispatchVp enter are the set that hv-vp defines from the backend's entry checks, given the children's shared capabilities. T7's table says where hv-vp's checks fail | hv-partition `spec::represents`; hv-vp `vps::Children::new`, `record::spec::enterable` |
| DispatchVp's check refuses a VP exactly where it's in 32-bit PAE paging mode, fails the entry checks, would start with a delivery that VM entry can't make, or has switched MSRs that the CPUs wouldn't take | hv-vp `dispatch::invalid`, `dispatch::spec::checks_fail` |

- **On main.** hv-vmx decides hv-hwspec's VM-entry checks exactly, keeps the VMCS as a typed shadow checked as a whole,
  and enters through one verified path, which rechecks the shadow and writes every field the checks read, with the
  shadow's values (#894), and an entry requires hv's record of those writes (#3021). hv-vmx states the model's T8
  predicate for the entries that `run`'s contract describes, for the root's, the children's, and the APs' VMCSs alike
  (#899). hv-virt's control-block and processor contracts (#194), and hv-vmx's capabilities for them (#332). Under VMX,
  real-mode states, such as RESET's, the one after INIT and a SIPI, and CreateVp's, pass the checks at the shadow, given
  values of IA32_PAT, the SYSENTER MSRs, and IA32_DEBUGCTL that the checks accept, since INIT keeps those (#922, #924).
  hv-hwspec models the state after INIT and SIPI, and hv-spec defines the INIT and SIPI states (#325). hv-vp's INIT and
  SIPI are proved to conform to the hardware's, but for CR0.NE, which stays set, as the root runs with it, and CS's
  attributes under SVM, 9BH rather than 93H (`signal::proofs`). Only a child's are tied to hv-spec's
  (`signal::child::proofs::lemma_init_held`, `lemma_start_held`). The root's per-CPU INIT and SIPI latch, proved exact,
  INIT and SIPI applied to a root vCPU's control block, the real-mode state that they leave it in (given that a vCPU
  which waits for its SIPI is as INIT left it, since hv's run loop, trusted glue, doesn't enter it), and a CPU parked
  while its root vCPU waits for a SIPI (#293, #304, #310, #328, #951), root-vmx. hv-spec's platform holds the VP states
  that its CPUs can enter, which DispatchVp's validity reads (#973), and the ABI names the pending debug exceptions as a
  register (#963), which hv-spec knows and INIT clears (#966, #975), and the model refuses 32-bit PAE paging mode at
  DispatchVp in v0, as hv's code does (below). hv-virt's check is exact and names the pending debug exceptions (#969),
  and its entry checks split into the controls and a function of the guest state's view, for blocks that the backend
  keeps canonical, with no injection and outside 32-bit PAE paging (#1017), with controls kept well formed for every CPU
  (#1022), virt-arch-abstraction. hv-vmx's block: its view encoded in VMCS fields, its guest registers read and written
  as hv-virt names them, and hv-virt's `ControlBlock` for the VMCS shadow (#353, #400, #401, #402), and the decoding of
  VM exits into hv-virt's, defensive, so that `enter`'s exit postconditions hold by proof alone (#416), vmx-enable, over
  the exit fields that hv read, each from its own field of the VMCS, as `run`'s contract says (`run::spec::read`,
  #3045). The root's INIT and SIPI delivered through the latches, and a proof, on a model of the gated entry window,
  that it applies every acknowledged request, a model that hv's stubs and NMI handler are trusted to follow (#398,
  #575), root-vmx. The trust report checks that only hv-intrinsics' VMX wrappers and hv-vmx's `run` name VMWRITE,
  VMLAUNCH, VMRESUME, or the entry trampoline, that `run` doesn't name VMPTRLD (as identifiers or in assembly,
  TRUSTED.md's restricted names), and that the code that it checks comes from no source that it doesn't read (#1102,
  with #1180's fix for a guarded match arm's binding, and #1198, which reads an item under an attribute that may be a
  macro's, and every attribute's own tokens, as the macro's input), xtask-build-test. It checks the same of VMRUN: only
  hv-intrinsics' SVM wrapper, the machine's `Core` and hv-svm's `Cpu`, which wrap it, and hv-svm's `Block::run_raw`
  name it, but for a test guest (#3035). A test checks each
  VMCS field encoding in `vmcs::field` against a second transcription of the SDM's
  (#1110), xtask-build-test. hv-vmx's adoption of the entry split, vmx-enable: a run keeps hv's CR0 and CR4 bits and
  states what an entry and an exit leave of the shadow (#1152), an exit's guest state is put in the view's form (#1153),
  a block enters with controls taken from the processor that runs it (#1155), and `accepts` is specified as the checks
  on the guest state that a view stands for (#1158); a canonical block's guest state checks like its view's (#1167), the
  checks split for VMX under the same premises (#1168), hv's controls and host state pass on every CPU that keeps
  `cpu_ok` (#1172), and every `Cpu` keeps it (#1174). The bridge from a real-mode view to the checks, for a canonical
  block with bit 12 of its pending debug exceptions clear, and with such values in those MSRs (#965), vp-regs.
  Completing an instruction leaves the single-step trap that the processor would raise pending and clears RF (#1151),
  world-switch, and a test checks that a halted guest with TF set needs that trap (#1204), vmx-enable. hv-vp's child
  loop runs the entry checks before every entry of a child's VP (#620), world-switch. hv-vmx's `Processor` for a CPU in
  VMX operation, whose `accepts` is #1158's spec (#423), with the payloads that reflecting an exception needs (#514),
  and children's CR8 and RDPMC exits and TSC offsetting (#585); a filter's I/O and MSR bitmaps apart (#601), the HLT
  activity state offered only without a hypervisor below (#614), children kept from user waits and supervisor state
  (#651), CR2, DR0 to DR3, and DR6 switched between guests in software (#816; #3017, in T6); and the per-CPU line: the
  check behind it is proved, that a CPU's entry capabilities are the bootstrap processor's (`Caps::same_entry_caps`,
  once each has narrowed its IA32_DEBUGCTL bits to the ones that all of them take, #2927), and that only CPUs which pass
  it run guests is trusted glue; and an entry that a machine check fails handed back (#508), with vmx-smoke's guest run
  through hv-virt on every CPU (#1244, a scenario), that children's large pages are single 2 MiB leaves only if every
  CPU that hv's glue adds allows it (`caps::LargeLeaves`, #565), speculation mitigated across VM entries and exits
  (#665), with every mitigation that the CPU supports in vmx-smoke (#1251), which hv-vmx's `Cpu::switch` picks as its
  contract says (#3053), vmx-enable, and in trusted stubs, the VM entry made restartable behind a per-CPU gate
  (#572), root-vmx. The root's VMCSs and run loop, trusted glue that checks every entry, as hv-vmx's `run` does again,
  and resets the platform if a check fails (#610), root-vmx. That a latch hands its CPU every signal once, in order
  (#759), and the root's CR0 mode switches (#684, #685), root-vmx. The NMI glue that the entry window assumes is trusted
  (#615, smp-bringup). Every MOV to CR0 or LMSW that the root's dispatcher applies leaves a state that the checks accept
  where the completed instruction's state is one, so a canonical block with no injection passes `Processor::check` where
  its controls do (hv-vp's `root::proofs::lemma_cr0_accepted` and `lemma_cr0_valid`, over hv-virt's
  `Processor::lemma_cr0_switch`, which hv-vmx and hv-svm prove, #2389): the exit comes at CPL 0 (`Guest::cr_exit_ok`),
  the CPUs' IA32_VMX_CR0_FIXED1 lets MP, EM, TS, WP, and AM be 1, as discovery requires, and, under SVM, CR3 is below 4
  GiB where the switch leaves IA-32e mode (#2563). What an entry of a child keeps (#1282), vmx-enable: hv-virt's
  `Processor::enter` now promises that a child's IA32_DEBUGCTL gains no bit, and that a child comes back active, or in
  the activity that its control block had before the entry (#2231, #3034).
  hv-vmx and hv-svm check both at every exit, in the state that the exit saved; should a check fail, it puts back
  the state from before the entry and reports an unsupported exit. `ControlBlock::lemma_absent` adds that a register
  that isn't well-formed reads 0, which hv-vmx proves of its view. A new VP's control block, as CreateVp builds it, is
  in real mode at hv-virt's view, which is #965's premise for a new VP (#931), vp-regs. A child VP's control block,
  which hv-vp builds and verifies on two trusted primitives (#821, with #810's constructor), over hv's blocks glue,
  which builds it on hv-vmx's verified `Block::new` (#1358), hypercall-core. The children's entry checks on the VMM's
  inputs: DispatchVp's hooks take the register page's inputs into the block, then run the exact entry checks on that
  block, so the block that it checks is the one that it enters, and hv-vp's dispatch refuses it where a check fails
  (`dispatch::invalid`, whose contract names each one, #3043), which the glue returns as INVALID_REGISTER_VALUE (#748,
  which landed with #774; #769's exits landed as #1296), world-switch. DispatchVp's acceptance, in the same contract: it
  runs the backend's check on the state with the register page's fields taken (#943), and refuses 32-bit PAE paging mode
  in v0 (#976), world-switch. For a record that hv can check (`checkable`), whose delivery to redo reads back from its
  pending interruption (`redo_wf`), the conditions of those refusals, with those of both-pending events and of a first
  delivery that VM entry can't make, hold exactly where its view leaves hv-vp's enterable states (#1233, #1529), and a
  child's run keeps such a record checkable (#1510), world-switch. The model's enterable states are hv-vp's: the
  partition table's refinement pins them to the VP port's set, which hv-vp defines from the backend's processor, the
  children's entry capabilities, and the switched MSRs' rules (#1770, #1810, world-switch), over #1017's split,
  `state_of`, the shadow's canonical form, and the registers' VMCS mapping (#1017, #400 to #402), with the model's set
  possibly infinite (#1228). That the capabilities are the children's shared ones, equal on every CPU, which boot checks
  (vmx-enable), stays a premise of the hypercall glue.
- **Not proved.**
  - Under VMX, that the shadow's launch state is the VMCS's, which is code: `Processor::load` keeps it after its
    VMCLEAR. With the wrong one, the VM entry fails, and hv stops the CPU.
  - **What DispatchVp's contract leaves to its code (#3032).** `dispatch::dispatch` refuses a VP that it holds exactly
    as `dispatch::spec::refusal` says (#3055), so it runs none whose state fails a check, by the records that its
    ghost value `dispatch::Seen` holds. That these are the VP's own rests on the code that threads them. The run
    enters no block in 32-bit PAE paging (`child::enter_planned`). hv enters no block that fails the
    processor's own checks either way.
  - What a tool or a test checks: that only hv-vmx's path names VMWRITE and VMX's entry instructions, that it makes no
    other VMCS current in between, which would be the one that the guest runs on, and that only hv-svm's
    `Block::run_raw` names VMRUN, by the trust report; the VMCS's field encodings, by a second transcription; and a
    test guest through VMRUN, by svm-smoke.
- **Trusted.** The root's run loop, which builds the root's VMCSs or VMCBs, and checks each entry. hv-vmx's `run` checks
  it again, but hv-svm's `Runner` only requires that it passed, so the root's entries under SVM rest on the loop. hv's
  bring-up of VMX and SVM on each CPU, which lets only the CPUs that pass the check of their capabilities run guests.
  The path to the hardware, each part with a row in [TRUSTED.md](TRUSTED.md): VMWRITE stores the field, VMLAUNCH and
  VMRESUME enter with the current VMCS, the entry and exit trampolines, and the reads of the capability MSRs that the
  checks use. In these stubs, the gated entry window, with the NMI handler's rewind, over a proved model of that window
  (`signal::window::proofs`). And hv-hwspec's models of the checks and of the state after INIT and SIPI.
- **Assumed.** The model of the entry checks is sound in one direction: a state that passes the modeled checks passes
  the hardware's. The owner approved this, for entries from 64-bit mode at CPL 0, outside SMM and SEAM, without MOV SS
  blocking, and with a current VMCS that isn't a shadow VMCS. That hv's entry path meets those conditions rests on its
  trusted entry trampolines, and no real-CPU probe tests the assumption yet. Under WHPX, an entry in the HLT activity
  state fails although the model accepts it, so hv avoids that state under any hypervisor (#614).
- **Deferred to v2.**
  - What a VMCS holds across VMWRITEs and entries (option B, which the owner approved on 2026-12-04): a trusted model
    of it in hv-intrinsics' VMX wrappers, which hv-vmx would thread through each VMCS's writes and entries (`Held`,
    #1332), over which `run` would skip the host-state writes (#1349) and the stable control writes (#1352) that
    wouldn't change the VMCS, vmx-enable. It's sound, but nested, it made exits faster on some hosts and slower on
    others. So on 2026-12-21 the owner closed the three PRs without merging them, and deferred the option to a
    bare-metal measurement in v2 (#2084); the branches are kept, and T8 doesn't rest on the model. If it comes back,
    the conditions in #1332's body still hold, and its VMCLEAR and VMPTRLD rows still await the owner's approval.
    Option A (#1393, #1400, #1418, #1429, #1437) was closed on 2026-12-05 after it failed its before/after gate on an
    Intel host; its branches are kept.
- **Open.**
  - Review facts that connect the proofs to the hardware: the field encodings match the SDM's (vmx-enable), which
    #1110's second transcription and a cross-check against Linux's `enum vmcs_field` (2026-12-03) back; #1110's
    test fails on a constant in `vmcs::field` without a row in its transcription (#2234). Review also covers what
    the trust report can't see: instruction bytes that assembly encodes as raw bytes, and an assembly macro that a
    macro's metavariable names.
  - That completing the root's instructions keeps its state one that the checks accept (root-vmx). The root's CR0
    mode switches take it as a premise (#2389): a 64-bit RIP that completes to the first non-canonical address is
    one that VMX's checks refuse. Under SVM, a switch out of IA-32e mode also takes CR3 below 4 GiB as a premise,
    which hv-hwspec's reading of VMRUN's checks needs until AMD hardware validates it (#2563). The check gate keeps T8
    regardless, and root-smoke tests the states. So it's about liveness, and has no issue
    ([Composition](composition.md#the-root-run-loop)).
  - AMD's SVM, M8 ([across the theorems](#across-the-theorems)): hv-svm's entry checks decide hv-hwspec's model of
    VMRUN's checks (#1351) on the VMCB that an entry composes from a block (`checks::vmrun_checks_pass`), with the
    block's own refusals (`block::entry::spec::valid`), and its runner takes only a block that passes them
    (`Runner::enter_once`), on main (#1577 to #1581, #1692, #1703, #1786, #1788 to #1791), over hv-hwspec's models of
    SVM's capabilities, the VMCB's fields, and what enabling SVM takes (#1330, #1338, and #1342), under the
    orchestrator's provisional approval (see the hardware models under the assumptions). The path reaches the hardware
    through the VMRUN trampoline and VMSAVE, trusted in hv-intrinsics (#1398), and no AMD processor has run it on bare
    metal yet (#2073).

## T9: panic and UB freedom

| What's proved | The statement |
|---|---|
| In the verified crates' code but their trusted items, no arithmetic overflows, no access is out of bounds, no assertion fails, and no panic is reachable, given that hv's glue, which is trusted, meets the preconditions of the verified functions that it calls | Verus's own obligations for each function that it verifies |
| Every function's proof keeps to its crate's budget, rlimit 10 | The same run, `cargo xtask verify`, which fails otherwise |

- **On main.** Verus proves, in all the code of the verified crates but their trusted items ([TRUSTED.md](TRUSTED.md)),
  that no arithmetic overflows, no access is out of bounds, no
  assertion fails, and no panic is reachable. CI's `verify` job checks each verified crate within its budget: a
  pull request's run checks the crates that its changes can affect, with their dependents, and runs on main, on
  demand, and the nightly stability job check all of them. It adds `--no-cheating` where a crate trusts nothing;
  crates with trusted items or VerusSync protocols have their trust inventoried instead. The trust report, a tool's
  check, requires one TRUSTED.md entry per trusted item and rejects `assume` and `admit`. It also rejects unverified
  code in verified crates, apart from what its policy allows outside Verus: test-only code, declarations, constants,
  type definitions, and a few listed macros. It limits what verified crates build on to the workspace's crates and
  Verus's, which keeps external macros out of its scan's reach. The nightly job re-verifies four times to catch
  unstable proofs. Every crate's budget is rlimit 10, which every function keeps to: hv-partition's `policy_call`,
  the last at 30, came under it once its proof went through lemmas that name only its class's decoding (#2416).
- **Trusted.** The trusted code (assembly entry and exit, instruction wrappers, hv's wiring, hvloader, the console
  drivers, and the verified crates' own register and memory accessors and `Display` impls) rests on review and the QEMU
  scenarios. So do the preconditions of the verified functions that hv's glue calls, since Verus checks them only in
  verified callers, and the safety obligations that `unsafe` functions document for their callers, which Verus doesn't
  check even where it verifies the function, as for hv-vmx's `run` (its current VMCS, its host state, and what its EPT
  and bitmaps give the guest). Verus doesn't check allocation failure; hv allocates its long-lived structures from a
  heap at boot. Verus, Z3, and rustc are assumed sound. The nightly job also verifies under the default seed, and all
  five of its runs use `--margins`: each run's summary lists every function whose largest query is above 70% of its
  crate's budget, and the run fails for one above 80% that no `above-margin` entry names (#2450). The issues that bring
  such proofs back under are filed under #2033.

## Across the theorems

| What's proved | The statement |
|---|---|
| If hv met the end-to-end obligation, T1 to T5 and T10 would hold in every state that hv reaches | hv-spec `theorems::refines`, `theorems::proofs::lemma_end_to_end` |
| hv-mm builds the frame table that its inputs describe, one that the model's initial states allow, or refuses | hv-mm `FrameTable::from_platform`, `boot_iommu`, `boot` |
| Boot's record is an initial state of the model where boot's checks passed (`Boot::checked`), given that x2APIC IDs number the cores as the manuals say (`Boot::topology`), and that only CPUs that run guests have root vCPUs (`Boot::recorded`); and the model has an initial state | hv-partition `partition::boot::proofs::lemma_state`; hv-spec `system::proofs::lemma_init_exists` |

What M8 proves of SVM and AMD-Vi is in the theorems' own tables.

- **Composition.** hv-spec states hv's end-to-end obligation (`theorems::refines`, #919): every state that hv
  starts in abstracts to an initial state, and each of hv's transitions, from a state whose abstraction satisfies
  the invariant, is a run of the model's steps, after which the caches may settle, since hv's shootdown batches a
  call's invalidations. It proves that the obligation gives T1–T5 and T10 in every state that hv reaches. Nothing proves
  that hv meets it. Each call but DispatchVp is proved to be a step of the model's, or, for a finalized child's
  AssertVirtualInterrupt, the sequence of its holds, against hv-partition's ports (hv-hypercall's `lemma_t7`), and hv-vp
  proves what each hold, exit, and return of DispatchVp's run does, by the steps that the run returns, and that hv-spec
  goes along with the whole run, under premises that it names (`switch::follows::lemma_run`). That the processor gets
  what hv's records hold is proved of all but a few registers, given what the trusted code that loads them says of it
  (T6). The wiring, which is trusted, connects them under the assumptions in its TRUSTED.md rows.
  [Composition](composition.md) argues it path by path (#921, vmx-enable), and [PLAN.md](PLAN.md) records the decision
  (#989).
- **Boot inputs and the initial state.** The memory map, hv's ranges, the RMRRs, the DRHD windows, and the direct
  map's base come from trusted wiring (hv-early, vtd-iommu); frame-ownership has moved the decoding of the first four
  into hv-mm (#1105, #1106, #1142, #1143), and hv's wiring calls it (#1235), so for the memory map and hv's ranges only
  the raw reads stay trusted, and the direct map's base stays trusted wiring. hv takes every unit and every RMRR of the
  DMAR, as `dmar::take` proves (#3023). On AMD's platforms, hv-iommu takes the IOMMUs, their register windows, and the
  IVMD ranges from the IVRS in verified code (`ivrs::take`), which proves that it takes them all (#3023), and refuses a
  block of a type that it doesn't know (#3047), and that each IOMMU is valid and within reach, and hv-mm
  takes the IOMMUs' records in a
  vendor-neutral form (#1605).
  From them, hv-mm's verified `FrameTable::boot` builds exactly the frame table that its inputs describe, one that the
  model's initial states allow, or refuses, and `FrameTable::from_platform` (#1142), through `boot_iommu` and `boot`, is
  the glue's entry point, which main's boot calls through vtd-iommu's `frames::table` (#544, #1235), and root-vmx's root
  EPT at boot takes its runs from the table (#607). Verified code builds the root's EPT, its identity domain, and its
  VMCSs, and boot's record (hv-partition's `partition::boot::Boot`, #2390) ties hv's whole state at boot, with the
  root's VPs (the bootstrap processor's active, the others waiting for a SIPI after INIT), the CPUs, and the platform
  facts that the invariant records (the lock bits, SMT and the CPUs that run guests, the TSC frequency, the partition
  cap, the VP states that the CPUs can enter, and the root's intercepts), to one of the model's initial states:
  `lemma_state` proves that the record's state is one, with the parameters that `Partitions::new`'s refinement takes,
  where boot's checks passed (`Boot::checked`), given two premises that no check establishes: that the CPUs' x2APIC IDs
  number their cores as the SDM and AMD's APM say (`Boot::topology`), and that only CPUs that run guests have root vCPUs
  (`Boot::recorded`). `lemma_system_boot` gives `system_ok` there, from more premises, which
  [Composition](composition.md#boot) lists, among them that physical memory holds hv's tables, and that no CPU caches a
  guest's translation yet. hv isn't verified, and `hypercall::start` builds no record: that the record's fields are what
  hv's boot has stays part of the trusted composition in v0, which review checks ([Composition](composition.md), "The
  start"). With the development-only override of the lock check, the record isn't locked, and the lemma doesn't apply.
  Such a state exists on SMT hardware: the SMT clause constrains only the CPUs that run guests (`Platform::guest_cpus`),
  not the siblings that hv parks, and `lemma_init_exists` builds one with two threads of one core (#2521). The record
  covers SMT on too, the explicit opt-in of `smt` in `hv.toml`: then every listed CPU has the root role, so any of them
  may run guests, and the clause doesn't apply.
- **Liveness and timing** are out of scope: lock fairness, the end of a shootdown's wait, and whether the INIT and
  SIPI states and the root's completed instructions pass the checks.
- **Validation on hardware.** So far nested runs only, and none counts as a physical check, which v2 makes (owner,
  2026-12-18). hv's scenarios, among them Azure Linux as the root with Linux children, run nested on VT-x and on SVM:
  on development hosts under WHPX, and on GitHub's runners under KVM, each night and on demand ([the KVM
  lane](ci.md#the-kvm-lane)). [PLAN.md](PLAN.md) §9.1 says which ran when, and what failed. The entry-check model has
  no real-CPU probe, VT-d takeover is unvalidated on bare metal, where hv refuses to start if the firmware's
  invalidation queue won't stop (#990, owner-confirmed on 2026-12-03), and the ACPI layouts are checked against QEMU's
  fixtures only. These wait for the test machine, and physical validation is deferred to v2 (owner, 2026-12-18), so
  they stay unverified until then (#2053, #2111). The owner approved a plan for it on
  2026-12-04: a USB stick that runs each iteration's experiments
  unattended, under one standing approval per iteration (docs/bare-metal.md's safety rules and unattended runs, #1353,
  #1360), and nothing boots real hardware until the owner approves an iteration. The plan changes no theorem's
  premises, but it is to test three of them on the machine: hv's builds there never set the development-only
  overrides, so hv itself checks the lock bits and requires a catch-all VT-d unit (T2, T3); before hv runs, a probe is
  to record the platform's locks, each CPU's SMRR, and each VT-d unit's capabilities, and predict hv's refusals from
  hv's own checks (T2, T3); and hvloader is to record the boot inputs, and each VT-d unit's state at handoff, which
  the takeover's assumptions are about (T2, T4). On main:
  - the probe, which records each CPU's CPUID, identity, and VMX MSRs, the ACPI tables and regions, the platform's
    locks and host bridge, the DMAR's units and RMRRs, the watchdog, and the machine's devices (#1364, #1371,
    #1378, #1394, #1423, #1424, #1452, #1453, #1476), and predicts hv's ACPI, sleep-register, survey, and HPET
    checks, hv's x2APIC check, which CPUs run children, by hv-vp's `runs_children` (#1589), and whether each CPU that
    hv starts has the bootstrap processor's SMRR (#1436, #1464, #1473, #1495, #1509); its tests run on the CPU that
    the q35 run recorded (#1575); it ran end to end on a native boot of the stick under QEMU's q35, with an emulated
    VT-d unit, TCG's maximal CPU, and two threads per core, where every collector succeeded and its predictions were
    as designed (linux-direct-boot);
  - replays over `bootinfo.bin`, whose format, writer, and reader are on main, with the previous boot's log (#1368,
    #1369, #1438), and which hvloader writes with BootInfo, the memory map, and the command line (#1597), the DMAR and
    the CPUID leaves that hv reads (#1667), the VMX, lock, and MTRR readings (#1668), the VT-d units' registers and
    queues at hand-over (#1688), and the watchdog's status as hvloader found and armed it, with the record's end
    marker (#1735, #1763), written again while its write changes the memory map (#1762): of hv's
    BootInfo, lock, DMAR, and frame-table checks, the DMAR's through hv-iommu's `dmar::take` (#1390, #1430, #1492,
    #1493), and of the root's MTRR and MAXPHYADDR checks, with hv-partition's code (#1494), and of VT-d's bring-up
    checks over the units' registers, with hv-iommu's code (#1566), with records that hvloader wrote under QEMU as
    fixtures (#1524), re-recorded whole, with VT-d's sections (#1697), and the identity domain built within a host
    budget (#1764);
  - the stick's runner, hv-bm, with its plan, state, ladder, and checks (#1384, #1414, #1415, #1428), its boot
    records and a lost boot's evidence (#1416), its loop on Linux (#1417), its service, evidence bundle, and package
    (#1526), its upload of a run's bundle and its checksum to the directory that HVRESULTS' upload.conf names (#1541),
    how it finds a lost boot's stop by hv's fatal-report marker (#1486, #1501), with test-hang's and test-crash's
    hooks acting on a run's first boot only, so that the next boot replays the report (#1625), and how it reads a
    watchdog reset from the next boot's `bootinfo.bin`, falling back to the driver's boot status (#1609), which needs
    a TCO that could reset the machine (#1785, linux-direct-boot); hvloader's
    one-shot, native mode, and ladder (#1395, #1439, #1470), with its arming of the platform's watchdog right before
    hand-over (#1752), a scenario's results volume (#1500), and hvloader's boot
    directory and log (#1558), and its copy of the persistent log region, as it found it, to prevlog.bin (#1565),
    which a one-shot `fresh` then starts over (#1573); the stick's partitions (#1396), its root's setup (#1444), and
    self-update: its formats (#1426), its manifest, its staged commit, its downloads and signature check, its taking
    of an update, and its wiring, with the image's key and the stick's wakes (#1548, #1555, #1562, #1561, #1564); the
    stick's image with its ladder (#1527), its test of the OS that runs it, `root-checks` (#1680), and its power-off
    from emergency or rescue mode (#1704); the ladder's rehearsal under QEMU, a scenario that boots the stick through
    its plan's steps and reboots, then checks HVRESULTS and the bundle (#1623), with `--plan`, which rehearses an
    iteration's plan (#1647), a native step that reboots into its stage again (#1716), its hold under TCG on a loaded
    host (#1710), a hang that only the platform's watchdog ends (#1784), and its unpack with the report's own reader
    (#1754); and the report, which reads each boot of hv's log (#1381, #1432, #1467, #1468), compares the
    probe's predictions with each boot (#1483, #1484), shows the last lines of each failure (#1520), reads a run that
    ended on a plan that didn't parse (#1705), takes packed bundles (#1521), runs the replay over each boot's record
    (#1737), reads no more of a bundle's file than it needs (#1766), and shows the machine's record from the last
    probe (#1806, #1824);
  - the libraries that let the probe and the replays run hv's own checks and print its lines: hv-boot's lock
    refusals and x2APIC check (#1401, #1473), hv-acpi's sleep-register checks (#1373), its table lookup and the root
    view's refusal lines (#1419), and its PM-timer and HPET-register checks (#1443, #1495), hv-iommu's DMAR take, unit
    checks, and start refusals (#1448, #1474, #1516, #1475), hv-smp's CPU list (#1447), hv-partition's MTRR refusals
    (#1455), and the survey's lines (#1443).

  On main too: hvloader-core's decision of which MSRs a record reads (#1829), and the report's account of the
  platform watchdog's evidence for a boot that hung (#1843, design-docs).
- **AMD's SVM (M8).** The owner started M8 on 2026-12-04, in parallel with DispatchVp's chain. hv-virt's interface
  stays as it is, so an SVM backend, hv-svm, implements it as hv-vmx does, without next-RIP saves, decode assists,
  flushes by ASID, or virtual NMIs ([the SVM backend](architecture/svm-backend.md), #1329). The theorems rested on
  hv-vmx, EPT, VT-d, and the VT-x models, so each needed SVM's counterparts, svm-backend. M8 was on the critical
  path (#1586), and #1584 ordered it toward a child under SVM. Its gate landed on 2026-12-08 (#2142, #2044's fix): a
  build with the `svm-root` switch alone ran the root under SVM, over AMD-Vi in production (A8d, #2037), and SVM's
  partition table holds children (#1972), which `svm-child-smoke` runs (#2018, #2019). Since #2143, every build picks
  SVM on AMD's and Hygon's processors, by their vendor, and the switch is gone. What stays open is under #2026 and
  #2027. Each piece:
  - T1 to T4 and T10 over AMD's nested page tables: hv-paging's NPT format (#1337), the nested-paging format trait
    (#1344, T1 and T10), NPT's instance of it, with its meaning in hv-virt (#1357), and hv-ept's managers generic over
    that trait, the children's (#1350) and the root's (#1354), are on main, so that NPT reuses EPT's proofs, and
    hv-virt takes its nested types and views from hv-paging (#1538, virt-arch-abstraction). hv's PAT gains WC and WP
    in entries 4 and 5 for NPT's leaves, while hv's own mappings keep to entries 0 and 3, which a test pins (#1343).
    NPT's walks, faults, walk writes, and memory types (#1359, #1361, #1363), and SVM's ASIDs and TLB control (#1376),
    have hardware models of their own, on main (hwspec), and hv-ept's tests run on both formats (#1366).
    hv-partition's ports to the table managers, and what its calls prove for T4, become generic over the format, as
    #1397 designs them: the ports carry their format, and each partition its own (#1553, paging-ept); their link to
    the processor's walk becomes the format's walk statement (#1556); and the root's EPT and NPT share one adapter,
    generic over the format (`RootSpace<F>`, #1590, #1397's step 3c, paging-ept), as the children's address-space
    adapter does for both nested formats (`Space<F: ChildFormat>`, #1606, root-vmx), so the partition table can take
    the root's NPT as its root port, which hv's SVM wiring builds for `svm-root-smoke`. hv's builder of that NPT uses
    hv-ept's verified `Root<Npt, _>` (#1354) directly, on the runs that the root's EPT takes (#1523, root-vmx); hv's
    SVM wiring calls it at boot and gives its root to the root's VMCBs as their nested CR3 (R3b, #1904), with each
    leaf's type proved to be the one that hv made it for (#1519), and SVM's partition table holds the children's NPTs
    (#1916). hv-svm's instruction fetch (#1696, V10 (b), hypercall-dispatch) reads the root's RAM through the root's
    fetch port (#1706, hypercall-dispatch), which walks the root's identity tables without a lock, as hv publishes them
    (#1698, root-vmx), with hv-ept's `lookup_in` (#1686, paging-ept), which finds what the format's walk finds in any
    tables that hold what it loaded (#3029), and
    refuses a frame that isn't the root's RAM or a leaf that is write-combining (`fetch::readable_type` of the leaf's
    `memtype_of`, #1701, paging-ept, and #2140, which reads under the other types, uncacheable included, as a root whose
    MTRRs are off needs), each word's walk and load in one `shootdown::withheld`; a child's memory for that fetch,
    through its NPT, is on main too (#1751, world-switch). T4's cache model, over each backend's model of its processor,
    with an ASID's nested root as a translation's tag, is designed (#1601), and its interface (#1633) and VMX's instance
    (#1634) are on main, and so are T4's proofs of what the CPUs cache over it, for any backend's processor: each CPU's
    invariant (#1670) and its step lemmas (#1672), a hold's CPU traces (#1678) and pairs (#1687), the cache's traces
    while hv changes a table (#1683), and the run loop's invariant, kept through the CPUs' fills and evictions (#1709,
    #1714) and hv's protocol steps (#1717), and a hold's end (#1721), paging-ept. Step 2b, designed in #1726, moves what
    a CPU may use and write, `o1`'s read side, and the run loop's start onto the model before NPT's instance: the
    model's uses and writes, with EPT's instance, are on main (#1734), and so are `o1`'s read side over them (#1750),
    guests' and hardware's writes (#1761), the run loop's start (#1774), and the fills' context premise, `current`,
    which hv's entry into a guest gives and its fills and the processor's own evictions keep (`enters`, `drops`, #1760),
    paging-ept, so that `o1` names no EPT type. Step 3, NPT's instance, has its facts on main: a nested mapping that a
    walk from N_CR3 reaches translates as the walk does (#1793), what a nested walk reads and reaches in memories of
    hv's NPT tables (#1808), what a processor may translate of hv's NPT through what it caches under the root (#1809),
    and fills (#1812), paging-ept, with the pool's flush and entry steps as relations (#1804, root-vmx); and so are hv's
    changes to its NPT (#1817) and its walks' translations and writes (#1820, with hwspec's #1826), and SVM's instance
    of the cache model (#1855). Step 4's code is on main: under SVM, hv's shootdown flushes a CPU's guest translations
    through its processor's flush request, not INVEPT, which the CPU's next VMRUN takes with GIF clear (#1828,
    paging-ept), and the runner's `enter_once` takes it after CLGI, before it assigns an ASID (#1788), which each VMRUN
    requires (`Block::run_raw`, #3021). The SVM clauses
    of the trusted row "hv's caches through a hold" are on main too, and with them deposits into the root's NPT
    (#1918); #1584 made them a prerequisite of the root's run under SVM (`svm-root-smoke`). SVM invalidates by
    giving fresh ASIDs rather than flushing by ASID, and a CPU flushes every ASID when it runs out, as hv-svm's
    per-CPU ASIDs do (#1382); the ASID pool is proved against #1376's TLB model: what a VMRUN, a fill, and an eviction
    leave standing for each nested root, with a fill adding only to the running guest's root (#1651, #1654), and
    nothing standing from a flush request's store until the next VMRUN's flush (#1739), root-vmx. Each CPU's SVM
    processor holds its ASIDs and that request's cell, which hv's NMI handler sets (#1591), and the run path takes the
    request with GIF clear, after CLGI (#1720, #1788), before it assigns the next VMRUN's ASID; hv-svm's pool retires
    the ASIDs of the roots that a flush names at once (`asid::Pool::flush`), as SVM's `Processor::flush` ensures
    (#3035; #1745, design). The first code steps of #1397's design are on main: hv-paging and hv-ept split
    EPT's processor link from the format's walk, leaving the ports as they are (#1462), and its step 2 states the calls'
    kept and settled facts and the quarantine's drops over a generic table format, and gives hv-paging's table engine a
    generic `dropped`, of which EPT's cache model's is the instance (#1536, #1537), paging-ept; the proof that the
    hardware's nested walk finds what hv-paging's NPT view holds, given that hv itself runs with 4-level paging and
    EFER.NXE, is on main (#1427, root-vmx), and hv's nested tables
    preset bit 6 in their table entries too (#1681, root-vmx). hv-ept's root tables keep read-only aliases beside the
    identity, which no change touches, and hv-ept checks, builds, and looks them up (#1768, #1769, #1778, #1823,
    root-vmx), for T3's page of all ones (below). The DMA sides needed AMD-Vi, which is on main. hv-mm takes the IOMMU's
    records in a vendor-neutral form (#1605, frame-ownership). AMD-Vi's bring-up is
    designed, with one device table that sends every device to the identity domain (#1676). Its registers and the
    values that hv writes (#1689), its commands as `amdvi`'s invalidations (#1702), and its bring-up registers, which
    quiesce what firmware left running and prove the order that turns an IOMMU on (#1711), are on main, and so are its
    command buffer, a trusted model of its tail pointer and completion store (#1759) under a verified queue of
    invalidations that a COMPLETION_WAIT waits for, with halts detected, which tests check (#1777), its device table,
    every entry of which sends its device to the root's identity domain (#1803), and AMD's I/O page table format for
    hv-paging (#1821), with the IOMMU's walk through hv's tables linked to `amdvi`'s model (#1822), and the identity
    domain generic over the table format (#1833), vtd-iommu; its 32-bit completion data restarts once used up, once
    every COMPLETION_WAIT has finished (#1783). The identity domain's AMD-Vi instance and the frames that it leaves out
    (#1834, #1838) and the bring-up's glue (A7) are on main, and so, since A8d (#2037), is the root over AMD-Vi in
    production, and hv reads each IOMMU's event log, whose entries hv-hwspec's `amdvi::event` models (A6, #2056).
    hv-iommu proves AMD-Vi's side of T4 over them: its cache invariant, where DMA through its caches reaches, and that
    hides, reveals, and the hardware's steps keep it (A8b, #1997, #2001, #2002, #2003), which hv-partition's IOMMU port,
    generic over the vendor, forwards (A8c, #2012 to #2017, with the vendors' model trait since #2057; T4).
    hv-acpi parses the IVRS and each IVHD's device entries in
    verified code, with a fuzz target (#1700, #1708, #1719,
    acpi-root-view). hv-hwspec models an AMD IOMMU's DMA translation, caches, and invalidations (#1637, #1638, #1639,
    with SysMgt 10b decided in #1699), and proves when its caches are fresh for a domain (#1653, #1660, #1722), that
    fresh caches translate as memory does and give only memory's accesses (#1723, #1724), with `amdvi::cache` narrowed
    so that a walk faults at an entry only at levels 1 to 5 (#1729), that fills keep them fresh (#1731, #1732, #1733),
    and freshness up to harmless page directory entries, for the driver's reveals (#1738), all on main, hwspec. The
    model covers requests whose first TLP prefix is a PASID TLP prefix too: with guest translation and the exclusion
    range off, as hv keeps them, a valid entry has them blocked wherever they go
    (`amdvi::proofs::lemma_pasid_blocked`). A PASID TLP prefix behind another prefix, whose handling 48882 leaves
    undefined, stays outside the model, an assumption of AMD-Vi's DMA isolation, hwspec.
  - T3: the root's intercept filter on SVM, as permission maps that verified code fills from a filter policy: the I/O
    map (#1346), the MSR map, which intercepts the range of SVM's and AMD's system MSRs, and EFER, whatever the policy
    says (#1347), and the filter that control blocks point at, proved to be the one that hv-virt asks for (#1348), all
    on main. So are a VMCB's intercept vectors, built from hv-virt's intercepts, with the intercepts that every VMCB
    sets (INIT, CPUID, the SVM instructions, RDPRU, and others) and SMIs' for a child alone (#3123), verified to
    intercept exactly what hv-virt's intercepts say (#1372), with INVLPGB's on the CPUs that have it (#1407). Both are
    proved against hv-hwspec's model
    of what a VMCB's intercepts catch, the permission maps' lookups included (#1406, #1469, hwspec; #3058). The root's
    CPUID view hides SVM and SKINIT, the instructions that no control block lets a guest run (MONITORX, INVLPGB,
    TLBSYNC, and RDPRU), memory encryption, AMD's features that work only through MSRs that the root's policy denies,
    and CET where the backend doesn't switch it (#1459, root-vmx), and counts only the root's processors in AMD's
    topology leaf 8000_0026H too (#1567, root-vmx); a test pins that hv owns exactly the root's CR4 enables whose
    features its view hides (#1682, root-vmx), as a build-time check does for the children's offer (#1673,
    world-switch), and others pin that the view shows AMD's features exactly where the root may use their MSRs and EFER
    bits (#2848, svm-backend). A child's offer, an allowlist, already leaves out their feature bits; the leaves that
    hv-abi's `feature_bits` doesn't cover, such as 8000_000AH and 8000_001FH, stay the VMM's, as the cache and topology
    leaves do, and a VMM that reports SVM or memory encryption there gives its child nothing that it can use, since hv
    intercepts the SVM instructions and denies their MSRs. A child's view hides XSAVES where a CPU has erratum 1386
    (#1594, vp-regs; #1616, world-switch), hides RDSEED, as the root's does, where a CPU's may return a number that
    isn't random (#2839, perf-hardening), and offers AMD's speculation controls and facts (8000_0008H's EBX) wherever
    the CPU enumerates them (#1587, vp-regs), as the orchestrator decided provisionally on 2026-12-05 (#1502, #1531,
    design, svm-backend). The root's MSR policy takes a table per vendor, with AMD's, which the orchestrator approved
    provisionally on 2026-12-05 (#1511, root-vmx), and hv's root dispatcher runs the reads that AMD's table forwards
    (#1513), with a fuzz test of AMD's table against root-partition.md (#1624), root-vmx. The root's x2APIC is locked
    under SVM as under VMX (#1608), and the root's smoke test learns the vendor and checks that CPUID hides SVM on AMD's
    processors (#1607) and Hygon's (#1650), root-vmx; each root CPU's LDR is checked against the logical ID that the
    ICR's emulation decodes (#1617, hypercall-core), which AMD's manual derives as Intel's does, the check staying for
    emulated APICs (#1677); under SVM the ICR's emulation also refuses a root's write that sets bit 12, which AMD
    reserves, and hv's glue raises the #GP (#1620, hypercall-dispatch). Each CPU sets VM_CR.R_INIT as it enables SVM, so
    that a native INIT at a CPU that runs hv raises #SX, which stops hv, where VMX drops it (#1602, vtd-iommu), and
    reads it back, refusing a processor where it doesn't stick on bare metal (#1955), on hwspec's `svm::ipi` (#1596),
    whose row also names the INIT pin (#1836). hv-partition's proofs of the root's CR0 and CR4 policy state hv-virt's
    condition for when a CR write exits, which
    #1545 adds to hv-virt, and hv-vmx proves it equal to VMX's model (#1559), root-vmx; hv-partition gives the root's
    CR ownership as hv-virt's `Owned` (#1569), root-vmx. `Processor::enter`'s promise is on main (#1571, root-vmx): a
    CR0 or CR4 access exits only as the interface says (`Guest::cr_exit_ok`, with the operand's low 32 bits outside
    64-bit mode and no read, and one to CR0 only at CPL 0 outside virtual-8086 mode, #2389, and one to CR8 only as a
    MOV), and hv-vmx checks it after each run (`exits::confirm_cr`). hv-svm's exit layer (V8)
    meets it, and computes what a CR write leaves by hv-hwspec's control-register model (`exits::cr::access`, #1552,
    hwspec; #1549, #1554, design), on main, and completes the write so (`exits::insn::complete`, #3057), which
    `Block::route` keeps (#3027). T3's statement takes the backend (#1451): under SVM, the root's
    intercepts keep EFER.SVME hv's and refuse the SVM instructions and INVLPGB. hv-partition's description follows the
    vendor, and its proof gives that statement with Intel's table under VMX and AMD's under SVM (#1518,
    acpi-root-view). Under SVM, the statement also keeps CR4.CET hv's, whose state v0 doesn't switch there (#1643,
    acpi-root-view, with spec-model's conjunct), over the root's ownership of CR4.CET where its view hides it, and of
    CR0.NE on both backends (#1631, root-vmx), both on main. The IOMMUs' own PCI functions are hidden from the
    root, as designed (#1727, on main): where the IVRS lists IOMMUs, the configuration ports exit, and a
    CONFIG_DATA access that names one reads all ones and drops its writes. T3's statement requires that of the
    functions that it lists, and hv-partition's verified decision for the ports meets it (#1740, acpi-root-view, with
    spec-model's conjunct). hv's glue, which holds CONFIG_ADDRESS and completes the accesses (#1748, acpi-root-view),
    and the root dispatcher's path to it (`Platform::config_port`, #1756, root-vmx) are on main too, with the root's
    port model fuzzed over them (#1776, acpi-root-view), and boot fills the functions from the IVRS (A8d, #2037).
    Their ECAM pages map to one read-only page of all ones, a frame of hv's boot memory that
    the frame table reserves, kept out of the identity map and the DMA domain. The model's root space has it (#1798,
    spec-model, with root-vmx's bridge); hv-ept's root tables keep, check, build, and look up such aliases (#1768,
    #1769, #1778, #1823), and QueryGpa reads the root's EPT (#1831), root-vmx; and hv-mm's frame table reserves the
    frame (#1758, #1797, frame-ownership). The AMD-Vi identity domain leaves it out (#1838, vtd-iommu), and boot
    maps the pages, which `Partitions::new` checks at run time (A8d, #2037); amdvi-boot checks at run time that the
    root can't reach the functions through the ports or their ECAM pages (#2123). T3's runtime checks under SVM run in
    root-smoke's guest (#1621, acpi-root-view), which `svm-root-smoke` runs in CI under TCG and in the KVM lane
    (#1907, #1908). Under NPT, firmware's MTRRs bound the cacheability of the root's types: with paging on
    and CR0.CD clear, a root MTRR write can't make memory that firmware made uncacheable cacheable, nor make memory
    write-back unless firmware's type is (hv-hwspec's `svm::memtype::proofs::lemma_cacheable_needs_all`,
    `lemma_wb_needs_all`, #1517, design).
  - T5: hv-svm keeps hv-virt's event contracts without virtual NMIs: hv tracks a guest's NMI blocking, through the
    IRET intercept and one step, and opens NMI windows from each state. Its contracts state hv-svm's own rules for
    events (`block::events::spec`), whose lemmas prove them to be those of hv-hwspec's model of event delivery
    (`svm::delivery`), which #1351 starts and #1389 continues, both on main, for the VMCB with which VMRUN enters
    (#3037): when an exit reports the injection that the guest didn't take (`lemma_untaken_intercepted`,
    `lemma_untaken_exact`, `lemma_untaken_sound`, `lemma_untaken_complete`), that an injected NMI that the guest
    took blocks NMIs (`lemma_nmi_blocked_taken`), the interrupt window (`lemma_window_rule`), and an injection's
    return address (`lemma_return_rule`). The one premise beyond the model is KVM's (`kvm_premise`), for the events
    that no intercept makes certain: a guest still at the RIP that VMRUN loaded, whose exit reports the injected
    event, didn't take it. hv-virt's `Processor::enter` carries the blocking on: an NMI that the guest took blocks
    the next until hv steps it over an IRET (`processor::spec::ran_on`, `block::exit::spec::holds_nmi`, #3037).
    hv-svm's events layer is on main: an entry's virtual-interrupt word and window intercepts (#1630), and an exit's
    interrupted event, interrupt shadow, and NMI blocking from EXITINTINFO (#1636), V9a and V9b, vtd-iommu; the
    software injections (V9c, #1658) and the step over an IRET (V9d, #1669), with the single step
    over an IRET or a shadowed instruction (#1690, #1691, vmx-enable) and the NMI window's arming and reports (#1685,
    vtd-iommu), as #1645 designs them with the interrupted deliveries (svm-backend).
    Every VMCB intercepts ICEBP, so that an interrupted #DB that isn't hv's own injection is a hardware one
    (#1611, design; V8e, vmx-enable). hv's `Backend` takes an exit's NMI (`take_nmi`): under VMX it raises vector 2,
    as before, and under SVM, where #VMEXIT leaves the NMI pending and STGI delivers it to hv's handler, it does
    nothing (#1713, world-switch).
  - T6: hv-vp's register split holds under SVM as under VMX (#3028). hv-svm's claim takes what SVM's world switches move,
    the VMCB's save area and the state that VMLOAD and VMSAVE move, from hv-hwspec's model of them (`svm::regs`,
    #1388), and lists what its own code switches. AMD's speculation mitigations, which start with AMD's enumeration
    (#1341), are T6's too. Until those mitigations landed, with the gate's proofs against model 11, for the steps that
    the trampoline is trusted to run (#1878, #1879, #1890, #1910; #3025), no guest but hv's own test guests ran under
    SVM (orchestrator, 2026-12-04; #2044). Their design is on main (#1375, #1392): Automatic IBRS where the CPU has it,
    and IBRS in hv's own IA32_SPEC_CTRL value, written after every guest's exit, wherever every CPU has IBRS; IBPB after
    each of a child's exits where Branch Type Confusion or SRSO affects the CPU (for SRSO, BP_CFG's BpSpecReduce
    instead where the CPU has it); VERW before each of a child's entries where TSA does; a serializing LFENCE, and Zen
    1's and Zen 2's fixes; and, as on VMX, IBPB at every partition change and the RSB fill after a child's exits.
    hv-vp's records of the vendor, the family, and CPUID 80000021H, which the choices read (#1377), its verified choices
    (#1383), hv's IBRS on AMD, set exactly where every CPU with IA32_SPEC_CTRL can hold it (#1391, #3053), and the
    choices of a serializing LFENCE and of Zen 1's and Zen 2's fixes (#1402) are on main, vp-regs, and so are AMD's
    configuration bits, set as each CPU starts (#1420), the warnings of what each CPU lacks (#1433) and of an
    IA32_SPEC_CTRL that CPUID doesn't list (#1457), and the VMRUN
    trampoline's mitigation parts (#1398, smp-bringup). Each CPU hands its mitigations to hv-svm's trampoline before
    its first guest entry, as `apply` does for hv-vmx (`mitigation::apply_svm`, #1614, vp-regs; called by the SVM
    root's start, #1904).
    The gate's measures rest on hv-hwspec's model of the speculation controls, the SVM design's model 11
    (#1743, with #1765's BTC and SRSO, design), whose eight parts are on main, each approved
    provisionally once cross-checked: IBRS, Automatic IBRS, IBPB with the return address predictor, BTC, SRSO, any
    branch as a trainer (a reading), TSA's VERW, and LFENCE (#1749, #1773, #1779, #1792, #1795, #1799, #1800, #1801,
    hwspec). Where hv doesn't switch IA32_SPEC_CTRL, a child's accesses exit (#1487); hv raises #GP for them itself
    where the child's MSR policy holds the register, as a new child's does, and leaves them to the VMM otherwise
    (#1525, world-switch), which the `world` case checks under KVM with #1780's no-SPEC_CTRL variant (#1787,
    world-switch); the root's raise #GP (#1504, vp-regs). hv-vp takes the strict side of AMD's Branch Type Confusion
    and SRSO lists (#1771), counts TSA and SRSO on the families that the models do (#1805), and names Branch Type
    Confusion's early-redirect residual (#1772) and the IBPB gaps across partitions and under ERAPS (#1825), vp-regs,
    and a CPU whose BP_CFG doesn't read BpSpecReduce back set takes IBPB after a child's exits instead (#1835,
    vp-regs); the trampoline fills the return stack after its IBPB, against SRSO (#1775, smp-bringup);
    model 11 gains Branch Type Confusion and SRSO (#1765, design). Each backend's block gives the bits that it keeps
    set in a guest's CR0, CR4, and EFER, and hv-vp runs a child with its backend's bits rather than VMX's (#1612,
    #1613, world-switch); SVM fixes none in the view, so EFER.SVME stays outside it (#1585, virt-arch-abstraction);
    and the children's glue has a `Backend` trait, with VMX's instance (#1600, world-switch) and SVM's (#1923, #1972).
    The bits of IA32_SPEC_CTRL that a value may set on a CPU, which bound each SVM block's value (#1581), are on main
    (`Enumerated::spec_ctrl_bits`, #1648, vp-regs). v0's AMD floor, Zen 2, below which a CPU runs no children on bare
    metal, is designed (#1481, #1496) and on main (#1497). A VP's IA32_SPEC_CTRL lives in the VMCB where the CPU
    virtualizes it (GuestSpecCtrl) and in the backend's state elsewhere, and the trampoline writes hv's value after
    every exit either way (designed in #1477 and #1482; hv-svm's `Cpu::switch`, which holds each CPU's mitigations,
    #1466, on main); the SVM block holds a VP's value in whichever home the boot uses (#1508, on main).
  - T7: VMCALL raises #UD on AMD, so the root calls hv with VMMCALL, which hv-svm reports as the interface's hypercall
    exit (`exits::insn::complete`, #3057), which `Processor::enter` passes on (T6, #3027); the ABI says so (#1582,
    hv-abi-v0) and names the vendors whose hypercall
    instruction it is, AMD's and Hygon's (#1641, hypercall-dispatch), and hvdrv (#1644) and the root payloads (#1649)
    pick it by CPUID's vendor, hvdrv-module. Stats counts each exit that SVM's backend reports at the VMX basic reason
    of the same kind, and the rest apart, after the reasons, through hv-vp's `stats::svm_reason`, whose contract is
    that map (`stats::spec::vmx_reason`, #3050), and which SVM's `Backend::stats_reason` calls, so that the scope
    means the same on both backends; the #VMEXITs that the backend completes itself aren't counted. The ABI's `other`
    pair, the map, and VMX's instance are on main (#1661, hypercall-core), and hvctl prints that last count (#1664,
    hvdrv-module). The VP port's host tests run over an SVM-shaped control block, in which every register sits where
    it does on VMX (#1652, vp-calls). OpenVMM's fork gives every child the root's vendor, so an AMD or Hygon root's
    children have VMMCALL in their hypercall page; it handles a memory intercept without a guest-linear address, which
    SVM's nested page faults don't report, and answers the AMD MSRs that guests read there, whose writes go nowhere
    but SYSCFG's and the OS-visible workarounds', which raise #GP (#1712, openvmm-virt-hv). The M8 lead decided on
    2026-12-05 that the set calls' STAR rule goes per backend: under SVM, STAR's bits 31:0 hold legacy mode's SYSCALL
    target, which a child's own WRMSR may set, and DispatchVp's loads take any 64-bit value there (`world::msr_rules`,
    #1972). The set calls take it too, by the same rule: hv-spec's `abi::star_low_reserved`, which the model leaves
    open and hv-vp's port reads from the directory's rules (`Children::new` requires them equal, which hv's glue
    vouches for), and hv-vp's `policy::check` decides it (#2155), in hv-vp's dispatch too, whose precondition
    requires the rules that the glue passes it to have hv-spec's STAR rule (#3317).
  - T8: hv-hwspec's SVM models (T8, "Open"), and hv-svm's VMRUN path, whose parts are each proved against them. Each
    VMRUN requires the VMCB that `Block::compose` wrote, and so one that passes VMRUN's checks (`Block::run_raw`,
    `lemma_t8`, #3021). The models of SVM's capabilities, the VMCB's fields, what enabling SVM takes, and VMRUN's
    checks are on main (#1330, #1338, #1342,
    #1351, hwspec). hv-svm's VMCB layout, with a test that checks it against the APM's tables, is on main (#1331), and
    so are the VMRUN trampoline and VMSAVE, the path's trusted base in hv-intrinsics (#1398), and hv-virt's set of a
    view's well-formed registers, which both backends share (#1498). The root's INIT and SIPI states follow the
    backend: CR4's bits from `ControlBlock::fixed` (`lemma_init_wf`, over #1612), and CS's attributes 93H under VMX
    and 9BH under SVM (#1671, root-vmx, on main). The root's run loop is generic over the backend (`RootBackend`),
    with VMX's instance unchanged (#1814, smp-bringup), and each CPU's SVM runner, built after one host VMSAVE, the
    root's wiring of its re-entries (#1832, R2, smp-bringup), and the SVM instance and the backend's pick (R3, #1904,
    #1907) are on main: behind a `svm-root` switch, which built only with `test-root` until the mitigations gate landed
    (orchestrator, 2026-12-06; #2044), and since #2143 in every build, which picks SVM by the processor's vendor.
    hv-svm discovers a processor's SVM capabilities, with the CR4 and EFER bits that its CPUID enumerates, INVLPGB,
    and 1-GByte nested pages (#1445), enables SVM and offers hv-virt its capabilities,
    on every CPU at boot, with those that the CPUs that run guests share published once (#1599), and holds each CPU's
    mitigations for each run's switch (#1409 to #1411, #1466); every CPU runs a test guest through VMRUN under
    `test-svm` (#1485), smp-bringup, all on main. Its other control-block layers are on main too: its
    VMCB as hv-hwspec's, the encoding of hv-virt's view and of the registers, and hv-virt's whole view of a control
    block (#1446, #1460, #1489 to #1491, #1505), the entry checks (#1577 to #1581), the view's EFER as the guest's
    own, without the VMCB's SVME (#1604), and the exit layer's decoding (#1615, #1618, #1629), smp-bringup, with the
    decoder of the instructions whose intercepts hv-svm completes, sound and complete against hv-hwspec's model of
    them (#1514, #1515, on #1449), and the entry checks' refusals of non-canonical bases and of an SS.DPL other than
    the CPL that VMRUN forces (#1528, design). So is V10, the SVM run path: each entry composed in full
    (#1692), the run (#1703), the save area settled after each exit (#1718), and the exit pipeline's routing (#1725),
    smp-bringup, with the fetch (#1696, hypercall-dispatch), the NMI window (#1685, vtd-iommu), and the register switch
    around the trusted VMRUN (`Block::run`, #1693, vp-regs; T6, #3026), with hv-svm's filter, which intercepts the
    guest's writes to IA32_DEBUGCTL whatever the policy says (#1827, vp-regs). The processor that runs them, hv-virt's
    `Processor` for SVM, `Runner`, with its entry and run loop, is on main too (#1786, #1788 to #1791, smp-bringup), and
    so is the design's V10 docs pass (#1794, svm-backend). hv-hwspec's models of what #VMEXIT reports, of the registers
    that SVM's world switches move and the values that they move, of how events reach a guest, of what a VMCB's
    intercepts catch, and of which exits can carry an invalid LOCK or skip a privilege check are on main (#1385, #1388,
    #1431,
    #1389, #1406, #1469), and so are the model of SPEC_CTRL's 2E0h without its virtualization, and of IBRS's host
    write after #VMEXIT (#1480), and those of the instructions that hv completes (#1449, #1479), all under the
    orchestrator's provisional approval (see the hardware models under the assumptions).

  CI runs the nested-SVM probe (#1059, #1060, #1328) and `svm-smoke`, which boots hv on four CPUs with AMD-V under TCG
  and checks that every CPU comes online (#1345) and enables SVM (#1411), and `svm-guest`, in which every CPU runs a
  test guest through VMRUN (#1485), and also `svm-root-smoke` (#1908), `svm-child-smoke` (#2019), and `amdvi-boot`
  (#1949). M8's exit criteria name the AMD mitigations, which runs on AMD hosts are to check, since TCG can't
  (#1403). TCG lacks XSAVEC and XSAVES too, without which hv runs no child through DispatchVp, so CI runs
  `svm-child-smoke`, whose test child switches no XSAVE state, and the scenarios that run children through DispatchVp
  under SVM run under nested SVM on the AMD development host's WHPX, as the orchestrator decided provisionally on
  2026-12-05 (#1666, svm-backend): `svm-root-payloads`, `svm-child-payload`, and `svm-child-linux` (#2150). The KVM
  lane's AMD jobs run svm-probe, svm-smoke, svm-guest, svm-root-smoke, and svm-child-smoke (#1744, #1746), and
  `svm-root-payloads` (#2152), and the checks that only bare-metal AMD can make wait for an AMD machine (#2073).

## Assumptions and decisions the theorems rest on

- **Hardware models**, owner-approved on 2026-12-02 ([TRUSTED.md](TRUSTED.md), hardware models):
  - EPT, tables, addresses, and bits for T1–T3 and T10, with memory types for T3 and VT-d for the DMA sides;
  - TLB and IOTLB for T4;
  - the APIC for T5's IPIs, and for the kicks that bound T4's waits;
  - registers and VMX host and guest state for T6;
  - exits, exit information, control registers, and MSRs for T7, and the guest-translation models behind
    TranslateGva's walker: linear addresses, the paging modes, protection keys, and instruction fetch;
  - VMX capabilities, controls, and entry checks, and the INIT and SIPI state, for T8.

  hv-iommu's own register, capability, and descriptor specifications were approved too, and on 2026-12-03 the vLAPIC's
  models: M1, M2a, M2b, and M3, power-up, INIT, and mode switches, and the TSC-deadline timer, all on main (#827,
  #832, #836, #878, #897, #933). They describe a processor with TSC-deadline mode, which a child that uses the vLAPIC
  must then see in its CPUID. On 2026-12-04 the owner approved the local APIC's local interrupts (#1156) and hv-boot's
  table of host bridges and their locks (#1264, #1265), all on main, and the model of what a VMCS holds across
  VMWRITEs and entries (#1332, part of option B, which the owner deferred to v2 on 2026-12-21, #2084, closing its PRs
  without merging them; their branches are kept). On 2026-12-23 the owner approved the local APIC timer's one-shot and
  periodic modes (#2803). Option A's widening of the VMCS's model to VMREADs (#1393) was
  closed on 2026-12-05, when option A failed its performance gate on the Intel host. M8's SVM and AMD-only models
  (#1330, #1338, #1342, #1351, #1359, #1361, #1363, #1376, #1385, #1388, #1389, #1406, #1431, #1441, #1449, #1454,
  #1469, #1479, #1480, #1540's `svm::mtrr`, #1552, #1592, #1596, #1637 to #1640, #1729's narrowing, #1811, #1826, and
  #1836) are on main under the orchestrator's provisional approval of 2026-12-05, the owner being unavailable: each
  once two lines other than its author had checked its claims against AMD's manuals, pending the owner's review, and
  no Intel-path code uses them until the owner confirms them. The speculation controls joined them as model 11
  (#1743, #1765, design), on the same route: its eight PRs (#1749, #1773, #1779, #1792, #1795, #1799, #1800, #1801,
  #1799 being a reading) were approved provisionally on 2026-12-06. So were, later, MOV's memory forms (`insn::mov`,
  #1931), AMD-Vi's MSI window and address translation range (#1993), its PASID-tagged requests (#2000), its event
  log's entries (#2330), and, on 2026-12-23, what a nested walk does with a guest-physical address beyond its reach
  (for #2901). On 2026-12-06 the orchestrator extended that route to VMX and Intel-path models, under which
  the EPT side of a guest's writes (#1472) and AMD's reserved bit 8 in the paging models that both vendors share
  (#2328) were approved provisionally too, pending the owner's review; all are on main.
- **One-direction soundness** of the entry-check model (T8), within the conditions listed under T8.
- **The platform.** All CPUs share 5-level paging and their CPUID features; a CPU whose IA32_SPEC_CTRL controls or
  XSAVE enumeration differ from the boot CPU's runs no children (T6, T7). hv checks the lock
  bits at boot (T3) on the host bridges that its table lists, and refuses any other; under the development-only
  override, they stay an assumption. The host bridge's registers that have no lock bit (the VT-d windows, MCHBAR,
  PCIEXBAR) stay in place under MSR_BIOS_DONE's IA_UNTRUSTED, which the table requires, since v0's bare metal supports
  only the families that have it (owner, 2026-12-04).
- **Owner decisions that set the scope.** Children trust the root, so its devices may DMA into child RAM (T1, T3).
  VPIDs are per VP (T4). ACPI is strict (T3). T6 compares what a child observes, and the resource channels
  and timing lie outside it (approved on 2026-12-03, #994). Hardware page walks may read their levels at different
  times; the existing TLB model covers that, O1's lift to the EPTs is on main, and so is its application to the
  partition table, CPU by CPU, with all of its premises (O1 under T4). Every frame that returns to hv's pool is
  zeroed, and so is every page that the root withdraws, including a deposited page that hv never used. The model
  leaves memory contents out, so the zeroing is tested rather than proved, and it assumes that the EPTs' accessed
  and dirty flags stay off. On 2026-12-04 the owner confirmed every decision taken provisionally until then, among
  them T4 proved CPU by CPU with H1 explicit, T3's statement that the root never runs with CR0.NW (#1287), and the
  CPU check for a child's IA32_SPEC_CTRL (T6). The owner's review of T1–T10's statements comes in batches, before the
  first release (#2100). On 2026-12-22 the owner ratified T4's running clause and its wording on reused EPT roots and
  VPIDs; T7 for a finalized AssertVirtualInterrupt (#2049), and for DispatchVp's run with its five premises and the one
  return that it didn't cover (#2231): one premise is proven since (#2770), two are narrower (#2774, #2789), and the
  return is covered (#2783); the plan for T6's handled exits (#2232); the starting state's premises (#2525, #2531); and
  T8's premise under SVM, that CR3 is below 4 GiB when the root leaves long mode (#2389, #2563).
- **VT-d covers every device** (owner decision, which hv enforces at boot, #795). hv refuses a platform with no
  DMAR, one where no remapping unit is a catch-all, and, on a host bridge that it knows, one that leaves out one of the
  processor's own units whose device is there (#3122), unless hv.toml sets an
  override that waives the last two. With the override, a device behind none of the DMAR's units
  may DMA anywhere, so the DMA sides of T2 and T3 don't hold for it; QEMU's IOMMU lists its devices explicitly, so
  the QEMU scenarios set it. A catch-all covers only its own PCI segment, and hv knows
  the processor's own units by a trusted model, so that every device sits behind some
  unit remains an assumption about the platform.
- **Before VT-d is on.** The theorems' DMA sides hold from the moment hv enables VT-d, which hv's design does first
  at boot. hv-iommu's takeover of a unit that firmware left on, which keeps translation on throughout, is on main
  (#360, #366), with the verified bring-up (#450, #451), and main's hv enables VT-d at boot with it (#544,
  vtd-iommu). The threat model assumes that no malicious DMA happens between the loader's start and that moment,
  unless the firmware's pre-boot DMA protection covers the window and hv takes it over
  ([threat model](threat-model.md)).
