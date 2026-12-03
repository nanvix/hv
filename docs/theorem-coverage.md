# Theorem coverage

As of 2026-12-03, main at `a85a6feb`. This page is a snapshot: it goes stale as pull requests merge, and where it
disagrees with the status table in [PLAN.md](PLAN.md) §9.1, the plan wins.

T1–T10 are hv's top-level theorems, stated over hv-spec's abstract model
([the theorems](architecture/verification.md#the-theorems-and-where-theyre-proven)). For each one, this page says
how far its proof reaches from hv's code today: what main proves, what open pull requests add, and what is still an
obligation, a trusted item, or an approved assumption. It's the entry point for reviewing the theorems. Each line's
owners checked their rows, and owners are named by workstream ([PLAN.md](PLAN.md) §9.4).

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
   frame table from them or refuses to start (main's boot doesn't yet; see "Boot inputs and the initial state"),
   and it holds the locks that the proofs assume.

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

| Theorem | Proved on main | In review | Open, with no pull request yet |
|---|---|---|---|
| [T1, T10](#t1-and-t10-children-and-their-memory) | Frame table; children's EPTs; partition calls; map, unmap, protect; large pages | A failed map leaves the tables alone | T4's gaps |
| [T2](#t2-hv-integrity) | Frame table; EPTs; root memory, deposits, withdrawals | IOTLB drain; VT-d | Boot inputs are trusted |
| [T3](#t3-root-confinement) | Root EPT; root policies | Root VMCS, filter, and exits; VT-d | The intercept policy's share is argued |
| [T4](#t4-unmap-and-tlb-safety) | The shootdown protocol and its refinement; what table changes keep for walks | Coverage, quarantine, IOTLBs, the pool side | The assembly; O1's lift, O2; VPIDs |
| [T5](#t5-interrupt-isolation) | Injection planning | Injection as a model step; vLAPIC | Child-loop premises; vLAPIC M3–M5 |
| [T6](#t6-cpu-state-isolation) | The model | hv-vp's register split | Refinement to the model's T6; hv's choices |
| [T7](#t7-hypercall-correctness) | Most partition and memory calls; the model's ABI, its encodings, decoding, and statuses | Outputs, dispatcher, VP calls, hookup | DispatchVp's refinement |
| [T8](#t8-vm-entry-validity) | Exact entry checks; one checked path, which writes every field the checks read; T8 for hv | Backend; root and child VMCSs | INIT/SIPI states; review facts |
| [T9](#t9-panic-and-ub-freedom) | Verus on every verified crate; trust report | — | Trusted code by review only |

## T1 and T10: children and their memory

- **On main.** hv-mm proves that its frame table is the model's frame map, with one owner per frame, so a shared
  frame names exactly one child, and that each share, unshare, deposit, withdraw, take, and release is the model's
  frame change. hv-paging and hv-ept prove that a child's EPT, as the hardware walks it, translates as the child's
  address space does, for both large-page backings. hv-partition's partition table refines the model's children,
  and the partition calls, MapGpaPages, UnmapGpaPages, ProtectGpaPages, and QueryGpa refine their transitions
  (#484, #485, #486, #488, #489, #490, #491), so T1 and T10 follow for them from the invariant. The children's
  large mappings refine the model's, and MapGpaPages, ProtectGpaPages, and UnmapGpaPages handle large pages
  (#523, #532, #537, #540).
- **In review** (hypercall-core): a failed map leaving the tables alone (#746).
- **Open.** Stale translations are T4's. T1 and T10 quantify over children only, and a partition's DMA reaches
  only through domains that it owns, so their DMA sides concern children's devices, which v0 doesn't give: in v0
  they hold vacuously. The root's devices may reach child RAM by design (owner decision); T2 keeps them from hv's
  frames, and T3 within what the root may reach. The adapters from hv-partition's ports to hv-ept are trusted
  wiring, approved as routine.

## T2: hv integrity

- **On main.** hv-mm: hv's frames and the reserved ranges never change after boot, and only root RAM is deposited
  or shared. hv-ept: the root's EPT is the identity over the runs it's given and maps nothing else, and hiding a
  frame unmaps only that frame. hv-partition: the ports for the root's EPT and identity domain, the root's memory
  as the model's, and WithdrawMemory and DepositMemory, which refine their transitions (#492, #493, #494). The
  refinement leaves the IOTLBs to the drain, and the dispatcher knows which frames are the root's RAM (#495, #497).
- **In review.** hv-iommu's identity domain: DMA through the tables reaches exactly the identity of the mapped
  frames, never hv's (#371, #374, #392, #397), and deposits hide frames, then drain (#399, #409, #415), vtd-iommu.
  The root EPT's runs taken from the frame table at boot (#607), root-vmx.
- **Open.** hv-iommu's mapped frames are tied to the model's frame states by hv-partition's root-domain adapter,
  which is trusted wiring on the integration line. The boot inputs (the memory map, hv's ranges, the RMRRs, and the
  DRHD windows) come from trusted wiring (hv-early, vtd-iommu).

## T3: root confinement

- **On main.** The root EPT, as in T2, whose view hv-partition's root ports make the model's root address space
  (#492, #493). hv-partition's root policies: the CPUID view, the default-deny MSR table, I/O, control registers,
  MTRR virtualization, and the exit decisions. hv-acpi's root ACPI view, proved against its own byte-level
  specification.
- **In review.** The intercept filter (#608), one root VMCS per CPU with that EPT and filter (#610), hv-vp's root
  exit dispatcher (#506), and MTRR writes through the verified retype (#558, #758), root-vmx and hypercall-core.
  The VT-d side, as in T2.
- **Open.**
  - The root EPT's runs come from trusted boot glue (#607), and the adapter from hv-partition's root port to hv-ept
    is trusted glue too (#680).
  - The intercept policy's share of T3 (no APIC relocation, no VMX or VT-d state, MTRRs virtualized) is argued in
    [root partition](architecture/root-partition.md), not stated against the model.
  - The ACPI view doesn't enforce T3. The firmware ranges are the frame table's reserved frames, taken from the
    DMAR and the memory map (#544, vtd-iommu), and the view's copying is proved relative to a trusted memory
    accessor. hv refuses to boot on an invalid firmware table (owner decision, ACPI strict).

## T4: unmap and TLB safety

- **On main.** hv-shootdown's protocol (generations, lazy flushes, acknowledged NMI kicks, and retirement before an
  identifier's reuse) refines the model's CPU caches. A CPU's generation covers what it may read from an EPT's
  memories, older generations included. The assembly lemma (#862) gives the model's cache invariant, and puts what
  the CPUs really cache within it, when no unmap or retirement is in progress, the model's CPUs, generations, and
  address spaces agree with the protocol's, every IOTLB entry is current, and coverage and reads hold. hv-paging's
  edits go through memories that translate each address as before or after them. hv-smp proves the mailbox's
  handoff (an acknowledgment shows only that the target took a request) and the ticket lock's mutual exclusion;
  its NMI kicks are meant to bound how long a shootdown waits, which isn't proved. T4 doesn't rest on them. hv-virt:
  flushing a partition's tag is the model's flush, and its control-block and processor traits track tags exactly
  (#194). hv-partition takes the generations from the protocol (#496). hv-paging says what each change to a page
  table keeps for hardware that walks it (#887, #889, #902), relates hardware's walks to any memory of hv's EPT
  tables, and says what a processor may cache of an EPT while hv changes it, which fills and hv's changes keep
  (#908, #909, #913, #914): O1's table side. hv-ept says what the root EPT's memories translate, frame by frame
  (#859).
- **In review.** Tables that an unmap unlinks kept free until its invalidation (#846, O3), and coverage per
  generation (#856), hypercall-core. The port for a child EPT's memories (#831), ept-manager. hv's root EPT adapter,
  which forwards the port for the root EPT's memories to hv-ept's root EPT, is trusted glue whose approved
  TRUSTED.md row assumes that hv-ept's contracts give the port's (#680, root-vmx); the root partition's half of T4
  rests on it. hv-iommu's cache invariant after every table write, and the drain (#436, #437, #439, #443, #807),
  vtd-iommu. The pool side (#932, stacked on #918), guest-pt-walker: the table records the root's generation at its
  last invalidation, and its invariant says that nothing a CPU running the root may read of the root's EPT, from
  that generation on, translates to a pool frame that holds metadata, and that no IOTLB caches such a frame.
  MapGpaPages reps carry out the pending invalidation before they take pool frames, and take none while a
  deposit's drain is pending. It also proves the withdraw direction: a frame that the root may access holds no
  metadata, is no child's table, and isn't quarantined.
- **Open.**
  - Assembling T4 for hv's calls in hv-partition, which discharges the assembly lemma's premises: agreement between
    the protocol's state and the model's, through a ghost view on hv-partition's existing port to the shootdown
    protocol; current IOTLB entries, from hv-iommu's cache invariant and drain; coverage, from the per-generation
    coverage above; and reads, from O1 and O2. hv-hypercall then states T4 next to T7 from the one fact that
    hv-partition exports. No trusted assumption is added (hypercall-core).
  - O1, hardware reads: a walk may read its levels at different times, or from paging-structure caches. hv-hwspec's
    TLB model already covers that, so only proofs are missing; they need O3's guarantee that an unlinked table
    stays unused while a CPU may still cache a link to it. hv-paging's side is on main; the lift to the child and
    root EPTs follows (ept-manager).
  - O2, a flush follows its generation's publication: the protocol side (ept-manager).
  - VPIDs: the model has no guest-linear translations, so the rule for flushing within the VPID that children
    share is unverified. Reusing that VPID's tag is safe trivially, since it never changes owner. A mistake in the
    flush rule could confuse only one partition's own VPs, since the EPT root keeps partitions apart
    (world-switch).
  - That a shootdown's wait ends rests on NMI delivery and trusted kick glue; liveness is out of scope.

## T5: interrupt isolation

- **On main.** hv-virt's injection planning injects only an event that the guest can take: an interrupted delivery
  first, then an NMI, then the interrupt.
- **In review.** A fresh injection is the model's injection step of a pending event, in the ABI's order (#222), and
  an exit that cuts an NMI's delivery short leaves NMIs unblocked (#785), virt-arch-abstraction. AssertInterrupt's
  refinement, in the stack from #586 to #793, hypercall-core. The vLAPIC (#828, #829, #842, #852, #868, #870),
  verified against hv-hwspec's models M1, M2a, M2b, and M3 (#827, #832, #836, #878), which await the owner's
  approval, vlapic-hv.
- **Open.** hv-vp's child loop must establish the injection hook's premises: hv's pending NMI and interrupt stand
  for the model's pending events, its view of what the guest can take agrees, and that view covers every waiting
  event, so that the injected one comes first in the ABI's order (world-switch). For the vLAPIC: its send path
  targets only the sender's partition, the M4 and M5 models (mode transitions and INIT, the timer and local
  interrupts), and integration after `child-tests` (vlapic-hv).

## T6: CPU-state isolation

- **On main.** The model: two states that differ only in the registers of VPs outside a child still differ only
  there after the same step, for every step.
- **In review.** hv-vp's split of every register a child reaches without an exit, between VM transitions, the
  backend, and hv's software, proved against hv-hwspec's register and VM-transition models (#636, #853); the MSR
  filter; checks on the state that hv loads (#769); register values (#801); and the mitigations (#638, #728),
  world-switch. The CPU-support model behind the CPUID policy (#812, #823), hypercall-core.
- **Open.**
  - The refinement from hv-vp's register split to the model's T6 (world-switch).
  - hv's own choices must not depend on other partitions' registers. The model's steps take them as inputs, so its
    T6 holds whatever they are, and each handler that makes one owes the proof: the event that hv injects
    (virt-arch-abstraction, world-switch), and the frame or identifier that a call picks and when a rep call stops
    (hypercall-core).
  - Trusted: the DispatchVp glue's switch of XCR0, the XSAVE components, and the software-switched MSRs, with IBPB
    both ways (approved), and the speculation controls in hv-vmx's entry and exit stubs.
  - Assumed: all CPUs share the XSAVE layout, 5-level paging, and their CPUID features. Microarchitectural channels
    are out of scope.

## T7: hypercall correctness

- **On main.** The ABI's semantics in the model, with the VMCALL's whole length, so that hv resumes the root past a
  prefixed VMCALL (#872); the ABI's encodings, the decoding of every call, the statuses that explain failures, and
  that pool moves keep them (#245, #316, #326, #327, #334, #345), hv-abi-v0; the partition and memory calls listed
  under T1 and T2; and the guest page-table walker behind TranslateGva (#826, #841).
- **In review.**
  - The ABI's outputs, the CPUID bits that follow a VP's registers, the handleable MSRs, and the supported leaves
    (#351, #725, #805, #812), hv-abi-v0; the XSAVE state's encoding and decoding for GetVpState and SetVpState
    (#702), hypercall-core.
  - The dispatcher: every root VMCALL that hv handles is one of the model's hypercall steps, from the state at its
    linearization point, up to the pool frames that the handlers take and return and to what other CPUs do
    meanwhile, as T7 states. That includes continuing rep calls, whose every execution is a step, and fast and
    memory outputs. It's in the stack from #375 to #589 and #755, with adapters (#609, #611, #686),
    hypercall-core. The glue and hookup (#679, #749) serve every call but DispatchVp from the root, and discovery's
    limits leaf reports the partition cap (#779). CreatePartition refuses a full table with NO_RESOURCES (#854),
    hypercall-core.
  - The VP calls, in the stack from #586 to #793, on hv-vp's port (#821, #845, #847, #857, #858), hypercall-core.
  - DispatchVp's run: hv-vp's run-owner protocol, directory, and dispatch (#593, #595, #596, #620, #626, #632, #682,
    #727, #748), and its glue (#774), world-switch.
- **Open.**
  - DispatchVp's refinement to the model's transition (world-switch).
  - The VP port's 25 interim trusted items, which are being proved, so the count keeps falling (hypercall-core).
  - TranslateGva's result is left open in the model, so only the walker's proofs back it.
  - The boundary: the calling CPU is a model CPU in root mode at CPL 0. CPL is proved; the rest comes from the
    root run loop's trusted glue (root-vmx). The hypercall glue is trusted (approved): it holds the lock from the
    table's first use to the VMCALL's end, copies root frames only after the table says the root reaches them,
    reads each input once, applies the result as the verified return says, starts the table once, and takes the
    table's refined state as the ghost pre-state; and after LogRead and Stats, it logs up to 64 recorded DMA faults
    through the table's verified fault drain.
  - While a call runs, the model lets other CPUs change a shut-down VP's state, which they can't. Tightening that
    needs hv's VP directory to track shut-down VPs: world-switch's status for them (#901), vp-calls' port change,
    and the model's clause (#883), spec-model, world-switch, and hypercall-core.

## T8: VM-entry validity

- **On main.** hv-vmx decides hv-hwspec's VM-entry checks exactly, keeps the VMCS as a typed shadow checked as a
  whole, and enters through one verified path, which writes every field the checks read, with the shadow's values,
  and rechecks the shadow first, so the VMCS that each entry finds passes the checks (#894). From that guarantee,
  hv-vmx states the model's T8 predicate for hv, for the root's, the children's, and the APs' VMCSs alike (#899).
  hv-virt's control-block and processor contracts (#194). hv-hwspec models the state after INIT and SIPI, and
  hv-spec defines the INIT and SIPI states (#325).
- **In review.** hv-vmx's backend for hv-virt, in the stack from #332 to #423, with #508, #614, #623, and #802,
  vmx-enable. The root's VMCSs and run loop, which checks every entry and resets the platform if a check fails
  (#572, #610), root-vmx. The children's control blocks, built over hv-vmx's verified block constructor, and their
  entry checks (#620, #748, #769, #810), world-switch.
  The APs' INIT and SIPI states (#293, #304, #310, #328, #575, #759), with the NMI glue that their signal window
  assumes (#615, smp-bringup), and the root's CR0 mode switches (#684, #685), root-vmx.
- **Open.**
  - Review facts that connect the proofs to the hardware: only the checked path executes VMWRITE, VMLAUNCH, and
    VMRESUME, and the field encodings match the SDM's (vmx-enable).
  - The model of the entry checks is assumed sound in one direction: a state that passes the modeled checks passes
    the hardware's. The owner approved this, for entries from 64-bit mode at CPL 0, outside SMM and SEAM, without
    MOV SS blocking, and with a current VMCS that isn't a shadow VMCS. That hv's entry path meets those conditions
    rests on its trusted entry trampolines, and no real-CPU probe tests the assumption yet. Under WHPX, an entry in
    the HLT activity state fails although the model accepts it, so hv avoids that state under any hypervisor
    (#614).
  - That the INIT and SIPI states, and the states after the root's CR0 mode switches, pass the checks is proved
    only at the shadow, for real-mode states such as RESET's, INIT and SIPI's, and CreateVp's (#922, #924). The
    bridge from a block's view, and the proofs that hv produces those states, follow (vmx-enable, hypercall-core,
    root-vmx). The check gate keeps T8 regardless, and root-smoke tests them (root-vmx).
  - VP-state validity, which DispatchVp requires, is still a placeholder in the model (world-switch).
  - hv-vmx's path reaches the hardware through trusted wrappers and stubs, each with an approved TRUSTED.md row:
    VMWRITE stores the field, VMLAUNCH and VMRESUME enter with the current VMCS, the entry and exit trampolines,
    and the reads of the capability MSRs that the checks use (vmx-enable).

## T9: panic and UB freedom

- **On main.** Verus proves, in every verified crate, that no arithmetic overflows, no access is out of bounds, no
  assertion fails, and no panic is reachable. CI's `verify` job checks each verified crate within its budget: a
  pull request's run checks the crates that its changes can affect, with their dependents, and runs on main, on
  demand, and the nightly stability job check all of them. It adds `--no-cheating` where a crate trusts nothing;
  crates with trusted items or VerusSync protocols have their trust inventoried instead. The trust report requires
  one TRUSTED.md entry per trusted item and rejects `assume` and `admit`. It also rejects unverified code in
  verified crates, apart from what its policy allows outside Verus: test-only code, declarations, constants, type
  definitions, and a few listed macros. It limits what verified crates build on to the workspace's crates and
  Verus's, which keeps external macros out of its scan's reach. The nightly job re-verifies four times to catch
  unstable proofs.
- **Open.** The trusted code (assembly entry and exit, instruction wrappers, hv's wiring, hvloader, and the console
  drivers) rests on review and the QEMU scenarios. So do the safety obligations that `unsafe` functions document for
  their callers, which Verus doesn't check even where it verifies the function, as for hv-vmx's `run` (its current
  VMCS, its host state, and what its EPT and bitmaps give the guest). Verus doesn't check allocation failure; hv
  allocates its long-lived structures from a heap at boot. Verus, Z3, and rustc are assumed sound.

## Across the theorems

- **Composition.** hv-spec states hv's end-to-end obligation (`theorems::refines`, #919): every state that hv
  starts in abstracts to an initial state, and each of hv's transitions, from a state whose abstraction satisfies
  the invariant, is a run of the model's steps, after which the caches may settle, since hv's shootdown batches a
  call's invalidations. It proves that the obligation gives T1–T5 and T10 in every state that hv reaches. Nothing
  proves that hv meets it: each crate refines its own transitions against its ports, and the wiring, which is
  trusted, connects them under the assumptions in its TRUSTED.md rows. [Composition](composition.md) argues it
  path by path (#921, vmx-enable).
- **Boot inputs and the initial state.** The memory map, hv's ranges, the RMRRs, the DRHD windows, and the direct
  map's base come from trusted wiring (hv-early, vtd-iommu). From them, hv-mm's verified `FrameTable::boot` builds
  exactly the model's initial frame table, or refuses; main's boot doesn't call it yet, and the glue that does is
  in review (#607, root-vmx). The rest of the model's initial state has no such proof yet: verified code
  builds the root's EPT, its identity domain, and its VMCSs, but no statement ties hv's whole state at boot, with
  the root's VPs, the CPUs, and the platform facts that the invariant records (the lock bits, SMT, the TSC
  frequency, and the partition cap), to one of the model's initial states. It's part of the composition above.
- **Liveness and timing** are out of scope: lock fairness, the end of a shootdown's wait, and whether the INIT and
  SIPI states and the root's CR0 mode switches pass the checks.
- **Validation on hardware.** The entry-check model has no real-CPU probe, VT-d takeover is unvalidated on bare
  metal, and the ACPI layouts are checked against QEMU's fixtures only. These wait for the test machine.

## Assumptions and decisions the theorems rest on

- **Hardware models**, owner-approved on 2026-12-02 ([TRUSTED.md](TRUSTED.md), hardware models):
  - EPT, tables, addresses, and bits for T1–T3 and T10, with memory types for T3 and VT-d for the DMA sides;
  - TLB and IOTLB for T4;
  - the APIC for T5's IPIs, and for the kicks that bound T4's waits;
  - registers and VMX host and guest state for T6;
  - exits, exit information, control registers, and MSRs for T7, and the guest-translation models behind
    TranslateGva's walker: linear addresses, the paging modes, protection keys, and instruction fetch;
  - VMX capabilities, controls, and entry checks, and the INIT and SIPI state, for T8.

  hv-iommu's own register, capability, and descriptor specifications were approved too. The vLAPIC's models (M1,
  M2a, M2b, and M3) await approval.
- **One-direction soundness** of the entry-check model (T8), within the conditions listed under T8.
- **The platform.** All CPUs share the XSAVE layout, 5-level paging, and their CPUID features.
- **Owner decisions that set the scope.** Children trust the root, so its devices may DMA into child RAM (T1, T3).
  Children share one VPID (T4). ACPI is strict (T3). Hardware page walks may read their levels at different times;
  the existing TLB model covers that, and hv's EPT proofs against it are still open (O1 under T4). Every frame that
  returns to hv's pool is zeroed, and so is every page that the root withdraws, including a deposited page that hv
  never used. The model leaves memory contents out, so the zeroing is tested rather than proved, and it assumes
  that the EPTs' accessed and dirty flags stay off.
- **VT-d covers every device** (owner decision; its enforcement is in review, #795 and vtd-iommu's glue, and main
  doesn't check it yet). hv will refuse a platform with no DMAR, and one where no remapping unit is a catch-all,
  unless hv.toml sets an override that waives only the catch-all. With the override, a device that no unit lists
  may DMA anywhere, so the DMA sides of T2 and T3 don't hold for it; QEMU's IOMMU lists its devices explicitly, so
  the QEMU scenarios set it. A catch-all covers only its own PCI segment, so that every device sits behind some
  unit remains an assumption about the platform.
- **Before VT-d is on.** The theorems' DMA sides hold from the moment hv enables VT-d, which hv's design does first
  at boot. Main's hv doesn't enable VT-d yet: the glue that does is in review (vtd-iommu), so on main nothing keeps
  the root's devices within the DMA sides of T2 and T3. The threat model assumes that no malicious DMA happens
  between the loader's start and that moment, unless the firmware's pre-boot DMA protection covers the window and
  hv takes it over ([threat model](threat-model.md)).
