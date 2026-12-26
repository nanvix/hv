# The SVM backend (M8)

Plan: §9.4 `svm-backend`, §7.6 (CI under TCG), and §2's SVM backend decision; the probe's results
([nested-svm-probe.md](../nested-svm-probe.md)); the [virtualization interface](virtualization-interface.md) that this
backend implements.

M8 adds a second backend, `hv-svm`, for AMD-V (SVM). It implements the virtualization interface's traits as they
stand, so the run loop, exit routing, event planning, INIT/SIPI, and their proofs serve SVM unchanged. Five choices
shape it:
- **No optional assists** (owner, 2026-12-03). The backend does without next-RIP saving, decode assists, flushes by
  ASID, and virtual NMIs, on hardware too. QEMU's TCG lacks all four, so one code path runs everywhere, and CI runs
  the SVM scenarios under TCG. The probe showed that TCG runs nested SVM with nested paging.
- **Verified like the VMX backend.** `hv-svm` proves the interface's contracts against new hardware models of SVM in
  `hv-hwspec`, and checks the state that each exit saved, so no contract rests on a trusted assumption about the
  processor. The trusted base grows only by SVM's instruction wrappers and the entry trampoline.
- **Parallel to the DispatchVp chain** (owner, 2026-12-04). M8 runs on the AMD development host, whose WHPX gives
  QEMU guests nested SVM. It changes no interface that the chain uses: whatever SVM needs beyond the interface stays
  inside `hv-svm`, and the few cross-line items wait for the chain ([below](#open-points)).
- **Mitigations first** (2026-12-04). No guest but hv's own test guests ran under SVM, neither the root nor a child,
  until hv's speculation mitigations for AMD landed, with [the gate](#open-points)'s proofs (#2044).
- **Zen 2 and later** (orchestrator, 2026-12-05, provisional). A CPU below Zen 2, of AMD's families before 17h, of
  Zen 1 (family 17h, models 00h–2Fh and 50h–5Fh, Zen+ included), or of Hygon's family 18h, which Zen 1 underlies,
  would need LS_CFG for SSBD, which the root's MSR policy denies. On one, hv runs no children, as for its other
  per-CPU refusals, while the root still boots under SVM, which hv picks on AMD's and Hygon's processors (#2143). The
  check goes by family and model, since a nested host may hide IA32_SPEC_CTRL's bits on later CPUs, and only on bare
  metal: under a hypervisor, which may report any family (QEMU's TCG reports AMD's family 6), the outer hypervisor's
  offer decides, as for the bits that the gate leaves to it. The check is the gate's ([open points](#open-points)).

## Components

```mermaid
flowchart TB
    CORE["hv core: run loop, exit handlers, INIT/SIPI, partitions"]
    IF["hv-virt: the virtualization interface"]
    VMX["hv-vmx: VMCS, EPT, INVEPT/INVVPID"]
    SVM["hv-svm: VMCB, NPT, ASIDs (M8)"]
    HW[("hv-hwspec: VMX models;<br/>SVM models (M8)")]
    PG["hv-paging: EPT and NPT formats"]
    GA["hv-guest: guest page walker"]
    INT["hv-intrinsics: VMX and SVM<br/>instruction wrappers (trusted)"]
    IOMMU["hv-iommu: VT-d and AMD-Vi"]
    CORE --> IF
    IF --> VMX
    IF --> SVM
    VMX -. "proved against" .-> HW
    SVM -. "proved against" .-> HW
    SVM --> PG
    SVM --> GA
    SVM --> INT
    CORE --> IOMMU
```

## How the interface maps onto SVM

| Part | SVM | Without the assists |
|---|---|---|
| Capabilities | CPUID 8000_0001h (SVM) and 8000_000Ah (nested paging required, the ASID count), VM_CR (SVMDIS, LOCK), SYSCFG (memory encryption must be off: [nested paging](svm-events-and-paging.md#nested-paging)) | Nothing relies on next-RIP, decode assists, flush by ASID, vNMI, or VMCB clean bits; next-RIP is only written, where a CPU has it ([events](svm-events-and-paging.md#events-without-virtual-nmis)) |
| Control block | One VMCB per VP: its control area (intercepts, EVENTINJ, V_INTR, TSC_OFFSET, ASID, TLB_CONTROL, nested root) and save area, plus the state that VMRUN doesn't load | — |
| Processor | Per CPU: EFER.SVME, the host save area (VM_HSAVE_PA), VM_CR.R_INIT, which makes an INIT that reaches hv a #SX, and DIS_A20M, which keeps A20 masking off ([entry and exit](svm-control-blocks.md#entry-and-exit)), IA32_DEBUGCTL at 0, and a host VMCB for the state that VMLOAD and VMSAVE move | — |
| Entry | CLGI, the gate check, VMLOAD, VMRUN, VMSAVE, STGI | — |
| Exits | The exit code with EXITINFO1/2 and EXITINTINFO | Instruction lengths and CR operands come from decoding the guest's instruction |
| Events | EVENTINJ; V_IRQ with the VINTR intercept for interrupt windows | NMI blocking tracked by hv, with the IRET intercept as the NMI window |
| Nested paging | NPT: long-mode page tables over guest-physical addresses, with memory types through hv's PAT | — |
| Invalidation | ASIDs, and TLB_CONTROL at VMRUN | Fresh ASIDs, and a flush of every ASID when a CPU runs out |
| AP signals | The x2APIC ICR intercept through the MSR permission map; INIT intercepted | No wait-for-SIPI state: hv parks the CPU, as under nested VMX |

Two pages give the details:
- [capabilities, control blocks, and exits](svm-control-blocks.md): what the backend offers, the VMCB behind the
  interface's view, the entry under GIF, and how exits decode;
- [instruction lengths, events, and nested paging](svm-events-and-paging.md): the decoder that stands in for
  next-RIP and decode assists, events without virtual NMIs, NPT beside EPT, ASIDs instead of flushes by ASID, and
  the partition table over the nested format.

## Leaf 8000_0021h in a child

In CPUID leaf 8000_0021h, AMD reports which speculative attacks a processor is open to, and what its microcode does
against them. A child's kernel chooses its own protections by it. hv leaves the leaf to the VMM: `GetSupportedCpuid`
reports zeros there, and `SetVpCpuid` takes any value. hv's isolation of a child doesn't depend on what the child knows.

OpenVMM gives a child on AMD's processors the bits that are plain facts about the processor (nanvix/openvmm#205 and
nanvix/openvmm#212), as the root's CPUID reports them:

| Register | Bits | Facts |
|---|---|---|
| EAX | 1, 2, 6, 14 | FsGsBaseWriteNotSerializing, LFenceAlwaysSerializing, NullSelectClearsBase, and L2TlbSizeX32 |
| EAX | 5 | VERW_CLEAR: VERW clears what TSA reads |
| EAX | 28 | IBPB_BRTYPE: IBPB drops the predicted types of branches too |
| EAX | 29, 30 | SRSO_NO and SRSO_USER_KERNEL_NO |
| ECX | 1, 2, 7 | TSA_SQ_NO, TSA_L1_NO, and TSA_FILL_NO |

Some of these facts also hold on processors whose CPUID doesn't report them. AMD asks a hypervisor to set them for its
guests, so OpenVMM takes them from elsewhere too:
- **On Zen 3 and Zen 4, from the root's Linux,** which knows whether the microcode has AMD's fixes. OpenVMM takes it that
  VERW clears where `/sys/devices/system/cpu/vulnerabilities/tsa` starts with "Mitigation: Clear CPU buffers", and that
  IBPB drops the types of branches where `spec_rstack_overflow`, beside it, is exactly "Mitigation: Safe RET" or
  "Mitigation: IBPB". Where the root's command line asks for another protection, or for none, a child doesn't get the
  bit.
- **On older processors, from AMD's lists:** TSA affects none before family 19h, and IBPB, where they have it, drops the
  types of branches on the models of Zen 1 and Zen 2 that AMD names (family 17h, models 00h to 7Fh and A0h to AFh). Those
  processors don't have the leaf. Where the root has it there, it's an outer hypervisor's, and a child gets the facts in
  it, and no others.

Every other bit reads as 0. Among them are the features whose enable or command bit hv refuses to a child with #GP (both
versions of Upper Address Ignore, Automatic IBRS, and SBPB), and ERAPS, for which hv would have to set a control in the
VMCB. The leaf is then the child's highest extended one. The highest stays 8000_0008h where the root doesn't report the
leaf and OpenVMM finds no fact elsewhere, as under an outer hypervisor that hides the leaf on Zen 5.

So a Linux child clears what TSA reads where its root does. On Zen 5 and Zen 6, it takes plain returns, which SRSO
doesn't reach there. On Zen 3 and Zen 4 with AMD's fix, and on Zen 2 with two threads per core, it takes the safe
returns, and `spec_rstack_overflow` says "Mitigation: Safe RET". If its command line asks for IBPB instead, it gets
that, at the cost of an exit to hv at each entry to its kernel. What remains:
- **On Zen 6, `tsa` may say "Vulnerable: No microcode".** AMD's reference for it (58655, revision 0.47) reserves
  TSA_FILL_NO's bit, and the child gets what the processor reports.
- **A snapshot holds no CPUID.** A restored child gets its new root's, but its kernel keeps what it chose as it booted.
  So one that booted on Zen 5 or later takes plain returns on Zen 4, where SRSO can steer them. Without the leaf, it
  would take the safe returns for Zen 1 and Zen 2, which Linux doesn't use on Zen 4. On Zen 3 and Zen 2, hv refuses the
  state of a child that uses AVX-512, as Linux does by default.
- **OpenVMM reads the leaf on one CPU,** though a child's VPs move between CPUs. hv compares the facts that it offers
  itself across CPUs, but not these, since it would find next to nothing (#2859). By AMD's references, most of them are
  the same on every processor of a model. Microcode brings only VERW_CLEAR and, on Zen 3 and Zen 4, IBPB_BRTYPE. hv
  checks every CPU for the fixes behind both, and [refuses to
  start](partitions-and-world-switch.md#speculation-mitigations) on one that's known to lack a fix that it needs. That
  leaves these cases, where a child may rely on what another CPU lacks:
  - TSA on Zen 3 and Zen 4, whose CPUID doesn't report the fix. hv only warns there, and the root's Linux goes by its
    boot CPU. If firmware updates only some of the CPUs, a child's VERW clears nothing on the others;
  - a machine with processors of different models or steppings;
  - an outer hypervisor that shows its CPUs differently;
  - `unsafe_missing_microcode`, in a test setup, with which hv starts without the fixes.

No nested run can show that these facts hold in a child: that waits for AMD's processors (#2073, item 16).

## hv-svm

The crate mirrors `hv-vmx`, with specifications, proofs, and tests in their own files:

| Module | Responsibility |
|---|---|
| Capabilities | CPUID and VM_CR into the interface's capabilities, the same on every CPU |
| CPU | Enabling SVM per CPU: EFER.SVME, the host save area, and the host VMCB |
| VMCB | The typed shadow of the control and save areas, with its layout tested against the APM's tables |
| Filter | The MSR and I/O permission maps, with verified bit indexing |
| Offer | The interface's intercepts as intercept vectors, and what a CPU can offer |
| View | The VMCB shadow and the backend's own state as the interface's view of a block |
| Block | The control block: typed accessors with exact effects |
| Checks | VMRUN's consistency checks, exact against the model (T8) |
| Exits | Exit codes and EXITINFO into normalized exits |
| Decoder | The instruction fetch and the length and operand decoder |
| Events | EVENTINJ, EXITINTINFO, the virtual interrupt, and NMI tracking without vNMI |
| Run | The entry: the gate, VMLOAD, VMRUN, VMSAVE, and reading the exit back |
| ASIDs | Each CPU's ASIDs: one nested root each, fresh ones for flushes, and generations |
| Processor | The processor: load, clear, check, enter, and flush |

## Hardware models

`hv-hwspec` gains SVM models from AMD's APM Vol. 2. They follow the APM's structure and hold hardware facts only, as
the VMX models do; a small capabilities summary is what `hv-svm` turns into the interface's capabilities. Each is a
new model for the owner to approve, and they went to the owner as one item (orchestrator, 2026-12-05):
1. **Capabilities, enabling SVM, and the VMCB's fields:** CPUID 8000_000Ah, with HOST_MCE_OVERRIDE; EFER.SVME,
   VM_CR's LOCK and SVMDIS, and the host save area's address (§15.4); and the control and save areas' fields with
   their widths and meanings. The byte layout stays in `hv-svm`'s tests.
2. **VMRUN's consistency checks** (§15.5.1, with EVENTINJ's legality, §15.20, and nested paging's, §15.25): the
   entry-check model, SVM's analog of the VM-entry checks (T8).
3. **NPT walks, nested page faults, and memory types** (§15.25): the nested walk over the long-mode paging model,
   where every access is a user access; a nested fault's EXITINFO1 and EXITINFO2; and how a nested leaf's type
   combines with the MTRRs and with the guest's type. It's shaped with the NPT layer.
4. **ASIDs and TLB_CONTROL** (§15.16): which translations a VMRUN may use under an ASID, what each TLB_CONTROL value
   drops, and fresh ASIDs instead of flushes by ASID.
5. **#VMEXIT and the world switches:** the exit codes (Appendix C) and EXITINFO1/2; which registers VMRUN,
   #VMEXIT, VMLOAD, and VMSAVE move, and the values that they move (§15.5, §15.6), with the attribute bits that the
   processor observes in each segment register.
6. **GIF, EVENTINJ, EXITINTINFO, and the interrupt shadow** (§15.17, §15.20).
7. **What the intercepts catch** (§15.10, §15.11, Table 15-7), the permission maps' lookups included: the filter and
   the offer prove against it.
8. **The guest's own walk under nested paging** (§15.25.5): its accesses to the guest's tables, each a nested user
   write; whether a guest #PF or a nested fault comes first; and the guest-physical width, a reading for the owner.
9. **Instruction encodings** (APM Vol. 3), generic x86 in `hv_hwspec::insn`: the opcodes, prefixes, and lengths of
   the instructions that the decoder completes.
10. **Control-register writes** (§3.1, §5.5.3, §14.6, §15.16, and Vol. 3's MOV CRn and CLTS): which of a guest's
    MOVs to CR0 and CR4 fault on AMD, what CLTS leaves in CR0, and which writes flush the TLB natively or oblige a VMM
    that completes them to flush, so that `hv-svm` completes the writes that don't exit as the processor would. The
    APM leaves some outcomes open, such as writes to CR0's reserved bits, and hv refuses those, a reading for the
    owner.
11. **Speculation controls** (§3.1.7, §3.2.9, §7.6.4, and §15.37, with Vol. 3's CPUID 8000_0008h and 8000_0021h),
    in `hv_hwspec::svm::predict`, for one hardware thread: SMT is off by default, and with it on, the model says
    nothing of a thread's sibling
    ([speculation mitigations](partitions-and-world-switch.md#speculation-mitigations)). The model states which
    earlier branches IBRS, in its AMD modes, and Automatic IBRS keep from steering a later indirect one, including
    under SPEC_CTRL virtualization's OR of the host's and the guest's registers. The earlier branch may be of any kind,
    including a RET and a direct CALL, JMP, or Jcc, a reading for the owner: AMD's paper on branch type confusion lets
    an indirect branch speculate at a predicted target whatever trained it. The model also states what IBPB and its
    variants clear, the return address predictor included; where branch type confusion and SRSO let a guest's
    training redirect hv's branches and returns, and what stops them; VERW's clearing against TSA; and LFENCE's
    dispatch serialization. The [mitigations gate](#open-points) proves against it.

While the owner is away, the models merge in stack order under the orchestrator's provisional approval, logged for
the owner: each once two lines other than its author have checked every claim that it puts to the owner against the
APM, and AMD-Vi's against AMD's IOMMU specification (orchestrator, 2026-12-05). The one that changes a model that VMX
code uses too, #1472, stays with the owner. #1540 changed one too, until AMD's TOP_MEM2 default moved into an SVM-only
model, `svm::mtrr`, which takes this route (orchestrator, 2026-12-06). Model 11 joined the list later, with the gate,
and takes the same route (orchestrator, 2026-12-06); a PR of it that states something that VMX code uses goes to the
owner instead. Where the APM leaves a fact to AMD's guidance documents, its claims are checked against those,
paraphrased as AMD's IOMMU specification (48882) is: AMD's papers on branch type confusion and on SRSO, its guidance
on TSA's VERW, and the DE_CFG bit that makes LFENCE dispatch-serializing.

## Layers and their interfaces

- **The VMCB layer:** the VMCB shadow, the permission maps, the intercept vectors, the capabilities and CPU
  enabling, the view, the control block, the decoder, the events, and the processor. Its interface is the
  virtualization interface: nothing above `hv-virt` sees a VMCB. Toward the NPT layer, it takes a block's nested
  root (the VMCB's nested CR3, as the EPT pointer is on VMX) and the ASID that each entry runs under.
- **The nested-format trait and the generic managers:** the trait in `hv-paging`, with EPT as its first instance,
  and `hv-ept`'s managers generic over it. EPT's behavior and its proofs don't change.
- **The NPT layer:** the NPT format in `hv-paging` and its instance of the trait, hv's PAT, NPT's meaning in
  `hv-virt`, the root's identity NPT, the children's NPTs, and the ASIDs.
- **The models:** `hv-hwspec`'s SVM models, which the layers prove against.
- **The entry trampoline and the SVM instruction wrappers:** trusted assembly in `hv-intrinsics`, each with a
  TRUSTED.md row that the orchestrator approves, as VMX's are.
- **hv's wiring:** choosing the backend at boot, and handing the processor its memory port. Every build of hv has
  both backends, and the bootstrap processor picks one by CPUID.0's vendor, which it records with what it enumerates
  for its mitigations, before it builds the root's identity tables, and publishes it for the APs (#2143). SVM runs
  where the vendor is AuthenticAMD or HygonGenuine (hv-vp's `Enumerated::amd()`, the vendors on which Linux uses
  VMMCALL, and the test that picks AMD's speculation mitigations and the hypercall pages' VMMCALL), and VMX where
  it's GenuineIntel, each after its own feature checks: a processor that lacks what its backend needs, such as one
  whose firmware disabled SVM, leaves hv no root to run. v0 refuses other vendors, where hv runs no root either.
  Where it picked SVM, no CPU tries VMX, which AMD's and Hygon's processors don't have, so none logs VMX as
  unusable; elsewhere each CPU tries both, and SVM's start stays quiet where CPUID doesn't enumerate SVM, as on
  Intel's.
  hv's glue reaches the backend through one trait, `Backend` (`hv/src/backend.rs`), with an instance for each: the
  children's glue (the VP directory and DispatchVp) is generic over it, and the root's glue (`root::run`) over
  `RootBackend`, which extends it with each CPU's processor, readied for the root's vCPU, that vCPU's control block,
  and the root's statics: the partition table, whose type holds the root's identity tables in the backend's format
  (`hypercall::start` starts the backend's), and what the root's vCPUs share, with the backend's root filter
  (`root::share`).

## Scenarios and CI

Every SVM scenario sets the scenario key `svm`, so one `cargo xtask qemu` command runs it under TCG
(`-cpu max,+svm,+npt`, with the flags by which it lists the fixes against speculation:
[scenarios](../../tests/scenarios/README.md)) and under WHPX (`-cpu host`) on the AMD development host. hv picks SVM
by the CPU's vendor, AMD's under both, so an SVM scenario builds hv as any other does. TCG's `max` model, which the
other scenarios get there, is AMD's with SVM too, so they run the root's path under SVM, and the ones that boot a
placeholder kernel, which hv doesn't boot, end with no root, as before. CI runs the ones that TCG can run, which are
all but those that run children through DispatchVp (item 4 below). A scenario passes when its guest or hook exits
through QEMU's debug-exit port with success and the log lines that its layer's owner names appear on COM1.
- **`svm-probe`:** the probe, as a step of CI's checks. It proves that the hosted runners' QEMU runs nested SVM, and
  can move to the nightly runs once the stages below run in CI.
- **hv's SVM stages,** one scenario each, added as their layers land. Earlier ones keep running, so a failure names
  its layer, and each that TCG can run is a step of CI's checks:
  1. `svm-smoke`: SVM detected and enabled on every CPU, four of them, without a guest;
  2. `svm-guest`: a flat test guest run through the VMCB layer, without the root (a test feature, like VMX's):
     CPUID, HLT, and I/O exits, lengths from the decoder, an injected event, and the NMI window from each state that
     it opens in; then the same guest under NPT, with a nested fault on an unmapped page and a remap with the deferred
     flush. Like the probe's guests, it runs only code that hv's test build supplies, so it doesn't wait for the
     mitigations ([open points](#open-points));
  3. `svm-root-smoke`: the root under SVM, with the root smoke test's checks over the identity NPT, on four CPUs,
     with test-root, so that the root is hv's own test guest. It ran before the mitigations gate, through a `svm-root`
     switch that built only with test-root (orchestrator, 2026-12-06), which #2143 replaced with the pick by vendor;
  4. children: `svm-child-smoke`, a child's VP over `hv-svm`, runs in CI under TCG, since its test child switches no
     XSAVE state. It runs the child on the bootstrap processor, and then the root smoke test's guest as the root on
     the state that the child's runs gave back. TCG loses a #DB that hv reflects into a delivery that hits a data
     breakpoint, so the child skips its #DB delivery loop there: that stage runs only where a processor's own SVM
     runs the child, under WHPX, under KVM on the KVM lane's AMD runners, and on hardware. The scenarios that run
     children through DispatchVp have SVM variants too, in hv's default build: `svm-root-payloads`, the root test
     payloads, whose world case runs a child's VP, with AMD's expectations where hv's AMD MSR table or SVM's exits
     differ, `svm-child-payload`, `svm-child-linux`, `svm-child-linux-smp`, `svm-child-linux-hv1`,
     `svm-child-linux-apic-timer`, `svm-child-azurelinux`, an HV#1 child: the Azure Linux child, booted through UEFI
     from a disk on VMBus, whose hypercall page hv keeps, with VMMCALL, and whose VMBus's hypercalls and synthetic MSRs
     hv forwards to the VMM; and `svm-child-azurelinux-xapic`, the same child in xAPIC mode, whose accesses to the xAPIC
     page are nested faults. The world case also moves its VP between two CPUs, has it fetch from a page without the
     execute right, which reaches its VMM, and has it write its own SYSCALL MSRs, which read back, SFMASK and, under
     SVM, STAR's bits 31:0 included. They run under WHPX on the AMD development host, with their results recorded: TCG
     lacks XSAVEC and XSAVES, without which hv runs no child through DispatchVp, since it switches a child's XSAVE state
     in the compacted format that the ABI's VP state uses, and switches IA32_XSS (orchestrator, 2026-12-05,
     provisionally). The KVM lane's AMD jobs run `svm-root-payloads`, which boots no Linux, in their default list
     (#2152), blocking since 2026-12-21 (#2706), and `svm-child-azurelinux` in their image list, non-blocking because
     with hv's dev build, its firmware's DXE stack overflows where the firmware runs too slowly (#2108).
     Its VMX twin, `child-azurelinux`, stays off the Intel jobs' list, since its firmware fails in DXE there
     ([CI](../ci.md#the-kvm-lane)). `svm-child-linux`, `svm-child-linux-smp`, and `svm-child-linux-hv1` (#2912),
     `svm-child-azurelinux-xapic` (#2918), and `svm-child-linux-apic-timer` (#2803) are in the AMD jobs' image list too.
     The first three have blocked since 2026-12-24 (#2734), and the last one since 2026-12-25 (#3014), while
     `svm-child-azurelinux-xapic` stays non-blocking for #2108 too.
     `svm-child-payload` hasn't run there yet, though its Linux root gets its timer there since #2144.
- **TLB behavior:** TCG flushes its TLB at every VMRUN, so CI can't catch a missing flush: a remap's deferred flush
  shows only where translations stay cached across VMRUNs, and under TCG the NPT stage checks the mapping alone. The
  WHPX run on the AMD development host checks the flush first; a bare-metal AMD run follows
  ([bare metal](../bare-metal.md)).
- **IA32_SPEC_CTRL under WHPX** (#2035): WHPX's CPU on the AMD development host doesn't list IA32_SPEC_CTRL. Leaf 7's
  EDX and leaf 8000_0008h's EBX enumerate none of IBRS, STIBP, and SSBD, and leaf 8000_000Ah's EDX lacks
  GuestSpecCtrl, so hv's mitigations leave the MSR alone there and keep guests from it. Its reads and writes still
  work, at the processor's speed, so WHPX doesn't intercept them, but the MSR doesn't keep its value:
  - with no guest, a value that hv wrote went back to 0 about 600 to 1,400 times a second on each CPU, about once
    for each time that WHPX interrupted the CPU for 20 µs or more, and stayed 0 until hv wrote it again;
  - in runs of a test guest, a value went to 0 with nothing writing the MSR in between, across VMRUN, from the
    trampoline's write (or hv's own write, which it read back) to the guest's first read, and across #VMEXIT, from
    the guest's write, which it read back, to the trampoline's read: in 17,433 of 783,557 runs like the scenario's,
    every one of them among the runs that took over 50 µs;
  - IA32_TSC_AUX, which WHPX lists and intercepts, kept its value across each of 36,000 to 71,000 intercepted reads
    on each CPU.

  `svm-guest` switches IA32_SPEC_CTRL wherever the MSR takes a value. Where hv runs under Hyper-V's CPUID signature
  and CPUID doesn't list the MSR, a round of the guest's IA32_SPEC_CTRL runs that went wrong only by values that read
  0 goes again, up to 64 rounds, and the test reports the losses as WHPX's limit; any other fault fails at once, and
  elsewhere one round decides. TCG's MSR takes no write, so CI doesn't run the check. It runs where the MSR takes a
  value, as on a bare-metal AMD processor (#2073).
- **The root's TPR writes under WHPX** (#2129): WHPX's nested SVM never completes the root's own WRMSR to its
  x2APIC's TPR (808h), which Linux makes as each CPU starts: the vCPU stays on the instruction, and no exit reaches
  hv, not even for an NMI. KVM's nested SVM completes it (lane run 48117529803, on all five of its AMD jobs, of three
  EPYC models), and a bare-metal AMD run is to show that the processor does (#2073). So under another hypervisor but
  KVM, the test with which the root's PAUSE exits, AMD's MSR table has hv make the root's TPR writes for it on the
  same CPU, as it makes its forwarded MSRs' (the policy's `forward_tpr`), while the root's other x2APIC accesses stay
  native, except the ICR's writes, which hv emulates. That costs an exit at each CPU's start: a WHPX run of
  `svm-root-azurelinux` forwarded seven, the bootstrap processor's and each AP's twice, once at boot and once more
  after the AP's offline and online round. svm-root-smoke's checks write the TPR, through hv under TCG in CI and under
  WHPX, and natively on the KVM lane. They don't read it back: under WHPX the root's native TPR reads return a TPR of
  WHPX's own, which hv's writes don't reach. Linux reads its TPR only to write it, so v0 leaves the reads native.

## Order and owners

With no Intel host, SVM is how hv runs children: TCG in CI for what it can run, and nested SVM under WHPX on the AMD
development host, which the children that DispatchVp runs need ([above](#scenarios-and-ci); orchestrator,
2026-12-05). M8 is the fleet's critical path, and its pieces go in the order of the scenarios that they let run. The
code stacks, as drafts, on the hardware models, which merge in stack order ([above](#hardware-models)): one linear
stack runs from the models through the decoder and `hv-svm`'s layers, and the later models that only some layers use
(EFER's writes and the AP signals) sit on its top model in a side chain that their users merge. *Held* marks a piece
that waits on nothing else. Changes owe their VT-x runs, which are recorded, not waited for.
1. **`svm-smoke`'s stage 1 and `svm-guest`** (held on item 1's models alone, #1330, #1338, and #1342; smp-bringup):
   SVM's capabilities, enabling, and bring-up on every CPU (#1409, #1410, #1411), and a test guest through VMRUN on
   every CPU, with its scenario and CI step (#1485). `svm-smoke` already runs in CI without stage 1's lines (#1345,
   hv-early).
2. **`hv-svm`'s control blocks and exits** (held; smp-bringup unless named):
   - the VMCB's view, encoding, registers, and control block (#1446, #1460, #1489 to #1491, #1505, #1508), VMRUN's
     checks and the entry's refusals (#1577 to #1581), and the decoder (#1514, #1515);
   - the exit layer: the read-back, the attribute normalization, the generic exits, and hooks that complete an exit
     or report it (V8a); the decoding of the exits that aren't intercepted instructions (V8d); the intercepted
     instructions, ICEBP and port I/O among them, completed or reported (V8e, vmx-enable); CR accesses completed
     against item 10, meeting `Processor::enter`'s `cr_exit_ok` (V8b, vmx-enable); and VMMCALL as the hypercall and
     the MSR exits, with EFER's completion against a model of EFER's writes (V8c, hypercall-dispatch);
   - the events (V9, vtd-iommu): the virtual-interrupt word and the window intercepts at entry, the exit's events,
     the software injections, and the step over an IRET; and the single step that carries a guest over an IRET or
     out of an interrupt shadow (vmx-enable);
   - the processor (V10): the entry's composition, the exit pipeline, the CPU, and `enter`'s loop, with the
     instruction fetch (hypercall-dispatch), the NMI window's arming and reports (vtd-iommu), and the switch of
     IA32_SPEC_CTRL and IA32_DEBUGCTL around VMRUN (vp-regs), with the read-back of the clear of BTF that a guest's
     #DB makes; and the ASIDs' allocator (#1382) and its proof against item 4 (root-vmx).
3. **`svm-root-smoke`** (hv-early, on the first PR that enters the root): the scenario ran before the mitigations
   gate, while the `svm-root` switch built only with test-root, and the root that boots Linux runs under SVM after it:
   - the `svm-root` switch (smp-bringup), which ran the root under SVM, and built only with test-root until the gate
     landed (#2044), so that svm-root-smoke ran hv's own test guest alone before it. Since #2143, every build picks
     the backend by the processor's vendor instead ([layers](#layers-and-their-interfaces), hv's wiring). The IOMMUs'
     vendor pick takes AMD-Vi for an IVRS without a DMAR ([boot](boot.md#amd-vi-first)), whose isolation hv-iommu
     proves (A8), so amdvi-boot runs the same guest as the root over QEMU's AMD IOMMU;
   - the root's identity NPT (#1523, root-vmx), the ports' walk over the format (#1556) and the generic root port
     (paging-ept), and hv's shootdown flush through each CPU's ASIDs, the NMI's purge included, since INVEPT faults
     on AMD (paging-ept, with root-vmx on the pool): each CPU's flush request (#1828), with the SVM clauses of "hv's
     caches through a hold" and T4's NPT instance (#1855), which let hv take deposits under SVM, since a deposit
     changes the root's NPT;
   - the root's fetch port (hypercall-dispatch): hv-svm's instruction fetch reads the root's RAM where the NPT maps it
     with any type but write-combining, each word in one `shootdown::withheld` over a walk of the NPT that takes no
     lock (#1698, root-vmx; #1686 and #1701, paging-ept), and nothing outside RAM, where the root runs no code. The
     types include uncacheable, which every leaf has while the root's MTRRs are off, as Linux has them on each CPU
     while it programs them (#2128; [nested paging](svm-events-and-paging.md#nested-paging));
   - the root's SVM policies (root-vmx unless named): IA32_SPEC_CTRL's denial (#1504, vp-regs), the AMD MSR table and
     its reads (#1511, #1513), T3's description (#1518, acpi-root-view), the x2APIC locked as on VMX (approved
     provisionally by the orchestrator, 2026-12-05), since Linux turns off an unlocked x2APIC
     without interrupt remapping, the root's TPR writes, which hv makes for it under another hypervisor but KVM
     (#2129; [above](#scenarios-and-ci)), CR4's ownership of CET where it's hidden, with T3 stating it under SVM
     (acpi-root-view, with abstract-spec's statement), and VMXE clear in the root's CR4, with NE still forced (a v0
     deviation under SVM);
   - the IOMMUs' PCI functions hidden from the root, where IVRS lists IOMMUs ([boot](boot.md#amd-vi-first)), beside
     AMD-Vi: the configuration ports' decision and the CONFIG_ADDRESS latch (acpi-root-view), their dispatch and the
     root NPT's read-only page of all ones at each function's ECAM page (root-vmx), and the capability block's lock
     and the ECAM pages that hv keeps (A7, vtd-iommu). The QEMU scenarios without an AMD IOMMU don't change;
   - the gate's last piece, the SVM glue's `apply` (vp-regs), on the mitigations' switch (#1466) and the bring-up
     (#1411);
   - hv's wiring by backend: a `Backend` trait that the children's wiring starts (world-switch) and the root's path
     extends (smp-bringup), with SVM's instance (`backend::Svm`): the root's VMCBs and permission maps (`root::svm`),
     and SVM's partition table, which holds the root alone until item 4. hv picks it on AMD's and Hygon's processors,
     by their vendor (#2143);
   - the root kernel's loader under either backend (#2039): hv sets the root kernel up wherever it built the root's
     identity tables, its NPT included, and the bootstrap processor's root vCPU starts the kernel through the
     backend's control block, with the CR4 bits that the backend fixes, none under SVM
     ([boot](boot.md#booting-the-root-kernel)). A test-root build runs hv's own guest as the root instead, and since
     the gate, a build without test-root runs the root kernel under SVM: through the `svm-root` switch until #2143,
     and on every AMD or Hygon processor since;
   - VMMCALL, by the same vendor test that picks SVM: the ABI's clarification (#1641, hypercall-dispatch), `hvdrv`'s
     (#1644, hvdrv-module), the root test payloads' (#1649, hvdrv-module), and `svm-smoke`'s vendor byte (root-vmx);
   - Stats' exit counters under SVM: each exit at the VMX basic reason of its kind, and the exits without one at index
     128 (#1661, hypercall-dispatch, with `hvctl`'s line by hvdrv-module);
   - XSETBV's AMD reading and the AP signals' model under SVM (hwspec), with VM_CR.R_INIT set on every CPU before its
     first STGI, so that an INIT still pending after an intercept becomes #SX rather than resetting the CPU
     (smp-bringup), and the root's ICR writes checked by AMD's reserved bits, bit 12 among them, with logical
     destinations decoded against the LDRs that hv reads (hypercall-dispatch);
   - the proofs that must cover SVM before the root runs under it ([open points](#open-points)): T3's statement
     (abstract-spec), and T4's cache model with ASID tags (paging-ept; NPT's instance, #1855), over the NPT walk's
     link and the leaf types (#1427, #1519; root-vmx);
   - `hvdrv`'s runs against hv under the SVM root that run no VP (hvdrv-module): its load and discovery, and its
     first VMMCALLs, through the ioctls for Stats and the log, under TCG; and, under nested WHPX, since without
     XSAVEC and XSAVES hv's partition table holds the root alone, a partition's create, map, unmap, and delete, whose
     deposits hide the root's frames from its NPT. `check.sh` tests `hvdrv` without hv, with a fake hv, so it doesn't
     depend on the backend.
4. **A child's VP over SVM** (`svm-child-smoke` in CI, then the child scenarios' SVM variants under WHPX; vp-calls):
   - hv's child glue made generic over the backend, first with no change on VMX (world-switch, on `main`), then its
     SVM instance;
   - the child smoke test's SVM instance (vp-calls): a guest under SVM runs only with hv's mitigations, which the
     CPUs share once the APs are online, so the test dispatches its child on the bootstrap processor alone, then,
     and the child's VP doesn't migrate as under VMX. Each of the test's stages runs on a runner of its own, which
     borrows the CPU's SVM state, host VMCB, and mitigations, and gives the state back before the root's processor
     takes it, so the root's runner still makes the CPU's one choice of mitigations and starts with every ASID
     flushed. The test's runners read the child's memory through the test's own nested tables, and do no shootdown
     or watchdog work between their entries;
   - a child's fetch port (world-switch): hv-svm's instruction fetch reads a child's memory where the child's NPT
     maps the root's RAM write-back, each word in one `shootdown::withheld` over a walk of the NPT that takes no
     lock, as DispatchVp's check of a spurious nested fault walks it, and outside that check's own `withheld`;
   - T6's register split per backend (world-switch): VMRUN and #VMEXIT move the save area's registers; VMLOAD and
     VMSAVE move FS, GS, TR, LDTR, and the SYSENTER MSRs, which are block registers as on VMX, and the SYSCALL MSRs
     and KernelGsBase, which the record keeps and the glue copies into the VMCB and back (hv-svm's
     `Block::set_syscall_msrs` and `syscall_msrs`); the backend switches DR7 too. The trampoline moves the general
     registers but RAX and RSP, and `SPEC_CTRL` and `DEBUGCTL`, and `Block::run` DR0 to DR3. hv-svm claims them
     all in hv-virt's `ControlBlock::switches`, VMRUN's and VMLOAD's from hv-hwspec's `svm::regs`, so hv-vp's
     `lemma_switched` holds as under VMX: each register that a child reaches is the backend's or hv-vp's to switch
     (#3028). The VP port places each register as on VMX, and its tests over an SVM-shaped block check it (#1652,
     vp-calls);
   - the children's NPTs (root-vmx), which take deposits (T4 step 4, paging-ept);
   - SVM's partition table holding children (`RootBackend::RUNS_CHILDREN`, world-switch), which the steps above
     complete: SVM's directory then offers them wherever the CPUs allow a child's exits and switch its XSAVE state,
     and a child's first run under SVM is also the deposit path's first live run there;
   - a child's AMD view: AMD's speculation controls in the offer (vp-regs, approved provisionally) and the XSAVES
     hook (world-switch). STAR's bits 31:0, which AMD's processors take as the legacy SYSCALL EIP, are done:
     DispatchVp's loads and the set calls take them under SVM by the same rule, the directory's
     (`Backend::STAR_LOW_RESERVED`, hv-spec's `abi::star_low_reserved`), so that a VMM can restore what it read (#2155);
   - the VMM's side (openvmm-virt-hv): every child keeps the host's vendor, so OpenVMM's hypercall page holds VMMCALL
     for an AMD child, which the fork now tests (nanvix/openvmm#170); `virt_hv` handles memory intercepts without a
     guest-linear address, which SVM's nested page faults don't report (nanvix/openvmm#171); and it answers the AMD
     MSRs that guests read on AMD's processors, whose writes go nowhere but SYSCFG's and the OS-visible workarounds',
     which raise #GP (nanvix/openvmm#172). The root image's OpenVMM has all three since #1712. The CPUID table that it
     builds for an AMD child also has the facts of [leaf 8000_0021h](#leaf-8000_0021h-in-a-child) (#2847);
   - `hvdrv-test`'s stress run against hv, whose VPs spin under signals, migrations, timer interrupts, and CPU
     hotplug, under nested WHPX, whose interrupt and IPI timing TCG hides (hvdrv-module).

Beside the path, AMD-Vi follows the root ([below](#amd-vi)): `hv-acpi`'s IVRS parser (acpi-root-view) and
`hv-iommu`'s driver (vtd-iommu). The bare-metal AMD run, for TLB behavior, the mitigations, and firmware's TOP_MEM2
override (#1540, #1543), waits for an AMD machine.

## AMD-Vi

The root's DMA isolation (B5) needs AMD's IOMMU on AMD platforms. [Boot](boot.md#amd-vi-first) has the design: one
64K-entry device table whose entries are all valid and send every device to the identity domain, interrupt remapping
off, and the steps that bring each IOMMU up. It also hides each IOMMU's PCI function from the root, through the
configuration ports and ECAM, and locks its capability block, until AMD's lock model covers the host bridge's other
registers. hv-hwspec's `amdvi` models the hardware that it relies on (#1637 to #1639).
- **In:**
  - `hv-acpi` finds the IVRS, which the root's view hides; the root's e820 reserves its IVMD ranges.
  - `hv-iommu`'s `amdvi` takes the IVRS and checks each IOMMU's PCI function. It has the device table with each
    DeviceID's SysMgt, the I/O page tables in AMD's format, and each IOMMU's command buffer and bring-up. Its root
    identity domain spans every IOMMU and leaves hv's frames out, for T2, T3, and T4.
  - The domain's isolation (A8): `hv-iommu` proves that what the IOMMUs cache lets DMA reach only the frames that
    the domain maps or hid since the last drain, through hides, reveals, and drains (A8b), for every value of the
    registers that hv doesn't program; and the partition table's IOMMU port is generic over the vendor, so that
    T4's device side covers AMD-Vi ([verification](verification.md#the-iommu-port-over-the-vendors), A8c). The port
    takes each vendor's hardware steps from the vendor's model, an instance of `hv-hwspec`'s IOMMU model trait in
    `hv-iommu`, which states once the bindings that the glue's trusted rows listed; the choice of relation for each
    step stays trusted, in the model's entry in docs/TRUSTED.md.
  - hv's boot picks AMD-Vi for an IVRS without a DMAR, and the root runs over it, with the IOMMUs' functions hidden
    from it (A8d). The amdvi-boot scenario runs hv's root test guest over QEMU's AMD IOMMU under TCG, in CI, where
    the guest checks that it can't reach the IOMMU's function, and hv that it dropped the guest's port writes to it.
  - The root's MSIs: with interrupt remapping off, hv, like Linux, relies on the IOMMU taking writes to
    FEE0_0000h to FEEF_FFFFh as interrupts, which QEMU's does. The specification leaves that to the implementation,
    and `amdvi` models both readings, under each of which the root's DMA stays isolated: it's the root's
    availability, not isolation, that relies on it ([boot](boot.md#amd-vi-first)).
  - The event log (A6): hv reads each IOMMU's event log as it reads VT-d's fault records, and logs each event with
    its device, address, request, and reason, and each overflow, after which it restarts the log. hv-hwspec's
    `amdvi::event` models the entries, and `hv-iommu` decodes them against it ([boot](boot.md#amd-vi-first)). The
    svm-root-dma-isolation scenario has QEMU's AMD IOMMU refuse edu's DMA to a page in hv's pool, and finds hv's
    IO_PAGE_FAULT lines in hv's log ([testing](../testing.md)).
- The other SVM scenarios run under QEMU with Intel's IOMMU and a dev-only override, as VMX's QEMU scenarios do
  without a catch-all VT-d unit.

## Open points

Some items touch other lines' components, or gate what runs under SVM. [The order](#order-and-owners) places them;
each names its owners here:
- **A child's x87 errors with CR0.NE clear, world-switch (a known limitation in v0):** hv-svm fixes no bit of a
  guest's CR0, so a child under SVM may clear CR0.NE and use x87's legacy error reporting through FERR# and IGNNE#.
  With CR0.NE clear, an unmasked x87 error freezes a child's CPU until an external interrupt (APM Vol. 2 rev. 3.46
  §15.14.2), and FERR#'s own signal is the platform's, which hv doesn't route to a child. The child's INTR and NMI
  intercepts turn the next one into an exit, and re-entry re-freezes, so only that VP stops making progress. hv
  doesn't intercept FERR_FREEZE (7Eh): the intercept would only replace the frozen wait with an exit loop, unless hv
  emulated legacy FERR handling (IRQ13 and IGNNE#, §15.30.2). Under VMX, VMX operation fixes NE, so a child always
  runs with it set and takes x87 errors as #MF (vector 16). Forcing NE under SVM too, as VMX does, with hv's CR0
  shadow showing the child its own bit, is the alternative after v0.
- **State switching (T6), world-switch:** `hv-vp`'s split of the registers that a child reaches holds for either
  backend now ([above](#order-and-owners), #3028). Two facts about AMD's processors bear on the XSAVE state, which
  `hv-vp` switches. On Zen1 and Zen2, XSAVES may fail to save the XMM registers (AMD's erratum 1386). hv's switch
  uses XSAVEC and XRSTOR only, so the erratum touches only a child's own XSAVES, which the children's CPUID hides on
  those CPUs, as Linux does for itself (the policies item, below). And XRSTOR always restores x87's error pointers, the
  addresses of its last instruction and operand, and that instruction's opcode, only where CPUID Fn8000_0008_EBX[2] is 1
  (APM Vol. 2 rev. 3.46 §11.5.10), as it is on Zen2 (AMD's PPR 55803). Without it, a child could find the root's there,
  but hv runs no children on older CPUs on bare metal (hv-vp's `Enumerated::below_floor`). Where no #MF is pending,
  XSAVEC may store zeros for them (§11.5.10), so a child, or the root after it, may find zeros there.
- **A guest's DR7.GD, smp-bringup:** no VMCB intercepts a debug-register access, so a guest may set DR7.GD natively,
  and #VMEXIT keeps it while it disables DR7's breakpoints (`hv_hwspec::svm::regs`). hv's first access of a debug
  register after the exit, in the run's switch of DR0 to DR3, then raises a general-detect #DB before it runs, which
  hv's exception handler resumes (`exception::general_detect`). The guest's DR7, GD included, stays in its VMCB. On
  VMX, a VM exit loads DR7 with 400H, which clears GD. Intercepting debug-register accesses while the guest's GD is
  set, as KVM does, would give the guest GD's protection without that #DB. It waits for a need, such as debugging a
  guest from its VMM.
- **CR3 outside long mode, hwspec (#2563):** the model of VMRUN's checks reads the APM's "MBZ bit of CR3"
  conservatively outside long mode, as any of bits 63:32. So the entry checks refuse the root's step out of long mode
  that clears CR0.PG while CR3 still holds page tables at or above 4 GiB, and hv resets the platform; the proof of the
  root's CR0 switch takes CR3 below 4 GiB as its premise there (#2389), which the owner ratified on 2026-12-22
  (#2100). The nested-SVM probe found that Hyper-V's nested SVM refuses such a state, while QEMU's TCG and KVM's
  nested SVM run it ([the probe's results](../nested-svm-probe.md#cr3-outside-long-mode)): the conservative reading is
  the one under which T8 holds wherever hv runs under Hyper-V. Whether AMD's processors refuse it waits for v2's
  physical runs.
- **The partitions' ports and T4's calls, paging-ept, with root-vmx and hypercall-dispatch:** they become generic over
  the nested format after the chain, and the root's identity NPT is built against them
  ([the partition table over the format](svm-events-and-paging.md#the-partition-table-over-the-format)). T4's cache
  model follows (`hv-paging`'s EPT cache and trace, and `hv-partition`'s CPU invariants), over each backend's model
  of its processor, with an ASID's nested root as a translation's tag, once the NPT-walk and ASID models exist, and
  before the root runs under SVM
  ([T4's cache model over the backends](svm-events-and-paging.md#t4s-cache-model-over-the-backends)).
- **Firmware's TOP_MEM2 override, hwspec and paging-ept, with root-vmx:** hv-hwspec's SVM-only `svm::mtrr` (#1540),
  which leaves `memtype` as VMX code uses it (orchestrator, 2026-12-06), `hv-ept`'s verified MTRR map (#1543), and the
  root's NPT, which gives the map SYSCFG and TOP_MEM2 (root-vmx), give AMD's write-back default between 4 GiB and
  TOP_MEM2 its type, so the root's NPT refuses only what the model leaves undefined
  ([firmware's TOP_MEM2 override](svm-events-and-paging.md#nested-paging)). `svm::mtrr` assumes that firmware's MTRRs
  form no pair of a type and a routing that the APM reserves (Table 7-13), such as WB where the fixed ranges' RdMem
  and WrMem, TOP_MEM, TOP_MEM2, or the IORRs send accesses to memory-mapped I/O. The manual run on AMD hardware
  checks it.
- **The hypercall instruction, hypercall-dispatch (the ABI) and hvdrv-module:** AMD runs VMMCALL; VMCALL raises #UD.
  `hvdrv`, the root kernel's one caller of hv, uses VMMCALL where CPUID.0's vendor is AuthenticAMD or HygonGenuine,
  the test by which hv picks SVM, and the ABI says so, a clarification within v0. A child's hypercall page holds
  VMMCALL on AMD too, whether hv writes it (M7's fast path 0) or the child's VMM does, by the child's vendor, which
  is the host's.
- **AMD's leaves and MSRs in the policies, root-vmx (the root's) and world-switch (children's):** the CPUID policies
  follow Intel's leaves today, and the root's CPUID view passes AMD's 8000_0001h ECX and 8000_0008h EBX through. On
  AMD, the root's view and a child's also hide what v0 doesn't give guests: SVM (8000_0001h ECX bit 2, and leaf
  8000_000Ah), SKINIT (ECX bit 12, SMX's analog), MONITORX (ECX bit 29), INVLPGB and TLBSYNC (8000_0008h EBX bit
  3), RDPRU (EBX bit 4), memory encryption (leaves 8000_001Fh, 8000_0023h, and 8000_0025h), and the features that work
  only through MSRs that the root's policy denies, or EFER bits that hv refuses: instruction-based sampling and
  lightweight profiling (with their leaves 8000_001Bh and 8000_001Ch), the uncore counters, branch sampling and the
  LBR stack, IRPERF, PPIN, the prefetch control, CPUID faulting, MCOMMIT, interruptible WBINVD, and Upper Address
  Ignore, among others ([the root's policy](root-partition.md#cpuid-policy)). Leaf 8000_0020h reads as 0 too, and
  CET's bits, CET_SSS among them, go with CET, which v0 hides under
  SVM. A child's offer is an allowlist (hv-abi's `LEAF_*_OFFERED`) that already leaves all of these out, while the
  leaves that hv-abi's `feature_bits` doesn't cover, such as 8000_000Ah and 8000_001Fh, stay the VMM's, as cache and
  topology leaves do, though they describe features: a VMM that reports SVM or SEV there gives its child nothing it
  can use, since hv intercepts the SVM instructions and denies the MSRs. A child's view also hides XSAVES on Zen2,
  where AMD's erratum 1386 can make it lose the XMM registers, as Linux hides it from itself and KVM from its guests:
  the table that hv's glue records at boot clears it where any CPU's model has the erratum (hv-vp's
  `Enumerated::xsaves_broken`). The same table hides RDSEED on Zen 5 and on Zen 2's model 47h, as the root's view does,
  since it may report success there for a number that isn't random (hv-vp's `Enumerated::rdseed_broken`;
  [root partition](root-partition.md#cpuid-policy)). SVM can't intercept RDSEED, so a program that runs it without
  asking CPUID still gets what the CPU returns. It offers AMD's
  speculation controls (8000_0008h EBX's IBPB, IBRS, STIBP, SSBD, and PSFD, with their hints) and the CPU's immunity
  facts there (SSB_NO, BTC_NO, and IBPB_RET), which a Linux child must see before it uses IA32_SPEC_CTRL and
  IA32_PRED_CMD on AMD, wherever the CPU enumerates them, as leaf 7's are offered on Intel, but not VIRT_SSBD
  (approved provisionally by the orchestrator, 2026-12-05, and logged for the owner). A hidden bit doesn't stop an
  instruction, so the backend makes INVLPGB raise #UD in every guest, and TLBSYNC either raises #UD or, where it
  runs, finds nothing to wait for
  ([capabilities](svm-control-blocks.md#capabilities)).
  Every access to the MSR map's third range reaches hv's MSR policy, whose default denial raises #GP, so the root's
  policy gains a reviewed decision for each AMD MSR that Linux uses at boot (approved provisionally by the
  orchestrator, 2026-12-05), while VM_CR, VM_HSAVE_PA, and the MSRs that set up SMM and memory stay refused to
  writes. A child's accesses there go to its VMM, as for any MSR that its policy doesn't cover.
- **T3's statement under SVM, abstract-spec, with hwspec and acpi-root-view** (orchestrator, 2026-12-04,
  provisional): hv-spec's platform records the backend, and T3's confinement of the root gains AMD's conjuncts
  under SVM:
  - hv owns EFER.SVME, as it owns CR4.VMXE on VMX;
  - the SVM instructions and INVLPGB raise #UD for the root, and VMMCALL is its hypercall at CPL 0, with #UD above
    it, as VMCALL is on VMX;
  - the AMD MSRs that the root's writes never reach (sealed): VM_CR, VM_HSAVE_PA, the SVM lock key, SMM's base,
    address, mask, and control, the memory layout (SYSCFG, the top-of-memory registers, the I/O range registers,
    and the configuration-space base), the microcode loader, CPUID's four override registers, the TSC ratio, and SEV's;
  - the AMD MSR bits that the root never changes (pinned): HWCR's SMM locks, its MCA-status write enable, its #GP for
    ports 0CF8h to 0CFFh, which hv accesses itself, and its bits that change the TSC's rate or what CPUID reports; and
    the controls that the mitigations gate sets.

  hwspec checks the list against the APM, abstract-spec states it, and acpi-root-view describes the root's AMD
  policy and proves that it keeps the list, before the root runs under SVM.
- **The speculation mitigations, a gate, vp-regs, with smp-bringup for the trampoline's parts (landed, #2044):** no
  guest but hv's own test guests ran under SVM until they landed, neither the root nor a child. They cover:
  - hv's protection from indirect branches that a guest trained: Automatic IBRS (EFER.AIBRSE) where the CPU has it,
    IBRS in its AMD modes otherwise, also where AIBRSE doesn't read back set, as an outer hypervisor may drop it, or
    another measure that the mitigations' own design justifies;
  - the return-stack fill after #VMEXIT, after the trampoline's IBPB, which keeps the return address predictor where
    IBPB_RET is clear, and IBPB around VMRUN on both directions of each dispatch (the owner's rule). Under ERAPS, model
    11 credits the fill with no clear, so hv names a CPU with ERAPS but not IBPB_RET as a gap (`Gaps::ibpb_ret`).
    CLEAR_RAP would close the gap's partition part, on the first VMRUN after a partition change (§15.37.2). But model
    11 leaves ERAPS's VMCB controls out, so v0 names the gap instead, and adopts CLEAR_RAP if a CPU with ERAPS but
    without IBPB_RET turns up (the ERAPS item below);
  - SRSO;
  - speculative store bypass: SSBD through IA32_SPEC_CTRL, switched per VP. Where the CPU virtualizes SPEC_CTRL
    (GuestSpecCtrl, Fn8000_000A_EDX[20], Zen 2 and later), VMRUN loads a VP's value from its VMCB's SPEC_CTRL field
    (VMCB offset 6E0h, 2E0h in the state-save area) and #VMEXIT saves it there. Elsewhere the trampoline's manual
    switch moves it, and the field stays 0, since the APM leaves it undefined there. Every CPU that runs guests has
    the boot CPU's GuestSpecCtrl (hv-svm's `Caps::same`), so a VP's value has one home per boot. hv's value is in
    the host's copy, which the trampoline rewrites after every exit of every guest, even where it already holds
    IBRS: AMD's IBRS guards only against branches from before the write (APM Vol. 2 §3.2.9 and §15.37.1, a reading
    for the owner). Before VMRUN, the entry checks refuse a value in the field with bits outside the controls that
    the CPU enumerates, as the manual switch's check does;
  - TSA, the transient scheduler attacks: VERW, in its memory form, as the last instruction before every child's
    VMRUN on the CPUs that TSA affects;
  - LFENCE serialization, which every fence here relies on: DE_CFG's bit 1 makes LFENCE dispatch-serializing,
    unless the CPU says it always is; where the bit doesn't read back set, as an outer hypervisor may drop it, hv
    names the gap, and refuses to start, as where microcode is missing (below);
  - the leaks of particular families, with the measures that Linux takes: Zenbleed (Zen2, a DE_CFG bit), the stale
    quotient of a division (Zen1, a harmless division before every child's VMRUN), the spectral chicken (Zen2),
    FPDSS (Zen1), and Zen2's op-cache isolation;
  - the AMD floor: a CPU below Zen 2 runs no children (the choices, above).

  The controls that these set at each CPU's start stay set: the root's MSR policy pins them (T3's statement,
  above). Since the root can't write those registers, hv also applies, as each CPU starts, the correctness
  workarounds that Linux applies in them: Zen4's shared-BTB fix (BP_CFG's SHARED_BTB_FIX, AMD's erratum 1485). Under
  a hypervisor, hv leaves the bits that Linux leaves there, Zenbleed's, the spectral chicken, Zen2's op-cache
  isolation, and Zen4's fix, to the outer hypervisor, and says so in its log.

  Some measures need microcode: IBPB itself, IBPB's dropping of the predicted branch types against SRSO, and the fix
  that makes VERW clear what TSA reads. On a CPU that's known to lack one, hv refuses to start, naming the CPU, the
  vulnerability, and what's missing, and so it does on a CPU with neither IBRS nor Automatic IBRS (owner decision,
  2026-12-22). It warns instead where the CPU doesn't say, as for TSA on family 19h, on a CPU below the floor, and,
  for test setups, where `hv.toml` sets `unsafe_missing_microcode`
  ([speculation mitigations](partitions-and-world-switch.md#speculation-mitigations)).

  As on VMX, the parts that run at each exit protect hv from children, and indirect-branch protection and the
  IA32_SPEC_CTRL switch cover every guest, so the gate holds the root too. The world switch's page lists the
  measures CPU by CPU ([speculation mitigations](partitions-and-world-switch.md#speculation-mitigations)).
  hv-vp's verified choice reads AMD's enumeration (CPUID 8000_0008h's EBX: IBPB, IBRS, STIBP, SSBD, and PSFD, and
  8000_0021h's EAX and ECX) beside Intel's, and hv's IA32_SPEC_CTRL value holds IBRS wherever every CPU can hold
  it. The SVM glue hands each CPU's mitigations, that value among them, to hv-svm's trampoline before the CPU's first
  guest entry (`mitigation::apply_svm`). The mitigations run before STGI, so no NMI can arrive first, and every path
  out of a conditional one reaches an LFENCE before hv's first return. TCG never speculates, so its runs can't show
  what the measures keep out. xtask has TCG's CPUID list IBRS, IBPB, and a serializing LFENCE, though, so CI's runs go
  through the trampoline's IA32_SPEC_CTRL write and its IBPB, both of which TCG drops. WHPX's nested CPU lists none of
  their features (#1972) and doesn't keep IA32_SPEC_CTRL's value ([scenarios and CI](#scenarios-and-ci)). So
  bare-metal runs check the measures, and WHPX's runs check only the trampoline's sequences that svm-guest turns on and
  hv's warnings for what's missing. What the measures rely on from the hardware is hwspec's
  [model 11](#hardware-models), one PR per measure: IBRS, Automatic IBRS, IBPB with the return address predictor,
  branch type confusion, SRSO, TSA's VERW, and LFENCE.
  That no indirect branch runs between #VMEXIT and the trampoline's SPEC_CTRL write is the trampoline's own
  property, not the hardware's, and `hv_intrinsics::hardware::svm_enter`'s TRUSTED row states it. On the CPUs that
  branch type confusion affects, Zen 2 among them, a child's training may still redirect the trampoline's steps
  between #VMEXIT and its IBPB, none of them a return or an indirect branch (the same row). AMD's paper bounds each
  such redirect's speculation by the early redirect, a bound that no model states, so the gate names those steps as
  a residual and logs it on each such CPU (vp-regs). On a Zen 2 on bare metal, where hv sets DE_CFG2's suppression
  of predictions on non-branches, the residual narrows to the trampoline's direct branches.
  On a CPU with ERAPS that SRSO affects and that runs children, where hv takes IBPB after a child's exits against SRSO,
  since the CPU lacks BpSpecReduce or the control doesn't read back set, a child's training may make the CPU push a
  return address at the IBPB's own write. Model 11 credits neither that IBPB's clear of the return address predictor
  nor the fill with dropping it, so the gate names that step as SRSO's residual and logs it on each such CPU too
  (`Enumerated::srso_window`, vp-regs). The residual stays within a partition: the push is in host mode, which ERAPS
  keeps from the next guest's returns (`lemma_change_srso`).

  The gate's proofs are hv-vp's, against model 11 (`mitigation::proofs`; #1878, #1879, #1890, and #1910), over a
  guest's run on a CPU with the mitigations that hv picks there, and hv's steps after it:
  - no guest's branch training steers hv's indirect branches after the trampoline (`lemma_branch_target`);
  - a child's training mistargets none of hv's steps after the trampoline's IBPB (`lemma_btc`), and makes none of hv's
    returns return where the child's CALLs pushed (`lemma_return`) or where its training made the CPU push
    (`lemma_srso`);
  - the VERW right before a child's VMRUN keeps TSA's data from the child (`lemma_tsa`);
  - the trampoline's LFENCE keeps hv's steps from running ahead of its mitigations (`lemma_lfence`);
  - DispatchVp's IBPB carries the claims on indirect branches and branch type confusion across a partition change,
    from any guest's run to the next guest's (`lemma_change_steer`, `lemma_change_btc`). After a child's run, it
    carries those on returns and SRSO too, with the trampoline's fill, or, where the CPU has ERAPS, with IBPB_RET's
    clear and ERAPS's split of host and guest mode (`lemma_change_return`, `lemma_change_srso`). After the root's run,
    which has no fill, only IBPB_RET drops the root's pushes, since children trust the root;
  - each claim's premise about what the CPU has holds unless hv names the gap (`lemma_gaps`), so wherever hv starts
    without `unsafe_missing_microcode`, all of them hold on every CPU above the floor that can take hv's
    IA32_SPEC_CTRL, which is every one that runs guests, but for TSA's on family 19h, which never says whether it has
    the fix (`lemma_started`).

  With them, the `svm-root` switch built without test-root (#2044), and since #2143 every build picks SVM on AMD's and
  Hygon's processors.
- **ERAPS without IBPB_RET, vp-regs, with hwspec:** no such CPU is known: AMD's IBPB clears the return address
  predictor from Zen 4 on, which enumerates IBPB_RET, and ERAPS came with Zen 5. If one turns up, outside a nested host
  that hides the bit, the gate closes `Gaps::ibpb_ret` in two parts. Between partitions, VMRUN's CLEAR_RAP on the first
  entry after a partition change, once model 11 states ERAPS's VMCB controls (§15.37.2). In hv, against SRSO's pushes
  before the IBPB after exits, ERAPS's clear of the predictor on MOV CR3, once a model credits it (§3.2.9).
- **AMD-Vi's completion data, vtd-iommu** (orchestrator, 2026-12-06, provisional, for the owner): each request's
  COMPLETION_WAIT stores fresh data below 2^32, so the store word's upper half stays 0, and hv's read needs each
  4-byte half seen whole, as VT-d's status words do. The data runs out after 2^32 - 2 requests, so the numbering
  restarts there (#1783): once it is used up, every COMPLETION_WAIT handed to the IOMMU has finished, and so has
  stored, so hv zeroes the word as it hands the IOMMU the next request, whose data is 1 again, and the queue's proof
  counts freshness from that request on ([boot](boot.md#amd-vi-first)). An IOMMU's command buffer then takes requests
  without limit.

Within the backend:
- **Child RAM's memory type on NPT (settled by the APM's tables, #2139):** on a CPU without self-snoop, VMX sets
  EPT's ignore-PAT for child RAM, since a child's uncached or write-combining alias of the VMM's write-back mapping
  wouldn't stay coherent there. NPT can't ignore a guest's PAT, and doesn't need to. Every leaf that hv's NPT makes
  for a child's RAM is write-back, and over memory that firmware's MTRRs make cacheable, APM Vol. 2's tables make the
  child's UC and UC- accesses CD (Table 15-20) and its WC accesses WC+ (Tables 15-19 and 15-20). Both are uncacheable
  types that probe the caches of every processor, the issuing one's included: a CD access writes back a modified line
  and invalidates it before it reaches memory (§7.4), and WC+ accesses observe cacheable writes (§7.4, §15.25.9). The
  child's WT, WP, and WB accesses are cacheable, which the caches' coherency protocol keeps coherent (§7.3), or CD
  where the child's type conflicts with the MTRRs' as it would on bare metal. Over memory that firmware's MTRRs make
  UC or WC, no access is cacheable, the VMM's and hv's included, and VMRUN and #VMEXIT drain the write-combining
  buffers (§15.25.9). So a child's PAT applies on every processor under SVM, and no shadow of it is needed.
  hv-hwspec's `svm::memtype` models the two tables, which match APM Vol. 2 rev. 3.44 cell by cell, and its
  `proofs::lemma_wb_host_probes` proves the property over them, with hv-paging's `npt::proofs::lemma_host_type` for
  the leaves' write-back host type. Like the model, the property leaves CR0.CD out: a child that sets its own CR0.CD
  makes its accesses to cacheable memory CD (§7.4), but §7.6.2 leaves the L2 and L3 caches' behavior then to the
  model, as for the root's fetch below. A bare-metal AMD run's timing of a child's UC accesses against its WB ones
  (#2073, item 3) stays the hardware confirmation.
- **hv's own CR0.CD (settled by the APM, #2141):** under SVM, hv's CR0.CD stays clear whatever the root writes. VMX's
  transitions leave CR0.CD as it is, so there hv's run loop gives the CPU's own CR0 the root's CD after each of the
  root's CR0 accesses that exit (`root::cache_disable`); SVM's backend skips that copy
  (`RootBackend::COPIES_CACHE_DISABLE`). VMRUN saves hv's CR0 and loads the root's from the VMCB, and #VMEXIT
  restores hv's (§15.5.1, §15.6). Under nested paging, the guest's MOV to CR0 changes the guest's copy only, and the
  VMM's registers "continue to control the second level translations" (§15.25.2), but hv's CR0.CD still reaches the
  root's accesses: §15.25.9 (§15.25.8 in rev. 3.44) lists gCR0.CD and hCR0.CD among the registers that combine into
  a guest access's memory type, and "either gCR0.CD or hCR0.CD can disable caching". So the root's own CR0.CD
  already disables caching for its accesses when it asks, and a copy would only leave both the root and hv uncached
  until the root's next CR0 access that exits, including after the root cleared its CD with a write that hv-svm
  completes without that exit. root-smoke's APs set CR0.CD in the CR0 write that enters protected mode, which exits,
  and hv logs at each AP's INIT that its CPU runs with CR0.CD set under VMX and clear under SVM (`svm-root-smoke`).
- **The root's fetch across the caches:** the root's fetch port reads the root's RAM through hv's write-back direct
  map under every leaf type but write-combining, uncacheable included, the type of every leaf while the root's MTRRs
  are off ([nested paging](svm-events-and-paging.md#nested-paging)). Where it reads bytes older than the root's last
  write, hv completes an older instruction, whose effects stay within the root's own state, as when the root
  rewrites an instruction between its exit and the fetch. v0 accepts the two cases where it may:
  - under an uncacheable leaf, a page that the root itself maps write-combining stays write-combining, which doesn't
    probe the caches;
  - while the root runs with CR0.CD set, the APM leaves the behavior of the L2 and L3 caches model-dependent
    (§7.6.2), whatever made an access CD; hv's own CR0.CD stays clear (above). Linux has CR0.CD set throughout
    its MTRRs' programming, from before it turns them off until after it turns them back on, and an AP has it from
    INIT until its start-up code clears it.
    The write-back-only port read in those windows too, except while the MTRRs were off, when it refused the fetch
    and hv reset.
- **The manual TLB check:** WHPX's nested SVM puts a hypervisor between hv and the CPU's TLB, so only a bare-metal
  AMD run checks it fully.
- **Performance:** the decoder's fetch at every completed exit, and the intercepted CR accesses for owned bits, are
  v0's costs. Using next-RIP and decode assists where a CPU has them would be a later decision.
- **Native INIT:** under SVM it fail-stops hv through #SX, where VMX drops it
  ([entry and exit](svm-control-blocks.md#entry-and-exit)). In v0 only the root can raise one (port 92h, CF9's soft
  reset, the keyboard controller, or an INIT-mode MSI before AMD-Vi's interrupt remapping), since no device is a
  child's, and the root is trusted for availability, so the cost is a panic screen instead of a clean reset, never
  isolation. For VMX's parity, hv's #SX handler could instead log an INIT (error code 1) without the log's lock, as
  the NMI handler does, and return: the trampoline then returns the INIT exit, which the backend drops. hv reads
  R_INIT back as it enables SVM: on bare metal (CPUID Fn0000_0001_ECX[31] clear), a CPU where the bit doesn't stick
  can't run guests, and under a hypervisor, which may not model it, hv warns and runs (orchestrator, 2026-12-06). TCG
  ignores writes to VM_CR, so it warns there and can't check the redirection. Under WHPX the bit reads back set, even
  with VM_CR.LOCK set, but no run sends hv an INIT there, so bare-metal runs check the redirection.
- **A20 masking:** each CPU sets VM_CR.DIS_A20M where it takes the bit
  ([entry and exit](svm-control-blocks.md#entry-and-exit)), and hv warns where one doesn't. Whether a processor that
  hv runs on still masks is open. AMD's references for Zen 2 and later call the bit reserved, though the APM has
  SKINIT set it (§15.27.6), so probably nothing is left to disable there. But the chipset parts still name sources of
  the signal: port 92h's `a20enb` on Zen 4 and Zen 5, and `usb_a20_en`, in the power-management registers, on Zen 4
  to Zen 6. If a processor masks and doesn't take the bit, hv has to keep the root from all of these, and from the
  keyboard controller's line where one drives the signal too, as part of [AMD's lock model](boot.md#open-points).
  QEMU's TCG masks and doesn't take the bit, so a malicious root could reach hv's memory there. Under KVM and WHPX,
  QEMU's switch doesn't reach the processor.

Related: [capabilities, control blocks, and exits](svm-control-blocks.md),
[instruction lengths, events, and nested paging](svm-events-and-paging.md),
[virtualization interface](virtualization-interface.md),
[partitions and the world switch](partitions-and-world-switch.md), [memory](memory.md),
[exits and interrupts](exits-and-interrupts.md), [verification](verification.md), [build and test](build-and-test.md).
