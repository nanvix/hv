# The SVM backend: capabilities, control blocks, and exits

Part of [the SVM backend (M8)](svm-backend.md): how the backend gives the virtualization interface's capabilities,
control blocks, entry, and exits on SVM, without the optional assists. Plan: §9.4 `svm-backend`.

## Capabilities

The backend reports what the interface's capabilities ask, from CPUID and the VMCB's intercept vectors:
- **Intercepts:** SVM forces no exit but VMRUN's own intercept, which every VMCB needs. The backend also forces
  machine-check exits ([entry and exit](#entry-and-exit)) and the intercepts of the other SVM instructions (VMLOAD,
  VMSAVE, CLGI, STGI, SKINIT, INVLPGA, and VMMCALL): every guest runs with EFER.SVME set, so an SVM instruction that
  a guest could run would act on the host's state, VMLOAD and VMSAVE through system-physical addresses. Every
  intercept that hv uses exists on every SVM CPU, so the intercepts that a child can't turn off map one to one.
  Beyond the interface's intercepts, every VMCB also intercepts RDPRU, which reads APERF and MPERF at any CPL, past
  the MSR policy, and which hv hides, as it hides MONITORX.

  A child's VMCB also intercepts SMIs, as KVM and Xen do, so SMM runs in hv's context once STGI lets the SMI in, rather
  than in guest mode, where the firmware's handler would find the child's RIP and CR3, and might take the child's
  addresses for the machine's. The root's VMCB doesn't (#3123), since most of the root's port I/O runs natively, and an
  SMI that one of the guest's own I/O instructions raised mustn't be intercepted. One from outside the processor stays
  pending after the exit, and "the effect of executing STGI in the hypervisor is undefined" then (§15.22.3). One that the
  processor raises itself, for a port that the firmware traps, is gone (Table 15-14). A child's port I/O all exits
  (hv-vp's `lemma_ports_exit`), so its SMIs come from elsewhere, such as from the root's I/O on another CPU. In the
  root's context, a handler finds what it would find on bare metal, since the root's addresses are the machine's. VMX's
  default treatment has no such exit for any guest. The processor ignores the intercept where firmware has set
  HWCR.SMMLOCK (§15.13.3), as it usually does, so there a child's SMIs run in guest mode too, as under any hypervisor on
  such a platform.

  The manual leaves one case open: an INS of the root's whose store faults in hv's tables. It doesn't say whether the
  processor has read the port by then. If it has, and the read raised an SMI, that SMI waits for STGI after the exit,
  and hv can't prevent it.

  INVLPGB raises #UD in every guest, so that a guest's broadcast invalidation never reaches other CPUs' ASIDs. The
  VMCB's enable bit, which leaves INVLPGB and TLBSYNC disabled, works only on CPUs that can disable them for a guest
  (TlbiCtl), so on every CPU that has INVLPGB, every VMCB also intercepts it, which takes priority over the disabled
  bit's #UD, and hv injects the #UD. TLBSYNC raises #UD where the CPU can disable it, and elsewhere runs and completes
  at once, since no guest's INVLPGB is ever outstanding.

  The backend offers every exception's intercept but #TS's. A #TS exit leaves its error code undefined, and its
  saved RIP may be the faulting instruction's or the new task's first (§15.12.11), so #TS isn't among the
  intercepts that a block can ask for. A #DF exit leaves its error code undefined too (§15.12.9), and its saved RIP
  as well, which the run path's records of the guest's events read. So an intercepted #DF, whether the block or a
  step intercepts it, puts back the state from before the entry and is reported as unsupported, a v0 deviation.
  Where the block intercepts #DF, VMX reports it as an exception exit; where only a step does, VMX, which needs no
  step, leaves its delivery to the processor. Under SVM, the guest's own #DF handler doesn't run: an unsupported exit
  of the root resets the platform, and one of a child's shuts its VP down, which its VMM learns as an unrecoverable
  exception, as after a triple fault.

  The intercepts of vectors 2 and 9 aren't implemented, and setting their bits has an undefined effect (§15.12.3,
  §15.12.10). So the VMCB's bits for them stay clear, whatever a block or a step asks for. Nothing is lost: an NMI
  exits by its own intercept, and processors no longer raise vector 9, the coprocessor segment overrun (§8.2.10).
- **Bounded runs:** SVM has no preemption timer, so runs are bounded by external-interrupt exits, the interface's
  fallback. A block with that intercept, a child's, runs with virtual interrupt masking (V_INTR_MASKING), and hv
  enters it with interrupts enabled under GIF=0, so neither the guest's IF nor its CR8 can hold off the interrupt
  that ends its run; its CR8 is a virtual TPR. The root takes interrupts natively, as on VMX, so its blocks run
  without virtual masking, and the root's IF and CR8 stay the processor's.
- **Halted state:** none. VMRUN can't enter a halted guest, so a halted root VP re-enters active past its HLT, as
  under nested VMX, and a child's HLT always exits.
- **Native instructions:** SVM runs RDTSCP and INVPCID natively unless intercepted, the reverse of VMX's enables,
  so the backend reports them as native where the CPU has them. XSAVES and XRSTORS have no intercept, so they're
  native wherever the CPU has them. IA32_XSS bounds them to a child's own state, as on VMX, but the VMCB doesn't
  hold it, so hv switches it in software. AMD has no user-wait instructions, and its MONITORX and MWAITX share
  MONITOR's and MWAIT's intercepts and stay hidden.
- **CET:** the VMCB holds S_CET, SSP, and ISST_ADDR, but the APM's VMRUN and #VMEXIT don't say what becomes of
  them or of the host's. So in v0, until a model of CET under SVM exists, the backend hides CET from every guest,
  the root included (CPUID 7.0's ECX bit 7 and EDX bit 20, and IA32_XSS's CET bits), and hv owns CR4.CET.

## Control blocks

The view is the interface's: registers, activity, blocking, the planned injection, windows, intercepts, the filter,
CR0 and CR4 ownership, the TSC offset, the nested root, the VP tag, the VP's IA32_SPEC_CTRL (`Guest::spec_ctrl`),
which the VMCB holds only where the processor virtualizes the MSR ([below](#entry-and-exit)), and, on this backend
alone, the SYSCALL MSRs and KernelGsBase (`Guest::syscall`), since the VMCB holds them. The backend keeps a typed
shadow of the VMCB, checked as a whole before each entry, as the VMX backend keeps one of the VMCS. Other parts of
the view, too, need more than a VMCB field:
- **Registers that VMRUN doesn't load:** the general registers other than RAX and RSP, which the trampoline swaps;
  the state that VMLOAD and VMSAVE move (FS, GS, TR, and LDTR with their hidden parts, KernelGsBase, STAR, LSTAR,
  CSTAR, SFMASK, and the SYSENTER MSRs), which the backend moves around each VMRUN; and DR0 to DR3, XCR0, IA32_XSS,
  and the other MSRs that no VMRUN switches, which are switched in software, as on VMX
  ([T6](svm-backend.md#open-points)). The run itself switches DR0 to DR3 for every block, the root's and a child's
  (`Block::run`): it writes the block's where the processor holds another value, and reads them back after the
  #VMEXIT, which leaves DR7 with every breakpoint disabled while hv runs. A guest's DR7.GD survives the #VMEXIT, so
  the first of those reads raises a general-detect #DB before it runs, which hv's exception handler resumes
  ([open points](svm-backend.md#open-points)).
- **Segments and the CPL:** the VMCB packs a segment's attributes into 12 bits and keeps the CPL in a field of its
  own, and the processor observes only some attribute bits of each segment register (APM Vol. 2 §15.5.1). The view
  uses VMX's layout, where SS's DPL is the CPL:
  - The view's SS.DPL is the VMCB's CPL field, both ways, as in KVM. VMRUN forces the CPL to 0 in real mode and to 3
    in virtual-8086 mode, the DPLs that VMX's checks require there, so the entry checks refuse any other SS.DPL
    there, as VMX's do.
  - VMX's reserved attribute bits 11:8 have no VMCB bit, so the backend keeps them in software, and the entry checks
    refuse nonzero ones, as VMX's do.
  - #VMEXIT and VMSAVE leave the bits that the processor doesn't observe undefined, so after each exit the backend
    fills those bits, and only those, in one form, which VMX's checks accept: S and A set in usable code and data
    segments, CS non-conforming at the CPL, TR busy, DPL and D/B clear in TR and LDTR, AVL clear everywhere and L
    outside CS, G set where the limit exceeds FFFFFh, as in KVM, and in a null segment all but P clear, with SS's DPL
    still the CPL; in virtual-8086 mode, CS, SS, DS, ES, FS, and GS take 0xF3's bits instead. The observed bits stay
    as the processor wrote them, which is what VMRUN loads again. The view then reads the same whichever unobserved
    bits the processor wrote.
  - The entry checks refuse a view whose unobserved bits aren't already in that form, so that an accepted state
    reads back as written. That's stricter than VMX's checks for a conforming CS, a data-type CS in unrestricted
    real mode, AVL set, L set outside CS, D/B or a DPL in TR or LDTR, bits other than P in a null segment, and G set
    over a limit of at most FFFFFh, where both encodings exist; in virtual-8086 mode it's laxer, since only the
    unobserved bits must be 0xF3's. Only a VMM's SetVpRegisters can write such states: the processor doesn't observe
    those bits, and a guest's own segment loads take the form at its next exit.
  - Every usable segment's limit is one that a descriptor can express, at most FFFFFh or with bits 11:0 set, so the
    normalization always finds VMX's G: the guest's own segment loads give only such limits, and the entry checks
    refuse the others, as VMX's do.
- **Registers narrower than the view's:** the processor holds bits 31:0 of SYSENTER_ESP and SYSENTER_EIP, bits 15:0
  of SYSENTER_CS, and bits 31:0 of ES's, CS's, SS's, and DS's bases (§6.1.1, Table B-2). The backend keeps the
  SYSENTER MSRs' other bits in software, so that what a VMM writes reads back, and the entry checks refuse nonzero
  ones, as they refuse those bases' upper halves. Guests reach the SYSENTER MSRs natively, and the processor keeps
  only the bits that it holds of their writes, so a nonzero software half would go stale. VMRUN and VMLOAD load the
  other bases as written only when they're canonical, so the entry checks also refuse a non-canonical base for FS,
  GS, TR, LDTR, GDTR, and IDTR. #VMEXIT and VMSAVE give back only the bits that the processor holds, even of an
  unusable segment, so both refusals apply whether a segment is usable or not, where VMX's checks skip ES's, SS's,
  DS's, and LDTR's when they're unusable.
- **RFLAGS' fixed bits:** bit 1 reads as 1, and bits 3, 5, 15, and 63:22 read as 0 (Figure 3-8). VMRUN runs a view
  that gives them other values, and #VMEXIT saves them in their fixed forms, which hv-hwspec's model leaves
  unspecified (`svm::state::rflags_held`). The entry checks refuse those other forms, as VMX's do, so a VMM sees one
  acceptance of these bits on both backends. After each exit, the backend gives the fixed bits the values that they
  read as, which is verified (`run::spec::settled`), so no run gives back a form that the next entry refuses. The
  root's RFLAGS only ever has those forms: INIT gives it 2, and neither the guest's writes nor hv's completions change
  a fixed bit. The other fixed bits need nothing of the kind: CR0.ET, CR0's reserved bits, and DR7's low fixed bits
  are treated alike on both backends, and VMRUN refuses DR6's and DR7's bits 63:32 too (§15.5.1). RFLAGS.VM is
  refused alike as well: VMX's checks refuse it in IA-32e mode or with CR0.PE clear, where it doesn't select
  virtual-8086 mode, and VMRUN's (§15.5.1) don't, so the entry checks refuse it there themselves (`entry::spec::vm_ok`).
  The model holds VM as the processor saves it, but doesn't say that the processor never saves it there, so after
  each exit the backend clears it outside protected mode and in long mode, which ignore it, and no run gives back a VM
  that the next entry refuses either.
- **CR0 and CR4 ownership:** SVM has no read shadows or guest/host masks, so the backend picks intercepts per block:
  - **Writes:** a block that owns CR0 bits has the selective CR0 write intercept, which exits when MOV to CR0
    changes a bit other than TS or MP, and on every LMSW (Table 15-7). It has the full CR0 write intercept, which
    also catches CLTS, if it owns TS or MP, or while an owned bit's shadow differs from the VMCB's CR0. A block that
    owns CR4 bits has the CR4 write intercept, since CR4 has no selective one.
  - **Reads:** the CR0 read intercept, which also catches SMSW, and the CR4 read intercept are on only while an owned
    bit's shadow differs from the VMCB's register, as KVM does; otherwise the register holds what a read returns. For a
    child, a read of CR4 so exits only while the child's own MCE is clear, since hv keeps the VMCB's set.
  - The backend completes, itself, exactly the accesses that VMX would run natively: reads, which return the
    shadow's bits where hv owns them, and writes that leave every owned bit as its shadow has it, which are the
    writes that the interface says don't exit (`Owned::write_exits`, `lmsw_exits`, and `clts_exits`). It reports
    every other write as the interface's CR-access exit, which hv's handlers take as on VMX. So it meets
    `Processor::enter`'s promise (`Guest::cr_exit_ok`): an access to CR0 or CR4 exits only where
    `Guest::cr_access_exits` holds, with a MOV's operand the register's low 32 bits outside 64-bit mode, and never a
    read. An access to CR0 that reports a CPL other than 0, or virtual-8086 mode, where the processor faults before
    the intercept (Table 15-7), it refuses (`Guest::cpl0`). This costs exits that VMX avoids, only for the registers
    where hv owns bits.
  - A completed write does what the processor would have, by hv-hwspec's model of control-register writes
    ([models](svm-backend.md#hardware-models), item 10), evaluated on the VMCB's state with the guest's operand. The
    processor checks a write's faults there before the intercept (Table 15-7), so the backend raises no #GP itself:
    hv owns every CR4 bit that it hides from a guest, as VMX also needs, so a write that sets one exits to hv's
    handlers, which raise #GP. A child's write that changes MCE goes to them too: they complete it, or raise #GP
    where an Intel processor would. A write that the model says faults, which the processor should have stopped, or
    whose outcome the APM leaves open, a change of LA57 in IA-32e mode, is refused as unsupported. CR0 takes ET, and
    EFER.LMA follows PG under LME. A write that must flush the TLB gives the VP a fresh ASID, as every such change of
    its registers does ([tags](svm-events-and-paging.md#tags-and-invalidation)); LMSW and CLTS never need one. Under
    SVM, legacy PAE paging's PDPT entries are checked as the processor translates, so a completed write reads none.
- **EFER.SVME:** VMRUN refuses a guest whose EFER doesn't set it, so the backend sets it in the VMCB and intercepts
  the guest's EFER accesses, which see the guest's own bit, as CR4.VMXE is hv's on VMX. The interface's view holds
  the guest's own EFER: the block keeps the guest's SVME beside the VMCB, so that what a VMM writes reads back, and
  the entry checks refuse a view that sets it, since SVM is hidden from every guest. A guest's write that sets SVME,
  or the EFER bit of another feature that its CPUID view hides, raises #GP, as on a processor without the feature.
- **Activity:** the VMCB has no activity state, so every entry starts the guest active. A guest that halts
  natively, as the root does, resumes past its HLT after the exit that woke it.
- **Pending debug exceptions:** the VMCB has no field for them either, so the block keeps them beside it
  (`Reg::PendingDebug`), and the backend delivers a pending #DB itself, before any event that it holds back
  ([events](svm-events-and-paging.md#events-without-virtual-nmis)). The entry checks refuse a #DB that is pending in an
  interrupt shadow: when it comes depends on whether MOV SS or STI made the shadow, which the view's one bit doesn't
  say. Where the block intercepts #DB, the backend reports a pending #DB as its #DB exit, without an entry, as VMX's
  entry exits on it. A #DB that the processor holds after MOV SS is a residual there too: an exit that cuts short the
  next software interrupt's delivery loses it.
- **The intercept filter:** the MSR permission map (two bits per MSR, over three ranges) and the I/O permission map,
  which a partition's blocks share, as VMX's bitmaps are shared. The map's third range, C001_0000h to C001_1FFFh,
  holds AMD's system MSRs, VM_CR and VM_HSAVE_PA among them. VMX's bitmaps don't cover it, so every access there
  exits on VMX, and the backend keeps it that way: it leaves the range out of what a policy decides and intercepts
  all of it. It also intercepts IA32_EFER whatever the policy says, and completes, itself, an EFER access that the
  policy lets run natively, against the VMCB's EFER, with SVME kept set there. It intercepts IA32_DEBUGCTL's writes
  the same way, since the trampoline switches that MSR and takes back only the clear of BTF that a #DB makes, and
  completes a write that the policy lets run natively: it takes BTF alone, raises #GP for a value with another bit,
  which no block holds, and reports an unsupported exit, after putting back the state from before the entry, for one
  that would give a child's VP a bit, as VMX's check of a child's exit does. Every filter's map also intercepts the
  x2APIC ICR's writes, so that no guest sends an IPI but through hv (T5). There the policy decides, so hv fills maps
  only from policies that have them exit, as `Filter::new` requires.

Load and clear have no hardware step: a VMCB holds no state on a CPU between runs, since the clean bits stay 0, so
VP migration needs nothing beyond the interface's rules. A VMCB enables nothing beyond nested paging: no LBR or
VMLOAD and VMSAVE virtualization, virtual GIF, vNMI, AVIC, or clean bits, TLB_CONTROL is 0 or 1, and the bytes that
hv doesn't name stay 0, which the model of VMRUN's checks assumes. The APM names EXITINTDATA and EVENTINJDATA
(170h to 17Fh) without saying what writes them, so the backend clears them again after each exit.

## Entry and exit

Global interrupts (GIF) make the entry atomic without VMX's restartable window. While GIF is 0, NMIs, INTR, INIT,
and SMIs wait (APM Vol. 2, Table 15-10). VMRUN sets GIF on entering the guest, and #VMEXIT clears it.

```mermaid
sequenceDiagram
    participant H as hv on CPU c
    participant G as Guest
    H->>H: CLGI: kicks and interrupts now wait
    H->>H: gate check: work for c?
    alt work waits
        H->>H: STGI, and return "gated": nothing ran, the injection comes back
    else none
        H->>H: VMLOAD the guest's state, load what VMRUN doesn't
        H->>H: enable interrupts: GIF still holds them
        H->>G: VMRUN (GIF = 1 in the guest)
        G-->>H: #VMEXIT (GIF = 0)
        H->>H: VMSAVE the guest's state, VMLOAD hv's own, disable interrupts
        H->>H: the speculation mitigations (a gate), before any interrupt can arrive
        H->>H: STGI: a kick that waited reaches hv's NMI handler
    end
```

- The speculation mitigations run after #VMEXIT and before STGI. They were a gate on what runs under SVM until hv-vp's
  proofs of them landed ([open points](svm-backend.md#open-points)).
- IA32_SPEC_CTRL: on a CPU that virtualizes it (GuestSpecCtrl), VMRUN loads the guest's value from the VMCB's
  SPEC_CTRL field (VMCB offset 6E0h, 2E0h in the state-save area) and #VMEXIT saves it back, while WRMSRs outside
  the guest reach only the host's copy. The run path keeps the VP's value there, and the trampoline gets hv's value
  as the guest's, so it skips its WRMSR before VMRUN and still writes hv's value after the exit, which arms IBRS
  anew. Elsewhere, and under TCG, the VP's value stays in the backend's own state, the trampoline switches the MSR
  by WRMSR, and the field stays 0. After each exit that defines the save area, the backend takes the VP's value back
  from its home and checks it against the block's bits (`Block::conclude_switch`): a value with another bit puts
  back the state from before the entry and reports an unsupported exit. Either way, `Block::run` proves that each
  VMRUN's guest finds the VP's value and that hv gets back the one that it leaves, given what docs/TRUSTED.md says
  of the trampoline and of what `Block::run_raw`'s VMRUN leaves (`Block::after_vmrun`).
- IA32_DEBUGCTL: VMRUN loads it only under LBR virtualization, which hv leaves off, so the trampoline loads the VP's
  value after the DIV0 clear (`Block::prepare_switch`), and right after it saves the guest's registers it reads the
  guest's value back and loads hv's, 0. hv's value is 0 from SVM's enabling on (`cpu::enable` clears it), so a VP
  whose value is 0 runs without the switch. Of hv's branches, only VERW's skip runs with the VP's value before VMRUN,
  and none is taken after #VMEXIT, and the entry checks refuse every bit but BTF, since no block virtualizes the LBR
  records. Every block's filter intercepts the guest's writes to the MSR whatever the policy says
  ([control blocks](#control-blocks)), so in a run only the guest's #DBs change it: a delivered #DB, an injected one
  included (APM Vol. 2 §15.20), clears BTF (§13.1.6.2). §15.12.2 is silent on the MSR for a #DB that hv intercepts,
  but none runs with BTF loaded: the root intercepts #DB only while hv's own single step is armed, which loads BTF
  clear and so switches nothing, and a child's value is 0. The backend takes that clear from the read-back, as VMX
  takes the MSR from its exit, and no other bit, so the VP's value gains none (`Block::conclude_switch`): the guest,
  and the single step that hv owes after an instruction that it completes under RFLAGS.TF, find BTF as the processor
  left it. A single step that hv arms runs its instruction with BTF clear, which needs no switch, since the VP's
  value sets no other bit, so the VP's own BTF stays in the block: the runner carries the switch's flag that it set
  across the run (`Runner::enter_once`), so the exit takes nothing back. WHPX and TCG accept BTF but don't keep it,
  so only bare-metal AMD shows a guest's branch single step and its clear.
- Between the VMLOAD of the guest's state and the VMLOAD of hv's, FS, GS, TR, LDTR, and the system-call MSRs are the
  guest's. The trampoline uses none of them and can't fault there, and GIF=0 keeps hv's NMI entry, which finds its
  CPU's data through GS, out of that window.
- Outside the trampoline GIF is 1, and an INIT would reset the CPU under hv: one that reaches hv, which no VMCB
  intercepts, and one that reaches a guest too, since the VMCB's INIT intercept leaves it pending after the #VMEXIT,
  until the trampoline's STGI (APM Vol. 2 §15.13.4, §15.21.8). Each CPU sets VM_CR.R_INIT as it enables SVM, before
  it can run a guest, which turns every such INIT into a security exception (#SX, vector 30, error code 1; §15.28,
  §15.30.1) when GIF is 1. hv treats #SX as fatal, as it does every exception but its recoverable #GPs, so an INIT
  at a CPU that runs hv stops hv.
- Before it enables SVM, each CPU also sets VM_CR.DIS_A20M, which disables A20 masking (§15.30.1). With masking on,
  bit 20 of a physical address is cleared, but not of a guest-physical one (§15.25.12), so the root could reach the
  frame 1 MiB below each frame of its own that has the bit set, hv's frames among those. QEMU's TCG does so in every
  mode. The APM defines masking for real mode alone, and warns of "address translation errors" in the others
  (§1.2.4), but it also lists the signal among what invalidates the whole TLB (§5.5.3), which holds translations. VMX
  blocks the signal (SDM Vol. 3C §26.8), but SVM doesn't. The write goes through `msr::try_write`, since AMD's
  references call the bit reserved on Zen 2 and later, and the bootstrap processor warns if a CPU didn't take it
  ([open points](svm-backend.md#open-points)).
- A kick that lands after the gate check waits under GIF=0, then makes the guest exit with an NMI right after
  VMRUN. That's an ordinary NMI exit, which the interface already routes, and EXITINTINFO tells whether the entry's
  injection completed, as for any exit: no NMI rewind and no reflected NMI is needed.
- Each VMRUN uses up what hv prepared for it alone (`Prepared`), and requires all of it (`Block::run_raw`), so
  hv-svm's proof fails where one of these steps is missing, comes out of order, or serves two VMRUNs (T3, T4, #3021):
  the check that what the CPU caches of the partition is current; CLGI (`Cpu::hold_events`); the take of the CPU's
  flush request; the pool's ASID and TLB_CONTROL for the block's nested root (`Cpu::assign`); and the VMCB, composed
  from a block that passes the entry checks. The check gives a token (hv-virt's `Refreshed`), which borrows the CPU's
  slot for its checks until the VMRUN: `enter`'s caller hands one for the first VMRUN, and before each later one, the
  re-entry hook (below) makes the check and returns its token, which borrows the slot on (`Loan`).
- The processor keeps a record of its runs, as a ghost (`Cpu::spec_runs`), to which only the trusted VMRUN adds: the
  view of the guest's block, and what the guest found in the processor's registers and left there. So
  `Processor::enter` says of each VMRUN that it makes that the guest ran on its own registers, with the controls that
  hv gave it (T3, T6, #3026; `block::run::regs`), and exactly which guest went in, by the exit before it
  (`processor::chain`).
- An entry that the run path makes again within one `enter`, after an exit that the interface doesn't see (an SMI, a
  step, or an instruction that the backend completes), first calls hv's re-entry hook (`Reentry::reenter`), which
  does the work that `enter`'s caller does before the first entry, and passes the gate check again. If either holds
  it back, `enter` returns hv's NMI (`Exit::Nmi`, reason 0), with the event that the run path planned as the
  interrupted one, so hv does its work as after any NMI exit: it serves its mailbox and enters the guest again, a
  child's VP only if nothing ends its run first
  ([ending a dispatch](partitions-and-world-switch.md#ending-a-dispatch)).
- Where the run gives up on an exit that the pipeline took, and puts back the state from before the entry, which
  leaves nothing of the exit, it first hands hv's wiring what it knew of the exit (`Reentry::refused`): why, the
  exit's code and words, the guest's RIP at the exit and its registers as the pipeline left them, and the bytes that
  it fetched at RIP, with whether the pipeline asked for them (`Block::needs_bytes`), since it fetches none
  otherwise. It does the same for an exit that the pipeline reports as unsupported. hv logs the root's as it
  stops ([refusal](svm-events-and-paging.md#instruction-lengths-and-operands-without-next-rip)).
- A machine check while GIF is 0 waits if the CPU can hold it, and otherwise shuts the CPU down (Table 15-10). One
  that waited is taken right after VMRUN, in the guest. Every block intercepts machine checks, which the capabilities
  report as a forced exit: a CPU with HOST_MCE_OVERRIDE makes the machine checks that it can contain exit anyway,
  and some CPUs shut down on one that a guest with CR4.MCE clear takes (§15.12.18), so hv keeps a child's set
  (hv-virt's `CHILD_MCE`), while the root's is its own, as on bare metal. So the backend reports machine
  checks only as exits after an entry; a child's stops hv, as on VMX, and a root's goes back to the root as a #MC.
  hv's root loop reflects it through `hv-virt`'s `reflect::reflection`, as it does on VMX for a machine check that
  failed the entry: the #MC goes first, an interrupt or NMI whose delivery it cut short waits, and an exception is
  discarded, since its instruction runs again (#1542). One that cut short the delivery of a double fault or of
  another machine check would shut the processor down, so hv resets the platform instead.
- The entry checks (T8) are exact against the model of VMRUN's consistency checks, as VMX's are against its VM-entry
  checks, and also refuse what the backend couldn't load or give back as written: the view's bits that the VMCB can't
  hold, segment limits that no descriptor can express, non-canonical bases that VMRUN and VMLOAD would load otherwise,
  attribute bits that the processor doesn't observe in any form but the one that the backend fills, and an SS.DPL other
  than the CPL that VMRUN forces ([control blocks](#control-blocks)). VMX's checks refuse nearly all of these too. So
  every state that the backend accepts reads back after an exit that ran nothing. They also refuse a #DB pending in an
  interrupt shadow, which the backend couldn't deliver at the right time
  ([events](svm-events-and-paging.md#events-without-virtual-nmis)). A refused VMRUN rewrites the VMCB's save area (the
  probe saw a changed RIP), so the backend puts back the state from before the entry, as for any failed check.
- What the interface's entry promises of a child's run holds as on VMX:
  - **Its IA32_DEBUGCTL gains no bit.** The guest's writes to the MSR exit, and the backend completes one that the
    policy lets run natively only where it gives the VP no bit, and takes only BTF's clear from the trampoline's
    read-back, so a run leaves no new bit in the block's value.
  - **Its IA32_SPEC_CTRL stays within its block's mask.** Each block holds the controls that its VP may use: the boot
    CPU's for a child's block, and its own CPU's for the root's. The VP's value, in the VMCB's field or beside it,
    stays within that mask: the entry checks it, and the backend checks it again after each exit, in the field or in
    the trampoline's read-back (`Block::conclude_switch`), and for a run that breaks it puts back the state from before
    the entry and reports an unsupported exit. A SHUTDOWN exit is the exception: its save area is undefined, so the
    backend reads nothing there and puts back the value from before the entry, with the rest of the state.
  - **A child comes back in the activity that it had:** the VMCB has no field for it, so the block keeps it, and a run
    never writes it.
  - **Registers that aren't well-formed read 0,** since the view maps only the well-formed ones, as the VMX
    backend's does.

## Exits

The backend decodes every exit code into the interface's normalized exits:

| SVM exit | Interface exit | Notes |
|---|---|---|
| CPUID, HLT, PAUSE, INVD, WBINVD, RDPMC, MONITOR, MWAIT, XSETBV | the same | Lengths from the decoder. MONITORX and MWAITX exit as MONITOR and MWAIT; the decoder tells them apart, and hv injects #UD for them, since they're hidden |
| MSR | MSR access | EXITINFO1 tells read from write |
| IOIO | Port I/O | EXITINFO2 is the next RIP |
| CR0, CR4, and CR8 reads and writes, with CLTS, LMSW, and SMSW for CR0 | CR access | The operand and length from the decoder; accesses that VMX would run natively are completed by the backend |
| VMMCALL | Hypercall | The decoder confirms VMMCALL |
| INTR, NMI, VINTR | External interrupt, NMI, interrupt window | — |
| IRET | NMI window | Only while hv tracks a blocked NMI; the window's other cases are under [events](svm-events-and-paging.md#events-without-virtual-nmis) |
| Exceptions 0–31 | Exception; #MC is a machine check; #DF and #TS are unsupported | #PF's address in EXITINFO2, #DB's conditions from DR6. #DF's saved RIP is undefined (§15.12.9), so the backend puts back the state from before the entry ([capabilities](#capabilities)). #TS's error code is undefined (§15.12.11), and only a step intercepts it ([events](svm-events-and-paging.md#events-without-virtual-nmis)) |
| ICEBP | Exception: INT1's #DB, as VMX reports it | Its own intercept, always, so that an interrupted vector-1 exception that isn't hv's own injection is a hardware #DB, exactly, as VMX's vectoring types tell them apart. Where the block doesn't intercept #DB, the backend completes ICEBP itself and delivers its #DB with RIP past it, as it injects ICEBP's #DB ([events](svm-events-and-paging.md#events-without-virtual-nmis)); the length from the decoder |
| NPF | Nested fault, with whether the processor reports a reserved bit | No guest-linear address: NPF doesn't report one. The bit may be one of hv's tables' or the address's: hv's walk of its tables tells ([exits](exits-and-interrupts.md)) |
| VMRUN, VMLOAD, VMSAVE, CLGI, STGI, SKINIT, INVLPGA, RDPRU, and INVLPGB | Virtualization instruction | hv injects #UD; RDPRU and INVLPGB join them as instructions that hv hides |
| INIT, SHUTDOWN | Native INIT, triple fault | A native INIT fail-stops hv through #SX, where VMX drops it (the interface's Native INIT row): the INIT exit never reaches the backend, since the INIT stays pending until the trampoline's STGI, which turns it into the #SX ([entry and exit](#entry-and-exit)). SHUTDOWN leaves the save area undefined (§15.14.3), so the backend reads nothing from it: it puts back the state from before the entry, as for a refused VMRUN, and hv marks the VP shut down, as on VMX |
| SMI | None | Only a child's VMCB intercepts it ([capabilities](#capabilities)). The backend takes it itself: STGI lets SMM run in hv's context, and the backend enters the guest again after another gate check |
| Anything else, VMEXIT_INVALID | Unsupported | T8 rules out VMEXIT_INVALID |

Related: [the SVM backend](svm-backend.md),
[instruction lengths, events, and nested paging](svm-events-and-paging.md),
[virtualization interface](virtualization-interface.md),
[partitions and the world switch](partitions-and-world-switch.md), [exits and interrupts](exits-and-interrupts.md).

