# The SVM backend (M8)

Plan: §9.4 `svm-backend`, §7.6 (CI under TCG), and §2's SVM backend decision; the probe's results
([nested-svm-probe.md](../nested-svm-probe.md)); the [virtualization interface](virtualization-interface.md) that this
backend implements.

M8 adds a second backend, `hv-svm`, for AMD-V (SVM). It implements the virtualization interface's traits as they
stand, so the run loop, exit routing, event planning, INIT/SIPI, and their proofs serve SVM unchanged. Four choices
shape it:
- **No optional assists** (owner, 2026-12-03). The backend does without next-RIP saving, decode assists, flushes by
  ASID, and virtual NMIs, on hardware too. QEMU's TCG lacks all four, so one code path runs everywhere, and CI runs
  the SVM scenarios under TCG. The probe showed that TCG runs nested SVM with nested paging.
- **Verified like the VMX backend.** `hv-svm` proves the interface's contracts against new hardware models of SVM in
  `hv-hwspec`, and checks the state that each exit saved, so no contract rests on a trusted assumption about the
  processor. The trusted base grows only by SVM's instruction wrappers and the entry trampoline.
- **Parallel to the DispatchVp chain** (owner, 2026-12-04). M8 runs on the AMD development host, whose WHPX gives
  QEMU guests nested SVM. It changes no interface that the chain uses: whatever SVM needs beyond the interface stays
  inside `hv-svm`, and the few cross-line items wait for the chain ([below](#cross-line-items)).
- **Mitigations first** (2026-12-04). No guest but hv's own test guests runs under SVM, neither the root nor a
  child, until hv's speculation mitigations for AMD land ([the gate](#cross-line-items)).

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
    IOMMU["hv-iommu: VT-d; AMD-Vi (later in M8)"]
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
| Capabilities | CPUID 8000_0001h (SVM) and 8000_000Ah (nested paging required, the ASID count), VM_CR (SVMDIS, LOCK) | Nothing relies on next-RIP, decode assists, flush by ASID, vNMI, or VMCB clean bits; next-RIP is only written, where a CPU has it ([events](#events-without-virtual-nmis)) |
| Control block | One VMCB per VP: its control area (intercepts, EVENTINJ, V_INTR, TSC_OFFSET, ASID, TLB_CONTROL, nested root) and save area, plus the state that VMRUN doesn't load | — |
| Processor | Per CPU: EFER.SVME, the host save area (VM_HSAVE_PA), and a host VMCB for the state that VMLOAD and VMSAVE move | — |
| Entry | CLGI, the gate check, VMLOAD, VMRUN, VMSAVE, STGI | — |
| Exits | The exit code with EXITINFO1/2 and EXITINTINFO | Instruction lengths and CR operands come from decoding the guest's instruction |
| Events | EVENTINJ; V_IRQ with the VINTR intercept for interrupt windows | NMI blocking tracked by hv, with the IRET intercept as the NMI window |
| Nested paging | NPT: long-mode page tables over guest-physical addresses, with memory types through hv's PAT | — |
| Invalidation | ASIDs, and TLB_CONTROL at VMRUN | Fresh ASIDs, and a flush of every ASID when a CPU runs out |
| AP signals | The x2APIC ICR intercept through the MSR permission map; INIT intercepted | No wait-for-SIPI state: hv parks the CPU, as under nested VMX |

### Capabilities

The backend reports what the interface's capabilities ask, from CPUID and the VMCB's intercept vectors:
- **Intercepts:** SVM forces no exit but VMRUN's own intercept, which every VMCB needs. The backend also forces
  machine-check exits ([entry and exit](#entry-and-exit)) and the intercepts of the other SVM instructions (VMLOAD,
  VMSAVE, CLGI, STGI, SKINIT, INVLPGA, and VMMCALL): every guest runs with EFER.SVME set, so an SVM instruction that
  a guest could run would act on the host's state, VMLOAD and VMSAVE through system-physical addresses. Every
  intercept that hv uses exists on every SVM CPU, so the intercepts that a child can't turn off map one to one.
  Beyond the interface's intercepts, every VMCB also intercepts:
  - SMIs, as KVM and Xen do, so SMM runs in hv's context once STGI lets the SMI in, rather than in guest mode,
    which would rely on firmware's SMM handler coping with SVM guests. VMX's default treatment has no such exit;
  - RDPRU, which reads APERF and MPERF at any CPL, past the MSR policy, and which hv hides, as it hides MONITORX.

  INVLPGB and TLBSYNC stay disabled in every VMCB, so they raise #UD in a guest: a guest's broadcast invalidation
  must never reach other CPUs' ASIDs.

  The backend offers every exception's intercept but #TS's. A #TS exit leaves its error code undefined, and its
  saved RIP may be the faulting instruction's or the new task's first (§15.12.11), so #TS isn't among the
  intercepts that a block can ask for. A #DF exit leaves its error code undefined too (§15.12.9), but #DF always
  pushes 0, so the backend reports 0.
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

### Control blocks

The view is the interface's: registers, activity, blocking, the planned injection, windows, intercepts, the filter,
CR0 and CR4 ownership, the TSC offset, the nested root, and the VP tag. The backend keeps a typed shadow of the VMCB,
checked as a whole before each entry, as the VMX backend keeps one of the VMCS. Five parts of the view need more
than a VMCB field:
- **Registers that VMRUN doesn't load:** the general registers other than RAX and RSP, which the trampoline swaps;
  the state that VMLOAD and VMSAVE move (FS, GS, TR, and LDTR with their hidden parts, KernelGsBase, STAR, LSTAR,
  CSTAR, SFMASK, and the SYSENTER MSRs), which the backend moves around each VMRUN; and DR0 to DR3, XCR0, IA32_XSS,
  and the other MSRs that no VMRUN switches, which are switched in software, as on VMX ([T6](#cross-line-items)).
- **CR0 and CR4 ownership:** SVM has no read shadows or guest/host masks, so the backend picks intercepts per block:
  - **Writes:** a block that owns CR0 bits has the selective CR0 write intercept, which exits when MOV to CR0
    changes a bit other than TS or MP, and on every LMSW (Table 15-7). It has the full CR0 write intercept, which
    also catches CLTS, if it owns TS or MP, or while an owned bit's shadow differs from the VMCB's CR0. A block that
    owns CR4 bits has the CR4 write intercept, since CR4 has no selective one.
  - **Reads:** the CR0 read intercept, which also catches SMSW, and the CR4 read intercept are on only while an owned
    bit's shadow differs from the VMCB's register, as KVM does; otherwise the register holds what a read returns.
  - The backend completes, itself, exactly the accesses that VMX would run natively: reads, which return the
    shadow's bits where hv owns them, and writes that leave every owned bit as its shadow has it. It reports every
    other write as the interface's CR-access exit, which hv's handlers take as on VMX. This costs exits that VMX
    avoids, only for the registers where hv owns bits.
- **EFER.SVME:** VMRUN refuses a guest whose EFER doesn't set it, so the backend sets it in the VMCB and intercepts
  the guest's EFER accesses, which see the guest's own bit, as CR4.VMXE is hv's on VMX.
- **Activity:** the VMCB has no activity state, so every entry starts the guest active. A guest that halts
  natively, as the root does, resumes past its HLT after the exit that woke it.
- **The intercept filter:** the MSR permission map (two bits per MSR, over three ranges) and the I/O permission map,
  which a partition's blocks share, as VMX's bitmaps are shared. The map's third range, C001_0000h to C001_1FFFh,
  holds AMD's system MSRs, VM_CR and VM_HSAVE_PA among them. VMX's bitmaps don't cover it, so every access there
  exits on VMX, and the backend keeps it that way: it leaves the range out of what a policy decides and intercepts
  all of it. It also intercepts IA32_EFER whatever the policy says, and completes, itself, an EFER access that the
  policy lets run natively, against the VMCB's EFER, with SVME kept set there.

Load and clear have no hardware step: a VMCB holds no state on a CPU between runs, since the clean bits stay 0, so
VP migration needs nothing beyond the interface's rules. A VMCB enables nothing beyond nested paging: no LBR or
VMLOAD and VMSAVE virtualization, virtual GIF, vNMI, AVIC, or clean bits, TLB_CONTROL is 0 or 1, and the bytes that
hv doesn't name stay 0, which the model of VMRUN's checks assumes.

### Entry and exit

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
        H->>H: the speculation mitigations (a gate, below), before any interrupt can arrive
        H->>H: STGI: a kick that waited reaches hv's NMI handler
    end
```

- Between the VMLOAD of the guest's state and the VMLOAD of hv's, FS, GS, TR, LDTR, and the system-call MSRs are the
  guest's. The trampoline uses none of them and can't fault there, and GIF=0 keeps hv's NMI entry, which finds its
  CPU's data through GS, out of that window.
- A kick that lands after the gate check waits under GIF=0, then makes the guest exit with an NMI right after
  VMRUN. That's an ordinary NMI exit, which the interface already routes, and EXITINTINFO tells whether the entry's
  injection completed, as for any exit: no NMI rewind and no reflected NMI is needed.
- A machine check while GIF is 0 waits if the CPU can hold it, and otherwise shuts the CPU down (Table 15-10). One
  that waited is taken right after VMRUN, in the guest. Every block intercepts machine checks, which the capabilities
  report as a forced exit: a CPU with HOST_MCE_OVERRIDE makes the machine checks that it can contain exit anyway,
  and some CPUs shut down on one that a guest with CR4.MCE clear takes (§15.12.18). So the backend reports machine
  checks only as exits after an entry; a child's stops hv, as on VMX, and a root's goes back to the root
  ([cross-line items](#cross-line-items)).
- The entry checks (T8) are exact against the model of VMRUN's consistency checks, as VMX's are against its
  VM-entry checks. A refused VMRUN rewrites the VMCB's save area (the probe saw a changed RIP), so the backend puts
  back the state from before the entry, as for any failed check.
- What the interface's entry promises of a child's run holds as on VMX:
  - **Its IA32_DEBUGCTL gains no bit.** Without LBR virtualization, the backend switches IA32_DEBUGCTL in software,
    so it reads the child's value after each #VMEXIT anyway, and checks in verified code that no bit appeared. A run
    that breaks it puts back the state from before the entry and reports an unsupported exit, as the VMX backend
    does. The check never fires in practice, since the processor only clears bits there.
  - **A child that wasn't halted doesn't come back halted,** since the view has no halted state.
  - **Registers that aren't well-formed read 0,** since the view maps only the well-formed ones, as the VMX
    backend's does.

### Exits

The backend decodes every exit code into the interface's normalized exits:

| SVM exit | Interface exit | Notes |
|---|---|---|
| CPUID, HLT, PAUSE, INVD, WBINVD, RDPMC, MONITOR, MWAIT, XSETBV | the same | Lengths from the decoder. MONITORX and MWAITX exit as MONITOR and MWAIT; the decoder tells them apart, and hv injects #UD for them, since they're hidden |
| MSR | MSR access | EXITINFO1 tells read from write |
| IOIO | Port I/O | EXITINFO2 is the next RIP |
| CR0, CR4, and CR8 reads and writes, with CLTS, LMSW, and SMSW for CR0 | CR access | The operand and length from the decoder; accesses that VMX would run natively are completed by the backend |
| VMMCALL | Hypercall | The decoder confirms VMMCALL |
| INTR, NMI, VINTR | External interrupt, NMI, interrupt window | — |
| IRET | NMI window | Only while hv tracks a blocked NMI; the window's other cases are under [events](#events-without-virtual-nmis) |
| Exceptions 0–31 | Exception; #MC is a machine check | #PF's address in EXITINFO2, #DB's conditions from DR6 |
| ICEBP | Exception: INT1's #DB, as VMX reports it | Its own intercept, on wherever #DB is intercepted; the length from the decoder |
| NPF | Nested fault, or malformed tables for a reserved bit | No guest-linear address: NPF doesn't report one |
| VMRUN, VMLOAD, VMSAVE, CLGI, STGI, SKINIT, INVLPGA, and RDPRU | Virtualization instruction | hv injects #UD; RDPRU joins them as an instruction that hv hides (#1362) |
| INIT, SHUTDOWN | Native INIT, triple fault | SHUTDOWN leaves the save area undefined (§15.14.3), so the backend reads nothing from it: it puts back the state from before the entry, as for a refused VMRUN, and hv marks the VP shut down, as on VMX |
| SMI | None | The backend takes it itself: STGI lets SMM run in hv's context, and the backend enters the guest again after another gate check |
| Anything else, VMEXIT_INVALID | Unsupported | T8 rules out VMEXIT_INVALID |

### Instruction lengths and operands without next-RIP

An exit that hv completes must advance RIP past the instruction. Only IOIO reports the next RIP (in EXITINFO2), and
without decode assists no exit names a CR access's register. So the backend fetches the instruction at the guest's
RIP and decodes it itself, as KVM does on CPUs without next-RIP:
- **Fetch:** up to 15 bytes, which cross at most one page boundary, through hv-guest's verified walker, over the
  guest's paging state in the VMCB and the block's nested tables, with a read-only memory port that hv's wiring
  gives the processor. The same fetch serves the instruction bytes of a child's MMIO exit, which decode assists
  would otherwise provide.
- **Decode:** a small verified decoder for the intercepted instructions alone: CPUID, RDMSR, WRMSR, HLT, VMMCALL,
  XSETBV, MONITOR, MWAIT, MONITORX, MWAITX, RDPMC, WBINVD, WBNOINVD, INVD, PAUSE, MOV to or from CR0, CR4, and CR8,
  CLTS, LMSW, SMSW, and ICEBP. INT n, INT3, and INTO join them for the length of a software event whose delivery an
  exit interrupted, which its re-injection needs. It also tells apart, by opcode alone, the instructions that a
  backend step must not run ([events](#events-without-virtual-nmis)).
  - Legacy prefixes count toward the length, and REX does only in 64-bit code: elsewhere 40h–4Fh are INC and DEC.
    F3 is part of PAUSE's and WBNOINVD's opcodes, which tells them from NOP and WBINVD.
  - Only INT n has an immediate, its vector byte, and the forms decoded have no displacement, so operand- and
    address-size prefixes don't change a length; only the prefix count and the 15-byte limit do.
  - MOV to or from a control register ignores ModRM's mod field: it's always the register form, three bytes after
    its prefixes. ModRM's fields name the control register and the general register.
  - LMSW and SMSW are decoded in their register forms. Their memory forms exit for every LMSW in a block that owns
    CR0 bits, and for SMSW while the CR0 read intercept is on, and v0 refuses them as unsupported: no guest that hv
    runs in v0 uses them, and ModRM's addressing forms can join the decoder if one does.
  - On AMD, LOCK MOV CR0 is the alternate encoding of MOV CR8, so a CR8 exit may carry LOCK.
- **Refusal:** if the fetch fails, or the bytes aren't an instruction of the kind that the exit names, the exit is
  unsupported. The guest runs no further, and nothing outside it is affected.
- **Stability:** the fetch reads the guest's memory after the exit, so another VP, or a child's VMM, can rewrite the
  instruction in between, which is cross-modifying code without the synchronization that the architecture asks for.
  The decoder may then see other prefixes or operands of the same kind. hv completes the instruction that the
  guest's memory held at the fetch, so its length and operands are that instruction's, and its effects stay within
  the guest's own state, as with KVM's emulation.

The interface's instruction length is therefore the length of the instruction at the guest's RIP when the backend
fetches it, which is the one that exited unless the guest rewrote it meanwhile, and hv's handlers complete
instructions as on VMX.

### Events without virtual NMIs

- **Injection:** EVENTINJ carries the one injection per entry. An interrupted delivery comes back in EXITINTINFO,
  valid only with its bit 31 (the probe saw a stale value with the bit clear).
- **Interrupt window:** a virtual interrupt request (V_IRQ, with TPR ignored) and the VINTR intercept exit as soon as
  the guest can take an interrupt (the probe's check 14).
- **NMI blocking and the NMI window:** without vNMI, the CPU doesn't track a guest's NMI blocking across exits, so hv
  does, and reports it as the view's blocking:
  - set when an injected NMI's delivery completes;
  - cleared when an IRET completes, or, for an IRET that switches tasks, once the outgoing TSS's update completes
    (§8.1.4). Unlike on Intel, an IRET that faults leaves NMIs blocked until a later IRET, normally the fault
    handler's, completes. While hv tracks a blocked NMI, the IRET intercept is on, whether or not the block asked for
    an NMI window; it's taken before the IRET executes (Table 15-7), and the backend then steps the guest over the
    IRET, with the guest's exceptions intercepted for the step. If the IRET faults, the blocking and the IRET
    intercept stay, so the handler's IRET is caught too; a nested fault during the step leaves the IRET to run again.
  - **The NMI window** opens once the guest can take an NMI: hv tracks no blocked NMI, no interrupt shadow holds,
    and no event is being delivered. VMX exits there before the guest's next instruction. The backend finds that
    point from the state that it enters the guest with, and checks again after each step:
    - a blocked NMI: the IRET intercept and the step above, whose end is the window unless the IRET faulted;
    - a planned injection: an NMI's delivery sets the blocking, so the IRET path follows. For any other event, the
      backend kicks its own CPU after the gate check, under GIF=0, before VMRUN, as a request, so hv's NMI handler
      owes no guest that NMI. VMRUN delivers an injected event before a pending interrupt makes the guest exit, as
      KVM relies on, so the guest exits right after the delivery, which also ends any interrupt shadow, and the
      backend checks again. If the exit comes first anyway, the event comes back in EXITINTINFO, and its next entry
      goes without the kick, so the window then waits for that run's exit;
    - an interrupt shadow (STI or MOV SS), with nothing planned: a step over the one instruction that it covers;
    - otherwise the window is open at entry, and the backend reports it without running the guest, as VMX's exit
      comes before the guest's first instruction.

    The backend looks for the window only for a block that asked for one, as the interface allows. The IRET
    intercept, though, stays on while hv tracks a blocked NMI, so for a block that didn't ask, the backend takes the
    IRET's exit and the step itself, and enters the guest again after another gate check, without returning an exit.
  - **A step** runs one instruction with TF set, IA32_DEBUGCTL.BTF clear, so that TF traps after any instruction,
    not only after a branch, and no injection planned. #DB, the guest's other exceptions, and physical interrupts
    are intercepted for it, so nothing is delivered with the step's TF in its frame. Afterwards the backend puts the
    guest's own IA32_DEBUGCTL back, and its TF too, unless the stepped instruction loaded RFLAGS itself (IRET, POPF,
    or SYSRET), whose TF stays; and it clears from DR6 only the single-step bit that a trap of its own set. The
    backend decodes the instruction first, and steps only one that can't observe or keep what the step changed: its
    trap comes right after it, and it neither saves an RFLAGS image that the guest can read later nor reads or
    writes IA32_DEBUGCTL:
    - in the interrupt shadow, it doesn't step PUSHF, SYSCALL, INT n, or a far CALL or JMP outside long mode, which
      save an image or can switch tasks; MOV SS or POP SS, which hold the trap past the next instruction; RDMSR or
      WRMSR, which could read or write IA32_DEBUGCTL while the step holds BTF clear; nor anything while the guest's
      own TF and BTF are both set. That window then waits for the run's next exit;
    - an IRET is a branch that saves no image, so it's stepped, except one that returns from a task (NT set, outside
      long mode), which saves EFLAGS in the outgoing TSS. v0 refuses that one as unsupported, as it refuses LMSW's
      memory forms: no guest that hv runs in v0 switches tasks.

    A guest that rewrites the instruction between that decode and the step, without the synchronization that the
    architecture asks of cross-modifying code, may find the step's TF in what the new instruction saves. As with
    the decoder's fetch ([stability](#instruction-lengths-and-operands-without-next-rip)), that stays within the
    guest's own state.
  - What a step catches goes where it would have gone without the step, so no exit reaches the interface that the
    block didn't ask for:
    - the single-step trap that the backend's TF caused is the backend's alone;
    - an exception that the block itself intercepts is reported as the interface's exception exit, a #DB with the
      guest's own debug conditions, as VMX would report them;
    - one that only the step intercepts, the guest's own breakpoint or single-step trap among them, the backend
      delivers to the guest, as the processor would have, with its CR2 or DR6;
    - a physical interrupt that only the step intercepts, at the root, ends the step before its instruction: the
      backend enters the guest again without the step, so the root takes the interrupt itself, and steps later;
    - an instruction that exits by itself ends the step with that exit.

    After any of these, the backend checks again at the next entry.
  - An exit that cut an NMI's delivery short leaves NMIs unblocked (the interface's rule from #785), which holds
    here by construction.
- **Software interrupts and exceptions:** without next-RIP, VMRUN can't inject INTn, INT3, or INTO with the right
  return address (APM §15.20). The backend advances RIP past the instruction, injects the event, and moves RIP back
  if EXITINTINFO shows that its delivery didn't complete. ICEBP's #DB goes in the same way, as a #DB exception: as a
  software interrupt, it would get INT n's privilege check, which ICEBP skips (§15.20). A CPU that saves next-RIP
  pushes the VMCB's next-RIP field as such an event's return address, whatever hv uses, so on those CPUs the backend
  writes the address that it computed there too for every event that it injects past an instruction, as KVM learned
  to; it never reads the field.
- **Interrupt shadow:** the VMCB's interrupt-shadow bit is the view's STI or MOV SS blocking.

### Nested paging

NPT is the interface's second nested-paging format, beside EPT, and reuses what EPT built:
- **The format,** in `hv-paging`: long-mode entries over four levels, as in hv's own tables, since nested walks use
  the host's paging mode. Every nested access is a user access, so every level sets U, and none sets G. The
  accessed and dirty bits are preset, so the processor never writes the tables, as with hv's own. The encoding
  reuses the long-mode format's field definitions, with its own lemmas for the mark, and the walk is proved against
  the NPT walk model.
- **A trait for nested formats,** in `hv-paging` beside the format trait, with EPT and NPT as its instances. It
  gives a page's views: its rights, its memory type, whether the guest's PAT combines with it, and the mark that
  tells a large page's leaves, in bit 11, which both formats leave to software. It also says whether the format can
  override the guest's PAT, and builds a page's attributes from those views. Every instance expresses every set of
  rights that includes read, all five memory types (UC, WC, WT, WP, and WB), and the guest's PAT combining with a
  page; only a format that can override the guest's PAT, as EPT can, expresses the opposite.
- **One table manager:** `hv-ept`'s root and child managers are generic over that trait, and run their tests on
  both formats. They keep EPT's names as aliases, so hv's wiring compiles unchanged. A separate NPT manager would
  have duplicated about 5,000 lines of verified code. The partition table's ports to them become generic over the
  format too ([below](#the-partition-table-over-the-format)), and T4's cache model stays EPT's until the NPT walk and
  ASID models give NPT its own, with ASIDs as the cache's tags.
- **Its meaning,** in `hv-virt`: as for EPT, the interface's nested-paging trait gives NPT's views their meaning in
  hv-spec's terms. A leaf allows reads when it's present, writes when it's writable, and execution unless it's
  no-execute. Its memory type is the entry of hv's PAT that its PAT, PCD, and PWT bits select. The guest's PAT,
  which the VMCB holds, always combines with that type, since NPT can't override it.
- **hv's PAT:** an NPT leaf's memory type is an entry of the PAT that hv runs with, so the root's write-combining
  and write-protected types, which come from its MTRRs, need entries that hold them. The power-up default, which hv
  has used so far, holds neither, so hv's PAT gains WC in entry 4 and WP in entry 5. hv's own mappings use only
  entries 0 (WB) and 3 (UC), which a check pins, so they don't change.
- **The root's memory types,** as on EPT: each leaf of the root's identity NPT takes the type that the root's shadow
  MTRRs give its frames, so the runs of one type and the two-step retype of a root MTRR write carry over. Unlike an
  EPT type, an NPT type also combines with the MTRRs that firmware set and hv leaves alone, which can only make an
  access less cacheable than the root's type, never more.
- **Children's memory types:** a child's leaves are write-back, and the child's PAT always combines with that type
  ([open points](#open-points)).
- **Width:** the physical-address width, less what memory encryption takes when it's on, and at most 48 bits for
  four levels. hv's nested entries never set the encryption bit. The width caps the frame table, as EPT's does.
- **Large pages:** 2 MiB always, and 1 GiB where CPUID reports it. The iTLB-multihit rule is for affected Intel
  CPUs, so NPT keeps its large leaves wherever EPT would split them.

### Tags and invalidation

- **An ASID stands for one nested root.** SVM tags TLB entries by ASID alone, while VMX's also carry the EPT root.
  So the backend gives each ASID on a CPU one VP tag and one nested root: a VP that enters with a nested root other
  than the one that its ASID ran under gets a fresh ASID first. ASIDs thereby refine the interface's tags as VPIDs
  with EPT roots do, and partitions stay isolated by the backend itself, beside hv's rule of flushing before it runs
  a VP that isn't the last one on a CPU.
- **Fresh ASIDs instead of flushes by ASID,** as KVM does on CPUs without them. A flush gives the tags that it names
  fresh ASIDs on its CPU, at their next VMRUN: a partition's flush, the ASIDs that ran under its nested root; a VP's,
  its ASID. A retired ASID's translations stay in the TLB, but no VMRUN uses it until the CPU has flushed every ASID
  (TLB_CONTROL 1). That happens when the CPU runs out of ASIDs, which starts a new generation, and for a flush of
  everything. A CPU hands out at most 255 ASIDs per generation, whatever its ASID count, so a small table records
  exactly what each one stands for; the cost is a flush of every ASID per 255 fresh ones.
- **The deferral is sound** only because nothing runs in a guest ASID before the CPU's next VMRUN. The backend's
  flush states and proves it, so a later path into a guest can't break it silently. hv's own translations aren't in
  a guest ASID and are flushed as today.
- **Steps:** the backend's first flush, of any kind, is a flush of every ASID at the CPU's next VMRUN; fresh ASIDs
  then replace it for the flushes of a partition or a VP. TCG flushes its TLB at every VMRUN, so CI sees no
  difference.
- **T4:** the processor's cached tags stay exact: an entry adds the block's nested root, and a flush removes what it
  names, since no VMRUN uses a retired ASID before the CPU flushes every ASID. The model of ASIDs and TLB_CONTROL
  shows it.

### The partition table over the format

The partition table changes the managers' tables through two ports, one for a child's address space and one for the
root's identity tables. Their contracts carry T4's histories: the memories that each change leaves, which hardware may
walk meanwhile, and what each of them translates. Today the ports state these in EPT's terms, and they also link what
a processor's EPT walk translates to what a memory holds. The root's identity NPT needs the ports generic over the
nested format. That comes after the DispatchVp chain, in this shape:
- **Each port names its format.** A port's tables have one nested format, and its contracts state the walks that each
  of its memories allows in that format's terms. hv's wiring names EPT under VMX and NPT under SVM.
- **The link to the processor moves into the format.** The ports stop naming a processor's translation. Each says
  instead, in the table engine's terms, that what a walk of one of its memories finds is what that memory holds: the
  frame of each address in the page, with the format's rights for the page. The step from what a processor translates
  to that walk belongs to the format, in `hv-paging`, which proves each format's walk against the processor's walk
  model: EPT's today, and NPT's once the NPT walk model exists. T4's cache model joins the two steps, and the
  managers' adapters forward only software facts.
- **What the calls prove for T4 holds in any format.** Each call keeps facts about histories:
  - each partition's history follows the table engine's discipline from the memory at which each of its generations
    began;
  - a table leaves an address space only through an unmap, which begins a generation after it;
  - the table then waits in the quarantine until the invalidation that follows the unmap releases it.

  Each partition's facts are stated in its own tables' format, so the calls' proofs need no rule that the root's and
  the children's formats agree, and they verify for EPT and NPT alike. The root's identity NPT can then be built and
  verified against the ports before the cache model covers NPT.
- **The cache model waits for the processor models.** What the run loop proves of the CPUs' caches, through each
  hold of the table's lock and from the run loop's start, rests on a processor's cache model: the translations that a
  CPU caches, the pointer that names a root, and the tags that a flush drops. It stays EPT's until the NPT walk and
  ASID models exist. It then becomes generic over each backend's model of its processor, with an ASID's nested root
  as a translation's tag ([tags](#tags-and-invalidation)). One model covers all of a CPU's partitions, the root and
  the children, so that's where their formats must be one, as they are with one backend per machine. The root runs
  under SVM only once the cache model covers it ([work plan](#work-plan)).
- **What stays:** the DispatchVp chain's interfaces, the calls' contracts, and everything proved for EPT. hv's two
  adapters name EPT, and forward the software statement where they forwarded the link to the processor.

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
new model, so each goes to the owner for approval, in this order:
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
5. **#VMEXIT:** the guest's state saved, hv's loaded (§15.6), the exit codes (Appendix C), and EXITINFO1/2.
6. **GIF, EVENTINJ, EXITINTINFO, and the interrupt shadow** (§15.17, §15.20).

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
- **hv's wiring:** choosing the backend at boot from the vendor and CPUID, and handing the processor its memory
  port.

## Scenarios and CI

Every SVM scenario sets the scenario key `svm`, so one `cargo xtask qemu` command runs it under TCG
(`-cpu max,+svm,+npt`) in CI and under WHPX (`-cpu host`) on the AMD development host. A scenario passes when its
guest or hook exits through QEMU's debug-exit port with success and the log lines that its layer's owner names
appear on COM1.
- **`svm-probe`:** the probe, as a step of CI's checks. It proves that the hosted runners' QEMU runs nested SVM, and
  can move to the nightly runs once the stages below run in CI.
- **hv's SVM stages,** one scenario each, added as their layers land. Earlier ones keep running, so a failure names
  its layer, and each runs as a step of CI's checks:
  1. `svm-smoke`: SVM detected and enabled on every CPU, four of them, without a guest (#1345);
  2. `svm-guest`: a flat test guest run through the VMCB layer, without the root (a test feature, like VMX's):
     CPUID, HLT, and I/O exits, lengths from the decoder, an injected event, and the NMI window from each state that
     it opens in; then the same guest under NPT, with a nested fault on an unmapped page and a remap with the deferred
     flush. Like the probe's guests, it runs only code that hv's test build supplies, so it doesn't wait for the
     mitigations ([cross-line items](#cross-line-items));
  3. `svm-root-smoke`: the root under SVM, with the root smoke test's checks over the identity NPT, once the
     mitigations have landed;
  4. children: the child scenarios gain SVM variants once the DispatchVp chain is on `main`.
- **TLB behavior:** TCG flushes its TLB at every VMRUN, so CI can't catch a missing flush: a remap's deferred flush
  shows only where translations stay cached across VMRUNs, and under TCG the NPT stage checks the mapping alone. The
  WHPX run on the AMD development host checks the flush first; a bare-metal AMD run follows
  ([bare metal](../bare-metal.md)).

## AMD-Vi

The root's DMA isolation (B5) needs AMD's IOMMU on AMD platforms. It comes later in M8, once the root runs under
SVM: the IVRS table in `hv-acpi`; device tables, I/O page tables, the command buffer for invalidations, and the
event log for faults in `hv-iommu`, beside VT-d; and the root's identity domain, which leaves hv's frames out (T2,
T3, T4). QEMU's AMD IOMMU device lets TCG scenarios exercise it. Until it lands, the SVM scenarios run under QEMU with
a dev-only override, as VMX's QEMU scenarios do without a catch-all VT-d unit.

## Cross-line items

These touch crates that the DispatchVp chain uses, or gate what runs under SVM, so they wait for the chain and for
their owners' agreement:
- **State switching (T6), world-switch:** `hv-vp`'s split of the registers that a child reaches credits CR2, DR0 to
  DR3, and DR6 to the backend, which `hv-svm` switches by the same contract: CR2 and DR6 through the VMCB, the
  others in software. What the VM transitions themselves load and save is VMX's model in the split's proofs; under
  SVM it's the VMCB's save area, without the state that VMLOAD and VMSAVE move. That part becomes a function of the
  backend. On Zen1 and Zen2, XSAVES may fail to save the XMM registers (AMD's erratum 1386), which Linux avoids by
  not using XSAVES there, so a child's switch on those CPUs, which uses XSAVES today, avoids it there or runs no
  children there.
- **The root's CR policy, root-vmx and hypercall-dispatch:** `hv-partition`'s proofs of the root's CR0 and CR4
  policy use VMX's CR-exit model. The SVM backend reports a CR write as an exit exactly when VMX would, so those
  proofs carry over once they rest on the interface's statement of that condition rather than on VMX's model.
- **The partitions' ports and T4's calls, paging-ept, with root-vmx and hypercall-dispatch:** they become generic over
  the nested format after the chain, and the root's identity NPT is built against them
  ([the partition table over the format](#the-partition-table-over-the-format)). T4's cache model follows
  (`hv-paging`'s EPT cache and trace, and `hv-partition`'s CPU invariants), over each backend's model of its
  processor, with an ASID's nested root as a translation's tag, once the NPT-walk and ASID models exist, and before
  the root runs under SVM.
- **The root's machine checks, root-vmx:** under SVM every block intercepts machine checks, so `hv-vp`'s root
  dispatcher gains the machine-check exit, which goes back to the root as a #MC; the root handles its own, as on
  VMX.
- **The hypercall instruction, hv-abi-v0 and hvdrv:** AMD runs VMMCALL; VMCALL raises #UD. `hvdrv`, the root
  kernel's one caller of hv, uses VMMCALL on AMD, and the ABI says so, a clarification within v0. A child's
  hypercall page holds VMMCALL on AMD too, whether hv writes it (M7's fast path 0) or the child's VMM does.
- **The interface's nested types, virt-arch-abstraction:** `hv-virt`'s rights and memory types, which `hv-vp` and
  `hv-vmx` use, stay `hv-virt`'s own beside the nested-format trait's. Making them one, with the interface's
  nested-paging trait built on the format trait, waits for the chain.
- **AMD's leaves and MSRs in the policies, root-vmx (the root's) and world-switch (children's):** the CPUID policies
  follow Intel's leaves today, and the root's CPUID view passes AMD's 8000_0001h ECX and 8000_0008h EBX through. On
  AMD, the root's view and a child's also hide SVM (8000_0001h ECX bit 2, and leaf 8000_000Ah), MONITORX (ECX bit
  29), INVLPGB and TLBSYNC (8000_0008h EBX bit 3), which every VMCB leaves disabled, RDPRU (EBX bit 4), and memory
  encryption (leaf 8000_001Fh), which v0 doesn't give guests. Every access to the MSR map's third range reaches
  hv's MSR policy, whose default denial raises #GP, so the root's policy gains a reviewed decision for each AMD MSR
  that Linux uses at boot, while VM_CR, VM_HSAVE_PA, and the MSRs that set up SMM and memory stay refused to
  writes. A child's accesses there go to its VMM, as for any MSR that its policy doesn't cover.
- **T3's statement under SVM, abstract-spec, with hwspec and acpi-root-view** (orchestrator, 2026-12-04,
  provisional): hv-spec's platform records the backend, and T3's confinement of the root gains AMD's conjuncts
  under SVM:
  - hv owns EFER.SVME, as it owns CR4.VMXE on VMX;
  - the SVM instructions raise #UD for the root, and VMMCALL is its hypercall at CPL 0, with #UD above it, as
    VMCALL is on VMX;
  - the AMD MSRs that the root's writes never reach (sealed): VM_CR, VM_HSAVE_PA, the SVM lock key, SMM's base,
    address, mask, and control, the memory layout (SYSCFG, the top-of-memory registers, the I/O range registers,
    and the configuration-space base), the microcode loader, CPUID's override registers, the TSC ratio, and SEV's;
  - the AMD MSR bits that the root never changes (pinned): HWCR's SMM lock and its MCA-status write enable, and the
    controls that the mitigations gate sets.

  hwspec checks the list against the APM, abstract-spec states it, and acpi-root-view describes the root's AMD
  policy and proves that it keeps the list, before the root runs under SVM.
- **The speculation mitigations, a gate, vp-regs, with smp-bringup for the trampoline's parts:** no guest but
  hv's own test guests runs under SVM until they land, neither the root nor a child. They cover:
  - hv's protection from indirect branches that a guest trained: Automatic IBRS (EFER.AIBRSE) where the CPU has it,
    IBRS in its AMD modes otherwise, or another measure that the mitigations' own design justifies;
  - the return-stack fill after #VMEXIT, and IBPB around VMRUN on both directions of each dispatch (the owner's
    rule). The VMCB's CLEAR_RAP isn't needed, since no guest of hv's can run SVM;
  - SRSO;
  - speculative store bypass: SSBD through IA32_SPEC_CTRL, switched per VP;
  - TSA, the transient scheduler attacks: VERW, in its memory form, as the last instruction before every child's
    VMRUN on the CPUs that TSA affects. VERW clears that state only with microcode that has AMD's fix, so what hv
    does on an affected CPU without it, refusing to run children there or running them exposed, follows the
    mitigations' rule for missing microcode, which covers every measure here that needs microcode and is still
    open;
  - LFENCE serialization, which every fence here relies on: DE_CFG's bit 1 makes LFENCE dispatch-serializing,
    unless the CPU says it always is;
  - the leaks of particular families, with the measures that Linux takes: Zenbleed (Zen2, a DE_CFG bit), the stale
    quotient of a division (Zen1, a harmless division before every child's VMRUN), the spectral chicken (Zen2),
    FPDSS (Zen1), and Zen2's op-cache isolation.

  The controls that these set at each CPU's start stay set: the root's MSR policy pins them ([T3's
  statement](#cross-line-items)).

  As on VMX, the parts that run at each exit protect hv from children, and indirect-branch protection and the
  IA32_SPEC_CTRL switch cover every guest, so the gate holds the root too. The world switch's page lists the
  measures CPU by CPU ([speculation mitigations](partitions-and-world-switch.md#speculation-mitigations)).
  Their first step, #1341, has `hv-vp`'s mitigation choice read AMD's enumeration (CPUID 8000_0008h's EBX: IBPB,
  IBRS, STIBP, SSBD, and PSFD) beside Intel's. Until the rest lands, hv's IA32_SPEC_CTRL value on AMD is 0, which is
  safe only while no guest of that kind runs. The mitigations run before STGI, so no NMI can arrive first, and every
  path out of a conditional one reaches an LFENCE before hv's first return (#1309). TCG can't test them, so WHPX and
  bare-metal runs check them.

## Work plan

Every PR stays under about 400 changed lines, with proofs and tests in their own files:

```mermaid
flowchart LR
    subgraph Models
        M1["caps, enabling, VMCB fields"] --> M2["VMRUN checks"]
        M3["NPT walks, faults, types"]
        M4["ASIDs, TLB_CONTROL"]
        M5["#VMEXIT, exit codes"]
        M6["GIF, events"]
    end
    subgraph VMCB["VMCB layer"]
        V1["VMCB shadow, layout"] --> V2["permission maps"] --> V3["intercepts, offer"] --> V4["caps, CPU enable"]
        V4 --> V5["trampoline, wrappers (trusted)"] --> V6["view, control block"] --> V7["checks (T8)"]
        V7 --> V8["exits, decoder"] --> V9["events without vNMI"] --> V10["processor, flush of every ASID"]
        V4 --> W["wiring: SVM at boot"]
    end
    subgraph NPT["Nested tables"]
        T1["nested-format trait, EPT instance"] --> T2["children's manager generic"] --> T3["root's manager generic"]
        N1["NPT format"] --> N2["hv's PAT, NPT instance"] --> N3["NPT meaning"]
        T1 --> N2
        T3 --> P2["ports and T4's calls over the format (after the chain)"] --> C1["T4's cache model over the format"]
        P2 --> N4["root identity NPT"]
        N3 --> N4 --> N5["children's NPTs"]
        N6["fresh ASIDs"]
    end
    M1 --> V1
    M2 --> V7
    M5 --> V8
    M6 --> V9
    M4 --> V10
    M3 --> C1
    M4 --> C1
    C1 --> R
    M4 --> N6
    V10 --> N6
    P["svm-probe in CI"] --> S["svm-smoke, svm-guest"]
    W --> S
    V10 --> S
    S --> R["svm-root-smoke, then children"]
    N4 --> R
    V5 --> MIT["AMD mitigations: the gate"] --> R
    POL["AMD leaves and MSRs in the root's policies"] --> R
```

The probe is part 0 (#1059, #1060), the PLAN order is #1326, and `svm-probe` joins CI in #1328. AMD-Vi follows the
root's run under SVM. The cross-line items don't: the partitions' ports, T4's cache model, the root's CR policy, the
root's machine checks, VMMCALL in `hvdrv`, AMD's leaves and MSRs in the root's policies, and the mitigations, which
gate every guest but hv's own test guests, come before the root runs under SVM; T6, a child's view of AMD's leaves,
and the interface's nested types come before children do.

## Open points

- **Child RAM's memory type on NPT:** on a CPU without self-snoop, VMX sets EPT's ignore-PAT for child RAM, which NPT
  can't. If AMD doesn't keep a child's uncached or write-combining alias of the VMM's write-back mapping coherent,
  the backend can give a child a write-back guest PAT and keep the PAT that the child writes in a shadow, which has
  ignore-PAT's effect. The APM's rules for aliased memory types decide whether it's needed.
- **The manual TLB check:** WHPX's nested SVM puts a hypervisor between hv and the CPU's TLB, so only a bare-metal
  AMD run checks it fully.
- **Performance:** the decoder's fetch at every completed exit, and the intercepted CR accesses for owned bits, are
  v0's costs. Using next-RIP and decode assists where a CPU has them would be a later decision.

Related: [virtualization interface](virtualization-interface.md),
[partitions and the world switch](partitions-and-world-switch.md), [memory](memory.md),
[exits and interrupts](exits-and-interrupts.md), [verification](verification.md), [build and test](build-and-test.md).
