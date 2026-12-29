# Composition: how hv's wiring composes the verified components

hv's verified crates each prove their own contracts, against hv-spec's abstract model or hv-hwspec's hardware
models. The hv binary composes them in Rust that isn't verified: the "hv wiring" rows of
[TRUSTED.md](TRUSTED.md#hv-wiring). For each wiring path, this page lists:

- the verified contracts or lemmas that the path composes;
- what the wiring must do between them, its obligations;
- how each obligation is checked today: review, a QEMU scenario (`tests/scenarios/`), or a TRUSTED.md row.

It describes `main`, and marks the pieces that are still in review with their PR numbers. It proves nothing new:
proving the composition is beyond v0, and hv's wiring stays trusted ([PLAN.md](PLAN.md) §6.3). The end-to-end
obligation that these paths discharge is hv-spec's `theorems::refines` (#919).

**Keep it current.** A PR that changes hv's wiring, in `hv/src` or in a verified crate's entry point that hv calls,
updates this page, as it updates TRUSTED.md's rows.

## Transitions and the abstraction

#919 states the obligation as `hv_spec::theorems::refines(start, step, abs)`:
- every start state abstracts to hv-spec's `init`;
- every transition of hv, from a state whose abstraction keeps hv-spec's invariant, is a run of the model's steps,
  possibly none, followed by `env::caches_settle`.

`lemma_end_to_end` then gives T1 to T5 and T10 in every reachable state. The abstraction is of the whole machine's
state. It's taken at boundaries where no CPU is between a hypercall's linearization point and the end of its
shootdown. hv's execution divides into transitions as follows. That each one meets `refines` is the composition
that stays unproven; see each path's "Nothing checks".
- **The start** is the state in which boot has handed every root CPU that runs guests to its root VP (#607, #608,
  and #610, on main):
  - the bootstrap processor is about to enter the root;
  - each AP came online, and one with the root role (`Role::Root`) entered its root VP's loop (`root::run`): hv refuses
    to start unless every enabled processor in the firmware's MADT is online once the APs are started, and in VMX
    operation or with SVM on (`check_cpus`, with hv-smp's verified `startup::check`, #2540, #3107). So no CPU that the
    root's MADT lists stays offline, and no processor that the firmware's lists runs code outside the model's CPUs;
  - each AP with the root role that runs guests (the backend's `runs_guests`: `vmx::runs_guests`, or
    `svm::runs_guests` under SVM), as `sipi::root_cpus` counts them, runs its root VP, parked in wait-for-SIPI, and
    any other AP, such as an SMT sibling, halts in `ap::park`;
  - nothing is cached yet: no TLB or IOTLB entries, and no flushed generations.

  That state abstracts to `init`: one running root VP per listed CPU, with no events and no run pages. The model's
  CPUs are the listed ones, which `Partitions::new` refines and the EPT invalidation protocol starts on. `init`
  leaves the activity open, so parked APs count. Only the protocol's members that run guests, the root CPUs above,
  ever enter a guest, so only they make steps; every other listed CPU, a parked SMT sibling or one that can't run
  guests, stays in `init`'s mode,
  in its root VP, and outside every partition in the protocol, for good (TRUSTED: hv's run loop through a hold, its
  clause (1)). `init`'s platform holds the boot facts that hv checked or set:
  - the lock bits are closed (`locked`). hv refuses to start while one is open, or while it doesn't know the host
    bridge (#1254, #1257), and a lock MSR that the processor lacks counts as open (#1262). hv-boot's table lists the
    host bridges of the IA_UNTRUSTED families that v0 supports and the 12 locks that each needs (#1264, owner-approved
    hardware model), with MSR_BIOS_DONE's IA_UNTRUSTED for the VT-d register windows, MCHBAR, and PCIEXBAR, which have
    no lock bit, so `locked` is checked on every host bridge that hv starts on without the development-only override,
    which every QEMU scenario sets but `platform-locks`. SMRR must cover TSEG, and each AP's SMRR must match the
    bootstrap processor's (#1265);
  - the CPUs that run guests (`guest_cpus`) are the root CPUs above, as `sipi::root_cpus` counts them, and with SMT
    off (`smt`, off unless `hv.toml` enables it, which BootInfo's settings carry), no two of them are threads of
    one core (`invariant::threads`, #2521). `cores` maps every listed CPU to its core, the parked siblings included,
    and the clause constrains only the CPUs that run guests, so it holds on SMT hardware: hv lists each core's first
    thread, by the SMT field of the x2APIC ID, before every sibling, and runs guests only on those (or only on the
    bootstrap processor, where CPUID doesn't give that field), which are the lowest-indexed threads of their cores
    (`first_threads`), and any set of those meets the clause (`lemma_threads`); `lemma_init_exists` builds an `init`
    state with two threads of one core. With SMT on, every listed CPU has the root role (hv-smp's `runs_root_smt`), so
    any of them may run guests, and the clause doesn't apply;
  - the root's intercepts (`root_intercepts`) are hv's root policies, and they confine the root
    (`intercepts::confines`, T3). That needs hv-partition's description of the policies and its proof, hv-vp's proof
    that its ICR emulation meets `ipi_confined` (#1104, #1135), and boot's sleep facts (#608, #1268), which hv-acpi's
    verified `sleep::controls::find` decides, with a contract that states what `lemma_confines` takes of them: hv
    refuses to start where the firmware lists no FADT, or two (`lookup::tables`, #3046), where a sleep register is
    neither a PM1 control register in I/O space nor PM1a's first or second byte, or where the FADT's SMI_CMD isn't
    an I/O port, and `find` gives the port policy every PM1 control register that the FADT names, with the sleep type
    that the DSDT gives S5 there, and the FADT's SMI command port, if it names one, with its S4BIOS request. It takes
    those that ACPI has OSPM ignore, too, since a root needn't: the ones on a hardware-reduced platform, whose DSDT
    gives S5 no sleep type there, and the older field of a PM1 control block, which has to name the newer one's
    register (#3046). hv assumes that the platform has no other way to sleep than PM1's registers and the S4BIOS
    request, and that their ports are where the FADT has them, and nowhere else. It requires the firmware's promise that
    no software moves them, unless the development-only `unsafe_unlocked_platform` lets it start without
    ([threat model](threat-model.md#assumptions), #3085). CR0.NW stays clear while
    the root runs (`cr0_clear`, #1287): hv never sets it for the root (#1277), and VM entries and exits leave CR0's CD
    and NW as they are (SDM Vol. 3C §27.3.2.1 for VM entries and §28.5.1 for VM exits), so the processor keeps hv's own,
    which boot clears. The bootstrap processor clears CD and NW, after a WBINVD where either was set, before the APs
    copy its CR0 through the trampoline, and boot-smoke checks that both read clear (#1289). Where the IVRS lists
    IOMMUs, which are PCI functions, `confines` also needs each of them among the functions that hv hides, whose
    configuration accesses the port policy answers (#1740). Boot's wiring fills both lists from the IVRS (A8d): the port
    policy's hidden functions and the platform's `root_intercepts` are the IOMMUs' DeviceIDs (`amdvi::Iommus::hiding`);
  - the backend (`backend`) is the one that hv's boot enters on every CPU that runs guests: VMX, on Intel's
    processors, where `confines` takes VMX's conjuncts, or SVM, on AMD's and Hygon's, which hv picks by the
    bootstrap processor's vendor (`backend::pick`, M8, #2143), where it takes AMD's instead: EFER.SVME stays hv's,
    the root can't set CR4.CET, whose state v0 doesn't switch there, and the SVM instructions and INVLPGB raise #UD,
    beside the sealed and pinned MSRs, which list both vendors'. hv-partition's proof covers both, each backend with
    its vendor's table (`lemma_confines`);
  - the CPUs that can run children (`child_cpus`), among the CPUs that run guests, on which alone DispatchVp runs a
    VP (`hypercall::unavailable`):
    those that hv-vp's verified `Enumerated::runs_children` lets run children when the CPU applies its mitigations
    (`mitigation::runs_children`): their IA32_SPEC_CTRL controls, and the facts about speculation that a child's CPUID
    offers, are the boot CPU's, and on AMD on bare metal they're at or above v0's floor, Zen 2 (#1497); and that
    enumerate the state that hv switches for children as the boot CPU does, which each CPU checks at its first
    DispatchVp (`world::xsave_same`). Both answers follow from CPUID, so they're fixed. Where boot's record takes the
    CPUs on which both checks pass (hv-vp's `dispatch::cpus::Enumerations::runs_children`), the model's set is
    exactly those that run guests, and the model refuses DispatchVp on a CPU that runs guests exactly where a check
    fails there (`dispatch::cpus::proofs`, #2231). That the glue makes both checks, and records each CPU's
    enumerations, is the DispatchVp section's row;
  - the VP states that the CPUs can enter (`enterable`): the table's refinement takes them from the VP port
    (`Vps::enterable`), which hv-vp defines when the port starts, from the backend's processor, the children's entry
    capabilities, and the switched MSRs' rules that the VP directory keeps (`Partitions::represents`,
    `Directory::rules`, #1770, #1810). That those capabilities are the children's shared ones is the DispatchVp
    section's premise;
  - the frame of all ones and segment 0's ECAM window (`ones`, `ecam`), which hide the AMD IOMMUs' PCI functions (T3):
    on AMD-Vi, they're what hv passes to `new` (`Hiding`), with the hidden functions those of `io::Config.hidden`;
    on VT-d, hv hides no function and has neither, so the table refines only states without them
    (`Partitions::new`, #1798). The root's QueryGpa reads the root's EPT (#1831).

  Boot's record ties hv's whole state at boot to one `init` state (hv-partition's `partition::boot::Boot`, #2390). Its
  fields are what boot found and set up: the frame table; the listed CPUs' x2APIC IDs, in `topology::list`'s order,
  which hv-smp proves holds each CPU once, with those that run root vCPUs with SMT off first (`listed`); the CPUs'
  physical cores, which hv doesn't read; whether SMT is on; the CPUs that run guests, and those that can run children;
  whether the lock check passed; the TSC's frequency; the partition cap; the enterable states; the port policy, the
  FADT's PM1 control registers with S5's sleep types, its SMI command port and S4BIOS request, and the IOMMUs that are
  PCI functions; the MSR policy's configuration;
  the frame of all ones and the ECAM frame; the PCI devices; the protocol's generations; and each root vCPU's
  registers and activity as boot leaves them, which `signal::apply`'s INIT leaves waiting for a SIPI and the bootstrap
  processor's `start` then makes active (`root_vps`), since the root's next steps read them; the record holds exactly
  the root vCPUs that boot initialized, only on CPUs that run guests, which the lemmas require (`Boot::recorded`), and
  a CPU whose root vCPU boot didn't initialize (a parked SMT sibling, or one whose loop stopped before the INIT) has
  its root VP waiting for a SIPI.
  `lemma_state` proves that the record's state (`Boot::state`) is an `init` state with the parameters that
  `Partitions::new`'s refinement takes (`Boot::starts`), where boot's checks passed (`Boot::checked`, each conjunct with
  the check that gives it) and the CPUs' x2APIC IDs number their cores as the SDM and AMD's APM say (`Boot::topology`).
  That's the one premise that no check establishes: threads of one core agree in their x2APIC IDs above CPUID leaf
  0x0B's SMT shift. With SMT off, it puts each CPU that runs guests first among its core's threads, so the SMT clause
  holds (`lemma_threads`); with SMT on, the clause doesn't apply. `o1`'s `lemma_system_boot` then gives `system_ok` at
  the record's state, through `lemma_system_base`. With the development-only override of the lock check, `locked` is
  false, and the lemma doesn't apply. hv isn't verified, and `hypercall::start` builds no record, so the lemmas hold of
  a record, not of hv's run: that each field is what hv's boot has, and that `hypercall::start` passes
  `Partitions::new` the record's parameters, stays part of the trusted composition in v0, which review checks, like
  `main`'s order. What's proven is that `Partitions::new`'s refinement and `Boot::starts` take the same parameters
  (`spec::boot_params`).
- **The hardware's own transitions**, each one model step:
  - a guest's execution between an entry and its exit (`Run`);
  - TLB fills and evictions, and IOTLB fills and evictions;
  - device interrupts and IPIs;
  - an NMI that no kick explains (`PlatformNmi`), which becomes pending at the CPU's root VP.
- **A root exit that hv handles itself** is one transition, from the exit to the next entry: a run of model steps,
  followed by `caches_settle`. The run is the exit step (`RootIntercept` for an ICR or MTRR write), then the steps
  for the exit's effects, such as the root's next EPT generation after an MTRR write (`Invalidate`) or an IPI that an
  ICR write sends (`Ipi`), then the injection at the next entry (`Inject`). An INIT or SIPI that an ICR write sends
  is the target's own `Init` or `Sipi` exit step, when the target's run loop takes its latch.
- **An NMI that no kick explains** has no exit step: the root gets it with the injection (`Inject`) at its next
  entry. While a child runs, hv finds the NMI before the child's next entry, and returns the CPU to the root as hv's
  own (`Yield`).
- **A stage B VP's timer expiry** is a step of its own (`Expire`), which names the VP: before an entry while the VP
  runs, at a stage B VP's dispatch right before the DispatchVp step, and at its HLT right before the HLT's step
  (`StageBHlt`), so that a halt decision sees the timer's vector. It linearizes at hv-vlapic's `expire`, or for a count
  of the one-shot and periodic modes at its `expire_count`, under the VP's lock, as one write of the VP's APIC history
  (hv-vp's `apic::history`). The model leaves out the host's TSC, so the step may come whenever the timer is armed, or
  whenever its count has ended by some value of that TSC. hv-vp proves the write's mapping, for the plan's, the halt
  decision's and the dispatch's latch holds alike: from a state whose VP the model holds with the APIC side that the
  hold found (`switch::stage_b::side::models`, over the record's `view_b`), the expiry is `Expire`, and the model then
  holds the side that the expiry wrote (`switch::stage_b::expire::lemma_expire_b`, #2647, #2654). At a dispatch, hv
  checks the VP's state before its hold expires the timer, and hv-spec's DispatchVp checks it after the expiry, but the
  expiry can't change the outcome: DispatchVp's checks read none of the vLAPIC's registers
  (`switch::stage_b::valid::lemma_expire_valid`), and hv's checks of a stage B record decide the same for the VP's
  model in the same activity (`lemma_view_b_enterable`, #2672).
- **An event that an exit's handling displaces** pends again in a step of its own (`Untake`), before the
  exit's step (at a stage B HLT, the timer's `Expire` comes in between), while the VP still runs on the CPU. It's an NMI or an interrupt that hv took for an earlier entry:
  the delivery to redo that hv held, or the one that the exit cut short, when a delivery that goes first takes its
  place (hv-vp's `keep` and `reassert`, and the root's exit loop for the NMIs and external interrupts that hv owes
  the root). The step linearizes where hv puts the event back: in stage A one write of the VP's slot (hv-vp's
  `HeldBus::give`), and in stage B one write under the VP's lock (hv-vp's `apic::untake`), where an NMI pends again
  and a vLAPIC vector leaves the ISR
  for the IRR (hv-vlapic's `undispatch`); the PIC's vector goes back to the run page instead, with no write of the
  history: the run keeps it as the run page's vector, which the dispatch writes back as it ends. Where a VMM left
  another vector there, the displaced one is lost, with no `Untake`, which hv-spec allows. So the run page's vector
  changes only when the page held none, and then to the vector that the entry carried, from 16 (hv-vp's
  `Pic::handled` ensures it): the PIC's vector goes back only as the run page's only one, as hv-spec's `Untake` puts
  the PIC's event back only as the VP's only one, with an external interrupt's vector (`pic_lone`). An `Untake` right
  after the event's injection can always put it back (`invariant::pic::lemma_untake_pic`). hv-vp proves that a VP's run
  gives back each one by its steps, a stage A VP's to its slot (#3030), and no other, but a PIC vector where its VMM
  left another one in the run page (`child::steps::none_lost`, #3034), and the give-backs against the model: a stage A
  VP's is `Untake` of its VMM's event (`switch::follows::planned::lemma_given`, `lemma_gave`, #3030), and in stage B
  (#2665), `give_back`'s is `Untake` on the VP's
  model
  (`switch::stage_b::untake::lemma_untake_b`), the PIC's give-back is `Untake` of the PIC's event where the run page
  held none or the same vector, and the PIC's drop is no step (`lemma_pic_back_b`), and a displaced redo goes back as
  the PIC's exactly when the VP's PIC origin is set (`lemma_origin_b`). The PIC's vector that hv keeps for a VP stands
  for the model's one PIC event, which meets `inv_pic`'s clause for the VP (`switch::stage_b::pic::lemma_pic_b`, #2672).
  Carrying those ties through a run, from each entry's plan to the handling and to each return, is the run's
  refinement's, on main (#2231). #2665's second review named two premises that hv-vp didn't check. The first, that the
  take-backs of one exit and `Pic::handled` name the same carried vector, is proved: an exit's handling takes the
  PIC's vectors as the entry's plan left them (`child::pic_from`), the carried one being the PIC's vector of the
  record's delivery to redo once the plan's injection is in (`switch::stage_b::early::lemma_late_carries`). The
  second, that the run's returns before an exit's handling leave the PIC mark (`redo_pic`) that the next run's tie
  reads, is proved for the returns after a plan, a late one and an entry that ran nothing, refused or gated
  (`child::requeue`), and for the returns before a plan, which leave the record and the run page's vector as the
  iteration found them (`child::unplanned`, `switch::unplanned`). A failed entry's machine check stops hv, so nothing
  reads the mark that it leaves, as the [vLAPIC](architecture/vlapic.md) page's open points and T7's row of
  [theorem coverage](theorem-coverage.md) state.
- **A stage B VP's APIC history** (hv-vp's `apic::history`) records the VP's APIC side, its vLAPIC, pending events
  and activity, as the model's VP has it. Each write under the VP's lock, a step that may change that side (a
  delivery, an injection's take, an expiry, a halt's, an access's write, or a call's: DispatchVp's, SetVpState's), makes
  exactly one write of the history, at the step's linearization point, even when it changes nothing, which is then
  a stutter. A delivery's write is a `grow`, which keeps every pending event of the side but a latched SIPI that an
  INIT drops; every other write may drop events, and marks the side dirty (`Clock::dirty`), which only the VP port's
  mark clears (`LocalHistory::clean`, #2185). A hold that only reads, an access that faults, and an access that finds
  no APIC side make none. No model
  step spans two holds: DispatchVp is one hv-spec step, so its take of the run page's inputs, its latches and its halt
  decision share a hold (hv-vp's `dispatch::latch::latch_hold`), which every stage B dispatch makes. It expires the
  timer first if it's due (`Expire`), then applies the latches to the VP's record, which the dispatch holds and no
  other CPU reads, and checks the state that they give (hv-spec's `latched_valid`). If that state fails the checks,
  DispatchVp fails: the record takes its values back, and the hold writes nothing after the expiry, so the latches
  stay and the run page's NMI doesn't pend. Otherwise the hold makes DispatchVp's write: its take of the run page's
  NMI, which pends as the VMM's, as a sender's delivery does (hv-vp's `apic::send::pend`); the latches' application
  to the side, INIT's reset of the vLAPIC and its wait for a SIPI, then a SIPI's start; and the halt decision for a VP
  that's halted or waits for a SIPI, which leaves the VP active if it wakes. That write is a stutter when it changes
  nothing. A VP that doesn't wake isn't entered: the dispatch returns the decision's window exit or `halted`
  (`halt_now`). The run page's PIC vector stays in the run page, which the model's DispatchVp makes the VP's only
  PIC event. SetVpState's write of a stage B VP's internal activity state, even to its current activity, or of its
  `APIC` state, drops the VP's latched INIT and SIPI, the write of their own register (#2806) replaces them, and its
  other writes keep them, as hv-spec's `abi::latched::write` has it (#2042), which stays opaque. The VP port's writes
  of those (`Vps::set_apic`, `Vps::set_apic_state`) change the side's latches in the same write: once the child is
  finalized, in one hold of the side's lock, and in setup, on the claimed record's side (#2046, #2049, #2159).
  A stage B VP's HLT is one step too (`StageBHlt`), in a hold of the same kind, once hv completed the
  instruction: the expiry first if it's due, then the HLT's write, its halt and decision, which leaves the VP active
  if it wakes, so that the run's next plan injects what woke it; otherwise the run ends with the decision's window
  exit or `halted`, or, for a latched INIT or SIPI, which the decision puts first, as hv's own return (`halt_stop`).
  FinalizePartition's write of the APIC side that the VP's record held in setup starts a VP's history, and
  DeleteVp's write of none ends it, inside those calls' transitions, under the partition table's lock. In setup, only
  the partition calls reach the record's side, inside their own transitions, and the port keeps the VP's registers
  and activity as the side holds them (hv-vp's `vps::spec::side_view`), and its pending events as the side's, so the
  first write changes nothing that the model sees. What's proven is that FinalizePartition's write is in the slot's
  history and that the side that it wrote holds the VP's registers as the model reads them, its pending events, the
  NMI and the latches among them, and its activity, so the slot's side right after that write is the model's VP: the
  port keeps the write's entry, and the table's FinalizePartition states it of each VP of a stage B child as the
  model has the VP after the call (hv-partition's `Vps::handed`, #2294). That no other write of the side comes
  between CreateVp and the child's phase change in the VP directory, at the end of the VP port's part of
  FinalizePartition, is by the protocol, not proven: no VP of a child in setup runs to send an IPI, since DispatchVp
  refuses a child that the directory shows in setup, and the port changes that phase only after its last write, and
  the VMM's interrupts go to the record's side, under the table's lock. With it, that entry is where the composition
  of a finalized VP's history with the model starts (#2050), at that phase change: a DispatchVp that races
  FinalizePartition may run a VP after it, before the call returns. Each later write is one step.
  The lock's invariant ties the vLAPIC's IRR and pending NMI to the side's pending events, from which
  the model derives both, with the PIC's vector apart, in the run page, and keeps those events from sources that
  hv-spec permits at a child's VP: its VMM, or a VP of its partition. A dispatch's holds of its VP's own side are all
  of the side of the slot that it holds, and the VP's IPIs reach only VPs of that slot's partition, whose sides a send
  holds only to find its targets and deliver to them (hv-vp's `Directory::send_ipi`): the dispatch holds the slot that
  its APIC bus names, and hands its run that bus, checked against its claim on the slot (`child::HeldBus`). Its latch
  hold takes the held slot's side (`latch::latch_hold`); its other holds of the side (`shown_cr8`,
  `run_page_deadline`, and `finish_run`'s unhalt), the run's steps' holds, and their sends of the VP's ICRs, are
  that `HeldBus`'s methods, which hold the held slot's side themselves, log each write of it and each send
  (`child::held::Last`'s `writes`, #3292), and send within the bus's partition, and never hand out the bus itself,
  whose fields are private (#2302). So the glue's bus
  decides only which VP the call dispatches (#2195). Before each entry, the dispatch's hold (hv-vp's
  `apic::plan::plan_take`) writes the timer's expiry (`Expire`) if it's due, then its take of what the entry injects
  (`Inject`), an unchanged write when it injects nothing fresh. The step linearizes at that write even when it
  injects the PIC's vector, which the run page keeps:
  the model counts that vector as taken from the hold on, since a sender's NMI after the hold would outrank it.
  hv-vp proves the take against the model, the NMI's, the PIC vector's and the vLAPIC vector's cases and the stutter
  (`switch::stage_b::inject::lemma_inject_b`, #2657). A hold
  that finds no APIC side, a VP that isn't active, which a run never plans for (a halted VP's plan waits for hv's
  decision that it wakes), or a latched INIT or SIPI, which the VP's next dispatch applies, writes the side back
  unchanged, a stutter, and the run ends as hv's own return (`Yield`),
  as for an entry that the gate held back. A timer's deadline that `hvdrv`'s timer would miss ends the run the same
  way, after the hold's take, whose delivery waits in the record as the one to redo: in the model, `Yield` right after
  the hold's `Inject` (`switch::stage_b::early::lemma_early_b`, #2657). The record's delivery to redo, and the PIC's
  vector that the run returns, are the model's after that yield, with hv-spec's `exit::injected` queuing the injected
  event as the pending interruption, with its PIC origin: the run states what it leaves at that return
  (`child::Late`, `child::yielded`), and its record and run page hold the VP as the yield leaves it
  (`switch::stage_b::early::lemma_late_b`, #2231). An entry that the gate held back, or that the entry checks refused,
  leaves the VP the same way: its injection comes back as interrupted and waits in the record as the delivery to
  redo, with the same PIC mark, and the entry changed only the block's plan and TSC offset, which the model doesn't
  read (`child::enter_run`, `child::requeue`, `child::replanned`, #2231). A stage A VP's entry that ran nothing
  leaves its record as `Yield` leaves the VP right after the plan's `Inject`, from T5's links in the glue
  (`child::Late::ok_a`, `switch::unplanned::lemma_late_a`, #2783). In both stages, the return of an entry that hv's
  checks refused is the model's `EntryRefused` rather than its `Yield` (`switch::refused`, #3031). The dispatch's
  reads as it returns, of the TPR's class, which the VP's record takes for the register page and the exit message
  (hv-vp's `apic::regs::cr8`), and of the deadline, are holds that only read. The read of the TPR's class comes after
  the dispatch's holds of the side before it, its latch hold and its run's, by proof: the run leaves the last entry of
  the side's history that its holds found or wrote, from the latch hold's on, and the read's entry is that one or a
  later one (`child::Shown::ok`, #2679), so a dispatch that read the TPR's class before its run wouldn't verify. That
  the entry that the dispatch hands `Host::shown` is its run's last rests on the code that threads it, the dispatch's
  and its run's, as the record that the dispatch hands the hook does: a dispatch that read early and passed an older
  entry would still verify, and so would one that passed none, or a run whose holds left an older entry than their own.
  A sender's delivery (hv-vp's `apic::send::pend`) is one write too,
  where the receiver's part of another VP's IPI (`Ipi`) or of its VMM's interrupt (`AssertInterrupt`) linearizes: the
  model records the receiver's result in the step, not on the wire. An accepted fixed vector pends from the sender,
  with its trigger mode in TMR (always edge for an IPI). A globally disabled receiver drops it; a software-disabled
  receiver drops legal fixed vectors but still records an illegal vector if globally enabled. A new vector from the
  error LVT pends from the receiver itself. The VMM's NMI always pends; an IPI's NMI requires global enable. An IPI's
  INIT or SIPI latches (hv-spec's `env::latch`): an INIT drops a latched SIPI and latches unless one is, and a SIPI
  latches unless one is; an INIT level de-assert makes no step. `pend`'s contract says what each delivery does to the
  side (`apic::send::spec::observed` and `pends`). That the receiver is then as the model's receipt leaves it
  (`env::received`) is proved: for what the VMM sends, a fixed vector (`apic::send::proofs::lemma_owned_fixed`) or an
  NMI (`directory::slot::addressed::proofs::lemma_nmi`), and for another VP's IPI, in every delivery mode
  (`directory::ipi::model::lemma_delivered`, #3135). So each delivery of an ICR that a VP sends is the model's `Ipi`
  step at that receiver, of the kind that the ICR names (`lemma_sent`), given that the sender runs on the sending CPU in
  the model's state then, and that the model's receiver has the side that the delivery's hold found. A VP that the model
  has as the lemmas on its own holds take it (`switch::stage_b::side::models`) has that side, and the step keeps it so
  (`lemma_models_kept`). That the sender runs then is argued here, not proved: a run's IPIs name the VP whose slot its
  dispatch holds (`child::HeldBus`), and the run sends them only between DispatchVp's step and the exit that ends the
  dispatch.
  A stage B VP's access to its vLAPIC (hv-vp's `apic::access::apply`) is its exit step (`Apic`),
  which linearizes in its hold: a write at its write of the history, and a read or a fault, which write none, at the
  hold's read of the side. hv-vp proves the access against the model (`switch::stage_b::access::lemma_access_b`,
  #2664), and the registers that the instruction's completion writes (`switch::synthetic`, `switch::cr_exit`,
  `switch::stage_b::page`, #2784). The run completes the instruction or raises #GP once it released the lock; until then the
  completion stays pending, unobservable, since only the dispatch reaches a running VP's registers. The VP port
  marks a stage B VP's side with the pending events that its view takes, and the side's activity, at each of its
  holds of the side, and keeps the mark while the VP exists (`LocalHistory::mark`). No dispatch runs a VP that the
  port holds, or parked shut, so only deliveries write a shut-down VP's side meanwhile, which keep its activity, and
  the port's next hold finds the side clean, with the mark's events but a latched SIPI, and the mark's activity
  (`LocalHistory::kept`). A VP that its dispatch's run shut down gets there too: the run leaves the side
  dirty, but the glue parks the VP shut with a view that hasn't seen the run, and the port's first hold of it
  refreshes the view from the side, which marks the side. A dispatch writes another VP's side only to deliver its VP's
  IPIs, which `grow` the side and leave it as clean as it was (`LocalHistory`), and its other writes are all of the
  side of the slot that it holds, the one that its APIC bus names (#2195), which its `HeldBus` keeps them to (#2302).
  The side's seal (`LocalHistory::sealed`) goes with the slot's holder: the run claim, or the port while it holds the
  VP or has parked it shut, and the slot's word while no claim holds the slot. Every write of the side but a delivery
  needs it unsealed, and the port seals it at the end of each of its holds of a VP that it holds, so a VP that the
  port holds, or parked shut itself with a view that isn't stale, has a sealed side (hv-vp's `vps::spec::entry_wf`),
  whose history isn't dirty (`LocalHistory::sealed_clean`): the port's next hold finds that the side kept the mark,
  with no run-time check (#2293). A VP whose view is stale, since FinalizePartition parked it or its run shut it down,
  has no such seal, and the port's first hold refreshes it. The side's dirty bit (`Local::dirty`) stays an upper
  bound on its history's, which some of a dispatch's holds set without a write.
  Before a dispatch hands back a VP that shut down, it writes the VP's side once more: a halted side becomes active
  (hv-vp's `apic::shut::unhalt`, `child::Host::unhalted`), so that no destination-based call's wake set names a
  shut-down VP. Only the record holds the shutdown, which the model's VP takes as its activity either way, so that
  write is a stutter; it marks the side dirty, as the run's writes do, and the port's first hold of the VP cleans it.
  That hold leaves the side not halted too, before it marks it (`apic::shut::refresh`), since the port can't tell
  which write came last: so the mark that the port keeps for a VP that it holds shut down, or parked shut, isn't
  halted (hv-vp's `vps::spec::entry_wf`), and nor is the side, while it keeps the mark.
- **A finalized child's AssertVirtualInterrupt** in hv-spec has one `InterruptVisit` step per visited VP,
  ordered by VP index (`hypercall::interrupt::scan`). Each step has its own before and after in one APIC hold.
  Other CPUs may act between holds; neither the wake set nor the empty-destination count requires sampling a
  VP again. A lowest-priority scan may end early and observes nothing about the remaining VPs. On stable
  inputs `lemma_stable_results` and `lemma_stable_effect` relate these observations to the single-state call,
  even with an unvisited suffix. They do not prove that a concurrent run had a partition-wide observation
  point. T7 relates these steps and their intervening `runs_settle` intervals to one `InterruptReturn`, which
  updates only the caller's registers. T6 states what that return carries over the scan (`t6_scan_returned`): which
  VPs a scan visits follows from the partition's membership, where a lowest-priority scan stops and the wake set and
  the empty-destination flag from the holds, each the visited VP as its visit found it. So two runs that start the
  call in states that the child can't tell apart, and whose visits find its view alike, return alike. hv's
  finalized return is T7's `execution` with the holds that hv took (hv-hypercall's `lemma_t7`, #2049), so that clause
  is T6 for hv's return: two of hv's runs of the call that start in states that the child can't tell apart, and whose
  visits find its view alike, visit the same VPs in the same order and return the same wake set and empty-destination
  flag (`lemma_t6_scan_returned`). The clause awaits the owner's review with T1 to T10's statements (#2100). Through the
  scan the partition table
  keeps its fields and its view of the VPs unchanged (#2303); the receivers' APIC sides change under their own
  locks, and the VP port keeps its own empty-destination counter.
  A visited VP that is parked shut has a step too: its receipt reads only its APIC, and the step keeps its own
  activity, a shutdown, which only its record holds. Its side is then never halted (hv-vp's `apic::shut`), so the
  scan's wake bit for it is clear, and the scan's wake bitmap is T7's `wakes` of its holds and receipts (hv-vp's
  `Directory::lemma_wakes`), which `write_wake` encodes on the output page.
  Each visited VP's step keeps its PIC event apart, as the one that its vector stands for (hv-virt's
  `pic_alone`). That holds of every VP that a visit finds, whichever CPU runs it, parked-shut ones included:
  hv-spec's invariant keeps each VP's PIC events to one at most, with an external interrupt's vector
  (`invariant::inv_pic`), and every state between the holds meets it (`runs_settle`), so the vector of that one
  stands for it (hv-virt's `event::proofs::lemma_pic_alone`). A VP that was parked shut when the call began gains no
  PIC event while other CPUs run (`env::shut_run`), so its visit finds the PIC event, if any, that it had then. In the
  model, no DispatchVp takes a shut-down VP's inputs (`hypercall::valid`), an `Untake` reaches only the VP that a CPU
  runs, and an IPI pends its sender's event (`env::proofs::lemma_ipi_shut_run`); in hv, the VP port's views hold no
  PIC event, since the side's lock keeps its events from the VMM or the partition's VPs (hv-vp's `apic::sourced`),
  and hv-partition's `lemma_shut_read` and `lemma_settles` show the clause from them. hv-vp's dispatch refuses a
  shut-down VP, and takes the run page's inputs only past that check, by the record that it saw
  (`dispatch::spec::refusal` and `made`, #3055); that it saw the VP's own is code, reviewed but not proven (#3032).
  The VMM may write another
  vector to an idle VP's run page meanwhile, a parked-shut VP's included, and only the VP's next dispatch takes it. So
  an idle stage B VP's PIC event, in the model of hv's state, is the vector that its last dispatch left in the run page
  (`Host::ended`'s `pic`), not the page's current one, and with it hv's states meet `runs_settle`'s `inv(actual)`,
  `inv_pic` included. hv-vp proves the VP's part: the model of a stage B VP whose PIC vector hv keeps as `pic` holds
  `pic`'s event as its one PIC event, which meets `inv_pic`'s clause for the VP (`switch::stage_b::pic::lemma_pic_b`,
  #2672). The rest is stated here, not proven: the VP port's views hold no PIC event, so proving it of hv's whole state
  would add one to the port's `vps` module, whose proofs S15 leaves unchanged. While a run holds the VP, the run keeps
  its vectors (`child::Pic`), which the run's refinement ties to the model (#2231), with the two premises above.
  hv's runtime takes those steps: the dispatcher hands the call to the partition table's method, which returns the
  VP port's holds with the call, and hv-hypercall's `lemma_t7` makes them T7's sequence (#2049). Waking the
  receivers is `hvdrv`'s: after a successful call, it wakes the VPs that the call's output names (S16c, #2656;
  [hvdrv](hvdrv.md)), so that a halted receiver's next dispatch takes what it got. The output names only receivers
  that the scan found halted and that didn't drop the interrupt, never one that waits for a SIPI, which nothing that
  the call delivers starts (hv-spec's `hypercall::interrupt::woken`, the scan's `wakes`, which `lemma_t7` carries).
  That contract is liveness, not isolation: TRUSTED.md's `hvdrv` row covers hvdrv as a component, and no wiring row
  changes for it.
  In setup only the VP port reaches the sides, and the single-state call still applies.
- **A hypercall** other than DispatchVp or the finalized call above is one transition, from its VMCALL exit to
  the return to the root: its hypercall step and its pool moves (a run of PoolTake and PoolRelease steps,
  `lemma_pool_moves_run`), followed by
  `caches_settle`. It's coarse on purpose:
  - hv holds PARTITIONS, the lock that the architecture pages call hv's lock, from the dispatcher's first table
    call until the call ends, and the call linearizes at its table update under the lock. For CreatePartition,
    FinalizePartition and DeletePartition, that's the store of the phase in the VP directory, since a dispatch reads the
    phase without the lock: after FinalizePartition's store, another CPU may dispatch one of the child's VPs while the
    call still holds the lock;
  - its shootdown then invalidates the other CPUs' caches, and the call returns only once the shootdown has
    finished;
  - outside the lock, before the first table call and after the release, the call touches only its own CPU's
    state: the exit, the root vCPU's registers, and the CPU's own input and output pages.
- **DispatchVp** is a sequence (#774):
  1. its own transition, the DispatchVp hypercall step, from the VMCALL exit to the child's first entry, with any
     injection at that entry;
  2. the child's execution up to each exit (`Run`);
  3. each child exit that hv handles, with any event that it displaces (`Untake`) and its injection, up to the next
     entry. hv reads the slot's events for a stage A VP's plan (hv-vp's `HeldBus::snapshot`), and the event that it
     injects leaves the slot in a later write (`HeldBus::take`). The VP's `Inject` linearizes at that write, which
     found no event that goes first: after taking an interrupt, hv reads the slot again (`HeldBus::reread`), and if
     one came in, it gives the interrupt back (`HeldBus::give`), with no step of hv-spec's, and plans anew. So the
     injected event, asserted again before the write, goes with the first in both
     ([T5](theorem-coverage.md#t5-interrupt-isolation), #3293).
     A WRMSR of the hypercall page's MSRs takes PARTITIONS for its table step (`Host::page_msr`): the
     partition's part of `exit::page_access` is linearized at the last of the locked writes, the store that ends the
     mirror's odd count, after the page's code and both MSRs, as is every locked write of the words that the count
     covers, the page's MSRs, the reference TSC MSR and the partition's TSC offset, SetVpRegisters' included, which
     stores the offset in the same write as the MSRs that it sets. hv-vp's count protocol (`directory::count`) checks
     that store order: only a write that its odd count opened stores a word, and its even count closes it. The writer's
     token holds the words' values, so a write leaves the values that it's given (`Directory::set_words`), and the VP
     port's own copy is the directory's whenever the lock is free (`vps::spec::writers_wf`). hv-vp's and
     hv-partition's tests check that hv writes each page before that write. A lock-free read of any of them retries
     while the count is odd or changes, so it sees no write half done, and the VP's completion stays pending,
     unobservable, until the run applies it. Other CPUs' runs may then see the page change between a view and the
     actual state, as T7's `vps_run` allows for a partition that keeps its page. A WRMSR of the reference TSC MSR takes
     PARTITIONS the same way, for the partition's part of `exit::time::time_access`, linearized at the store that ends
     the count, after the reference TSC page, as `vps_run` allows for a partition that keeps that page. A read of the
     MSRs that the guest only reads, the VP index's, the TSC frequency's, and the reference counter's
     (`exit::time::time_access`), takes no lock: the counter's read loads the partition's TSC offset from the VP
     directory under the count, as each entry does, and is linearized at that load, with the host's TSC that the run
     reads as the step's input, which the model leaves free;
  4. the exit that returns the CPU to the root, with the exit message.

  The T7 refinement of its steps is on main (#2231): each hold, exit and return of the run is the model's step for the
  VP, by the run's own steps, but for one return: where hv shuts down a VP whose XSAVE area XRSTORS wouldn't take, which
  has no step by decision. It's given four premises, which the paragraph below names where it takes them. The run
  returns its own steps, each from where the one before it ended, a stage B VP's holds at an exit among them
  (`child::steps::Steps`), and the dispatch hands them on. hv-vp proves that hv-spec's go along with them, whatever
  comes from elsewhere in between, under premises that it names (`switch::follows::lemma_run`, `spec::Leg::given`). One
  of these is argued here: that each hold of a stage B VP's lock found the APIC side that hv-spec's steps left. The
  side's history orders the holds. The run's own are its steps, an IPI that the VP sent itself among them, by proof
  (`Step::writes`, #3292), and every other one that writes the side while the VP runs is a delivery, which is
  hv-spec's step at this VP (`apic::send`, above). In
  stage A, each plan has one: that the VP's pending events are the ones that the plan's take found in its slot, or,
  where it takes none, that the ones that hv read there are pending, on the word of hv's DispatchVp glue. The run's own
  writes there are its steps, too, but for an interrupt that a plan takes and gives back (`child::plan_a`), and every
  other one while the VP runs is an AssertInterrupt. Of the three premises that the run's steps are given, one has an
  issue under #2033: the cross-CPU part of a flush wait's end, and of a stage B VP's events during it and between the
  run's other steps (#2820). The registers that a stage B VP's vLAPIC access completes, once a premise, hv-vp proves
  (`switch::follows::stage_b::regs`, #2784). The second, the registers of the exits that hv serves itself,
  `switch::effected` proves from the backends' report of the exit, which `Processor::enter` ensures and the run states
  (#2787). The third, under which `switch::answered` proves the registers
  of the exits that take steps of their own, rests on the word of hv's DispatchVp glue since #2938, but for a stage B
  flush's part, which is #2820's. #912, on main, maps a parked VP's record to hv-spec's model of the VP, which it needs.
  For a stage B VP, hv-vp maps each of its holds to hv-spec's steps on the VP's model (`Record::view_b`,
  `switch::stage_b`), as the steps above say, and the refinement ties those maps to the run (#2231). It also ties the
  activity in which hv checks a stage B VP's record to the one in which hv-spec's DispatchVp checks the VP's model
  (`entry_activity`), since hv's checks decide the same for the model only in the same activity
  (`lemma_view_b_enterable`): a stage B VP's control block never waits for a SIPI (`Record::wf`), since no child's run
  leaves it waiting unless it was (hv-virt's `Processor::enter`), so once the dispatch has refused a VP that shut down,
  hv checks the record in the active state that DispatchVp checks the model in
  (`switch::stage_b::valid::lemma_refused_b`). hv-spec decides a stage B VP's halt at its HLT (`exit::hlt_vp`) on the
  registers that `exit::saved` gives, which hv-spec now defines as hv's record once hv completed the HLT (hv-vp's
  `root::spec::completed`, hv-spec's `abi::past_vmcall`): RIP past the instruction, no STI blocking, RFLAGS.RF clear,
  and, if RFLAGS.TF single-steps the VP, the single step's trap pending, as hv-vp's `child::halt_exit` leaves it. hv-vp
  proves that hv's completion leaves the VP's model so (`switch::stage_b::hlt::lemma_hlt_saved`), and that hv's decision
  on that record, the one that `switch::halt::lemma_halt_b` reads, is the model's HLT step's (`lemma_hlt_decision`).
  `child::halt_exit` states the record that it decides from (`child::Halting`), so its run is hv-spec's `StageBHlt`
  (`switch::stage_b::halted::lemma_halted_b`), for the backend's report of the exit, as for the forwarded exits below.
  That state is what lets `sti; hlt` with a pending interrupt wake (#2050's carry-forward from S10, recorded on #2231).
  The run's return after an exit that hv forwards to the root (`child::forwarded`) is the model's `to_root`: the run
  changes only the record's delivery to redo, to the one that the exit cut short, as `exit::saved` puts it back, and its
  PIC mark (`child::Exited`), so the record holds the VP as `to_root` leaves it from the registers that the VP ran to
  the exit with, which `env::run` lets be the record's (`switch::exited::lemma_exited_a`, `lemma_exited_b`), for the
  report of the exit that the backend leaves in the control block (`child::Exited::report`), whose cut-short delivery
  (`exit::cut_short`) and instruction length `Processor::enter` ensures are the ones that hv redoes and completes
  (`switch::exited::reports`, #2770). The exception is a stage B VP's access to its xAPIC page that hv takes back
  (`child::page`): hv completes the MOV, or has the VP make it again. If the run then returns, for a receiver that the
  access woke, or an EOI that the vLAPIC broadcast, it states no `child::Exited`, but, as after its HLT and its other
  accesses to its vLAPIC, that the exit's end changed only the delivery to redo, its PIC mark, and, for an access that
  faults, RFLAGS.RF for its #GP(0) (`child::steps::finished`). A nested fault that the tables no longer cause is no step
  of the model's, and neither is an NMI's exit: the run goes on from both with the VP as the exit left it, and states
  that (`child::went_on`). A run that ends at one of its two bounds, the limit of handled exits or a second kick's exit
  in a row (`child::at_bound`), returns as hv's own (`Yield`), as one that ends before a plan does (`child::unplanned`).
  For a stage B VP, the `Untake` steps of the deliveries that the exit's handling displaced come first
  (`switch::stage_b::untake`). The return after a triple fault, or an exit that hv doesn't support, is the model's
  `to_root` for `Exit::TripleFault` the same way: the run also sets the guest's activity to a shutdown
  (`child::Exited::shut`), so the record holds the VP shut down, as `to_root` leaves it (`switch::shut::lemma_shut_a`,
  `lemma_shut_b`). An exit that hv serves itself (`child::serves_itself`), after which the VP runs again or the run
  yields as hv's own return (`Some((Stop::Interrupted, true))`), is the model's `handled`, or the step that hv-spec
  gives it instead: CPUID's, the hypercall page's and reference time's MSRs', a refused fast call's, and a flush's
  `fast_call` and `FlushDone`. Each changes the VP only in its registers (`switch::own`). The steps in between, which
  the VP doesn't take (hv-spec's `system::elsewhere`), keep the caller's CPU and VP but for its registers and pending
  events, which an IPI or an interrupt may change, as hv-spec proves from its step relation (`system::stays`, #2775),
  and so does the flush as a whole. The yield is `to_root` for `Exit::Yield` (hv-virt's `exit::spec::yielded`): the run
  keeps what the record's view holds besides the registers (`child::Exited::served`), and the VP's slot keeps its
  pending events, so the record holds the VP as those steps leave it (`switch::served::lemma_served_a`,
  `lemma_served_b`, `switch::own::lemma_answered_a`, `lemma_answered_b`), given that its registers are the ones that the
  step gives, which hv-spec defines for the fast calls, CPUID, the own steps' MSRs and a child's exits, and leaves
  opaque for the rest (`exit::handled_effect`, #2788). For a child's exits that hv handles itself, `switch::effected`
  proves that premise from what the run's steps state (`lemma_effected_regs`), for hv-spec's exit as hv-virt's
  `model_exit` gives it, given that the backend's report gives its exit reason and qualification as hv-spec reads them,
  which `Processor::enter` ensures and the run states (`child::handled_itself`, #2787), and given two facts that every
  parked record has, and that the run states too (`features_hosted`, `limits_ok`, #3078). For the steps of their own,
  `switch::answered` proves that premise from what the run's steps state, under narrower premises that it names: that
  hv's exit and what hv read of the host are the model's (`answered_as`): to answer a synthetic MSR, and a call's input
  and XMMs, which are the ones that the CPU holds (`child::HostRead`, `switch::follows::live`); and that a stage B
  flush's caller's registers, at the call and at the wait's end, are the ones that the exit left the record with but for
  its APIC side, which the receipts below may change (#2938). hv-spec proves that the steps in between keep the flush's
  reps and a stage A caller's registers (`system::keeps_wait`). From what hv read, it proves that an RDMSR reads the
  model's value, that hv refuses exactly the WRMSRs that the model refuses, and that the call that hv decodes is
  hv-spec's `child_call` of the VP's registers (`lemma_decoded`); that what hv read is the model's rests on the word of
  hv's DispatchVp glue (docs/TRUSTED.md), whose host's page MSRs, TSC offset, input pages and XMMs are the partition's
  and the VP's. Of #2938's premises, only that word and the stage B flush's end (#2820) stay open. The run states that a
  child's IA32_DEBUGCTL is 0 and hv owns no CR0.PE at each such exit (`record::spec::child_guest`,
  `child::handled_itself`), since it runs only DispatchVp's checkable records and keeps them so. After a flush, it's
  also given that the wait ends at `flushed`, which hv states only as the reads that ended it (below), and, for a stage
  B VP, that its APIC side and run page hold the events that the steps in between left it with, which the flush's own
  steps keep (`switch::flushed`, below; #2820). For a stage B VP, the `Untake` steps of the deliveries that a raised or
  reflected exception displaced come first, as for the forwarded exits. A reflected exception that shuts the VP down
  (`Reflection::Shutdown`) is two of the model's steps for the one exit: `handled`, and then `to_root` for
  `Exit::TripleFault` with a report that cuts nothing short, so the triple fault keeps the registers that `handled`
  left. The run clears the record's delivery to redo and sets the guest's activity to a shutdown
  (`child::Exited::reflected`), so the record holds the VP shut down, as those steps leave it
  (`switch::reflected::lemma_reflected_a`, `lemma_reflected_b`): hv-spec's reflection gives such an exception the
  record's registers, with no pending interruption (`exit::handled::reflect::reflected`,
  `switch::reflect_exit::lemma_shutdown_regs`), given that the backend's report decodes as the exception (hv-virt's
  `Exit::described`, which the run states, #2787). A reflected exception that hv injects (`Reflection::Inject`) records
  the delivery's state in the guest and makes the injection the delivery to redo (`child::Exited::injected`), which are
  the registers that hv-spec's `reflected` gives, a double fault's or the delivery's
  (`switch::reflect_exit::lemma_injected_regs`), and so `served`'s premise for the exit
  (`switch::reflected::lemma_injected_a`, `lemma_injected_b`), under the same premise. No such exit, one that `route`
  has hv serve itself (`child::serves_itself`), ends the run for the VMM (`Handled::Vmm`): the record's invariant keeps
  the exits that `route` has hv handle to those that hv handles (`record::spec::child_exits`), so `handle_exit` returns
  no `Stop::Exit` for them (`child::handles`, `child::vmm`), given the glue's `Host::covered`, whose `ensures` keeps the
  host's MSRs to those that a policy can hold, hv-vp's `child::own::handle`, which keeps its own exits from the VMM, and
  the glue's `Blocks::fresh`, whose `ensures` gives every child's block the children's filter. The exits that `route`
  forwards, such as port I/O, still go to the VMM. `switch::handled` proves three register results that hv's handlers
  for the exits that it serves itself share, each as one of hv-spec's helpers for `handled_effect` under its own
  premises, over the record's registers and its stage B model: `redo` leaves unchanged registers that already hold the
  delivery that the exit cut short (`lemma_redo`), hv's completion of the instruction is `completed`
  (`lemma_completed`), and a fault that hv raises is `raised` (`lemma_raised`). A reflected exception that shuts the
  child down clears the delivery instead. On these, `switch::synthetic` proves the handlers of the synthetic MSRs'
  registers hv-spec's `msr_read`, `msr_written` and `msr_refused` (#2774), given the value that an RDMSR reads and
  whether the partition takes a WRMSR, and `switch::fast` proves hv's return from a fast call hv-spec's `fast_return`,
  given the call's status and reps, and `switch::cpuid` proves hv's answer to CPUID hv-spec's `cpuid_return` of
  `cpuid_result`, given the VP's CPUID table. `switch::msr_exit` composes them with hv's handlers for the WRMSRs to
  IA32_DEBUGCTL and the MTRRs that hv completes, which are `msr_written` (`lemma_debugctl`, `lemma_mtrr_written`), as is
  hv's answer to a WRMSR of 0 or 1 to IA32_PRED_CMD where the children's CPUID announces IBPB (`lemma_pred_cmd`), for
  the RDMSRs of the MTRRs, IA32_MTRRCAP and SYSCFG that hv answers, which are `msr_read` (`lemma_mtrr_read`, given the
  record with EDX:EAX loaded that `msr_answered` goes through, which `child::mtrr::read`'s ensures don't state yet), and
  for the accesses that hv refuses with #GP(0), which are `msr_refused` (`lemma_refused`), and `switch::xsave_exit` with
  `child::own::handle`'s answers to XSETBV, which are `xsetbv_effect` (`lemma_xsetbv`, `lemma_xsetbv_refused`), and to
  an RDMSR of IA32_XSS and a WRMSR of 0 to it (`lemma_xss_read`, `lemma_xss_written`). `switch::cr_exit` proves hv's
  handler of the accesses to the control registers that exit hv-spec's `cr_effect`: a MOV from CR8 and one to it of a
  value below 16 complete with the task priority read or set (`lemma_cr8_read`, `lemma_cr8_written`), a MOV to CR0 where
  the processor doesn't fault completes and sets CR0 and IA32_EFER (`lemma_cr0_written`), and one to CR4 completes and
  sets CR4 (`lemma_cr4_written`), the accesses that hv refuses with #GP(0) are `raised` (`lemma_cr_refused`), and those
  that hv leaves to the VMM are `redo` (`lemma_cr_vmm`), given the records that the handler goes through.
  `switch::effected` composes these lemmas with what the run states of each exit that hv handles itself
  (`child::Exited::effected`) into the registers that `handled_effect` gives (`lemma_effected_regs`), for hv-spec's exit
  as hv-virt's `model_exit` gives it, given that the backend's report gives its exit reason and qualification as hv-spec
  reads them, which `Processor::enter` ensures (#2787).
- **A call on a VP that another dispatch has marked** can be one that hv refuses and the model allows. From when a
  dispatch marks the VP's slot as running (hv-vp's `Slot::run`) until it parks it, hv refuses a call on the VP:
  DeleteVp, the register and state calls, TranslateGva, and another DispatchVp. In the model's state, the VP runs from
  DispatchVp's step, which comes before the mark, until the exit that ends the dispatch, which hv may decide before it
  parks the slot. From then on, the VP is idle there, and so it is all along where it's a stage B VP that sleeps, which
  the dispatch never enters (`vp::halt_now`). In these two cases, the model has no step in which the call fails. hv's
  return from it is the root VP's own `Run`, which changes only that VP's registers and needs no lock (hv-spec's
  `system::lock`, #3054). T7 has the call fail in a state in which the VP runs, one that other CPUs' runs reach
  (hv-partition's `hold_failed`).
- **Kicks** aren't transitions of their own. The mailbox requests that a kick serves, such as a shootdown's flush,
  belong to the transition of the call that posted them.

Transitions on different CPUs overlap in time, and the lock doesn't cover a call from its exit to its return. The
composition orders the transitions at their linearization points: the other CPUs' activity during a call is their
own transitions, ordered before or after an individual step, not necessarily before or after the whole call.
For single-transition calls that reduction is what the lock, the call's CPU-local parts and
T7's `runs_settle` justify. Like the rest of the composition, nothing proves it: this page names the boundaries,
and doesn't prove that every interleaving reduces to them. Since the abstraction is never taken between a call's
linearization point and the end of its shootdown, a CPU that made a single-transition hypercall reaches a
boundary only once the call's shootdown has finished. DispatchVp's VMCALL is still in progress at the child's
entries and at the child exits that hv handles, and those are boundaries of their own.

Besides a child's remote flush (below), three of the model's steps stand for more than one moment of hv's. Another CPU
may act in between, and what it reads may then be in no state of the model:
- a rep call stores its pages' entries one after the other, and the model's step has them all at once. Between two of
  them, one access may fault on a page that the call has changed already, and the next one on a page that it hasn't
  changed yet. Wherever the model has the call's step, it then has one of the two exits (`Exit::Mmio`) only with
  `refused` set, whose effect is the same;
- SetVpRegisters of a stage B VP writes the VP's APIC side, and then the partition's TSC offset;
- a stage B VP's MOV to its xAPIC page: hv walks the child's tables, to see that they refuse the access, and then takes
  the VP's APIC side.

T4 needs no more than hv gives here. Of what happens without the table's lock, its induction takes only that it leaves
what the lock guards as it is, and keeps the model's invariant (`lemma_system_call`, `lemma_system_unlocked`, #3054).

A child's flush (hv-spec's `exit::flush`) is the one point where a run waits for other CPUs' transitions. hv-vp
proves what `Directory::flush` returns: for each target that it kicked or found unrun, why its wait for that target
ended, from the slot word and the bits that its last reads saw (`directory::flush::spec`, `Directory::waited`): no
other CPU ran the target, it left the run that the flush kicked, its stale mark was clear, or its own flush was in
progress. The flush's end premise is that each of those ends is hv-spec's `flushed` for that target. It's argued,
not proved, and not a trusted row: no ghost state follows the stale marks and flushing bits (`directory::VpBits`),
and hv's view of a child maps the model's `stale` and `flushes` to empty sets. The reason is the three bullets of
`directory::flush`'s module note. Of those, the postcondition proves only the reads that end each wait, and what
they saw: the second bullet's run that the slot word no longer shows and its clear mark, and the third's flushing
bit. That those reads come after the caller's flushing bit and marks, and what each end means for the model, stay
argued (#2820).

The flush's events premise is the stage B half. hv-vp proves the caller's part of it: the run is `fast_call`, the
steps in between, which the caller's VP doesn't take, and `FlushDone` (`switch::flushed::flush_run`), and the two
steps of its own keep the VP's events (`lemma_flush_events`), so the record holds the VP as `FlushDone` leaves it
given only that the APIC side and the run page hold the events that the steps in between left at the wait's end
(`lemma_flushed_b`; stage A needs no such premise, `lemma_flushed_a`). The caller's CPU writes no APIC side during
the wait: `Directory::flush` marks its targets stale, kicks their CPUs and reads their slot words and bits, and
takes no APIC side's lock. What's argued is the other CPUs' part: each delivery that one of them makes to the side
meanwhile (`apic::send::pend` or `pend_at`) is the receipt of the step among those that made it, at its
linearization point: an IPI, an `AssertInterrupt`, or one visit of a finalized `AssertVirtualInterrupt`
(`InterruptVisit`). Both remainders are #2820's.

## TLB fills

A CPU's TLB fills and evictions are model steps only if what the CPU really caches lies within the model's TLBs
(T4's O1 and O2, [verification](architecture/verification.md)). hv-partition proves that against hv-hwspec's TLB
model (#971, #986, and for the partition table #1010, #1016, #1023 and #1030). The proof takes two facts
about physical memory as hypotheses:
- an EPT's tables in memory hold its current memory, as hv-paging's ghost history records it, at every fill and
  after each of hv's stores to them;
- a table that an unmap dropped reads as not present until the unmap's invalidation has finished.

A hold of the table's lock that changes EPTs doesn't stop the other CPUs. They go on filling and evicting, and
take the shootdown protocol's steps on their own state. hv-partition's `o1::hold` follows one CPU through a hold
(#1281, #1285, #1291). It takes the two facts above for each fill (hv-paging's `trace`, #1274), and two more about
the hold's timeline:
- each EPT's memories follow one another in the order of its history: the memory current at a CPU's step is never
  earlier than the one current at its previous step. This rests on `DirectMem`'s rows (hv's stores land as the
  history records them, in its order, since x86 doesn't reorder stores), so hv-partition can't prove it. It sees
  only the table at a hold's start and end;
- a CPU's check of a partition reads a generation that's at least the partition's generation at the hold's start,
  and that began at or before the memory current at the check. Each half follows from verified facts plus the
  first timeline fact. The table records each generation's start as the memory current at its bump (`started`).
  hv-shootdown's transitions order the bump before any check that reads it, and generations only grow
  (`ShootdownProtocol`'s `generations` invariant). Discharging it needs a model of the hold's steps of all the
  CPUs and of hv in one sequence, which the per-CPU trace leaves out (option (B'), 2026-12-04).

From those, `o1::hold::call` gives what the CPU caches at the hold's end: `cpu_ok` for the table that the hold left
(`lemma_hold_cpu`, #1293). `o1::hold::system` gives it for every CPU (`cpus_ok`, `lemma_hold_cpus`, #1303).
Besides the run loop's facts at the hold's start and end, they take three premises for each CPU:
- the CPU holds no pair of a partition that the hold created, which has no VPs yet;
- at each fill, the CPU runs a partition of the table at the hold's start or end, in a context whose tags stand for
  the partition's root (the cache model's `current`). That always holds under VMX, whose tags are the roots. Under
  SVM (`NptCache`), each VMRUN gives it (`Caches::enters`), since it requires the take of the CPU's flush request, an
  `assign`, and an N_CR3 that holds the root's table address alone (hv-svm's `Block::run_raw`, #3021). The run loop's
  glue gives the previous premise and the traces themselves (TRUSTED: hv's caches through a hold);
- each EPT is `settled` at the hold's end: no table has left it since its current generation began. It follows
  from `settled` at the hold's start and the calls' `kept`: its clauses on each EPT's new generations and drops for
  the partitions that the hold keeps (#1292, `lemma_settled_kept`), and one for those that it creates (#1307).

With those, `lemma_system_hold` gives `system_ok` at the hold's end (#1315), deriving each EPT's `settled` there.
It takes `memory_ok` there, which `o1::hold::units` gives from each IOMMU's trace through the hold
(`lemma_memory_hold`, #1305), and the running clause there, in which hv-spec's view of each CPU inside the partition
that it runs is the protocol's: hv-spec allows that view when a call returns, and its invariant holds
(`lemma_settle`, #1544), and `lemma_running_hold` assembles the clause from it. hv-spec's state there is the table's
view, which keeps every child VP `Idle` and as the lock holder last read it, with what the dispatches run and ran
laid over it: their VPs `Running`, their CPUs in the child, and each VP's registers, activity, events, and window
request theirs, the table keeping their run pages and CPUID tables (`runs`, #2438). Two of hv-spec's steps switch a
dispatch's CPU: DispatchVp's, to the child, by the dispatch's first `shootdown::enter`, and the exit that ends it, to
the root, after that enter and by the park, which releases the VP's slot (`lemma_system_unlocked`). hv-spec takes both
where hv decides them. They can't wait for the enter and the park, since another CPU may change what they read by then:
an interrupt, for one, wakes a VP whose HLT has ended its dispatch. From either step to the CPU's next
`shootdown::enter`, hv-spec and the protocol have the CPU in different partitions. It runs hv then, and the clause asks
nothing of its context (`running_ok`, #2438, #3054).
The traces and the rest of the running clause are obligations on the run loop's glue
([T4's table](#t4-for-the-caches-that-the-cpus-really-hold)). A call (`vmcall::handle`, `Partitions::write_page_msr`)
takes and leaves the table's own view (`refines`, `inv`), in which no CPU is inside a child. The machine's state agrees
with that view in all that the table's lock guards (hv-spec's `system::lock::guarded_alike`, #3054). The other CPUs'
steps keep that, since they don't need the lock, and so does the holder's call, taken from the view and from the
machine's state (`system::lock::proofs`). So the table runs the machine's state at the hold's end (`lemma_runs_alike`),
whatever VPs the other CPUs entered, ran, and parked meanwhile, and `lemma_system_call` takes `system_ok` through the
whole hold.

Guests' writes between calls keep both: writes to frames that hold no table keep what fills read (#1032), and
guests' writes miss the tables (#1047). A guest's write reaches only a frame that its CPU's walks and cached
translations allow, in a context whose tags stand for its root (the cache model's `may_write`: hv-hwspec's
`may_access` under VMX, and `svm_may_access` under SVM). Between calls, that's a frame of the address space of the
partition that the CPU runs: what the CPU uses is within hv-spec's TLB (T4's link), which holds only current
translations of the partition that a CPU runs. No address space translates to one of hv's frames (T2), and every
table is in one of them. No table is dropped and unreleased between calls, since the quarantine is empty then. A
processor's own writes to the tables that it walks change nothing there (the model's `walk_write`): EPT's walks write
nothing, and NPT's, from N_CR3 or resumed below a cached entry (hv-hwspec's `npt_walk_may_write`), set accessed and
dirty bits that hv's entries already set (`npt::cache::lemma_walk_write`). The models judge each write at the memory
of its time, so `lemma_system_writes` takes a trace of memory's changes between calls (`memory_steps`), with the
CPUs' caches and contexts and the IOMMUs' caches fixed through it. Each step is one CPU's write as its backend's
model relates it (the cache model's `writes`: `guest_writes` under VMX, and `svm_may_access` and `npt_walk_may_write`
under SVM), which isn't one store: it may change several words, each one that the model allows at the memory before
the step (`lemma_writes`). Or it is devices' writes, which may change many words, each in a frame that an IOMMU
reaches at the memory before the step (`devices_wrote`, by `dma_reaches`, which a read request's translation
establishes as well as a write's, so it bounds devices' writes more loosely than `dma_may_access`). Or it is any write
that misses every table of the EPTs, the NPTs and the IOMMUs (`misses`), whoever makes it (`lemma_missed_writes`,
#3153): hv's own in its stacks, its VPs' records and its log, a processor's save of a guest's state at an exit, or an
IOMMU's event in its log. A write does if it lands in a frame that isn't hv's (`lemma_unowned`), in a VP's record, in a
free frame of those that the root deposited, or in hv's own memory outside the reserve of the root's tables and the
IOMMUs' (`lemma_unwalked`). That reserve is the boot pool, which hv's stacks, its heap and the IOMMUs' logs come from,
too. There, each table has whole frames of its own. The time from the run loop's start, where `system_ok` holds
(`lemma_system_base`), to the first call counts as between calls, too.
`lemma_system_writes` assumes such a trace and proves, step by step, that it keeps `system_ok`; it doesn't check the
trace. A trace of the CPUs' writes alone gives more, a bound from its first memory to its last: what a guest may
write reads memory only through hv's tables (`lemma_may_write_kept`), so the trace changes only what the guests may
write at its first memory (`guests_wrote`, `lemma_cpus_wrote`).
The rest is the composition's:

| Obligation | Checked by |
|---|---|
| Physical memory changes only by hv's stores to its tables in a hold of the table's lock, as their history records them, and by writes that a model allows, or that miss every table of the EPTs, the NPTs and the IOMMUs: a guest's, where `may_access` allows (the cache model's `may_write`); a processor's own writes to the tables that it walks (`walk_write`: none under VMX, and under SVM NPT's accessed and dirty updates, `npt_walk_may_write`); a device's, in a frame that some DMA request may reach then, a read's too (`dma_reaches`); and hv's other stores, and those that a processor or an IOMMU makes by itself, which miss the tables | TRUSTED: `DirectMem`'s rows, for hv's stores in a hold, and the hardware models. While no CPU holds the lock, hv-partition derives where guests' and their walks' writes land from the models, step by step over a trace of memory's changes, each judged at the memory of its time (`lemma_cpus_wrote`, #2384). A write that misses every table keeps `memory_ok` (`lemma_missed_writes`), and so the trace keeps `system_ok` (`lemma_system_writes`). TRUSTED (hv's run loop through a hold, its clause (5), #3153): that memory changes in no other way then |
| hv writes an EPT's tables only through hv-paging's `DirectMem`, each store landing as the history records, and uses their frames for nothing else meanwhile | TRUSTED: `DirectMem`'s rows; review |
| A dropped table mapped nothing when it was dropped, and nothing takes it for another use until the unmap's invalidation has finished | Verified: hv-paging's `disciplined` drops only empty tables, and the partition table's quarantine (#846) keeps them in the pool, where no take reaches them until then |
| The root's EPT tables are in frames of hv's own memory, as its root table is | Verified: hv-ept says which frames hold the root EPT's tables (#1065), and its port names them and their reserve, which `Partitions::new` checks is `Hv` (#1079); #680's adapter, on main, carries the sentence |
| No device writes hv's frames, which hold every table: no device domain translates to an hv-owned frame, the pool's included (T2). The pool takes a deposited frame only once the root's caches no longer reach it (#932) | Verified: the IOMMUs' tables are in hv's own memory (#1086), devices' writes between calls miss every table (#1087), and guests' and devices' writes together keep every table and each IOMMU's caches within bounds (`memory_ok`, #1089), as do the IOMMUs' fills, evictions, drains, hides, reveals, and fault reads, through the lemmas that the port forwards (#1171), through a hold of the table's lock included (next row). #678's adapter, on main, carries the sentence, with #1284's drain count in its row (#1308). hv-iommu proves those lemmas (#1094, #1095, #1176) |
| What each IOMMU caches through a hold of the table's lock, while it fills and evicts, memory changes, and hv hides, reveals, drains, and reads faults | Verified for a trace of the IOMMU's steps through the hold: its caches stay within the bound of the domain that it sees (`o1::hold::units`, #1305), and with a trace of each IOMMU, the hold keeps `memory_ok` if memory holds every table at its end (`lemma_memory_hold`). As the CPUs' traces take the first fact above, the traces take that memory holds the domain's tables at each fill, or, partway through a hide or a reveal, the tables after hv's writes so far (next row), which hv's stores give through `VtdMem`'s rows, and that other writes miss those tables. A drain changes the domain that an IOMMU sees at the IOMMU's own invalidation, which is sound since a drain keeps the tables, and one that times out stops hv. TRUSTED: hv's IOMMUs through a hold gives VT-d's traces (#1535), and hv's AMD IOMMUs through a hold AMD-Vi's |
| Devices' writes and the IOMMUs' fills while hv is partway through a hide or a reveal, between two of its writes to the domain's tables | Verified for a trace of each IOMMU through the hold, which takes a hide or a reveal one write at a time (`Begin`, one `HvWrite` per entry of hv-iommu's ghost history of the domain's tables, and `End`, #2387): after `w` of the writes, memory holds the tables after them (the port's `memory_after`), and the IOMMU's caches stay within the frames that the new domain lets DMA reach, translated or stale (`unit_at`'s `dma_within`), through each of hv's writes (#807's `lemma_write`, and AMD-Vi's `AmdVi::lemma_write`, #2002) and each fill, eviction, and write that misses those tables, through the lemmas that the port forwards; at `End`, they're within the new domain's bound. As at the hold's other steps, the traces take that memory holds those tables at each fill. TRUSTED: the root identity domain's rows give the forwarding, and hv's IOMMUs through a hold, and hv's AMD IOMMUs through a hold, the order in which an IOMMU sees hv's stores, with `VtdMem::write`'s row for VT-d units that don't snoop their walks |
| The IOMMUs' caches at takeover, the induction's base: each unit's `dma_ok` before hv's first call | Verified from a trace of each unit from boot's takeover of it (`o1::takeover`): once the unit completes boot's global context-cache invalidation, then its global IOTLB invalidation, its caches are within the bound of the domain that boot built (hv-iommu's `lemma_dma_global`, #1319, which the port forwards), and its steps keep them within bounds up to the run loop's start, where `lemma_memory_start` gives `memory_ok`. The traces take boot's takeover sequence (hv-iommu's `boot::start`, #451, which boot's glue calls, #544), with the unit completing the queue's descriptors in order, and that memory holds the domain's tables when the unit completes its global IOTLB invalidation, at each of its fills, and across every write. Until every unit translates with hv's tables, nothing that hv proves keeps DMA off those tables, so there the traces rest on the [threat model](threat-model.md#assumptions)'s boot-time assumption: no malicious DMA happens before hv enables VT-d, unless firmware's pre-boot DMA protection covers that window and hv takes it over. It also rests on a trusted assumption of `Regs::new` (TRUSTED.md): firmware hands each unit over with no command in progress. On AMD-Vi, the port's first invalidation and its window hold of any caches (`begins`, `ready`), and the last is INVALIDATE_IOMMU_ALL, which hv-iommu's `start::unit` has each IOMMU complete, with a COMPLETION_WAIT, before AMD-Vi comes up (`platform::up`); until then, the traces rest on the same boot-time assumption. Boot's glue is to give the traces |
| A DMA write that an IOMMU admitted before a hide and that hasn't completed (hv-hwspec's `PendingDma`, and AMD-Vi's `AmdPendingDma`) | Verified for each IOMMU's trace through a hold, which lists its requests in flight (`pending`, #2387): the IOMMU admits one (`Admit`) only as its caches and the tables at that step allow (the port's `admits`), so it is to a frame that DMA may reach, translated or stale, and the drain's invalidation drains it (the port's `lemma_admits_covered`: hv-iommu's `Iommu::lemma_admits_covered` and `AmdVi::lemma_admits_covered`). A hide keeps the frames that it takes stale until the drain, which leaves in flight no request to RAM that it covers, so each request in flight stays to such a frame or to one that isn't RAM (`pending_ok`, `lemma_pending_hold`), and one that completes (`Complete`) writes only such a frame (`lemma_complete`). Between calls no frame is stale, so such a request writes none of hv's RAM, and the partition table takes a hidden frame only once the drain has drained the DMA to it (`Partitions::lemma_pending_write`, #932). As with the caches, the traces take the requests in flight at the run loop's start to be within bounds (`pending_ok`). TRUSTED: hv's IOMMUs through a hold, and hv's AMD IOMMUs through a hold, give the steps, and the entries for `hv_iommu::iommu::port` and `hv_iommu::amdvi::port` the model's `Pending`, `admits`, and `drain_covers` |
| Guests' and devices' writes during a call, between its linearization point and the end of its invalidation | The ordering of transitions at their linearization points ("Transitions and the abstraction") |

The run loop's part is to carry `memory_ok`, what the CPUs cache (`cpus_ok`), and each IOMMU's caches from one call
to the next, from the start state, in which nothing is cached. What guests and devices reach depends on the caches
that T4 bounds, so the facts hold together, step by step. `system_ok`, an invariant of the machine between calls,
is on main, with what keeps it: hardware's steps (#1188), a CPU between two partitions (#1199), the run loop's
protocol steps (#1206), purges, and the calls that change no EPT (#1207). The calls that change an EPT are to reach
it through hv-hypercall's `Model::kept`, which every component call keeps (#1220). hv-partition's is what one hold
of the table's lock keeps, or equality (`o1::call::kept`, #1270), and every call of the table keeps it, the holds
outside VMCALLs included (#1273). The IOMMUs' fill, evict, and drain steps reached the port with #1171. A hold that
changes EPTs keeps `system_ok` (`lemma_system_hold`, #1315), given the run loop's glue's obligations in T4's table.
That what the CPUs and the IOMMUs cache changes by no other steps between calls is trusted: hv's caches through a hold,
and the two rows on the IOMMUs through a hold (#3179).
`system_ok` holds at the start (`lemma_system_start`, #1316): no CPU is in a partition, holds a pair, or caches
anything; the table that `new` built refines hv-spec's initial state, which has no child; and `new` gives the
root's EPT `settled`. Boot's glue is to give the rest (T4's table): the protocol's state, the EPT pointers, and
`memory_ok` there, which `lemma_memory_start` gives from H1 and its IOMMU analog at the start (memory holds each
EPT's current memory and the domain's tables) and a trace of each IOMMU from boot's takeover of it (the takeover row
above).

## Boot

The bootstrap processor runs `hv/src/main.rs`'s `main`, on the entry page tables that hvloader built
([boot](architecture/boot.md)). Each AP runs `hv/src/ap.rs` after the trampoline.

```mermaid
sequenceDiagram
    participant L as hvloader
    participant B as Bootstrap processor
    participant V as Verified crates
    participant A as Each AP
    L->>B: main(BootInfo), on the entry page tables
    B->>B: copy BootInfo, GDT and TSS, IDT, CR4.MCE, CR0.CD and NW clear
    B->>V: hv-boot: validate BootInfo, the memory map, and the command line
    B->>V: hv-boot's bump allocator under hv-smp's ticket lock: the boot pool
    B->>V: hv-boot: check that no CPU feature that writes memory by itself is on, then the host bridge's locks
    B->>V: hv-acpi: RSDP, MADT, FADT, HPET, WSMT, and the DMAR, or the IVRS and the MCFG, on the entry identity map
    B->>V: hv-acpi: check that the firmware vouches for its SMI handlers, by its WSMT
    B->>V: hv-smp: CPU roles (topology), TSC calibration
    B->>V: hv-iommu and hv-boot: take the DMAR, and check that it leaves out none of the processor's own VT-d units
    B->>A: x2APIC on, then hv-smp's INIT to every other processor (startup::init_others)
    B->>V: hv-boot and hv-acpi: the root kernel's boot setup, on the entry identity map (#742)
    B->>V: hv-paging: build hv's page tables
    B->>B: load CR3, move to its own stacks
    B->>V: hv-vmx: discover the capabilities, VMXON (cpu::enter), or hv-svm: enable SVM (cpu::enable)
    B->>A: SIPI, SIPI, through the trampoline
    A->>A: hv's page tables, own stacks, IDT, GS base
    A->>V: hv-boot: the same check of the AP's features
    A->>V: hv-vmx: VMXON (cpu::enter), or hv-svm: enable SVM (cpu::enable)
    A-->>B: online
    B->>V: hv-smp: every processor of the MADT runs hv (startup::check)
    B->>V: hv-smp's mailbox: an NMI kick round trip with each CPU
    B->>B: root::share, then enter the root at its kernel's 64-bit entry (#742), or stop without a kernel
    A->>A: a root AP that runs guests: the root run loop, parked until the root's SIPI (#610)
```

| Step | Verified contracts | Obligations of the wiring | Checked by |
|---|---|---|---|
| Entry | none | hvloader passes the address of a BootInfo in identity-mapped memory; `main` copies it out and checks its magic and version before it trusts any field | TRUSTED: hv's boot sequence, hvloader; every scenario |
| Descriptor tables | none | The GDT, TSS and GS base, then the IDT, before anything can fault; CR4.MCE only once the IDT handles #MC | TRUSTED: GDT and TSS, IDT, per-CPU data; the exception scenarios |
| Caches | none | CR0.CD and CR0.NW cleared, after a WBINVD where either was set, before the log starts and before the APs copy this CR0 through the trampoline, so every CPU runs with its caches on and coherent, and the root never runs with NW (T3's `cr0_clear`, #1289) | TRUSTED: hv's boot sequence; boot-smoke checks that both read clear |
| BootInfo | `hv_boot::info`, `hv_boot::regions`, `hv_boot::map` | Reads only inside the entry identity map; passes the physical-address limit from CPUID and hv's extent from the linker script; stops hv on an invalid record | TRUSTED: BootInfo validation glue; boot-smoke |
| Boot memory | `hv_boot::bump`, `hv_smp::lock` | The pool is the validated layout's; frames come only from it; nothing is freed | TRUSTED: boot memory; review |
| Platform locks | `hv_boot::locks::config_address`, `hv_boot::locks::first_open`, the table's `known` (#1264), and `smrr_range` and `smrr_covers` (#1265) | Only the bootstrap processor runs, after the boot pool is up, since the readings go into a heap vector; reads the host bridge's IDs and locks through CONFIG_ADDRESS and CONFIG_DATA and `msr::try_read`, where an absent MSR counts as open; refuses to start while a lock is open or the host bridge is unknown, unless the development-only override is set | TRUSTED: hv's platform lock check; platform-locks, boot-smoke |
| CPU features that write memory by themselves | `hv_boot::locks::may_have`, `hv_boot::locks::check_writers` | Each CPU runs it on itself, on hv's IDT and before VMXON: it reads the MSR of each feature that its CPUID doesn't rule out with `msr::try_read`, where an absent MSR counts as off; hv refuses to start where one is on, unless the development-only override is set, and an AP with one on stays offline (#3158) | TRUSTED: hv's platform lock check; boot-smoke |
| ACPI | `hv_acpi`'s lookup and its RSDP, MADT, FADT, HPET, DMAR, IVRS, MCFG and WSMT parsers | Reads firmware tables only from the memory map's ACPI regions; nothing that points into them outlives the switch off the entry identity map | TRUSTED: ACPI lookup; boot-smoke |
| SMI handlers | `hv_acpi::wsmt::check` | Checks what the lookup took from the firmware's WSMTs, before it uses any other table; refuses to start where the firmware doesn't vouch for its SMI handlers, unless the development-only override is set | TRUSTED: hv's platform lock check; boot-smoke |
| VT-d's units | `hv_iommu::dmar::take` and `unit_of`, `hv_boot::locks::units::check` | Before VT-d starts, on a host bridge that hv-boot's table knows: reads the registers that place the processor's own units through CONFIG_ADDRESS and CONFIG_DATA, and in MCHBAR's window on the entry identity map, and hands them over with the bases of every unit that `take` returned, and that of the unit that names the imaging unit in the DMAR, if one does; refuses to start where the DMAR leaves out one of these whose device is there, where one of them is off, or where hv can't tell where they are, unless the development-only override is set | TRUSTED: hv's VT-d bring-up; boot-smoke |
| The chipset's SMIs | `hv_boot::locks::smi::is_locked` and `port`, and the table's `has_smi_switch` | Tries, before any AP starts, whether the firmware locked the chipset's switch for SMIs, which it finds from PM1a's control register, as `hv_acpi::sleep::controls::find` gave it (#3123); refuses to start where the switch moves, unless the development-only override is set | TRUSTED: hv's platform lock check; boot-smoke, smi-switch-locked |
| CPUs and the TSC | `hv_smp::topology`, `hv_smp::tsc`, and `hv_acpi`'s `Fadt::pm_timer` and `Hpet::registers` | Lists the CPUs from the MADT before any AP starts; reads the timers while the identity map holds them | TRUSTED: per-CPU data, TSC calibration; smp-smoke |
| hv's address space | `hv_paging::hv`'s builder | Describes hv's image by parts at its link addresses, each with its own rights and the page below the boot stack left out; the boot pool, the persistent log and the framebuffer at their identity addresses; and RAM and the ACPI tables in the direct map, which leaves out the image, so nothing maps hv's code writable. Maps the CPUs' stacks above guard pages. Each CPU, the APs included, writes hv's PAT as it loads CR3 (`enter`): entries 0 to 3 keep their power-up types, and entries 4 and 5 hold WC and WP for NPT's leaves (#1343); hv's own mappings use only entries 0 and 3 | TRUSTED: page-table glue, stacks; boot-smoke, the page-fault scenario; hv-paging's test that hv's mappings use only PAT entries 0 and 3, and exception-gp, which reads the PAT back |
| x2APIC | `hv_smp::x2apic`'s ICR encodings | x2APIC mode before the first IPI | TRUSTED: x2APIC driver; boot-smoke |
| VMX bring-up | `hv_vmx::cpu::enter`: discovery against hv-hwspec's capabilities, IA32_FEATURE_CONTROL, the CR0 and CR4 fixed bits, VMXON | On hv's page tables, which each CPU keeps, so its host state holds their CR3; the bootstrap processor before the APs; each CPU's own VMXON region, set before the CPU comes online | TRUSTED: VMX bring-up; vmx-smoke |
| SVM bring-up | `hv_svm::cpu::enable`: discovery against hv-hwspec's SVM capabilities, VM_CR.R_INIT, read back, EFER.SVME, and VM_HSAVE_PA; before it, `disable_a20_masking`, with VM_CR.DIS_A20M | In VMX's place, on each CPU whose CPUID enumerates SVM: the bootstrap processor before the APs, each with a host save area of its own; a CPU where R_INIT doesn't stick is unusable unless a hypervisor runs it, and hv warns if DIS_A20M doesn't stick | TRUSTED: SVM bring-up; svm-smoke, amdvi-boot |
| INIT to the others | `hv_smp::startup::init_others` | Sent with the x2APIC on, and followed by the SDM's 10 ms, before the IOMMUs translate, since a device could write the firmware's loop afterwards: `vtd::start` and `amdvi::start` take its `InitSent` (#3107) | TRUSTED: AP startup, hv's boot sequence; firmware-loop |
| APs | `hv_smp::x2apic` | Two SIPIs each, at the SDM's delay; one AP at a time on the trampoline, and none after one that didn't come online; `online` published with Release and read with Acquire | TRUSTED: AP startup; smp-smoke, and svm-smoke in CI, which boots four CPUs with AMD-V under TCG (#1345) |
| Every processor in hv | `hv_smp::startup::check` | Takes the MADT's enabled processors, whether it lists one that can be turned on later, and of each CPU its x2APIC ID, whether it's online, and whether it holds hv-vmx's or hv-svm's `Cpu`; after the SMRR check, and before `vmx::share` and `svm::share`; refuses to start where the check does, and puts its `AllInHv` in what the root's vCPUs share (#3107) | TRUSTED: hv's boot sequence; too-many-cpus |
| Cross-CPU check | `hv_smp::mailbox` | At most one kick in flight per CPU (its kick flag); the NMI handler takes no lock, and waits for no CPU but one that makes the root's access to the SMI command port (#3123), which itself waits only for NMIs | TRUSTED: cross-CPU requests, NMI handler; smp-smoke, svm-smoke |

Why the order:
- `stop::fatal` and the log need the per-CPU data, and the IDT's NMI, #DF and #MC gates need the TSS's IST stacks;
  a machine check before the IDT handles #MC would shut the CPU down.
- The console settings are BootInfo fields, so the magic and version come first.
- The framebuffer, the persistent log and the pool are trusted only once hv-boot has validated them.
- The ACPI tables, the HPET and the PM timer are reachable only on the entry identity map, so the TSC is calibrated
  and the MADT copied before hv's page tables replace it. The BSP's IST stacks are mapped only by hv's tables.
- INIT, SIPI and the kicks go through the x2APIC. VMXON on hv's tables keeps their CR3 as the host's, and a kick
  targets only online CPUs.
- The other processors leave the firmware's loop before the IOMMUs translate. The threat model has no malicious DMA
  until then, but the loop is in the root's memory, which a device could write afterwards.

Nothing checks:
- that no identity-address pointer other than hv's identity segments survives the switch to hv's page tables
  (hv-paging proves that the tables map exactly the layout);
- that nothing allocates before `memory::init`;
- the order itself, beyond boot-smoke and smp-smoke running it end to end.

On `main`, after the kick round trips, the bootstrap processor has:
- checked the platform's locks (#1257, #1262);
- published, once the APs are online, the capabilities that the CPUs that run guests share (`hv_vmx::offer::meet`):
  those online then whose entry capabilities are the bootstrap processor's (`Caps::same_entry_caps`), but for the
  IA32_DEBUGCTL bits, which each narrows to the ones that all of them take (#2927); any other CPU gets none and runs
  no guests (#508); under SVM, `svm::share` does the same for SVM's (#1599);
- built the frame table and started VT-d (#544, #1235), or, where the firmware lists an IVRS and no DMAR, AMD-Vi
  (A7, and in production since A8d, #2037), with the identity domain's bound from hv-mm's verified
  `FrameTable::domain_bound`, and the run-time frames, with the deposit pool that hv.toml sizes (#549), through
  hv-mm's verified `frames::pool_size` (#1367);
- built the root's EPT, with the root's MTRRs, at boot, over that frame table, once `vtd::start` has used it (#607),
  or, under SVM, the root's NPT (`root::build_npt`, #1523, #1904), and published the root's policies and intercept
  filter (#608), in the record that the root's vCPUs share (`root::share`);
- loaded the root kernel at boot, on the entry identity map, after the root's EPT and before hv moves to its own
  page tables: hv-boot's verified Linux boot protocol places the kernel, the initrd, and the boot parameters in the
  root's RAM, with hv-acpi's root view (#742).

It then runs its root vCPU from the kernel's 64-bit entry point (#742), and each AP with the root role that runs
guests runs its root vCPU, parked until the root's SIPI (#610). Right before the root's first entry, it hands the
screen to the root (`log::hand_over_screen`). With no root EPT or NPT, or a kernel that hv can't boot, which it logs,
there's no kernel, and the bootstrap processor stops (`stop::done`), as it does where hv runs no root; test-root
builds run the test guest instead. `stop::fatal` reports and resets once, with the first caller winning (#866, #906).

## NMIs and VM exits

**NMIs** (`hv/src/nmi.rs`, `hv/src/smp.rs`). An NMI arrives on its own stack (IST2). The handler consumes the CPU's
kick flag and serves its mailbox (`hv_smp::mailbox`), then returns. An NMI that no kick explains is the root's: the
root run loop hands it to the CPU's root vCPU as a virtual NMI (`root::nmi`, #610), and a parked CPU drops it. Its
obligations: it never faults, since a fault's `iretq` would unblock NMIs; it never waits for a lock, nor for another CPU
but the one that makes an access of the root's to the SMI command port (`hv/src/smi.rs`, #3123); and what it logs skips
the log's lock. Checked by: TRUSTED: NMI handler, cross-CPU requests, hv's holds for the SMI command port, IDT, log;
smp-smoke's kick round trips.

**VM entries and exits** (`hv_vmx::run`, `hv_vmx::cpu`; [exits and interrupts](architecture/exits-and-interrupts.md)).
`run` checks the VMCS shadow, writes it, and enters; the exit comes back through the trusted trampolines to `run`,
which reads the exit and the guest state back.

- Verified: `run` enters only with a shadow that passes hv-hwspec's VM-entry checks, and the VMCS that the entry
  finds passes them too (T8; `hv_vmx::run::proofs::lemma_t8`, #894, #899). Each entry uses up a check by the CPU of
  the tables that it runs on (T4, #3021).
- On main too, hv-vmx's hv-virt backend adds more:
  - `Processor::enter` rechecks the state that an exit saved, and when a machine check fails the entry, hands the
    block back unchanged but for its injection, which it clears and returns as the interrupted event
    (`info.interrupted`), for the run loop to keep and plan again (#508);
  - it switches CR2, DR0 to DR3, DR6 and the general registers but RSP, and VM entries and exits switch the registers
    that have guest-state fields. It says so of both: a guest finds there what it left, or what hv has set since, on the
    bits that its mode has (#816, #3017, #3026);
  - it keeps the CR bits that hv owns, and drops the NMI blocking of an interrupted NMI delivery (#785, which
    superseded #802);
  - the run loops' entry gate (#572) and the speculative-execution mitigations (#665; vmx-smoke checks them, from
    the guest's side too, #1251) come with it;
  - by its own contract, each run is of its block's own shadow, as a child's exactly if the block is one, and gets
    what the CPU's mitigations ask for such a guest (`processor::spec::entry_ran`, #3025).
- Deferred to v2 (owner, 2026-12-21, #2084), VMCS option B, which the owner approved on 2026-12-04: hv-intrinsics'
  wrappers would carry a trusted model of what a VMCS holds across VMWRITEs and entries (#1332), over which `run`
  would skip the host-state and stable control writes that wouldn't change the VMCS (#1349, #1352). The three PRs
  were closed without merging, until it's measured on bare metal, and their branches are kept. Its obligation:
  since the shadow was made, only `run`, with that shadow, has written the VMCS. VMCLEAR and VMPTRLD keep its fields,
  under VMPTRLD's condition that the CPU that last had the VMCS active cleared it first. For children's blocks, hv-vp's
  verified dispatch meets hv-virt's `Processor::load`, whose placement hv-vmx's `Cpu::load` and `Cpu::clear` track;
  the root's run loop and vmx-smoke load each of their VMCSs on one CPU only. Option A (#1393, #1400, #1418, #1429,
  #1437), which threaded the same model through `run`'s VMREADs too, under the same obligation, was closed on
  2026-12-05, after it failed its gate on an Intel host.
- Under SVM (M8), hv-svm's runner takes `run`'s place (`Runner::enter_once`, #1786, #1788 to #1791): each of its VMRUNs
  finds the VMCB that hv composed from a block that passes hv-hwspec's VMRUN checks, and so passes them too
  (`Block::run_raw`'s precondition, `Prepared::of`; T8, `hv_svm::block::run::proofs::lemma_t8`, #3021). Each also has
  the trampoline's switch that the CPU's mitigations ask for its block's guest (#3025). And by `Processor::enter`'s
  contract, each of these guests finds its own registers, and has the controls that hv gave its block (T3, T6, #3026).
  The VMCB reaches the processor through the VMRUN trampoline and VMSAVE in hv-intrinsics (#1398), and TRUSTED.md's rows
  for hv's SVM bring-up, processors, wiring, and root state what it takes of the wiring.
- Obligations of the wiring:
  - the VMCS is current on this CPU (`load`), and only this CPU uses it;
  - its host state is this CPU's (`cpu::host_state`): hv's page tables, the exit path, and this CPU's stack;
  - its EPT and its filter give the guest only what it may use, and physical memory holds the filter's bitmaps at the
    filter's addresses, so that each MSR and port access exits where the filter says, by hv-hwspec's model of the
    processor's lookups (hv-vmx's `processor::proofs::exits::lemma_filter_exits`, #3024);
  - every block has NMI exiting on, and an NMI exit reaches hv's NMI handler with NMIs still blocked;
  - while hv switches IA32_SPEC_CTRL, hv's NMI entry, in assembly, loads hv's value before any return or indirect
    branch on each CPU that armed it (`protect_spec_ctrl`), fences, and puts the interrupted value back last (#668,
    on main); or no NMI arrives while guests run (`Cpu::set_mitigations`' contract, #665). #728, the production
    caller, is on main.
- Checked by:
  - the trust report: only `run`'s two files (`run.rs` and `run/record.rs`) and hv-intrinsics' wrappers name VMWRITE,
    VMLAUNCH and VMRESUME (#1102), and `run`'s files don't name VMPTRLD, so `run` makes no other VMCS current before
    its entry (#3021). Review checks that those files open no other way to them;
  - a test and review: the field encodings are SDM Vol. 3D Appendix B's (#1110);
  - TRUSTED: the VM entry and exit trampolines and the VMX instruction wrappers;
  - vmx-smoke: CPUID and VMCALL exits on every CPU, from a VMCS shadow and through hv-virt (#1244), with every
    mitigation that the CPU supports and a guest-side IA32_SPEC_CTRL round trip (#1251).

## The root run loop

`hv/src/root.rs` ([the root partition](architecture/root-partition.md)): #607, #608, and #610, on main, with INIT
and SIPI from the #398 line, the re-INIT round (#624), the latch's taker (#759), CR0's mode switches (#684, #685),
the root kernel's entry (#742), and the MTRR arm (#758), all on main. The root APs that run guests run the loop, and
the bootstrap processor enters the root at its kernel's entry. The loop is generic over the backend (`RootBackend`,
#1814): what follows describes VMX's instance, and under SVM (R2 and R3, #1832, #1904) each CPU's block is its own
root VMCB, the identity tables are the root's NPT (`root::build_npt`), `svm::runs_guests` says which CPUs run guests,
and hv-svm's runner enters the block, as TRUSTED.md's rows for hv's SVM root and processors say.

- **Boot, on the bootstrap processor.** `root::build` builds the root's identity EPT over the frame table, typed by
  the root's MTRRs, which it keeps for the partition table (#607, #758). It takes the table as `frames::table` built
  it, after `vtd::start`, so VT-d keeps devices out of hv's memory before the EPT exists. Once the APs are online and
  their capabilities shared, `root::share` publishes one record: the EPT root, the shared capabilities, the intercept
  filter, and the platform facts. It's claimed with AcqRel and published with Release.
- **On every root CPU.** Only a CPU with the root role (`Role::Root`) calls `root::run(cpu, start)`, and it returns
  at once on one that doesn't run guests (`vmx::runs_guests`): one whose entry capabilities differ from the
  bootstrap processor's, since hv refuses to start where one is offline or out of VMX operation. That CPU, like an SMT
  sibling, halts in `ap::park` and runs no root VP. On the others, it waits for the record (Acquire), adopts the shared
  capabilities, and builds its block on its own VMCS region: intercepts, CR ownership, the EPT, and VPID 1. It
  applies the INIT state and loads the block; the bootstrap processor also takes the loader's entry (#742).
- **The loop.** Each turn:
  1. clears the entry gate (SeqCst), then takes the INIT/SIPI latch and any NMI owed to the root. A vCPU that waits
     for its SIPI is parked at the loop's top: it first waits until its latch holds signals, at once if a SIPI is
     already latched, then drops the NMIs that came meanwhile (`Parked`), and only then does `latch::park` take the
     latch. So the drop comes before every take that could start the vCPU, and an NMI after the drop stays owed;
  2. plans the event to inject;
  3. checks the block, stops for good once another CPU has reported a fatal error (`stop::park_if_stopping`),
     then enters it, and starts the turn again after a gated entry; the watchdog times each stay in hv between
     entries, except while a vCPU waits for its SIPI;
  4. handles the exit: ICR writes, MTRR writes, VMCALLs (below), resets, and NMI exits, which go to hv's NMI
     handler through `int 2`.
- **Verified contracts.**
  - hv-vmx: `Block::new` and the setters, `Processor::check`, `enter`, `load`, and `flush`.
  - hv-virt: `event::plan`.
  - hv-vp: `signal::apply`, `latch::park`, `root::handle` and `complete`, and `icr::write`; and `signal::window`,
    the model of the gated entry window, with its proof (#575).
  - hv-partition: the root's policies and `Mtrrs`.
  - hv-ept: `root`.
  - What the wiring meets: a VMCS region of the CPU's own, with the revision identifier; the block loaded before
    the first entry; an entry only after `check` returned true (T8); and, for `root::handle`, the root's policies on
    this CPU: the ones that `root::Platform::policy` names, with XCR0 states that the CPU supports, since they come
    from the root's view of CPUID leaf 0DH, which only masks the CPU's.
  - Each block stays canonical (hv-virt's `ControlBlock::canonical`): it comes from `Block::new`, and the loop, and the
    glue that it hands the block to (`linux::start`, or in test builds `smoke::start`; `mtrr`; `hypercall::vmcall`,
    whose DispatchVp loads the block again; and `hvctl::serve`), change it through nothing but hv-virt's setters, the
    processor's `load` and `enter`, and hv-vp's `root::handle`, `complete`, `raise_gp`, `raise_ud`, and
    `hvctl::access`, `signal::apply`, and `latch::park`, whose contracts all keep it so. `Processor::enter`
    requires that, and the backends' `lemma_filter_exits` take it: the processor then exits where the root's
    filter says (T3, #3024).
  - The INIT and SIPI states meet the premises of hv-vmx's `block::proofs::lemma_view_passes` (#965): the block is
    canonical, and INIT writes the pending debug exceptions as 0 with DR7 at 400H, which a SIPI keeps, so their bit 12
    is clear. The entry check that the loop runs before every entry then passes on them. That's liveness: T8 itself
    rests on `check` before every entry.
  - A MOV to CR0 or an LMSW that hv-vp's `root::handle` applies, at CPL 0 as the backend checks, leaves a state that
    the entry checks accept where the completed instruction's state is one (`root::proofs::lemma_cr0_accepted`,
    #2389), with CR3 below 4 GiB under SVM where the switch leaves IA-32e mode (#2563). The block, canonical and
    with no injection, then passes `check` where its controls do (`lemma_cr0_valid`). That completing an
    instruction keeps a state that the checks accept is liveness too.

| Obligation | Checked by |
|---|---|
| Only this CPU touches its VMCS region and block | Review; TRUSTED: hv's root partition |
| The record is written once, before it's published, and never changes after | Review; smp-smoke, root-smoke |
| The gate is cleared (SeqCst) before the latch and the owed NMI are taken, or, by a child's run, looked for (`root::reopen`, #2892), and the entry checks it last, inside the entry window (#572). An NMI in the window is rewound to the window's start (#615), so the work that its kick brought gates the entry; the rewind requires that nothing the NMI handler serves loads, clears or writes a VMCS, or touches `vm_enter`'s frame | The protocol: `hv_vp::signal::window`'s proof (#575). A child's run follows that order by proof: before each entry's check and plan, its steps ask for a look of its own, the gate's opening and then the flush's mark, each of which adds itself to the run's log only where it found nothing that ends the run (hv-vp's `child::steps::looked`, #3213); that `root::reopen` opens the gate before it looks is TRUSTED (hv's DispatchVp glue). The rewind's requirement: review. root-smoke's INIT/SIPI rounds and NMIs run the paths, but don't establish the ordering |
| An NMI exit reaches hv's NMI handler with NMIs still blocked; its `iretq` unblocks them | Review; root-smoke |
| The NMIs that reach a vCPU waiting for its SIPI are dropped before each take of its latch; later ones stay owed | Review; root-smoke |
| The intercepts pass the entry checks: PAUSE exiting only where forced, or nested and available | root-smoke |
| A halted vCPU enters active where the processor can't enter the HLT state | root-smoke under WHPX |
| CR0's PE/PG read shadow is synced before each entry; VPID 1 is flushed after INIT and on a change of PG | root-smoke's long-mode round (#685): each AP turns on PE, then PG, and is INITed again from 64-bit mode. vmx-root-payloads' APs do the same (#742). #613's rounds stay in real mode |
| PARTITIONS is locked before `retype_root`'s locks, as in the hypercall glue (#758) | Review; vmx-root-payloads |
| INIT at the bootstrap processor, a triple fault, an EPT violation, or an unsupported exit resets the platform | Review; TRUSTED: root platform |

Nothing checks:
- that nothing else in hv enters the root's block, beyond the review fact behind T8;
- that the glue picks the right platform facts (FADT PM1 ports, `\_S5`), though they're parsed by verified code;
- that the platform has no other way to sleep than PM1's control registers and the S4BIOS request at the SMI command
  port, and that their ports are only where the FADT has them ([threat model](threat-model.md#assumptions), #3085);
- liveness: parked vCPUs and gate spins.

## The child run loop: DispatchVp

`hv/src/world.rs` ([partitions and the world switch](architecture/partitions-and-world-switch.md)): hv's directory of
the children's VPs over its pool's frames (#1299) and DispatchVp (#774), with hv-vp's dispatcher (#632, #682, with the
shut-down token and the entry and exit hooks, #1196 and #1197, the dispatch hooks, #748's, which landed with #774,
and the pending event's delivery, #881), the records' state (#1298), the exits that reach past a child's registers
(#1296, #1304), and the rest of DispatchVp's chain (#929, #943, #959, #976, #980, #1025, #1083, #1224, #1249, #1283),
all on main, and so are its refinement's third stage's first steps (#1233, #1510, #1529, #1557, #1659), with the
switched MSRs' check and the XSAVE header's check after each run in verified code (#1694, #1707), and the records'
invariant that keeps every parked VP's XCR0 and XSAVE area loadable (#1728, #1741); that stage's next step is on main
too (T7, #2231), given the premises under "Nothing checks" below: the holds, exits and returns of the run, by the steps
that it returns, as the model's, and the per-CPU refusal set. Children run under SVM too, since svm-children (#1923,
#1932, #1958, #1972), through the backend's `Backend` trait, whose SVM instance switches a child's SYSCALL MSRs through
its VMCB and gives hv-svm's fetch the child's memory.

- **Boot, on the bootstrap processor, inside `hypercall::start`.** All three steps use the same partition cap:
  1. the shootdown generations (#701);
  2. `world::start`, after the capabilities are shared. It records the host's CPUID table, checks that the processor
     allows the children's shared block parts, allocates each CPU's root XSAVE area, with no children where XSAVE
     doesn't manage x87 and SSE (#1741), and builds the VP directory;
  3. the partition table.
- **On each CPU, before its first root entry.** The shootdown admission, then the speculation mitigations (#610,
  #728), from what the CPU enumerates in Intel's leaves and in AMD's CPUID 80000008H:EBX (#1341).
- **Per call.** The VMCALL's dispatcher returns DispatchVp. The glue then:
  1. releases the table lock;
  2. checks the partition and the VP's index, then that this CPU can run children (`mitigation::runs_children`,
     `world::xsave_same`), where the CPUs that pass both are the model's (`hv_vp::dispatch::cpus`, #2231);
  3. runs `hv_vp::dispatch::dispatch`;
  4. parks a VP that the dispatch hands back shut down, under the table lock (`park_shut`);
  5. writes the exit message;
  6. loads the root's block again;
  7. completes the VMCALL.
- **Verified contracts.**
  - `hv_vp::dispatch::dispatch`, which requires that the binding is this CPU's, that the capabilities are the
    CPU's, and that the rules' STAR rule is hv-spec's. It ensures that no block is current once it succeeds, and that
    a failure leaves the current block as it was. It refuses a VP that it holds exactly as `dispatch::spec::refusal`
    says, by the records that it saw (`dispatch::Seen`, #3055). It checks the register page's values itself, through
    `policy::check` (`dispatch::values_ok`, #3317). That makes it hv-spec's DispatchVp, given that the glue reads the
    run page as hv-spec's decode does, and for a stage B VP, that the model's APIC side is the one that it saw
    (`dispatch::model::lemma_dispatch_a` and `lemma_dispatch_b`, #3088, #3106).
    The glue returns each refusal's status from `hv_vp::dispatch::status`, which hv-spec explains for the reason
    that the refusal gives (`dispatch::model::lemma_status`, #3032).
  - Inside it: the slot protocol (hold, run, park), `hv_vp::child::run` (the entry checks before every entry, T8),
    the exit loaders, the VP policy and register calls, the shootdown, and the mitigation choice.
  - The glue's `child::Host` keeps what the dispatcher's contract names across `handle` and `leave`. The
    register-page fields that its `inputs` reads go into the record only through hv-vp's verified
    `inputs::take`.

| Obligation | Checked by |
|---|---|
| No table lock is held across the run; the slot's claim is the record's only owner | The slot protocol is verified; review of #749's release order |
| Only the calling CPU uses its binding cell | Review |
| The capabilities that the glue asserts are the shared ones that `world::start` checked | Review; TRUSTED: the VP directory |
| The platform's enterable states, which the table's refinement takes from the VP directory (`Partitions::represents`, `Vps::enterable`), are those of the capabilities and the switched MSRs' rules that DispatchVp runs with: the glue gives `Children::new` the children's shared entry capabilities as a ghost value, `Children::new` takes the rules from the VP directory, which keeps the ones that `world::start` gave it (`Directory::rules`), DispatchVp's glue passes the same directory's rules (`Directory::msr_rules`), and hv-vp's `lemma_refused` makes DispatchVp's refusals exactly the states that leave the set, and, for a stage B VP, those whose model leaves it in the same activity, whatever its vLAPIC holds (`switch::stage_b::valid`, #2672) | Review; TRUSTED: the hypercall glue, the DispatchVp glue |
| `Host::covered` is the partition's MSR policy's membership of each MSR whose accesses exit: the glue asks the filter that the children's bitmaps were filled from (hv-vp's verified `ChildFilter::any_exits`), which, of the MSRs that a policy can hold, names IA32_XSS, IA32_PRED_CMD, IA32_DEBUGCTL, for its writes, IA32_SPEC_CTRL where hv doesn't switch it, and the fast paths' MSRs, the synthetic ones and the MTRRs (`switch::proofs::lemma_policy_exits`), and it covers only an MSR that a policy can hold (`child::spec::handleable`). A child reaches the others natively. The run also counts the APIC's MSRs as covered in stage B, as hv-spec's `exit::covers` and hv-virt's `lemma_route` require. Whether the policy covers the MSR is one of the grounds on which hv forwards an exit or serves it itself (hv-vp's `switch::forwarded::grounds`, `switch::serving::grounds`), which hv-vp proves from the answers in the run's log (`switch::follows::told`, #3292) | Review; hv-vp's `lemma_policy_exits`; hv-vp's run tests, with a mock policy |
| A child's VMCALL is one that hv refuses itself (hv-vp's run's `refused`, which `route` sends to hv) exactly when hv-spec's `keeps_page` and `refused` hold of the VP's partition and registers, and while hv keeps the page, the call isn't in the partition's hypercall policy, as hv-virt's `lemma_route` assumes, and hv-vp's `switch::forwarded::grounds` for a call that hv forwards (for one that hv refuses, `switch::serving::grounds` asks that the TLFS refuse it, and for one that it serves, that the policy have it): `keeps_page` is the policy's cover of both of the page's MSRs (`Host::covered`, the row above); `vmcall_refused` reads CR0.PE and the CPL from the VP's block, which the record's view gives the model, and the hypercall MSR from the VP directory's mirror, which equals the partition's whenever the table's lock is free (the DispatchVp glue's row); and a call that the policy lists, only fast path 1's four flush calls (`fast_path::hypercall_policy_valid`), is hv-vp's `fast::served`'s, hv-spec's `Exit::FastCall`, outside `lemma_route` | Review; hv-vp's run tests of refused VMCALLs (#1902) |
| A child's nested fault that goes to its VMM is an access that the child's space doesn't allow, or one at an address that the processor refuses (`reserved`), as hv-virt's `lemma_route` and hv-vp's `switch::forwarded::grounds` assume. For a fault without the reserved bit, the run asks `Host::spurious`, and runs the VP again where the tables allow the access by now. For one with it, it asks `Host::malformed`, and hv stops where one of its own entries explains the bit. The glue answers both from a walk of the partition's nested tables, `spurious` with hv-ept's verified `child::fault_in`, and `malformed` with hv-paging's verified `npt::fault::malformed_in` | Review; hv-vp's run tests, with mock tables; TRUSTED: the DispatchVp glue |
| hv-vp's verified `child::own::handle` handles the exits that hv handles beside the run's own (`child::spec::host_handles`) as `child::own::spec::effect` says (#2232), through the glue's `Host::xsetbv`, `clear_xss`, and `ibpb`, which load into the CPU the XCR0 and IA32_XSS that it set and issue the IBPB that it takes, and `has_ibpb`, which says whether the CPU has IBPB. That it calls `ibpb` for each IBPB that it takes, and only then, is verified (`child::calls`, #3026). `Host::leave` changes only the switched MSRs and the XSAVE area's content (#1741). hv-vp's run handles the control-register accesses and IA32_DEBUGCTL's writes itself, and the MTRRs, IA32_MTRRCAP, and SYSCFG where the policy covers them (`child::mtrr`), with `Host::syscfg`, whether the CPUs have SYSCFG, which the glue gives by the root backend's vendor | Review; TRUSTED: the DispatchVp glue |
| DispatchVp runs a VP only on a CPU that passes both checks, the model's `child_cpus` where boot's record takes those CPUs (`Boot::runs_children`): `mitigation::runs_children` reads the answer that hv-vp's verified `Enumerated::runs_children` gave against the bootstrap processor's record, `world::xsave_same` compares the CPU's enumeration of the state that hv switches with the bootstrap processor's, and hv-vp's `dispatch::cpus` proves that the model's set and its refusal (`hypercall::unavailable`) are exactly those of the CPUs that pass both (#2231) | Review; TRUSTED: the DispatchVp glue, the speculation-mitigation glue |
| The root's block is loaded again after a run, which leaves no block current | Review; vmx-root-payloads' `world` case |
| The run page stays root RAM while the VP exists, and its inputs are read once each | CreateVp's verified frame checks; review. hv-vp's verified `page::rewrite` writes the register page (#774) |
| The switch carries XCR0, the children's XSAVE state, the switched MSRs, CR2, DR0 to DR3 and DR6, with IBPB both ways. Which state must switch is verified (`lemma_filter_switched`, T6's `lemma_disjoint`), and so is each backend's own switch: of CR2, DR0 to DR3 and DR6, and under SVM of the SYSCALL MSRs, too (its `Processor::enter`, #3017, #3026). The glue's contracts say what it loads and saves (`switch::held`), and hv-vp proves from them that the VP runs on its own values, which hv-spec's VP has (T6, `switch::finds::run`) | TRUSTED: the DispatchVp glue; the `world` case |
| The switched MSRs' values that an entry loads are ones that the CPUs take; a run leaves an XSAVE area that XRSTORS takes, or ends as a shutdown; and every parked VP's XCR0 and XSAVE area are ones that the CPUs load, as `Host::enter` requires | Verified: hv-vp's dispatch checks the first two (`exits::msrs_loadable`, #1694; the header's check after each run, #1707), under the rules that the glue passes: 5-level paging as the bootstrap processor reports it, and STAR's bits 31:0 reserved under VMX (TRUSTED: the DispatchVp glue); and it keeps the third as the records' invariant (`Record::parkable`, #1741), which the VP port's writers keep too (#1728) |
| The shootdown's `enter` runs before every entry, with the nested root of the block that the run then enters | The protocol is verified (#691); each entry uses up the token of a check, by its CPU, of its block's nested root (hv-virt's `Processor::enter`, #3021), which hv's glue makes only where that check passed (TRUSTED: hv's EPT invalidation glue). For a child's entries, hv-vp's run proves that the root that it hands `Host::refresh` is its block's (#2375). For the root's, its run loop hands its own block's root, by review; shootdown-smoke |
| An NMI exit, one that hv gives up included (`Processor::given_up`, #3184), reaches hv's handler before anything unblocks NMIs: under VMX, the backend's `take_nmi` raises vector 2 (#1713); under SVM, #VMEXIT leaves the NMI pending and STGI delivers it, so `take_nmi` does nothing | Review; hv-vp's host tests; child-smoke, where hv gives up a kick's exit under VMX and still takes the kick |
| The CPUID table is recorded before the directory starts, and `world::start` runs once | Review; boot-smoke |
| A dispatch refused at the entry checks leaves the dirty fields and the pending event alone | Verified: the both-pending refusal (#881) comes before `Host::inputs` reads the run page; the refusals of 32-bit PAE paging, of the entry checks, and of a first delivery that VM entry would reject come before `take_event` takes the pending event, and `restore` puts back what `inputs::take` replaced (#943); and a refused DispatchVp leaves the VP's view unchanged (#980). A stage B VP's latched state that fails the checks is refused the same way, after the latch hold put the record back and wrote nothing of the VP's history after the timer's expiry (`latch::latch_hold`); each refusal once the dispatch holds the VP, all but a shut-down VP's, hands the T5 hook `Host::unchanged` the record as the dispatch found it and as it parks it, which `Refused::ok` requires to agree in every place, with `redo_pic`, and a latch hold's refusal to be `Invalid` with no such write (#2239). That the VMM's inputs stay untaken is proven only for `dispatch::took_inputs`, the dispatch's one call of `Host::took`: review, and the refusal tests, cover a direct call |
| While a dispatch runs a VP, only the event that it injects leaves the VP's slot for good, and none does while the dispatch reads the slot; a slot's events are the model VP's pending events | The first is verified for the other CPUs' writes: a write that clears a slot's event bits needs the seal of the slot's words, which the dispatch takes from its claim, and the run holds (`child::held::Last`), to read the words (`HeldBus::snapshot`, `HeldBus::reread`) and to take the event that it injects (`HeldBus::take`, #3030). That the run itself takes no other event for good is verified: its log of the words' writes (`child::Last`'s `writes`) ends as its steps ask (`Steps::writes`, #3292). The second is TRUSTED, with the event that a plan holds between a take and the give that puts it back (#3293): the DispatchVp glue's row, on main (#774), with the link to the model VP's events, which the snapshot's call site in `child::run` uses: before each entry, the run proves that it planned the entry from the snapshot of the slot's events, whose words stand for the slot's ghost events and show them, with blocking that agrees with hv-spec's of the record's view with those events, and that its injection is `plan`'s choice from them, but for an interrupt that the record's CR8 holds back (#2701) (`Host::planned`, `Planned::ok`): `lemma_plan_injects_first`'s premises at the VP's level. With the row's link, a fresh injection is the model's injection of the VP's first pending event that it can take, and there's none while the entry delivers the record's pending debug exception first (world-switch); review |

Nothing checks:
- that the glue's part of the switch does what its contracts say: `enter`, `leave`, `xsetbv`, and `clear_xss` say of a
  token for the CPU that it holds the VP's values during the run, and the root's after it (`switch::held`), which hv-vp
  builds on, but they're trusted, and only the `world` case tests them. The rest of the switch is the backend's: under
  VMX, CR2, DR0 to DR3, DR6, the general registers, IA32_SPEC_CTRL, and the ones that VM transitions switch, and under
  SVM, all that it switches, among them the SYSCALL MSRs and KernelGsBase, which the glue copies into the block and
  back. The backend's entry says that they switch, on the contracts of its own trusted stubs (#3017), and hv-virt's
  `Processor::enter` says so, too, for a child, of each of these but DR6, and under SVM, RIP, RFLAGS, and IA32_DEBUGCTL.
  From the two, hv-vp proves that a child runs on the registers of hv-spec's VP, but for those few, the bits of CR0 and
  CR4 that hv owns, the XSAVE components that the VP's CPUID hides, and IA32_SPEC_CTRL and IA32_DEBUGCTL, which the
  model doesn't hold, and which are the VP's own in its record. That takes one premise: that a record can have what the
  CPU holds of a VP at each exit (T6, `switch::finds::run::lemma_finds`);
- the capabilities assumption above;
- the watchdog's calls and `park_if_stopping` (#1093) in the child loop's `entering` and `exited` hooks, and hv's
  NMI handler that its `nmi` hook runs, which #774's glue makes, with the child loop's `Stop::MachineCheck` sending
  #MC to the fatal path (#1035) and the exits counted: review only;
- that DispatchVp returns to the root as the model's step does where hv shuts down a VP whose
  XSAVE area XRSTORS wouldn't take, which has no step by decision. And of
  a dispatch, that the records that it saw are the VP's own, that its VP sleeps where the model's does, and that the run
  checks for 32-bit PAE paging before each entry (#3032). All of this is code and review, as
  [theorem coverage](theorem-coverage.md#t7-hypercall-correctness) says;
- the premises of the T7 refinement of the run's steps, which is on main and builds on #912's mapping too (#2231): that
  what hv reads of the host for the exits that take steps of their own is the model's, and that what the host answered
  the run of an exit, which the run's log has, is the partition's (`switch::follows::spec::answered_by`), which hv's
  DispatchVp glue promises (#2938, #3292). That the run forwards, serves, or refuses an exit by those answers, and
  writes a stage A VP's slot's event words and a stage B VP's APIC side only as its steps ask, is proved
  (`switch::follows::told`, `Steps::writes`, #3292). The rest is open: the cross-CPU part of a flush wait's end,
  and of a stage B VP's events and registers during it and between the run's other steps, and that a VP whose call hv
  serves waits for no flush already (#2820).

## Hypercall entry

`hv/src/hypercall.rs`: the glue (#679) and the hookup (#749), both on main. Of the pieces it composes, the dispatcher
(#375 to #383, #386, #390, #408, #589, and #755), the partition and memory calls' forwarders (#609, #611), and the VP
calls' adapters (#675 fits the forwarders and the Stats counts to them, #676, #683, #700, #709, #715, #791 and #792
decode the calls, and #793 implements `VpCalls`), with #1028 and #1085 above them, are on main, and so are the adapters
for the root's EPT (#680), children's EPTs, and the root's identity domain (#678), the partition table's shootdown port
over hv-shootdown (#691) and its glue (#701), the VP records' state, the slots' events, and the partitions' MSR policy
(#1298), hv's directory of the children's VPs over its pool's frames (`hv/src/world.rs`, #1299), the children's filter
(#1302), the VP port's first layers, with #810's control block, built and verified on two trusted primitives (#821), the
policy (#845, #847, #857, #858), the register layers (#865, #867, #873, #875, #882, #888, #891), the VP state's and
CPUID's (#898, #903, #905, #907), TranslateGva's walk over the child's memory, with its tests (#1290, #1294, #1297,
#1300, #1301), the rest of the VP port: its register page, state, frame helpers, entry readers, proofs, and
implementation (#1310 to #1314), and the blocks glue, hv's side of its `Blocks`, which builds a child VP's control block
on hv-vmx's verified `Block::new` (`world::Frames`, #1358), and the glue's side of Stats' exits and frames scopes, which
the dispatcher serves (#1108): `stats::exits()` and `Table::census` (#1123, #679), which #749 implements over
`Partitions::census`. So is DispatchVp (#774).

- **Boot, on the bootstrap processor**, in two phases (#749's `main`):
  1. On the entry identity map, before `paging::build`, after `frames::table`, `vtd::start` or `amdvi::start`, whose
     driver keeps the root's identity-domain bound that `vtd::bound` or `amdvi::bound` takes from the frame table
     through hv-mm's verified `FrameTable::domain_bound` (#2336), and `root::build` or `root::build_npt`:
     `frames::start` sizes the deposit pool
     with hv-mm's verified `frames::pool_size` (#1367), takes the table and returns the run-time frames.
  2. After the APs are online and `vmx::share` or `svm::share`, before `root::share`: `vtd::log_faults` or
     `amdvi::log_faults`, then `hypercall::start`.
     That checks that the boot pool covers the partition cap (whose per-partition budget counts the VP port's entries,
     #1374), starts the shootdown generations, the children's world switch and the VP directory, and
     builds `Partitions` under the PARTITIONS ticket lock, stopping hv (`stop::fatal`) if `Partitions::new` refuses
     the root's EPT or identity domain.
- **At run time, on any CPU.** The root loop's VMCALL arm calls `hypercall::vmcall`. That calls
  `hv_hypercall::vmcall::handle` with the CPU's own input and output pages, drains the DMA fault log after a
  LogRead or Stats that completed, even with an error, releases the lock, and applies the result. DispatchVp goes
  to the child run loop.
- **Verified contracts.**
  - `hv_hypercall::vmcall::handle`, which requires that the table refines a state that keeps hv-spec's invariant,
    and whose CPUs include the caller's, and ensures `handled`, with the receivers' holds that it returns, which
    `lemma_t7` makes a step of hv-spec's system, or, for a finalized child's AssertVirtualInterrupt (0303h),
    hv-spec's execution of the call with those holds (T7).
  - `lemma_return`.
  - `hv_partition::Partitions::new`, and hv-partition's calls, its `root_page` check, and `next_fault`.

| Obligation | Checked by |
|---|---|
| PARTITIONS is held from the dispatcher's first table call until the VMCALL ends, shootdowns and drains included. DispatchVp, and a call that the dispatcher refuses from its registers alone, take none, but for LogRead and Stats: hv takes the lock for their DMA-fault drain after any completion, a refusal included. A call refused at its input frame has taken the lock for the `root_page` check | Review; vmx-root-payloads' `memory` and `dispatch` cases |
| Root pages are copied through the direct map only after the verified `root_page` check, under the same hold, into per-CPU pages, with each word read once | Review; the `memory` case |
| The result goes back as `lemma_return` says: RAX (and RDX for a DispatchVp that succeeds, with the outcome of the stop that the dispatch reports, `child::Stop::outcome`), RIP past the VMCALL, as hv-vp's `root::completed` completes it (RFLAGS.RF clear, and a single step pending under RFLAGS.TF unless the root's IA32_DEBUGCTL.BTF is set, `abi::past_vmcall`), RCX for a rep call that continues, #UD from the root's user mode. The model's root `DEBUGCTL` is the root vCPU's IA32_DEBUGCTL in its control block (`Reg::DebugCtl`): under VMX, the VMCS's guest IA32_DEBUGCTL, which VM entry loads and VM exit saves. The root's intercepted WRMSRs set it (root-vmx's `Outcome::DebugCtl`), and its runs may change it (a #DB clears BTF), as `env::run` allows. Under SVM it's hv-svm's block field beside the VMCB, since the VMCB has LBR virtualization off, so VMRUN doesn't load it: the trampoline loads it where it isn't 0 and reads it back after #VMEXIT, and the block takes BTF's clear from the read-back (`Block::conclude_switch`), so its BTF follows the processor's, as under VMX | Review; the `dispatch` case |
| The table starts once, on the bootstrap processor, before any VMCALL, in `Partitions::new`'s required state, with the directory's CPU numbering | Review; vmx-smoke's partition-table line |
| The DMA drain after LogRead or Stats runs under the same hold, through `next_fault` | Review; vtd-dma, vtd-takeover |

TRUSTED.md's "hv's hypercall glue" row, on main with #679, covers the lock, the root-page copies, and the VMCALL's
result; #749 widened it with the table's start and the DMA-fault drain after LogRead and Stats, and #1659 with
`Partitions::new`'s premise that the children's address spaces' bound is at most the VP directory's for nested roots.
Nothing checks:
- that the glue's ghost `pre` is the state that the table refines with the invariant, an induction from
  `Partitions::new` through the verified calls that holds only if nothing else touches the table. It's review only,
  and no proof composes T7 over the run loop yet;
- that the exit's instruction length is the VMCALL's;
- the rep deadline (liveness).

## T4 for the caches that the CPUs really hold

hv-spec states T4 over modeled caches. What the CPUs really cache is hv-hwspec's `TlbState`, which hv-paging
models from each EPT's memories since a flush (`tlb_ok`). hv-partition puts it within hv-spec's TLB (#962, #971,
#986, and the O1 table line: #1010, #1016, #1023 and #1030):
- `cpus_ok`: what each CPU caches is what hv-paging's model allows for its live pairs, with the quarantine as the
  tables that hv dropped and hasn't released (`dead`). `partition::o1::cpu`'s lemmas keep it through every step:
  - the CPU's fills, evictions and INVEPT;
  - its protocol steps;
  - hv's EPT changes, new generations, and releases.
  The table's invariant gives those lemmas what they take of each EPT: each EPT's history is disciplined from
  every generation's start (`discs`), and the table below lists the rest.
- `lemma_o1_reads`: then each translation that a CPU may use for the partition that it runs is one that
  `o1_read` allows, and `lemma_t4_o1` puts it within `st.cpus[c].tlb`. It reads the CPU's cache through the cache
  model's read side (`used`, `linear`), in the CPU's context, whose tags must stand for the partition's root
  (`current`), as they always do under VMX, whose tags are the roots. `Model::caches` for the table is these
  hypotheses (#956).

| Obligation | Checked by |
|---|---|
| Each CPU runs each partition with an EPT pointer that locates its EPT's root: 4 levels, with the capabilities that hv's tables need (`eptps_ok`) | hv-vmx proves that each entry's pointer has four levels and the root that the CPU checked (`Prepared::ok`, #3021). Review that it's the partition's root, and of the capabilities; vmx-smoke, root-smoke |
| Physical memory holds each partition's current EPT memory, and reads the tables that hv dropped and hasn't released as not present (`mem_ok`) | The two physical-memory facts of "TLB fills" (#1002) |
| Distinct partitions' EPT roots differ, so a CPU's fill for one partition caches nothing tagged as another's (`lemma_cpu_fill`'s premise) | Verified: a child's root table is one of its own tables, and `Partitions::new` checks that the root's is one of hv's frames, which no call takes (`lemma_roots`, `lemma_fill_tags`) |
| The tables that a call drops from an EPT join the quarantine, `dead` (`lemma_cpu_call`'s premise) | Verified: every table that a partition's changes dropped since hv last released its quarantined tables is quarantined with it (`drops`, in the table's invariant). An unmap drops only tables that it unlinks, which the quarantine takes; changes of rights, maps and the root's changes drop none |
| When hv releases a dropped table, no memory of its EPT since the wait's generation began reaches it (`lemma_cpu_release`'s premise) | Verified: the quarantined tables are in no memory of their EPT from the start of the partition's generation on (`unreached`, in the table's invariant), so walks from there visit none of them (`lemma_release_ok`) |
| Each CPU's trace through a hold of the table's lock, which `lemma_system_hold` takes (`hold_trace`): the CPU's cache and protocol steps, from its state at the hold's start to its state at the end, with the CPU holding no pair of a partition that the hold created, which has no VPs yet, and running, at each fill, a partition of the table at the hold's start or end; and each IOMMU's trace through the hold, handed to `o1::hold::units` (`traced`) | TRUSTED: hv's caches through a hold, for the CPUs (world-switch), with the protocol's states from the port's tokens, and hv's IOMMUs through a hold, for the IOMMUs (vtd-iommu, #1535). The traces take H1 and the two timeline premises of "TLB fills", which stay hypotheses there. `o1::hold::build` builds the rest from facts that hold step by step (#1320): the timeline from the tables and the memory current at each step (`Partitions::timeline`), the tables that the hold dropped (`hold_drops`), and the trace segment by segment, one step each (`CpuTrace::single`), such as a port call's protocol step, or the fills and evictions between two of them, each segment followed by the next (`CpuTrace::then`, `lemma_then`) keeping to the timeline and to H1 when each does (`lemma_timeline_then`, `lemma_hold_ok_then`) |
| While no CPU holds the lock, from the run loop's start on, each CPU's cache and its protocol state, and each IOMMU's caches, change only by steps that keep `system_ok`: a CPU's fills, evictions, and guest entries (`lemma_system_fill`, `lemma_system_evict`, `lemma_system_run`), its protocol steps (`o1::steps`), and an IOMMU's fills and evictions (`lemma_system_unit_fill`, `lemma_system_unit_evict`). And an IOMMU's requests in flight change only by those that it admits and those that complete, which keep `pending_ok` (`lemma_pending_step`) | TRUSTED: hv's caches through a hold, hv's IOMMUs through a hold, and hv's AMD IOMMUs through a hold (#3179) |
| At the end of a hold of the table's lock, each CPU that runs a partition runs the one that hv-spec says, in the context of its next or last VM entry, with that partition's EPT pointer, and hv-spec's CPU is the protocol's (`abs_cpu`): `system_ok`'s running clause, which `lemma_system_hold` takes | Verified for hv-spec's view of the CPUs' caches: when a call returns, hv-spec asks of them only its invariant (`caches_settle`), so the run loop takes each CPU that is inside the partition that it runs to be the protocol's (`settle`), and the table runs that state, whose invariant holds (`lemma_settle`, #1544): such a CPU meets hv-spec's invariant for its cache by the protocol's (hv-shootdown's `lemma_cpu_tlbs`), and the others keep theirs. hv-spec's state is the table's view, which keeps every child VP `Idle` (`wf`) and as the lock holder last read it (`Vps::vps`), with what the dispatches run and ran laid over it: their VPs `Running`, their CPUs in the child, and each VP's registers, activity, events, and window request theirs, as are the marks that a child's remote flush leaves until the marked VPs enter, and the flushes that wait, the table keeping which VPs there are, their run pages and CPUID tables, and a child's VPs in setup (`runs`, which `unrun` undoes; the table runs each state that it refines, `lemma_unrun`, #2438). A call (`vmcall::handle`, `Partitions::write_page_msr`) takes and leaves the table's own view (`refines(pre)`, `inv(pre)`), in which no CPU is inside a child. The machine's state agrees with it in all that the table's lock guards (hv-spec's `system::lock::guarded_alike`), before the call and after it: every step that doesn't need the lock keeps that (`system::lock::proofs::lemma_step_alike`), and so does the holder's step, taken from the view, as its call's contract has it, and from the machine's state: a VMCALL's (hv-hypercall's `vmcall::proofs::lock::lemma_alike`, which also has hv-spec allow the machine the call), a page MSR write's (`lemma_page_write_alike`), and an MTRR write's (`lemma_retyped_alike`). Each call leaves a view that keeps hv-spec's invariant, which the next call's contract asks for. A VMCALL starts from that view with its own root VP as the machine has it (`lemma_next_call`), so T7's premise that its CPU runs the root at CPL 0 is one on the machine. So the table runs the state that the hold leaves, whose invariant hv-spec's steps keep (`lemma_runs_alike`, #3054). hv-spec takes DispatchVp's step by the dispatch's first `shootdown::enter`, and the exit that ends the dispatch (`exit::to_root`, or `exit::halt_stop` after a stage B VP's HLT or an EOI for its VMM) after that enter and by its park, where its slot is released, both where hv decides them (`lemma_system_unlocked`, #2438, #3054); from either to the CPU's next `shootdown::enter`, hv-spec and the protocol have the CPU in different partitions, and the clause asks nothing of its context, as #1199 relaxed it between two partitions (`running_ok`). The run loop's protocol steps (#1206) can't carry the clause through a hold: `system_ok` doesn't hold partway through one, and the hold's call moves the generations and the history that `abs_cpu` reads. `lemma_running_hold` (`o1::hold::system`) assembles the clause: given each CPU inside the partition that hv-spec has it run at the hold's end as one that stayed inside it through the hold, in the VP of the hold's start and with its context's EPT pointer (the holder, inside the root, and a CPU still in its dispatcher since an exit), or that entered it during the hold, with its EPT pointer, it gives the clause for the settled state, which hv-spec allows when the call returns (`caches_settle`), a CPU that stayed keeping the start's, since its partition has an EPT (`caches::lemma_running`) whose pointer the hold keeps. `lemma_system_call` puts these together for a whole hold. TRUSTED (hv's run loop through a hold, its clauses (3) and (4), #3054): what changes hv-spec's state during a hold: the holder's own step, and what happens without the lock, which leaves what the lock guards as it is and keeps hv-spec's invariant, as hv-spec's steps that don't need the lock do (`system::lock::needs_lock`), such as DispatchVp's entries and children's exits to the root, each where hv decides it, as above, and ordered as "Transitions and the abstraction" says; that the VP whose slot a DeleteVp or a SetVpState holds is idle meanwhile, since only a dispatch that holds the slot runs it; and each CPU's case at the hold's end, stayed or entered, as `lemma_running_hold` takes it. hv-vp's `dispatch` parks the VP's slot before it returns, so another CPU can dispatch or delete the VP before the root's next `shootdown::enter`, so the exit to the root is taken by the park. The ruling on #2233, which the owner ratified on 2026-12-22 (#2100), took it at the park; since #3054, it may come before, where hv decides it. The slot's release stays where it is. Proved: each entry's EPT pointer is that of the root that `shootdown::enter` took (hv-vmx's `Prepared::ok`, #3021), its block's nested root (hv-virt's `Processor::enter`), which hv-vp's run hands over for a child's VP (`Host::refresh`'s precondition), and the root's run loop, which is glue, for its own block (`nested_root()`). What TRUSTED.md states already: the block is the dispatched VP's, of the child that `refresh` enters, whose nested root is the child's EPT root, by the token of it that hv-vp's run hands `refresh` (hv-partition's `NestedRoot`, #3021), which the child keeps while it lives (the DispatchVp glue's row), or the CPU's own root vCPU's, whose nested root is the root EPT's (the root partition's row). A CPU's context there is its last VM entry's until `shootdown::enter` puts it inside the next partition, and its next entry's from then on, even once another control block is current: after a child's exit, `dispatch_vp` makes the root's block current before the root's next `shootdown::enter`, while the CPU is still inside the child, though hv-spec took it back to the root by the dispatch's park, and a root CPU's dispatcher makes a child's block current before the child's enter. The hold's own hv-spec steps, the call's and the other CPUs' VP switches, see the caches as the hold's start left them, which none of their guards reads, so settling them only at the hold's end is sound |
| Each of the root's holds of the table's lock outside a VMCALL's, for its MTRR accesses (`root::mtrr`), keeps `system_ok`, as `lemma_system_hold` takes a VMCALL's, given the running clause at the hold's end | Verified: each call starts from a state that the table refines, with hv-spec's invariant (`retype_root`'s `refines(pre)` and `inv(pre)`), which `system_ok` at the hold's start gives while no CPU is inside a child (the run loop's induction, which the composition carries, trusted in v0), and ensures `kept` (#1273), which chains through a hold (`lemma_kept_trans`); an MTRR write's state, `retyped`, is two `Invalidate` steps of the root from the call's, which keep hv-spec's invariant (hv-partition's `lemma_retyped_run`). TRUSTED (hv's run loop through a hold, its clause (2)): the hv-spec steps that each hold takes, an MTRR read's none and an MTRR write's those two; the DMA-fault drain runs within a VMCALL's hold and keeps every state that the table refines. The running clause at the hold's end is the row above's. While another CPU is inside a child, the write's two `Invalidate` steps leave the machine's state alike `retyped`, the call's, in all that the table's lock guards, whatever the other CPUs do between them (`lemma_retyped_alike`, #3054), so `lemma_system_call` takes this hold, too. DispatchVp's holds are cases of it as well: its WRMSR of a page's MSR (`page_msr`), the child's exit in the machine, which sets the page that the call sets (`lemma_page_write_alike`), and its parking of a shut-down VP (`park_shut`), which changes nothing that the lock guards. TRUSTED (its clause (4)), as the row above says: how `page_msr`'s holder got inside the child, where it still is at the hold's end; the run's refinement takes `page_msr`'s access as the model's `page_access` step on the VP, which changes only its registers (`switch::own`, #2231), so what is left of its place in DispatchVp's sequence is this hold's |
| At the run loop's start, what `lemma_system_start` (#1316) takes besides the table that `new` built: the shootdown protocol's state (`protocol_ok`, `agrees`), with no CPU in a partition or holding a pair; no CPU caching anything, since no mapping tagged with an EPT root exists before the first VM entry; the EPT pointers (`eptps_ok`); and `memory_ok`, which is H1 at the start and the IOMMUs' caches at takeover | `lemma_system_base` (#1324) builds it from boot's state, in `main`'s order, which review checks: the table: the composition takes the state of boot's record, `st` (`Boot::state`), an initial state of hv-spec (`init(st)`) with boot's parameters (`lemma_state`; `lemma_system_boot` applies `lemma_system_base` at it, #2390), hv's frames, the partition cap, the port's generations, CPUs 0 to the VP directory's count, and hv's fast paths at the TSC's frequency that boot calibrated (hv-partition's `fast_paths_at`, whose platform meets hv-spec's `inv_platform` by `lemma_fast_paths_platform`), which the table that `Partitions::new` builds from the same parameters refines (its `refines(st)` for every such `st`), with `settled(ROOT)`, and its port's view at the protocol's start (`agrees(start_state(cpus, ids))`) from hv-vp's `Table::new` and hv-shootdown's `start_state` (`lemma_start_state`), all verified, which `hypercall::start` builds before any root vCPU first enters (TRUSTED: hv's hypercall glue); hv-spec's CPUs: `Partitions::new` refines only states whose CPUs are 0 to the VP directory's count, every listed CPU, which `world::start` and `shootdown::start` both count where `hypercall::start` passes them the same CPUs and the same identifiers, the partition cap, at least 1 (review), which are the model's CPUs, as the abstraction above takes them: the protocol's members that run guests make the steps, and every other listed CPU, a parked SMT sibling or one that can't run guests, stays in `init`'s root VP outside every partition, making no step (TRUSTED: hv's run loop through a hold, its clause (1)); no CPU caches anything: for each CPU that enters VMX operation, `hv_vmx::cpu::enter` starts from a record that only an INVEPT of all contexts gives (`cpu::cached::drop_all`), and that it comes right after VMXON is by review, `cached()` being the EPT roots under which the processor may cache guest-physical or combined translations, each of which hv-hwspec's TLB model (TRUSTED) tags with one (`GuestPhysCached::eptrta`, `CombinedCached::eptrta`), so both sets are empty (the cache model's `tagged(.., |r| false)`, which `lemma_system_base` takes for each listed CPU), and they stay so until a VM entry, since root operation fills nothing tagged with an EPT root, over the whole window from `cpu::enter` to the CPU's first VM entry, its root vCPU's first entry, in which each CPU's `vmx::start` and the bootstrap processor's `hypercall::start` run in VMX root operation (TRUSTED: hv's caches through a hold; builds with test-vmx or test-child, which run guests at bring-up before `hypercall::start`, are left out); under SVM, each CPU's ASID pool starts owing a flush of every ASID (hv-svm's `cpu::enable`), so nothing in what its processor caches stands for any nested root (`Caches`' `lemma_new`), which is the cache model's `tagged(.., |r| false)` for `NptCache`, and nothing does until its first VMRUN, which flushes every ASID; and every listed CPU, which `lemma_system_base` takes this for, does one or the other, one that never runs a guest too, since hv starts no root otherwise (hv-smp's `startup::check`, #3107); the EPT pointers (`eptps_ok`): the root's, as the EPT-pointer row above checks; `mem_ok`: `lemma_system_base` takes `agrees(pm, ept_history(ROOT).last())`, H1 for the root EPT's last memory at the start, a hypothesis, as in "TLB fills", and gives `mem_ok` from it, since the table that `new` built has no child and nothing quarantined; and the IOMMUs: the domain that hv-iommu's verified `boot::start` returns, which it ensures `wf()` (#451), its memory agreeing with physical memory at the start (`agrees(pm, domain.memory())`, H1's IOMMU analog, a hypothesis), and boot's takeover traces (`taken`, #1321), the takeover row in "TLB fills" (vtd-iommu). What's left is review of boot's order, of the record's fill ("The start"), and of the run loop's glue's statement of the CPUs (#2233), and, as hypotheses, H1 and its IOMMU analog at the start |
