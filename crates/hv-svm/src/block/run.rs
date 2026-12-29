// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Running a block's guest on the processor that runs this code (V10; docs/architecture/
//! svm-control-blocks.md, "Entry and exit"), and what the run path puts back of a block.
//!
//! `Block::run` enters the guest through hv-intrinsics' VMRUN trampoline, at the block's VMCB. What
//! the run leaves there is what hv-hwspec's model of SVM's world switches allows (`spec::run_frame`):
//! #VMEXIT, or a VMRUN that its checks refuse, writes the state that VMRUN loads and what it
//! reports, and the trampoline's VMSAVE the state that VMLOAD moves; after a shutdown, the whole
//! state-save area and the interrupt words are undefined (`svm::state::shutdown_frame`). The values
//! are unspecified, so the run path checks them after the exit, and it clears again EXITINTDATA and
//! EVENTINJDATA, which the APM names without saying what writes them. The guest's general registers
//! but RAX and RSP, which the VMCB holds, come back in the block.
//!
//! The run path takes a snapshot of the block once it has composed an entry (`Block::snapshot`),
//! and puts it back where the run leaves nothing to keep (`Block::put_back`): a gated entry, which
//! ran nothing; a VMRUN that its checks refused, which may have rewritten the save area; a
//! shutdown, whose save area is undefined; and an exit whose state fails the checks.

use core::sync::atomic::AtomicU32;
#[cfg(verus_keep_ghost)]
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_keep_ghost)]
use hv_hwspec::svm::exit::{VMEXIT_INVALID, VMEXIT_SHUTDOWN, save_defined};
use hv_intrinsics::svm::{Entry, Gprs, Kick, Switch};
#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::block::spec::IA32_XSS;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::Reg;
use hv_virt::guest::Segment as Name;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_virt::held::keeps;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

#[cfg(verus_keep_ghost)]
use super::entry::spec::{controls_ok, entered, rflags_fixed, spec_ctrl_ok, valid, vm_ok};
use super::{Block, Controls, RFLAGS_HELD, SVME, page_mut};
#[cfg(verus_keep_ghost)]
use crate::asid::Slot;
#[cfg(verus_keep_ghost)]
use crate::asid::spec::paging;
use crate::asid::{Assigned, Tag};
use crate::bits::bit;
#[cfg(verus_keep_ghost)]
use crate::cpu::State;
use crate::cpu::{Cpu, Permit, Vmrun};
#[cfg(verus_keep_ghost)]
use crate::filter::proofs::lemma_icr_exits;
use crate::view;
#[cfg(verus_keep_ghost)]
use crate::vmcb::Vmcb;
#[cfg(verus_keep_ghost)]
use crate::vmcb::spec::zero;
use crate::vmcb::{Control, Save, Segment};

mod debug;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod regs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use debug::DebugRegs;

verus! {

/// What the run path puts back of a block (`Block::snapshot`): all that the block holds but its
/// VMCB's address and the bytes after the VMCB's state-save area, which neither an entry nor a run
/// changes.
pub struct Snapshot {
    control: Control,
    save: Save,
    gprs: [u64; 16],
    dr: [u64; 4],
    debugctl: u64,
    pending_debug: u8,
    sysenter_cs_high: u16,
    sysenter_esp_high: u32,
    sysenter_eip_high: u32,
    reserved: [u8; 8],
    svme: bool,
    controls: Controls,
}

/// One VMRUN as hv prepared it (`Runner::prepare_entry`), which the VMRUN uses up: its permit, which
/// the processor's steps before it filled in; the block as hv composed the VMRUN from it, `taken`;
/// and whether a step is armed. What a VMRUN asks of them is `Prepared::of`.
pub tracked struct Prepared<'a> {
    pub permit: Permit<'a>,
    pub ghost taken: Block,
    pub ghost armed: bool,
}

impl Block {
    /// Executes VMRUN for the block's guest on this processor, through hv-intrinsics' trampoline
    /// (`Cpu::vmrun_guest`), unless `gate` holds a value other than 0, with the mitigations
    /// that `switch` turns on, and kicking this processor itself with `kick`, and returns at the
    /// guest's next #VMEXIT (§15.5, §15.6). The VMCB then holds what `spec::run_frame` allows, and
    /// nothing else of the block changes. The guest's general registers but RAX and RSP, which the
    /// VMCB holds, go in and come back in `gprs`, and `debug` stands for DR0 to DR3, which stay in
    /// the processor. A gated entry changes nothing of the block.
    ///
    /// It's hv's only VMRUN of a block, and each uses up what hv prepared for it on this processor,
    /// `cpu` (`Prepared::of`): the VMCB is the one that hv composed, and its ASID and TLB_CONTROL
    /// are the ones that the processor's pool gives for its nested root, after the processor's check
    /// and its take of its flush request. The VMRUN gives back a record of itself, for the
    /// processor's ASIDs (`Cpu::exited`), and a gated entry gives none. What hv prepared also has
    /// the block's guest intercept NMIs, and physical interrupts too if the block is a child's, so
    /// the VMCB does, as `Cpu::vmrun_guest` asks, with its filter's intercept of the x2APIC ICR's
    /// writes (`proofs::lemma_prepared_controls`, `filter::proofs::lemma_icr_exits`).
    ///
    /// The record also says from which view of the block hv composed the VMRUN, what the guest
    /// found in the processor's registers, if it ran, before any event that the VMRUN injects, and
    /// what it left there, if the exit defines that (`regs::found`, `regs::left`): the VMCB's, by
    /// hv-hwspec's model of SVM's world switches; the general registers but RAX and RSP in `gprs`,
    /// which the trampoline loads and saves; DR0 to DR3 in `debug`, which stay in the processor;
    /// and IA32_SPEC_CTRL and IA32_DEBUGCTL, each where `switch` takes it, in `switch`, which the
    /// trampoline loads from and saves to, or, where the processor moves IA32_SPEC_CTRL itself, in
    /// the VMCB. Where `switch` doesn't take IA32_DEBUGCTL, the guest runs with hv's 0. Of any
    /// general register, that's the part that the guest's mode has at that point (hv-hwspec's
    /// `regs::gpr_held`), since the rest is undefined there. The record also keeps what hv handed
    /// over and got back, as a whole (`Vmrun::given`, `taken`), which says nothing of the
    /// processor. If the guest ran, the VMRUN adds its run to the processor's (`Cpu::spec_runs`),
    /// so that no run is missing there. `cpu` is there for these alone. Of `switch`, only the
    /// guest's value of each MSR that it takes changes (`spec::switch_kept`).
    ///
    /// In the registers that hv switches itself and hv-svm leaves alone (`regs::spared`), which no
    /// world switch of SVM's moves and the trampoline doesn't touch, the guest found what the
    /// processor held, which `held` says, and `held` then says what it left. The record has both
    /// (`Vmrun::had`, `has`). It left XCR0 and IA32_XSS as it found them, where the VMCB has XSETBV
    /// and the guest's writes of that MSR exit (`regs::unwritten`).
    ///
    /// # Safety
    ///
    /// As `Cpu::vmrun_guest`'s, for the block's VMCB at its physical address, with the controls
    /// that the block holds there, with `child` as the block's placement says (`Block::new`), and
    /// with `icr` the word of the block's filter that holds the bit for the x2APIC ICR's writes
    /// (`Filter::icr_word`): the block is a child's if its nested root is one of hv's children's,
    /// and the processor reads that word in the filter's MSRPM at the address that the VMCB names
    /// (`Filter::msr_in_memory`), in a frame of hv's guests' filters (`Filter::new`). `debug` is
    /// this processor's.
    #[allow(clippy::too_many_arguments, reason = "the VMRUN's, its registers, and what it uses up")]
    unsafe fn run_raw(
        &mut self,
        gprs: &mut Gprs,
        debug: &mut DebugRegs,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
        cpu: &mut Cpu,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: (Entry, Tracked<Option<Vmrun>>))
        requires
            prepared.of(*old(cpu), *old(self), *old(switch)),
        ensures
            *final(self) == (Block { perm: final(self).perm, ..*old(self) }),
            final(self).perm@.ptr() == old(self).perm@.ptr(),
            final(self).perm@.is_init(),
            regs::passed_on(r.1@, old(held)@, final(held)@),
            r.0 is Gated ==> {
                &&& final(self).page() == old(self).page()
                &&& final(cpu).spec_runs() == old(cpu).spec_runs()
                &&& r.1@ is None
            },
            r.0 is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
            r.0 is Exited ==> (r.1@ matches Some(v) && {
                &&& v.cpu() == prepared.permit.cpu()
                &&& prepared.permit.given() == Some(v.with())
                &&& v.code() == final(self).page().control.exit_code
                &&& v.info2() == final(self).page().control.exit_info2
                &&& v.guest() == prepared.taken.guest()
                &&& final(cpu).spec_runs() == if v.code() == VMEXIT_INVALID {
                    old(cpu).spec_runs()
                } else {
                    old(cpu).spec_runs().push(regs::run_of(v))
                }
                &&& v.code() != VMEXIT_INVALID ==> regs::unwritten(*old(self), v)
                &&& v.code() != VMEXIT_INVALID ==> regs::found(
                    old(cpu).spec_caps()@,
                    old(self).page()@,
                    old(gprs).regs@,
                    old(debug).held(),
                    *old(switch),
                    v.found(),
                )
                &&& save_defined(v.code()) ==> regs::left(
                    old(cpu).spec_caps()@,
                    old(self).page()@,
                    final(self).page()@,
                    final(gprs).regs@,
                    final(debug).held(),
                    *final(switch),
                    v.left(),
                )
                &&& v.given() == regs::passed(
                    old(cpu).spec_caps()@,
                    old(self).page()@,
                    old(gprs).regs@,
                    old(debug).held(),
                    *old(switch),
                )
                &&& v.taken() == regs::passed(
                    old(cpu).spec_caps()@,
                    final(self).page()@,
                    final(gprs).regs@,
                    final(debug).held(),
                    *final(switch),
                )
            }),
            spec::switch_kept(*old(switch), *final(switch)),
            final(cpu).ran_since(old(cpu)),
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&self.controls.filter);
            proofs::lemma_prepared_controls(prepared, *cpu, *self, *switch);
            lemma_icr_exits(self.controls.filter);
        }
        let ghost (g0, s0, c0) = (*gprs, *switch, *cpu);
        // SAFETY: the caller's, for the block's VMCB at its physical address, which the block's
        // claim is on. VMRUN reads in that VMCB the controls that `spec::controls` reads in the
        // value that the block's permission holds, which is the VMCB's. They intercept NMIs and
        // MSR accesses through the MSRPM, and physical interrupts if the block is a child's
        // (`proofs::lemma_prepared_controls`), and the filter's MSRPM intercepts the x2APIC ICR's
        // writes (`lemma_icr_exits`).
        let e = unsafe {
            cpu.vmrun_guest(
                gprs,
                self.pa,
                gate,
                switch,
                kick,
                Tracked(self.claim.borrow()),
                Ghost(spec::controls(self.page()@)),
                Ghost(self.placement().child),
                Ghost(self.controls.filter.icr_word()),
            )
        };
        let ran = self.after_vmrun(
            gprs,
            debug,
            switch,
            cpu,
            e,
            Ghost(g0),
            Ghost(s0),
            Ghost(c0),
            Tracked(prepared),
            held,
        );
        (e, ran)
    }

    /// What the VMRUN that `run_raw` just executed through `Cpu::vmrun_guest`, which ended in `e`,
    /// left of the block, of `gprs` and `debug`, of `switch`, and of this processor, `cpu`, as
    /// `run_raw` describes it: `g0`, `s0`, and `c0` are `gprs`, `switch`, and `cpu` before it, and
    /// `prepared` is what it used up. hv-intrinsics' machine says nothing of these, as the VMRUN
    /// leaves them, so this states it: it touches no hardware, and it gives back the VMRUN's
    /// record, which verified code can't make.
    #[verifier::external_body]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[allow(clippy::too_many_arguments, reason = "what the VMRUN left, and what it found")]
    fn after_vmrun(
        &mut self,
        gprs: &Gprs,
        debug: &mut DebugRegs,
        switch: &Switch,
        cpu: &mut Cpu,
        e: Entry,
        Ghost(g0): Ghost<Gprs>,
        Ghost(s0): Ghost<Switch>,
        Ghost(c0): Ghost<Cpu>,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: Tracked<Option<Vmrun>>)
        requires
            prepared.of(c0, *old(self), s0),
            old(cpu).ran_since(&c0),
            old(cpu).spec_runs() == c0.spec_runs(),
        ensures
            *final(self) == (Block { perm: final(self).perm, ..*old(self) }),
            final(self).perm@.ptr() == old(self).perm@.ptr(),
            final(self).perm@.is_init(),
            regs::passed_on(r@, old(held)@, final(held)@),
            e is Gated ==> {
                &&& final(self).page() == old(self).page()
                &&& final(cpu).spec_runs() == c0.spec_runs()
                &&& r@ is None
            },
            e is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
            e is Exited ==> (r@ matches Some(v) && {
                &&& v.cpu() == prepared.permit.cpu()
                &&& prepared.permit.given() == Some(v.with())
                &&& v.code() == final(self).page().control.exit_code
                &&& v.info2() == final(self).page().control.exit_info2
                &&& v.guest() == prepared.taken.guest()
                &&& final(cpu).spec_runs() == if v.code() == VMEXIT_INVALID {
                    c0.spec_runs()
                } else {
                    c0.spec_runs().push(regs::run_of(v))
                }
                &&& v.code() != VMEXIT_INVALID ==> regs::unwritten(*old(self), v)
                &&& v.code() != VMEXIT_INVALID ==> regs::found(
                    c0.spec_caps()@,
                    old(self).page()@,
                    g0.regs@,
                    old(debug).held(),
                    s0,
                    v.found(),
                )
                &&& save_defined(v.code()) ==> regs::left(
                    c0.spec_caps()@,
                    old(self).page()@,
                    final(self).page()@,
                    gprs.regs@,
                    final(debug).held(),
                    *switch,
                    v.left(),
                )
                &&& v.given() == regs::passed(
                    c0.spec_caps()@,
                    old(self).page()@,
                    g0.regs@,
                    old(debug).held(),
                    s0,
                )
                &&& v.taken() == regs::passed(
                    c0.spec_caps()@,
                    final(self).page()@,
                    gprs.regs@,
                    final(debug).held(),
                    *switch,
                )
            }),
            spec::switch_kept(s0, *switch),
            final(cpu).ran_since(&c0),
    {
        Tracked::assume_new()
    }

    /// Runs the block's guest on this processor until its next #VMEXIT, as `run_raw` describes,
    /// with the block's registers in the processor: the VMCB's, which VMRUN and the trampoline's
    /// VMLOAD load; the general registers, which the trampoline does; and DR0 to DR3, which this
    /// loads before the VMRUN and takes back after it (`debug`), since no VM transition switches
    /// them. This proves two things (`regs::ran_on_own`) of the registers that hv-svm switches, but
    /// for the four that it changes itself around a run (`regs::covered`). If the guest ran, it
    /// found in each what the block holds for it, but in LSTAR, CSTAR, and KernelGsBase only where
    /// that's a canonical address (`regs::loadable`). And if the exit defines what the guest left,
    /// which a shutdown doesn't, hv got that back in each: the block then holds it, but for
    /// IA32_SPEC_CTRL, which hv takes from `switch` only once it has checked it (`regs::handed`,
    /// `conclude_switch`). Of a general register, both speak of the part that the guest's mode has
    /// at that point (`regs::held`). In the rest, too, hv handed over what the block holds, and the
    /// block then holds what hv got back. RIP, RFLAGS, and DR6 are the VMCB's (`regs::in_vmcb`):
    /// the guest found what it holds for this VMRUN, and it then holds what the guest left. The
    /// same goes for IA32_DEBUGCTL and `switch` (`regs::ran_debugctl`).
    ///
    /// The VMCB holds what `spec::run_frame` allows, the view's registers change, but for
    /// IA32_DEBUGCTL, which only the exit's take-back changes (`conclude_switch`), and nothing else
    /// that hv-virt, the entry checks, or the events layer read does. A gated entry changes
    /// nothing. A canonical block keeps `exited`'s form, but after a shutdown, whose state-save
    /// area is undefined: the run path puts that block back.
    ///
    /// Only this crate can call it, since code that isn't verified, as hv's glue is, could make
    /// `prepared` up.
    ///
    /// # Safety
    ///
    /// As `Cpu::vmrun_guest`'s, for the block's VMCB at its physical address, with the controls
    /// that the block holds there, and with `child` and `icr` from the block's placement and
    /// filter, as `run_raw` says.
    #[allow(clippy::too_many_arguments, reason = "the VMRUN's, what it uses up, and the processor's token")]
    pub(crate) unsafe fn run(
        &mut self,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
        cpu: &mut Cpu,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: (Entry, Tracked<Option<Vmrun>>))
        requires
            prepared.of(*old(cpu), *old(self), *old(switch)),
            old(self).spec_tag().of(prepared.permit.cpu(), prepared.permit.given()->0),
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).guest() == (Guest {
                regs: final(self).guest().regs,
                syscall: final(self).guest().syscall,
                spec_ctrl: final(self).guest().spec_ctrl,
                ..old(self).guest()
            }),
            final(self).guest().reg(Reg::DebugCtl) == old(self).guest().reg(Reg::DebugCtl),
            spec::beside_kept(old(self).guest(), final(self).guest()),
            final(self).placement() == old(self).placement(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            r.0 is Gated ==> final(self).page() == old(self).page() && final(self).guest() == old(
                self,
            ).guest(),
            r.0 is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
            r.0 is Exited ==> (r.1@ matches Some(v) && {
                &&& v.cpu() == prepared.permit.cpu()
                &&& prepared.permit.given() == Some(v.with())
                &&& v.code() == final(self).page().control.exit_code
                &&& v.info2() == final(self).page().control.exit_info2
                &&& v.guest() == prepared.taken.guest()
                &&& final(cpu).spec_runs() == if v.code() == VMEXIT_INVALID {
                    old(cpu).spec_runs()
                } else {
                    old(cpu).spec_runs().push(regs::run_of(v))
                }
                &&& regs::ran_on_own(old(cpu).on(), *old(self), *final(self), v)
                &&& regs::ran_debugctl(*old(self), prepared.armed, *old(switch), *final(switch), v)
                &&& v.taken() == regs::handed(*final(self), *final(switch))
                &&& final(self).spec_suits() == paging(v.left().vmcb.save)
            }),
            r.0 is Gated ==> r.1@ is None && final(cpu).spec_runs() == old(cpu).spec_runs(),
            regs::passed_on(r.1@, old(held)@, final(held)@),
            keeps(old(held)@, final(held)@, (old(self).guest().filter.msr)(IA32_XSS, true)),
            final(cpu).ran_since(old(cpu)),
            old(self).canonical() && !(r.0 is Exited && !save_defined(
                final(self).page().control.exit_code,
            )) ==> final(self).exited(),
    {
        proof {
            use_type_invariant(&*self);
        }
        // SAFETY: the code stays on this processor until it has taken the registers back, and hv
        // writes them nowhere else.
        let mut debug = unsafe { DebugRegs::new() };
        debug.load(&self.dr);
        // SAFETY: the caller's. `debug` is this processor's, as above.
        let (e, ran) = unsafe {
            self.run_loaded(&mut debug, gate, switch, kick, cpu, Tracked(prepared), held)
        };
        proof {
            if e is Exited {
                proofs::lemma_run_kept(*old(self), *self);
            } else {
                assert(self.guest().regs =~= old(self).guest().regs);
            }
        }
        (e, ran)
    }

    /// The VMRUN of `run`, once the processor holds the block's DR0 to DR3 (`debug`): it hands the
    /// block's general registers over, and takes back what the guest left in them and in DR0 to DR3.
    /// It proves what `run` says of the registers, and `run` proves what the block keeps
    /// (`proofs::lemma_run_kept`), so that neither query carries the other's terms.
    ///
    /// # Safety
    ///
    /// As `run`'s. `debug` is this processor's.
    #[allow(clippy::too_many_arguments, reason = "the VMRUN's, its registers, and what it uses up")]
    unsafe fn run_loaded(
        &mut self,
        debug: &mut DebugRegs,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        kick: Option<&Kick<'_>>,
        cpu: &mut Cpu,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: (Entry, Tracked<Option<Vmrun>>))
        requires
            prepared.of(*old(cpu), *old(self), *old(switch)),
            old(self).spec_tag().of(prepared.permit.cpu(), prepared.permit.given()->0),
            old(debug).held() == old(self).dr@,
        ensures
            *final(self) == (Block {
                perm: final(self).perm,
                gprs: final(self).gprs,
                dr: final(self).dr,
                asid: final(self).asid,
                ..*old(self)
            }),
            r.0 is Gated ==> {
                &&& final(self).page() == old(self).page()
                &&& final(self).gprs == old(self).gprs
                &&& final(self).dr == old(self).dr
                &&& final(self).asid == old(self).asid
            },
            r.0 is Exited && save_defined(final(self).page().control.exit_code)
                ==> !final(self).flush_due(),
            r.0 is Exited ==> spec::run_frame(old(self).page(), final(self).page()),
            r.0 is Exited ==> (r.1@ matches Some(v) && {
                &&& v.cpu() == prepared.permit.cpu()
                &&& prepared.permit.given() == Some(v.with())
                &&& v.code() == final(self).page().control.exit_code
                &&& v.info2() == final(self).page().control.exit_info2
                &&& v.guest() == prepared.taken.guest()
                &&& final(cpu).spec_runs() == if v.code() == VMEXIT_INVALID {
                    old(cpu).spec_runs()
                } else {
                    old(cpu).spec_runs().push(regs::run_of(v))
                }
                &&& regs::ran_on_own(old(cpu).on(), *old(self), *final(self), v)
                &&& regs::ran_debugctl(*old(self), prepared.armed, *old(switch), *final(switch), v)
                &&& v.taken() == regs::handed(*final(self), *final(switch))
                &&& final(self).spec_suits() == paging(v.left().vmcb.save)
            }),
            r.0 is Gated ==> r.1@ is None && final(cpu).spec_runs() == old(cpu).spec_runs(),
            regs::passed_on(r.1@, old(held)@, final(held)@),
            keeps(old(held)@, final(held)@, (old(self).guest().filter.msr)(IA32_XSS, true)),
            final(cpu).ran_since(old(cpu)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut gprs = Gprs { regs: self.gprs };
        // SAFETY: the caller's.
        let (e, ran) = unsafe {
            self.run_raw(&mut gprs, debug, gate, switch, kick, cpu, Tracked(prepared), held)
        };
        proof {
            let v = ran@;
            regs::proofs::lemma_unwritten(
                prepared,
                *old(cpu),
                *old(self),
                *old(switch),
                v,
                old(held)@,
                held@,
            );
        }
        if let Entry::Exited = e {
            self.gprs = gprs.regs;
            self.dr = debug.save();
            self.asid.ran(Tracked(ran.borrow().tracked_borrow()));
            proof {
                regs::proofs::lemma_ran_on_own(
                    prepared,
                    *old(cpu),
                    *old(self),
                    *self,
                    *old(switch),
                    *switch,
                    ran@->0,
                );
                regs::proofs::lemma_ran_debugctl(
                    prepared,
                    *old(cpu),
                    *old(self),
                    *self,
                    *old(switch),
                    *switch,
                    ran@->0,
                );
                if save_defined(self.page().control.exit_code) {
                    regs::proofs::lemma_left_paging(old(cpu).on(), *old(self), *self, ran@->0);
                }
            }
        }
        (e, ran)
    }

    /// What the run path puts back of the block (`spec::holds`), taken once it has composed an
    /// entry, before the entry's advance and record.
    pub fn snapshot(&self) -> (s: Snapshot)
        ensures
            spec::holds(s, *self),
    {
        proof {
            use_type_invariant(self);
        }
        let p = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
        Snapshot {
            control: p.control,
            save: p.save,
            gprs: self.gprs,
            dr: self.dr,
            debugctl: self.debugctl,
            pending_debug: self.pending_debug,
            sysenter_cs_high: self.sysenter_cs_high,
            sysenter_esp_high: self.sysenter_esp_high,
            sysenter_eip_high: self.sysenter_eip_high,
            reserved: self.reserved,
            svme: self.svme,
            controls: self.controls,
        }
    }

    /// Puts back what snapshot `s` holds of block `taken`, which this block was before its entry
    /// and run (`spec::alike`): the VMCB's areas, the general registers, and all that the block
    /// holds beside the VMCB. The bytes after the VMCB's state-save area, which the snapshot
    /// doesn't hold, stay as they are: hv keeps them 0, and nothing writes them. The block keeps its
    /// ASID, unless hv must flush for a change of the guest's paging registers (`flush_since`).
    pub fn put_back(&mut self, s: &Snapshot, Ghost(taken): Ghost<Block>)
        requires
            spec::holds(*s, taken),
            old(self).placement() == taken.placement(),
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            spec::alike(*final(self), taken),
            final(self).page().reserved_6e8 == old(self).page().reserved_6e8,
            old(self).canonical() && taken.canonical() ==> final(self).canonical(),
            old(self).exited() || old(self).asid_given_up() ==> final(self).asid_suits(),
            old(self).asid_given_up() ==> final(self).asid_given_up(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let was = self.paging();
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control = s.control;
        p.save = s.save;
        self.flush_since(&was);
        self.gprs = s.gprs;
        self.dr = s.dr;
        self.debugctl = s.debugctl;
        self.pending_debug = s.pending_debug;
        self.sysenter_cs_high = s.sysenter_cs_high;
        self.sysenter_esp_high = s.sysenter_esp_high;
        self.sysenter_eip_high = s.sysenter_eip_high;
        self.reserved = s.reserved;
        self.svme = s.svme;
        self.controls = s.controls;
    }

    /// Gives what a run left in the VMCB's state-save area the forms that hv keeps it in
    /// (`spec::settled`), which change nothing that the processor holds, and clears the control
    /// area's bytes from 0E0h, where EXITINTDATA and EVENTINJDATA are, which hv keeps 0, so that a
    /// block that the run left `exited`, with its IA32_SPEC_CTRL back (`conclude_switch`), is
    /// canonical again, and its RFLAGS one that the entry checks accept (`rflags_fixed`). Returns
    /// whether the run kept the bits of CR0 and CR4 that hv owns as snapshot `s` holds them of
    /// block `taken`, from before the entry (`spec::owned_kept`). The run path calls it after each
    /// exit that defines the save area, and puts the block back where it returns false.
    pub fn settle(&mut self, s: &Snapshot, Ghost(taken): Ghost<Block>) -> (ok: bool)
        requires
            spec::holds(*s, taken),
        ensures
            final(self).page() == (Vmcb {
                control: Control {
                    reserved_0e0: final(self).page().control.reserved_0e0,
                    ..old(self).page().control
                },
                save: spec::settled(old(self).page().save),
                ..old(self).page()
            }),
            zero(final(self).page().control.reserved_0e0@),
            final(self).guest() == (Guest { regs: final(self).guest().regs, ..old(self).guest() }),
            final(self).guest().reg(Reg::Cr0) == old(self).guest().reg(Reg::Cr0),
            final(self).guest().reg(Reg::Cr4) == old(self).guest().reg(Reg::Cr4),
            final(self).guest().reg(Reg::DebugCtl) == old(self).guest().reg(Reg::DebugCtl),
            rflags_fixed(final(self).guest().reg(Reg::Rflags)),
            vm_ok(
                final(self).guest().reg(Reg::Rflags),
                final(self).guest().reg(Reg::Cr0),
                final(self).guest().reg(Reg::Efer),
            ),
            old(self).exited() && spec_ctrl_ok(*old(self)) ==> final(self).canonical(),
            final(self).placement() == old(self).placement(),
            final(self).spec_routed() == old(self).spec_routed(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            ok == spec::owned_kept(final(self).guest(), taken.guest()),
            // What the guest is due next is what the run left it (T6), and of the registers that
            // hv-svm changes itself around a run, this changes none.
            regs::settles(old(self).state(), final(self).guest()),
            spec::adjusted_kept(*old(self), final(self).guest()),
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
        let save = settled(&p.save);
        let control = Control { reserved_0e0: [0u8;0x320], ..p.control };
        proof {
            assert(control.reserved_0e0@ =~= Seq::new(0x320, |i: int| 0u8));
        }
        self.set_areas(control, save);
        let (cr0, cr4) = (s.controls.cr0_owned.mask, s.controls.cr4_owned.mask);
        let ok = (save.cr0 ^ s.save.cr0) & cr0 == 0 && (save.cr4 ^ s.save.cr4) & cr4 == 0;
        proof {
            regs::proofs::lemma_settles(*old(self), *self);
            proofs::lemma_settled_adjusted(*old(self), *self);
            proofs::lemma_settled_suits(*old(self), *self);
            proofs::lemma_settled(old(self).page().save);
            let o = old(self).page().save;
            proofs::lemma_settled_rflags(o.rflags, o.cr0, o.efer);
            proofs::lemma_owned(save.cr0, s.save.cr0, cr0);
            proofs::lemma_owned(save.cr4, s.save.cr4, cr4);
            proofs::lemma_reg(*self, Reg::Cr0);
            proofs::lemma_reg(*self, Reg::Cr4);
            proofs::lemma_reg(*self, Reg::Rflags);
            proofs::lemma_reg(*self, Reg::Efer);
            // The view's EFER takes the block's SVME, beside the VMCB's, which leaves LMA.
            let (e, x) = (
                o.efer,
                if self.svme {
                    SVME
                } else {
                    0
                },
            );
            assert(((((e | 0x1000u64) & !0x1000u64) | x) & (1u64 << 10u64) != 0) == (e & (1u64
                << 10u64) != 0)) by (bit_vector)
                requires
                    x == 0 || x == 0x1000,
            ;
            proofs::lemma_reg(*old(self), Reg::Cr0);
            proofs::lemma_reg(*old(self), Reg::Cr4);
            proofs::lemma_reg(*self, Reg::DebugCtl);
            proofs::lemma_reg(*old(self), Reg::DebugCtl);
            proofs::lemma_reg(taken, Reg::Cr0);
            proofs::lemma_reg(taken, Reg::Cr4);
        }
        ok
    }

    /// The code with which the block's last run exited (EXITCODE, 070h).
    pub fn exit_code(&self) -> (code: u64)
        ensures
            code == self.page().control.exit_code,
    {
        proof {
            use_type_invariant(self);
        }
        ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control.exit_code
    }

    /// The ASID and TLB_CONTROL for the block's next VMRUN, on processor `cpu`, with its nested root
    /// and VP tag (`cpu::Cpu::assign`). A block that has given up its ASID gets a fresh one, under
    /// which the processor caches nothing (`cpu::Permit::fresh`), and a canonical block has given it
    /// up wherever a flush is due (`flush_due`). The VMRUN must use what this gives, and hv must
    /// report it to the processor once it ran (`cpu::Cpu::exited`). Nothing else that hv-virt, the
    /// entry checks, or the run path read changes. `permit` is the VMRUN's, which keeps what this
    /// gives.
    pub fn assign_asid(&mut self, cpu: &mut Cpu, Tracked(permit): Tracked<&mut Permit<'_>>) -> (r:
        Assigned)
        requires
            old(self).canonical(),
            old(permit).taken(),
            old(permit).cpu() == old(cpu).spec_asids().spec_cpu(),
        ensures
            old(self).flush_due() || old(self).asid_given_up() ==> final(permit).fresh(),
            final(permit).fresh() || old(self).spec_tag().of(old(cpu).spec_asids().spec_cpu(), r),
            final(self).spec_tag().of(final(cpu).spec_asids().spec_cpu(), r),
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).guest() == old(self).guest(),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            final(self).canonical() == old(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger] valid(c, *final(self)) == valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                controls_ok(c, *final(self)) == controls_ok(c, *old(self)),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(cpu).spec_caps() == old(cpu).spec_caps(),
            final(cpu).spec_hsave() == old(cpu).spec_hsave(),
            final(cpu).spec_mitigations() == old(cpu).spec_mitigations(),
            final(cpu).spec_runs() == old(cpu).spec_runs(),
            final(cpu).spec_asids().spec_cpu() == old(cpu).spec_asids().spec_cpu(),
            final(cpu).spec_asids().spec_last() == old(cpu).spec_asids().spec_last(),
            final(cpu).spec_asids().kept(old(cpu).spec_asids()),
            old(cpu).spec_asids().owed() ==> final(cpu).spec_asids().owed(),
            1 <= r.asid < final(cpu).spec_asids().spec_next(),
            r.asid < final(cpu).spec_caps()@.nasid,
            final(cpu).spec_asids().slot(r.asid) == (Slot {
                root: old(self).guest().nested_root,
                vp: old(self).guest().vp_tag,
                retired: false,
            }),
            r.tlb_control == final(cpu).spec_asids().spec_tlb_control(),
            r.generation == final(cpu).spec_asids().spec_generation(),
            final(permit).given() == Some(r),
            final(permit).check() == old(permit).check(),
            final(permit).cpu() == old(permit).cpu(),
    {
        let r = self.take_asid(cpu, Tracked(permit));
        proof {
            let p = self.spec_paging();
            crate::asid::proofs::lemma_must_flush(p, p, p);
            assert(self.guest().regs =~= old(self).guest().regs);
            assert forall|c: SvmCaps| #[trigger] entered(c, *self) == entered(c, *old(self)) by {}
        }
        r
    }

    /// Gives up the block's ASID, so that its next entry takes a fresh one (`assign_asid`), which
    /// holds no translation of the guest's. The run path does so where it puts back a run that left
    /// nothing to keep (`Runner::conclude_run`): the run may have cached translations, under the
    /// ASID, of state that the put-back discards. The block holds the same state otherwise.
    pub fn give_up_asid(&mut self)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            final(self).asid_given_up(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.asid = Tag::stale();
    }

    /// `cpu::Cpu::assign` for the block's ASID, nested root, and VP tag (`assign_asid`).
    fn take_asid(&mut self, cpu: &mut Cpu, Tracked(permit): Tracked<&mut Permit<'_>>) -> (r:
        Assigned)
        requires
            old(self).asid_suits(),
            old(permit).taken(),
            old(permit).cpu() == old(cpu).spec_asids().spec_cpu(),
        ensures
            *final(self) == (Block { asid: final(self).asid, ..*old(self) }),
            final(self).asid.spec_suits() == old(self).spec_paging(),
            final(self).spec_tag().of(final(cpu).spec_asids().spec_cpu(), r),
            old(self).asid_given_up() ==> final(permit).fresh(),
            final(permit).fresh() || old(self).spec_tag().of(old(cpu).spec_asids().spec_cpu(), r),
            final(cpu).spec_caps() == old(cpu).spec_caps(),
            final(cpu).spec_hsave() == old(cpu).spec_hsave(),
            final(cpu).spec_mitigations() == old(cpu).spec_mitigations(),
            final(cpu).spec_runs() == old(cpu).spec_runs(),
            final(cpu).spec_asids().spec_cpu() == old(cpu).spec_asids().spec_cpu(),
            final(cpu).spec_asids().spec_last() == old(cpu).spec_asids().spec_last(),
            final(cpu).spec_asids().kept(old(cpu).spec_asids()),
            old(cpu).spec_asids().owed() ==> final(cpu).spec_asids().owed(),
            1 <= r.asid < final(cpu).spec_asids().spec_next(),
            r.asid < final(cpu).spec_caps()@.nasid,
            final(cpu).spec_asids().slot(r.asid) == (Slot {
                root: old(self).guest().nested_root,
                vp: old(self).guest().vp_tag,
                retired: false,
            }),
            r.tlb_control == final(cpu).spec_asids().spec_tlb_control(),
            r.generation == final(cpu).spec_asids().spec_generation(),
            final(permit).given() == Some(r),
            final(permit).check() == old(permit).check(),
            final(permit).cpu() == old(permit).cpu(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let root = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control.nested_cr3;
        let vp = self.controls.vp_tag;
        let ghost now = self.spec_paging();
        self.asid.follow(Ghost(now));
        cpu.assign(&mut self.asid, root, vp, Tracked(permit))
    }

    /// Writes the VMCB's control area `control` and state-save area `save`, leaving the rest of the
    /// block as it is.
    fn set_areas(&mut self, control: Control, save: Save)
        ensures
            *final(self) == (Block { perm: final(self).perm, ..*old(self) }),
            final(self).perm@.ptr() == old(self).perm@.ptr(),
            final(self).perm@.is_init(),
            final(self).page() == (Vmcb { control, save, ..old(self).page() }),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control = control;
        p.save = save;
    }
}

/// State-save area `s` as a run left it, in the forms that hv keeps it in (`spec::settled`).
fn settled(s: &Save) -> (r: Save)
    ensures
        r == spec::settled(*s),
{
    let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
    let cpl = s.cpl & 3;
    let fixed = (s.rflags & RFLAGS_HELD) | 2;
    let rflags = if bit(s.cr0, 0) && !bit(s.efer, 10) {
        fixed
    } else {
        fixed & !0x2_0000u64
    };
    let ss = settled_segment(Name::Ss, &s.ss, cpl, v86);
    Save {
        es: settled_segment(Name::Es, &s.es, cpl, v86),
        cs: settled_segment(Name::Cs, &s.cs, cpl, v86),
        ss,
        ds: settled_segment(Name::Ds, &s.ds, cpl, v86),
        fs: settled_segment(Name::Fs, &s.fs, cpl, v86),
        gs: settled_segment(Name::Gs, &s.gs, cpl, v86),
        gdtr: settled_table(&s.gdtr),
        ldtr: settled_segment(Name::Ldtr, &s.ldtr, cpl, v86),
        idtr: settled_table(&s.idtr),
        tr: settled_segment(Name::Tr, &s.tr, cpl, v86),
        cpl: ((ss.attributes >> 5u16) & 3) as u8,
        efer: s.efer | SVME,
        rflags,
        sysenter_cs: s.sysenter_cs & 0xffff,
        sysenter_esp: s.sysenter_esp & 0xffff_ffff,
        sysenter_eip: s.sysenter_eip & 0xffff_ffff,
        ..*s
    }
}

/// Segment register `n`, `d` as a run left it, in the form that hv keeps it in, for a guest at CPL
/// `cpl`, in virtual-8086 mode if `v86` (`spec::settled_segment`).
fn settled_segment(n: Name, d: &Segment, cpl: u8, v86: bool) -> (r: Segment)
    ensures
        r == spec::settled_segment(n, *d, cpl, v86),
{
    let base = match n {
        Name::Es | Name::Cs | Name::Ss | Name::Ds => d.base & 0xffff_ffff,
        _ => d.base,
    };
    Segment { attributes: view::normalized(n, d.attributes, d.limit, cpl, v86), base, ..*d }
}

/// Descriptor-table register `d` as a run left it, in the form that hv keeps it in
/// (`spec::settled_table`).
fn settled_table(d: &Segment) -> (r: Segment)
    ensures
        r == spec::settled_table(*d),
{
    Segment { selector: 0, attributes: 0, limit: d.limit & 0xffff, ..*d }
}

} // verus!
