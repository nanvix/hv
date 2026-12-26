// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::cr8_from_tpr;
use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::apic::derived;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::registers::Table;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::abi::{reg, reg_value};
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::{Activity, Event, IrqSource, RunState, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::caps::Caps;
use hv_virt::guest::spec::{Guest, GuestState};
use hv_virt::guest::{Activity as Run, CHILD_CR0, CHILD_MCE, Fixed, Reg, Segment};
use hv_virt::processor::Processor;

use super::*;
use crate::apic::history::LocalView;
use crate::apic::regs::fold::lemma_side_class;
use crate::apic::regs::spec::side_regs;
use crate::child::spec_delivery_ok;
use crate::directory::Records;
use crate::directory::spec::vp_of;
use crate::exits::{MsrRules, OWNED_CR0, OWNED_CR4, cr4_run, msr_values_ok};
use crate::switch::alike::redo_wf;
use crate::switch::children_filter;
use crate::vps::blocks::{Blocks, filtered};
use crate::vps::policy::spec::limits_ok;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{
    agrees, delivery, held, lemma_agrees, name_of, names, plain, segment_index, value,
};
use crate::vps::xsave::spec::{features_hosted, xstate_ok};

verus! {

/// Guest `g`, a child's, exits only as hv's handling of its exits expects (`child::handle_exit`):
/// hv owns exactly its bits of CR0 and CR4 (`OWNED_CR0`, `OWNED_CR4`), so the child's LMSW and CLTS
/// never exit and, with no bit but MCE in CR4's shadow, its MOV to CR4 exits only where it sets a
/// bit that hv refuses (`exits::HIDDEN_CR4`) or changes MCE; and the children's filter decides its
/// MSR and port exits (`switch::children_filter`).
pub open spec fn child_exits(g: Guest) -> bool {
    &&& g.cr0_owned.mask == OWNED_CR0
    &&& g.cr4_owned.mask == OWNED_CR4 && g.cr4_owned.shadow & !CHILD_MCE == 0
    &&& children_filter(g.filter)
}

impl<B: ControlBlock> Record<B> {
    /// The record can be an idle VP's: its control block is active on no CPU and clear, so any
    /// CPU may load it.
    pub open spec fn parked(&self) -> bool {
        &&& self.block.placement().cpu is None
        &&& !self.block.placement().launched
    }

    /// The record reaches its XSAVE area and its CPUID table where hv reaches the frames of its
    /// pool, as `M` says, and its table's entries in use fit the table.
    pub open spec fn areas<M: Records<Self>>(&self) -> bool {
        &&& self.xsave_perm@.ptr() == M::page::<XsaveArea>(self.xsave as nat)
        &&& self.xsave_perm@.is_init()
        &&& self.cpuid_perm@.ptr() == M::page::<CpuidTable>(self.cpuid as nat)
        &&& self.cpuid_perm@.is_init()
        &&& self.cpuid_len <= CPUID_ENTRIES
    }

    /// The record is VP `vp`'s, which runs on its partition's own nested tables: its control block
    /// names their root, by the record's token of it, which is `vp`'s.
    pub open spec fn rooted(&self, vp: VpRef) -> bool {
        self.root@ matches Some(root) && root.vp() == vp && root.root()
            == self.block.guest().nested_root
    }

    /// The record's VP runs as `old`'s does: under the same VP tag (`directory::slot::Slot::tag`),
    /// with the same filter, on the same nested tables (`rooted`).
    pub open spec fn runs_as(&self, old: Self) -> bool {
        &&& self.block.guest().vp_tag == old.block.guest().vp_tag
        &&& self.block.guest().filter == old.block.guest().filter
        &&& self.block.guest().nested_root == old.block.guest().nested_root
        &&& self.root == old.root
    }

    /// The record reaches the same areas as `old`, whatever its XSAVE area holds now, with the same
    /// CPUID entries (`table`), and its VP runs as `old`'s does (`runs_as`).
    pub open spec fn keeps_areas(&self, old: Self) -> bool {
        &&& self.xsave == old.xsave
        &&& self.xsave_perm@.ptr() == old.xsave_perm@.ptr()
        &&& self.xsave_perm@.is_init() == old.xsave_perm@.is_init()
        &&& self.cpuid == old.cpuid
        &&& self.cpuid_len == old.cpuid_len
        &&& self.cpuid_perm@.ptr() == old.cpuid_perm@.ptr()
        &&& self.cpuid_perm@.is_init() == old.cpuid_perm@.is_init()
        &&& self.cpuid_perm@.value() == old.cpuid_perm@.value()
        &&& self.runs_as(old)
    }

    /// The record holds a child's VP, which runs only with the intercepts that a child can't turn
    /// off, with hv owning the child's bits of CR0 and CR4, and exits only as hv's handling expects
    /// (`child_exits`); its task priority fits CR8; its control block never waits for a SIPI, since a
    /// stage B VP's APIC side keeps that state, and a stage A VP's VMM. So a ready block that isn't shut
    /// down is active (`determined`), as a child's run needs it, and the activity in which hv checks a
    /// stage B VP's record is the one in which DispatchVp checks its model
    /// (`hypercall::vp::entry_activity`,
    /// `switch::stage_b::valid::lemma_refused_b`); and its delivery to redo reads back from its
    /// pending interruption (`switch::alike::redo_wf`), as the backends hand back only such
    /// deliveries (hv-virt's `Processor::enter`).
    pub open spec fn wf(&self) -> bool {
        &&& self.block.placement().child
        &&& self.block.guest().intercepts.child_safe()
        &&& self.block.guest().child_owned()
        &&& child_exits(self.block.guest())
        &&& self.cr8 < 16
        &&& self.block.guest().activity != Run::WaitForSipi
        &&& redo_wf(self.redo)
    }

    /// The record is an idle VP's that CPUs with capabilities `caps` can run, and that
    /// DispatchVp's check reads only through its view (`checkable`): what the directory says of
    /// every parked record.
    pub open spec fn idle(&self, caps: Caps) -> bool {
        &&& self.parked()
        &&& self.wf()
        &&& caps.allows(self.block.guest().intercepts)
        &&& checkable(*self, caps)
    }

    /// What `M` says of every parked record (`directory::Records::parked`): it's idle for CPUs with
    /// capabilities `caps`, it reaches its areas where `M` says, and its XSAVE state is one that
    /// the CPUs load (`vps::xsave::spec::xstate_ok`), for components that they support
    /// (`features_hosted`), so that DispatchVp's switch loads it with no check of its own (T7); its
    /// limits are those of its CPUID table (`vps::policy::spec::limits_ok`), which a run keeps, so
    /// that the run's statements give them (`child::handled_itself`, `child::accessed`); and its
    /// filter is the one that `M` gives every child (`vps::Blocks::filter`), by which a dispatch
    /// checks the CPU (`dispatch::Refusal::Cpu`).
    pub open spec fn parkable<M: Records<Self> + Blocks<B>>(&self, caps: Caps) -> bool {
        &&& self.idle(caps)
        &&& filtered::<B, M>(self.block.guest().filter)
        &&& self.areas::<M>()
        &&& xstate_ok(*self)
        &&& features_hosted(*self)
        &&& limits_ok(self.table(), self.limits)
    }

    /// The CPUID table of the record's VP: the results of the first `cpuid_len` entries of its
    /// table's frame (`view`).
    pub open spec fn table(&self) -> Table {
        cpuid_of(self.cpuid_perm@.value()@.take(self.cpuid_len as int))
    }

    /// What `M` says of a record that the slot of key `k`, whose VPs run under VP tag `tag`, parks
    /// (`directory::Records::parked`): it's parkable, its control block carries that tag, and its VP
    /// is the slot's, and runs on its own partition's nested tables.
    pub open spec fn parked_under<M: Records<Self> + Blocks<B>>(
        &self,
        caps: Caps,
        k: nat,
        tag: nat,
    ) -> bool {
        &&& self.parkable::<M>(caps)
        &&& self.block.guest().vp_tag == tag
        &&& self.rooted(vp_of(k))
    }

    /// The VP that this record holds while it's parked, as hv-spec's model has it, with the
    /// pending events `events`, which the VP's slot keeps rather than its record:
    /// - idle: a running VP's registers are the CPU's, and DispatchVp's refinement relates the two
    ///   at its entries and exits;
    /// - its activity, as hv-virt shows it to the model: a halted VP is active there, and HLT
    ///   stays in its registers;
    /// - every register of v0's but the TSC, whose value is its partition's, and the rest of the
    ///   XSAVE state, by their TLFS names, as GetVpRegisters and GetVpState read them from the
    ///   record (`vps::regs::spec::held`), with the XSAVE components that its limits give, and the
    ///   pending interruption's PIC origin, hv's own register (`vps::regs::spec::origin`). So the
    ///   registers' domain is always `vps::regs::spec::names()`, and CR0 and CR4 read as the VP
    ///   sees them, through hv's shadows;
    /// - the CPUID results of the first `cpuid_len` entries of its table;
    /// - the two root frames of its run page;
    /// - no interrupt-window request, which every return to the root clears.
    pub open spec fn view(&self, events: Set<Event>) -> Vp {
        Vp {
            run: RunState::Idle,
            activity: self.block.guest().activity@,
            regs: held(*self, self.limits.features),
            events,
            cpuid: self.table(),
            run_page: set![self.run_page[0] as nat, self.run_page[1] as nat],
            window: false,
        }
    }

    /// The stage B VP that this record holds, with APIC side `apic` (`apic::history`) and the
    /// PIC's vector `pic` in its run page, as hv-spec's model has it when hv plans the VP's entry:
    /// `view`'s, but with the APIC side's registers in place of the APIC's names (`side_regs`), its
    /// activity, and its pending events, with the PIC's.
    pub open spec fn view_b(&self, apic: LocalView, pic: Option<u8>) -> Vp {
        let events = match pic {
            Some(v) => apic.events.insert(Event { source: IrqSource::Pic, vector: v as nat }),
            None => apic.events,
        };
        let vp = self.view(events);
        Vp { activity: apic.activity, regs: side_regs(vp.regs, apic), ..vp }
    }

    /// The CR8 that hv-spec derives for the stage B VP that this record holds, with APIC side `l`:
    /// its model's (`view_b`), as `abi::apic::derived` gives it, which is `l`'s TPR's class
    /// (`lemma_derived_cr8`). It's closed, so that the dispatch, which states it
    /// (`child::Host::shown`), doesn't unfold the VP's model.
    pub closed spec fn derived_cr8(&self, l: LocalView) -> int {
        derived(self.view_b(l, None))[reg(name::CR8)]
    }
}

/// A stage B VP's model with APIC side `l` has the CR8 that `l` reads, its TPR's class, as hv-spec
/// derives it (`Record::derived_cr8`), whatever its record's CR8.
pub proof fn lemma_derived_cr8<B: ControlBlock>(rec: Record<B>, l: LocalView)
    ensures
        rec.derived_cr8(l) == cr8_from_tpr(l.apic.ints.tpr) as int,
{
    let regs = rec.view(l.events).regs;
    lemma_side_class(regs, l);
    assert(rec.view_b(l, None).regs == side_regs(regs, l));
}

/// A record's view agrees with the record as the VP port's views do (`vps::regs::spec::agrees`):
/// each register of v0's but the TSC reads from the record as the view has it, and the record's
/// activity is the view's.
pub proof fn lemma_view<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    ensures
        agrees(rec.view(events), rec.limits.features, rec),
{
    let (v, features) = (rec.view(events), rec.limits.features);
    lemma_agrees(v, features, rec);
    assert forall|n: nat| #[trigger] known_register(n) && n != TSC implies value(rec, n)
        == reg_value(v.regs, n) by {
        assert(names().contains(n));
    }
    assert(names().contains(XSAVE_REST));
}

/// The TLFS value of segment register `s` in registers `regs`: its base in bits 63:0, its limit in
/// bits 95:64, its selector in bits 111:96, and its attributes in bits 127:112
/// (`vps::regs::spec::segment_bits`).
pub open spec fn segment_value(regs: Regs, s: Segment) -> u128 {
    reg_value(regs, (name::ES.0 + segment_index(s)) as nat) as u128
}

/// The TLFS value of the GDTR (`gdtr`), or of the IDTR, in registers `regs`: its limit in bits
/// 63:48, and its base in bits 127:64 (`vps::regs::spec::table_bits`).
pub open spec fn table_value(regs: Regs, gdtr: bool) -> u128 {
    reg_value(
        regs,
        if gdtr {
            name::GDTR.0 as nat
        } else {
            name::IDTR.0 as nat
        },
    ) as u128
}

/// Register `r` of a child's VP whose registers, as hv-spec's model has them, are `regs`, as hv
/// holds it in the VP's control block (`vps::regs::write`) on a backend that keeps the bits
/// `fixed` set (`ControlBlock::fixed`):
/// - the registers that the block holds as they are (`vps::regs::spec::plain`) read as `regs`
///   has them;
/// - CR0 and CR4, which `regs` has as the VP sees them, with the bits that hv owns as hv sets
///   them: CR0's CD and NW clear and its fixed bits set, and CR4's as `exits::cr4_run` has them;
/// - the segment and descriptor-table registers' fields, from their TLFS values;
/// - IA32_DEBUGCTL, which no write to a child's registers reaches, 0, as are the registers that
///   don't exist.
pub open spec fn reg_of(regs: Regs, r: Reg, fixed: Fixed) -> u64 {
    match r {
        Reg::Cr0 => (reg_value(regs, name::CR0.0 as nat) as u64 & !CHILD_CR0) | fixed.cr0,
        Reg::Cr4 => cr4_run(reg_value(regs, name::CR4.0 as nat) as u64, fixed.cr4),
        Reg::DebugCtl => 0,
        Reg::Base(s) => segment_value(regs, s) as u64,
        Reg::Limit(s) => ((segment_value(regs, s) >> 64u128) as u32) as u64,
        Reg::Selector(s) => ((segment_value(regs, s) >> 96u128) as u16) as u64,
        Reg::Attributes(s) => ((segment_value(regs, s) >> 112u128) as u16) as u64,
        Reg::GdtrBase => (table_value(regs, true) >> 64u128) as u64,
        Reg::GdtrLimit => ((table_value(regs, true) >> 48u128) as u16) as u64,
        Reg::IdtrBase => (table_value(regs, false) >> 64u128) as u64,
        Reg::IdtrLimit => ((table_value(regs, false) >> 48u128) as u16) as u64,
        _ => if plain(r) {
            reg_value(regs, name_of(Loc::Block(r))) as u64
        } else {
            0
        },
    }
}

/// The activity that hv holds in a child's VP's control block for hv-spec's `activity`. hv-spec
/// has no halted VP: the view shows a halted VP as active, so this gives back a record's activity
/// only where it isn't halted (`determined`).
pub open spec fn run_of(activity: Activity) -> Run {
    match activity {
        Activity::Active => Run::Active,
        Activity::WaitForSipi => Run::WaitForSipi,
        Activity::Shutdown => Run::Shutdown,
        Activity::Halted => Run::Halted,
    }
}

/// The state that a child's VP whose registers and activity, as hv-spec's model has them, are
/// `regs` and `activity` enters with (`Processor::accepts`), on a backend that keeps the bits
/// `fixed` set: its registers as hv holds them (`reg_of`), and the interrupt shadow and NMI
/// blocking that its interrupt-state register holds.
pub open spec fn state_of(regs: Regs, activity: Activity, fixed: Fixed) -> GuestState {
    let interrupt = reg_value(regs, name::INTERRUPT_STATE.0 as nat) as u64;
    GuestState {
        reg: |r: Reg| reg_of(regs, r, fixed),
        activity: run_of(activity),
        shadow: interrupt & interrupt_state::INTERRUPT_SHADOW != 0,
        nmi_blocked: interrupt & interrupt_state::NMI_MASKED != 0,
    }
}

/// The guest states that hv's checks before each entry of a child's VP admit (`child::enter_planned`)
/// on CPUs whose entry capabilities are `caps`: those that the backend's entry checks accept, but
/// 32-bit PAE paging, which v0 refuses (`dispatch::pae_paging`).
pub open spec fn admitted<P: Processor>(caps: P::EntryCaps) -> ISet<GuestState> {
    ISet::new(|s: GuestState| P::accepts(caps, s) && !s.pae())
}

/// The registers and activities that hv can enter a child's VP with on CPUs whose entry
/// capabilities are `caps`, and whose rules for the switched MSRs are `rules`: those whose state
/// the backend's entry checks accept, but 32-bit PAE paging, which v0 refuses
/// (`dispatch::pae_paging`), whose deliveries DispatchVp takes (`deliverable`), and whose switched
/// MSRs the CPUs take (`msrs_ok`). It's hv-spec's `Platform::enterable`, the set that DispatchVp's
/// `state_valid` reads (T8), as the refinement instantiates it. The set is infinite, as the checks
/// leave most registers' values free.
pub open spec fn enterable<P: Processor>(caps: P::EntryCaps, rules: MsrRules) -> ISet<
    (Regs, Activity),
> {
    let fixed = <P::Block as ControlBlock>::spec_fixed();
    ISet::new(
        |p: (Regs, Activity)|
            P::accepts(caps, state_of(p.0, p.1, fixed)) && !state_of(p.0, p.1, fixed).pae()
                && deliverable(p.0) && msrs_ok(p.0, rules),
    )
}

/// The switched MSRs of a child's VP whose registers, as hv-spec's model has them, are `regs`
/// hold values that the CPUs with rules `rules` take (`exits::msrs_loadable`). The VMM sets them,
/// and a child writes the ones that its MSR policy passes through, so DispatchVp checks them
/// before each run.
pub open spec fn msrs_ok(regs: Regs, rules: MsrRules) -> bool {
    msr_values_ok(
        reg_value(regs, name::STAR.0 as nat) as u64,
        reg_value(regs, name::LSTAR.0 as nat) as u64,
        reg_value(regs, name::CSTAR.0 as nat) as u64,
        reg_value(regs, name::SFMASK.0 as nat) as u64,
        reg_value(regs, name::KERNEL_GS_BASE.0 as nat) as u64,
        reg_value(regs, name::TSC_AUX.0 as nat) as u64,
        reg_value(regs, name::XSS.0 as nat) as u64,
        rules,
    )
}

/// The deliveries of a child's VP whose registers, as hv-spec's model has them, are `regs` are
/// ones that DispatchVp takes: it hasn't both a delivery to redo, its pending interruption, and a
/// pending exception event, its pending event 0 (`child::both_pending`), and VM entry can make the
/// first of them (`child::delivery_ok`), as CR0's PE, which hv doesn't own, says.
pub open spec fn deliverable(regs: Regs) -> bool {
    let redo = delivery(reg_value(regs, name::PENDING_INTERRUPTION.0 as nat) as u64);
    let event0 = reg_value(regs, name::PENDING_EVENT0.0 as nat) as u128;
    &&& !(event0 & 1 == 1 && redo is Some)
    &&& spec_delivery_ok(reg_value(regs, name::CR0.0 as nat) as u64, redo, event0)
}

/// What DispatchVp's check of a record needs of it to decide exactly what hv-spec's `state_valid`
/// decides of the record's view (`proofs::lemma_refused`), on CPUs with capabilities `caps`: its
/// control block is `ready`, which is all that it reads.
pub open spec fn checkable<B: ControlBlock>(rec: Record<B>, caps: Caps) -> bool {
    ready(rec.block, caps)
}

/// The control block of a checkable record: `settled`, with no injection planned. It's opaque, so
/// that a child's run, which keeps a ready block ready through every exit, doesn't unfold it: the
/// lemmas that keep it do.
#[verifier::opaque]
pub open spec fn ready<B: ControlBlock>(block: B, caps: Caps) -> bool {
    &&& settled(block, caps)
    &&& block.guest().injection is None
}

/// A control block is canonical, with controls that every CPU with capabilities `caps` accepts,
/// NMI exits among them (`Processor::lemma_valid_splits`, `lemma_controls_ok`), and a guest state
/// that its record's view determines (`determined`): what a child's run keeps of a ready block
/// while it plans an entry's injection (`child::run`).
pub open spec fn settled<B: ControlBlock>(block: B, caps: Caps) -> bool {
    &&& block.canonical()
    &&& controls_wf(&block, caps)
    &&& determined(block.guest(), B::spec_fixed())
}

/// A record's view determines its guest state `g` (`proofs::lemma_state_of`), on a backend that
/// keeps the bits `fixed` set: hv owns CR0's and CR4's bits as every child's block has it
/// (`exits::OWNED_CR0`, `OWNED_CR4`), those bits are as hv sets them, with `fixed`'s and MCE set,
/// IA32_DEBUGCTL is 0, and the VP isn't halted. The registers that don't exist read 0 in every
/// block (`ControlBlock::lemma_absent`).
pub open spec fn determined(g: Guest, fixed: Fixed) -> bool {
    &&& g.cr0_owned.mask == OWNED_CR0 && g.cr4_owned.mask == OWNED_CR4
    &&& g.reg(Reg::Cr0) == (g.cr0_owned.visible(g.reg(Reg::Cr0)) & !CHILD_CR0) | fixed.cr0
    &&& g.reg(Reg::Cr4) == cr4_run(g.cr4_owned.visible(g.reg(Reg::Cr4)), fixed.cr4)
    &&& g.reg(Reg::DebugCtl) == 0
    &&& g.activity != Run::Halted
}

/// The guest of a child's record `rec`, as hv keeps a ready block's (`determined`): its
/// IA32_DEBUGCTL is 0, and hv owns no CR0.PE (`proofs::lemma_child_guest`).
pub open spec fn child_guest<B: ControlBlock>(rec: Record<B>) -> bool {
    &&& rec.block.guest().reg(Reg::DebugCtl) == 0
    &&& rec.block.guest().cr0_owned.mask & 1 == 0
}

} // verus!
