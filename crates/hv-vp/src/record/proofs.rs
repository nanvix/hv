// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DispatchVp's check against hv-spec's `state_valid` (T7): a checkable record's view gives back
//! its block's guest state (`lemma_state_of`), so DispatchVp refuses the record's VP exactly when
//! its view isn't in the platform's enterable set (`lemma_refused`).

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::reg_value;
use hv_spec::state::Event;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::{CHILD_CR0, Reg, Segment};
use hv_virt::processor::Processor;

use super::Record;
use super::spec::{
    checkable, child_guest, deliverable, determined, enterable, msrs_ok, ready, reg_of, run_of,
    segment_value, state_of, table_value,
};
use crate::child::{both_pending, spec_delivery_ok};
use crate::dispatch::{CR0_PG, CR4_PAE, EFER_LMA, spec_pae_paging};
use crate::exits::{MsrRules, OWNED_CR0, msr_values_ok};
use crate::switch::alike::lemma_plan_inputs;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{
    held, interrupt_bits, loc, name_of, names, plain, segment_at, segment_bits, segment_index,
    table_bits, value,
};

verus! {

/// Register `n` of v0's but the TSC reads from a record's registers, as its view has them, as the
/// record holds it.
proof fn lemma_held<B: ControlBlock>(rec: Record<B>, n: nat)
    requires
        known_register(n),
        n != TSC,
    ensures
        reg_value(held(rec, rec.limits.features), n) == value(rec, n),
{
    assert(names().contains(n));
}

/// A control-block register that the block holds as it is sits where its TLFS name says, and the
/// name is one of v0's but the TSC.
proof fn lemma_plain(r: Reg)
    requires
        plain(r),
    ensures
        loc(name_of(Loc::Block(r))) == Loc::Block(r),
        known_register(name_of(Loc::Block(r))),
        name_of(Loc::Block(r)) != TSC,
{
    // The case split lets the solver evaluate `loc` and `name_of` for each kind of register.
    match r {
        Reg::Gpr(_) => {},
        Reg::Dr(_) => {},
        _ => {},
    }
}

/// The fields of a segment register's TLFS value read back as the fields that make it.
proof fn lemma_segment_fields(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        segment_bits(base, limit, selector, attributes) as u64 == base,
        ((segment_bits(base, limit, selector, attributes) >> 64u128) as u32) as u64 == limit,
        ((segment_bits(base, limit, selector, attributes) >> 96u128) as u16) as u64 == selector,
        ((segment_bits(base, limit, selector, attributes) >> 112u128) as u16) as u64 == attributes,
{
    assert(((base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
    attributes as u128) << 112u128)) as u64 == base) by (bit_vector)
        requires
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
    assert(((((base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
    attributes as u128) << 112u128)) >> 64u128) as u32) as u64 == limit) by (bit_vector)
        requires
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
    assert(((((base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
    attributes as u128) << 112u128)) >> 96u128) as u16) as u64 == selector) by (bit_vector)
        requires
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
    assert(((((base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
    attributes as u128) << 112u128)) >> 112u128) as u16) as u64 == attributes) by (bit_vector)
        requires
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// The fields of a descriptor-table register's TLFS value read back as the fields that make it.
proof fn lemma_table_fields(base: u64, limit: u64)
    requires
        limit <= 0xffff,
    ensures
        (table_bits(base, limit) >> 64u128) as u64 == base,
        ((table_bits(base, limit) >> 48u128) as u16) as u64 == limit,
{
    assert(((((limit as u128) << 48u128) | ((base as u128) << 64u128)) >> 64u128) as u64 == base)
        by (bit_vector)
        requires
            limit <= 0xffff,
    ;
    assert(((((((limit as u128) << 48u128) | ((base as u128) << 64u128)) >> 48u128) as u16) as u64)
        == limit) by (bit_vector)
        requires
            limit <= 0xffff,
    ;
}

/// The interrupt shadow and NMI blocking read back from the TLFS interrupt state that holds them.
proof fn lemma_interrupt_fields(shadow: bool, nmi: bool)
    ensures
        (interrupt_bits(shadow, nmi) & interrupt_state::INTERRUPT_SHADOW != 0) == shadow,
        (interrupt_bits(shadow, nmi) & interrupt_state::NMI_MASKED != 0) == nmi,
{
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert(0u64 & 1 == 0 && 0u64 & 2 == 0 && 0u64 | 0u64 == 0) by (bit_vector);
    assert(1u64 & 1 != 0 && 1u64 & 2 == 0 && 1u64 | 0u64 == 1) by (bit_vector);
    assert(2u64 & 1 == 0 && 2u64 & 2 != 0 && 0u64 | 2u64 == 2) by (bit_vector);
    assert((1u64 | 2u64) & 1 != 0 && (1u64 | 2u64) & 2 != 0) by (bit_vector);
}

/// A record holds segment register `s`'s fields as `reg_of` reads them from its view.
proof fn lemma_segment_of<B: ControlBlock>(rec: Record<B>, s: Segment)
    ensures
        ({
            let (regs, g, f) = (held(rec, rec.limits.features), rec.block.guest(), B::spec_fixed());
            &&& reg_of(regs, Reg::Base(s), f) == g.reg(Reg::Base(s))
            &&& reg_of(regs, Reg::Limit(s), f) == g.reg(Reg::Limit(s))
            &&& reg_of(regs, Reg::Selector(s), f) == g.reg(Reg::Selector(s))
            &&& reg_of(regs, Reg::Attributes(s), f) == g.reg(Reg::Attributes(s))
        }),
{
    let g = rec.block.guest();
    let regs = held(rec, rec.limits.features);
    let n = (name::ES.0 + segment_index(s)) as nat;
    rec.block.lemma_regs_fit();
    lemma_held(rec, n);
    assert(segment_at(segment_index(s) as int) == s);
    assert(loc(n) == Loc::Segment(s));
    assert(Reg::Limit(s).fits(g.reg(Reg::Limit(s))));
    assert(Reg::Selector(s).fits(g.reg(Reg::Selector(s))));
    assert(Reg::Attributes(s).fits(g.reg(Reg::Attributes(s))));
    lemma_segment_fields(
        g.reg(Reg::Base(s)),
        g.reg(Reg::Limit(s)),
        g.reg(Reg::Selector(s)),
        g.reg(Reg::Attributes(s)),
    );
    assert(segment_value(regs, s) == segment_bits(
        g.reg(Reg::Base(s)),
        g.reg(Reg::Limit(s)),
        g.reg(Reg::Selector(s)),
        g.reg(Reg::Attributes(s)),
    ));
}

/// A record whose guest state its view determines holds register `r` as `reg_of` reads it from
/// the view.
pub(crate) proof fn lemma_reg_of<B: ControlBlock>(rec: Record<B>, r: Reg)
    requires
        determined(rec.block.guest(), B::spec_fixed()),
    ensures
        reg_of(held(rec, rec.limits.features), r, B::spec_fixed()) == rec.block.guest().reg(r),
{
    let g = rec.block.guest();
    let regs = held(rec, rec.limits.features);
    rec.block.lemma_regs_fit();
    match r {
        Reg::Cr0 => {
            lemma_held(rec, name::CR0.0 as nat);
        },
        Reg::Cr4 => {
            lemma_held(rec, name::CR4.0 as nat);
        },
        Reg::DebugCtl => {},
        Reg::Base(s) => lemma_segment_of(rec, s),
        Reg::Limit(s) => lemma_segment_of(rec, s),
        Reg::Selector(s) => lemma_segment_of(rec, s),
        Reg::Attributes(s) => lemma_segment_of(rec, s),
        Reg::GdtrBase | Reg::GdtrLimit => {
            lemma_held(rec, name::GDTR.0 as nat);
            assert(Reg::GdtrLimit.fits(g.reg(Reg::GdtrLimit)));
            lemma_table_fields(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit));
            assert(table_value(regs, true) == table_bits(
                g.reg(Reg::GdtrBase),
                g.reg(Reg::GdtrLimit),
            ));
        },
        Reg::IdtrBase | Reg::IdtrLimit => {
            lemma_held(rec, name::IDTR.0 as nat);
            assert(Reg::IdtrLimit.fits(g.reg(Reg::IdtrLimit)));
            lemma_table_fields(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit));
            assert(table_value(regs, false) == table_bits(
                g.reg(Reg::IdtrBase),
                g.reg(Reg::IdtrLimit),
            ));
        },
        _ => {
            if plain(r) {
                lemma_plain(r);
                lemma_held(rec, name_of(Loc::Block(r)));
            } else {
                rec.block.lemma_absent();
                assert(!r.wf());
            }
        },
    }
}

/// A record whose guest state its view determines has its block's guest state as `state_of`
/// gives it from the view's registers and activity.
pub proof fn lemma_state_of<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    requires
        determined(rec.block.guest(), B::spec_fixed()),
    ensures
        state_of(rec.view(events).regs, rec.view(events).activity, B::spec_fixed())
            == rec.block.guest().state(),
{
    let g = rec.block.guest();
    let v = rec.view(events);
    let s = state_of(v.regs, v.activity, B::spec_fixed());
    assert forall|r: Reg| #[trigger] reg_of(v.regs, r, B::spec_fixed()) == g.reg(r) by {
        lemma_reg_of(rec, r);
    }
    assert(s.reg =~= g.state().reg);
    lemma_held(rec, name::INTERRUPT_STATE.0 as nat);
    assert(loc(name::INTERRUPT_STATE.0 as nat) == Loc::Interrupt);
    lemma_interrupt_fields(g.shadow, g.nmi_blocked);
    assert(run_of(g.activity@) == g.activity);
    assert(s == g.state());
}

/// A record whose guest state its view determines, and whose delivery to redo reads back from its
/// pending interruption, has deliveries that DispatchVp takes exactly where its view does
/// (`spec::deliverable`): the view's pending interruption and pending event 0 are the record's,
/// and the VP runs with the CR0.PE that it reads, since hv doesn't own PE.
pub(crate) proof fn lemma_deliverable<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    requires
        determined(rec.block.guest(), B::spec_fixed()),
        rec.wf(),
    ensures
        deliverable(rec.view(events).regs) == (!both_pending(rec) && spec_delivery_ok(
            rec.block.guest().reg(Reg::Cr0),
            rec.redo,
            rec.event0,
        )),
{
    let g = rec.block.guest();
    lemma_plan_inputs(rec, events);
    lemma_held(rec, name::PENDING_EVENT0.0 as nat);
    assert(loc(name::PENDING_EVENT0.0 as nat) == Loc::Event);
    lemma_held(rec, name::CR0.0 as nat);
    assert(loc(name::CR0.0 as nat) == Loc::Cr0);
    let (cr0, vis, f) = (
        g.reg(Reg::Cr0),
        g.cr0_owned.visible(g.reg(Reg::Cr0)),
        B::spec_fixed().cr0,
    );
    B::lemma_fixed();
    assert(CHILD_CR0 == 0x6000_0000) by (compute_only);
    assert(cr0 & 1 == vis & 1) by (bit_vector)
        requires
            cr0 == (vis & !0x6000_0000u64) | f,
            f & !0x20u64 == 0,
    ;
}

/// The switched MSRs that a record's view holds are its own (`exits::msrs_loadable` reads them
/// from the record): its view's MSRs pass `spec::msrs_ok` exactly when the record's values pass.
proof fn lemma_msrs<B: ControlBlock>(rec: Record<B>, events: Set<Event>, rules: MsrRules)
    ensures
        msrs_ok(rec.view(events).regs, rules) == msr_values_ok(
            rec.msrs[0],
            rec.msrs[1],
            rec.msrs[2],
            rec.msrs[3],
            rec.msrs[4],
            rec.msrs[5],
            rec.msrs[6],
            rules,
        ),
{
    lemma_held(rec, name::STAR.0 as nat);
    assert(loc(name::STAR.0 as nat) == Loc::Msr(0));
    lemma_held(rec, name::LSTAR.0 as nat);
    assert(loc(name::LSTAR.0 as nat) == Loc::Msr(1));
    lemma_held(rec, name::CSTAR.0 as nat);
    assert(loc(name::CSTAR.0 as nat) == Loc::Msr(2));
    lemma_held(rec, name::SFMASK.0 as nat);
    assert(loc(name::SFMASK.0 as nat) == Loc::Msr(3));
    lemma_held(rec, name::KERNEL_GS_BASE.0 as nat);
    assert(loc(name::KERNEL_GS_BASE.0 as nat) == Loc::Msr(4));
    lemma_held(rec, name::TSC_AUX.0 as nat);
    assert(loc(name::TSC_AUX.0 as nat) == Loc::Msr(5));
    lemma_held(rec, name::XSS.0 as nat);
    assert(loc(name::XSS.0 as nat) == Loc::Msr(6));
}

/// DispatchVp refuses a checkable record's VP, for both a delivery to redo and a pending exception
/// event (`child::both_pending`), for a first delivery that VM entry can't make
/// (`child::delivery_ok`), for 32-bit PAE paging, for failing the entry checks
/// (`dispatch::pae_paging`, `Processor::check`), or for switched MSRs that the CPUs with rules
/// `rules` wouldn't load (`exits::msrs_loadable`), exactly when hv-spec's `state_valid` fails for
/// the record's view on a platform whose enterable set is `spec::enterable` of the CPU's entry
/// capabilities and those rules. Its delivery to redo reads back from its pending interruption
/// (`switch::alike::redo_wf`), as every record's does (`Record::wf`).
pub proof fn lemma_refused<P: Processor>(
    cpu: &P,
    rec: Record<P::Block>,
    events: Set<Event>,
    rules: MsrRules,
)
    requires
        checkable(rec, cpu.caps()),
        rec.wf(),
    ensures
        (both_pending(rec) || !spec_delivery_ok(
            rec.block.guest().reg(Reg::Cr0),
            rec.redo,
            rec.event0,
        ) || spec_pae_paging(rec.block.guest()) || !cpu.valid(&rec.block) || !msr_values_ok(
            rec.msrs[0],
            rec.msrs[1],
            rec.msrs[2],
            rec.msrs[3],
            rec.msrs[4],
            rec.msrs[5],
            rec.msrs[6],
            rules,
        )) == !enterable::<P>(cpu.entry_caps(), rules).contains(
            (rec.view(events).regs, rec.view(events).activity),
        ),
{
    reveal(ready);
    let g = rec.block.guest();
    let v = rec.view(events);
    lemma_state_of(rec, events);
    lemma_deliverable(rec, events);
    lemma_msrs(rec, events, rules);
    assert(CR0_PG == 0x8000_0000 && CR4_PAE == 0x20 && EFER_LMA == 0x400) by (compute_only);
    assert(spec_pae_paging(g) == g.state().pae());
    if !g.state().pae() {
        cpu.lemma_valid_splits(&rec.block);
        cpu.lemma_controls_ok(&rec.block);
    }
    assert(enterable::<P>(cpu.entry_caps(), rules).contains((v.regs, v.activity)) == (P::accepts(
        cpu.entry_caps(),
        g.state(),
    ) && !g.state().pae() && deliverable(v.regs) && msrs_ok(v.regs, rules)));
}

/// A ready record keeps its guest as `child_guest` says: `determined` holds IA32_DEBUGCTL at 0 and
/// hv's CR0 bits at `OWNED_CR0`, which leaves PE to the child.
pub proof fn lemma_child_guest<B: ControlBlock>(rec: Record<B>, caps: Caps)
    requires
        ready(rec.block, caps),
    ensures
        child_guest(rec),
        determined(rec.block.guest(), B::spec_fixed()),
{
    reveal(ready);
    assert(OWNED_CR0 & 1 == 0) by (compute_only);
}

/// The VP of a ready record is active unless it's shut down, as a child's run needs it
/// (`child::run`): a ready block is never halted (`determined`), and no record's waits for a SIPI
/// (`Record::wf`).
pub proof fn lemma_active<B: ControlBlock>(rec: Record<B>, caps: Caps)
    requires
        rec.wf(),
        ready(rec.block, caps),
        !(rec.block.guest().activity is Shutdown),
    ensures
        rec.block.guest().activity is Active,
{
    reveal(ready);
}

} // verus!
