// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's accesses to its vLAPIC: hv-vlapic's WRMSR gives hv-spec's write
//! (`exit::apic_allows`), and a write pends no vector below 16, so it keeps the VP's APIC side
//! tied.

use vstd::prelude::*;

use hv_hwspec::bits::mask;
use hv_hwspec::lapic::Lapic;
use hv_hwspec::lapic::access::{
    Apic, Effect, LVT_MASK, SEND_ILLEGAL_VECTOR, lvt_index, reserved_access_allows, write_allows,
};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::mode::page_interface;
use hv_hwspec::lapic::regs::{Lvt, Reg, x2apic_reg, xapic_reg};
use hv_hwspec::lapic::timer::{Count, deadline_after};
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::{VERSION, nmi_pending};
use hv_spec::exit::proofs::lemma_written_irr;
use hv_spec::exit::{
    ApicAccess, ApicResult, apic_allows, apic_events, count_writes, eoi_broadcast, is_init,
    is_sipi, send_errors, write_errors,
};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::Access;
use super::spec::{access_view, floor_kept, spec_page_index};
use crate::apic::history::LocalView;
use crate::apic::plan::proofs::{lemma_low_clear, lemma_receive_low};
use crate::apic::plan::spec::tied_view;

verus! {

/// `Vlapic::wrmsr`, followed only for an ICR by `Vlapic::send`, refines one `Exit::Apic`.
/// Writing the ICR itself detects no error; its send can change the IRR but not the timer mode.
/// A timer register's write, which the timer's count takes, leaves the vLAPIC's registers.
pub proof fn lemma_written_mid(
    pre: Apic,
    written: Apic,
    post: Apic,
    msr: u32,
    value: u64,
    e: Effect,
)
    requires
        exists|mid: Apic|
            #![trigger error_allows(pre.ints.errors, mid, written)]
            write_allows(
                pre,
                mid,
                x2apic_reg(hv_vlapic::regs::VERSION, msr).unwrap(),
                true,
                value,
                e,
            ) && error_allows(pre.ints.errors, mid, written),
        if e is Ipi {
            write_errors(pre.ints.errors, written, e, true, post)
        } else {
            post == written
        },
    ensures
        post.lvt == written.lvt,
        e matches Effect::Timer(r, _) ==> (r is InitialCount || r is Dcr) && post == pre,
        exists|mid: Apic| #[trigger]
            write_allows(pre, mid, x2apic_reg(VERSION, msr as nat as u32)->0, true, value, e)
                && write_errors(pre.ints.errors, mid, e, true, post),
{
    let mid = choose|mid: Apic|
        #![trigger error_allows(pre.ints.errors, mid, written)]
        write_allows(pre, mid, x2apic_reg(hv_vlapic::regs::VERSION, msr).unwrap(), true, value, e)
            && error_allows(pre.ints.errors, mid, written);
    if let Effect::Ipi(icr) = e {
        assert(x2apic_reg(VERSION, msr)->0 is Icr);
        assert(mid == written);
        let sent = choose|sent: Apic|
            #![trigger error_allows(written.ints.errors, sent, post)]
            send_errors(written, icr, true, sent) && error_allows(written.ints.errors, sent, post);
        assert(sent.lvt == post.lvt);
    }
    assert(write_allows(pre, mid, x2apic_reg(VERSION, msr as nat as u32)->0, true, value, e));
}

/// A write that isn't to the timer's registers, and leaves its count stopped or with the floor that
/// it had, keeps the floor (`floor_kept`).
pub proof fn lemma_floor_kept(count: Count, held: nat, after: nat)
    requires
        count.end is None || after == held,
    ensures
        floor_kept(count, Effect::None, held, after),
{
    reveal(floor_kept);
}

/// `Vlapic::xapic_write` of a store's low 32 bits, followed only for an ICR by `Vlapic::send`,
/// refines one `Exit::Apic` of the xAPIC page with the store's operand: an xAPIC-mode write reads
/// only its value's low 32 bits. Writing the ICR itself detects no error; its send can change the
/// IRR but not the timer mode. A timer register's write, which the timer's count takes, leaves the
/// vLAPIC's registers.
pub proof fn lemma_page_written(
    pre: Apic,
    written: Apic,
    post: Apic,
    index: u64,
    operand: u64,
    e: Effect,
)
    requires
        exists|mid: Apic|
            #![trigger error_allows(pre.ints.errors, mid, written)]
            match xapic_reg(hv_vlapic::regs::VERSION, index) {
                Some(reg) => write_allows(pre, mid, reg, false, (operand as u32) as u64, e),
                None => reserved_access_allows(pre, mid) && e is None,
            } && error_allows(pre.ints.errors, mid, written),
        if e is Ipi {
            write_errors(pre.ints.errors, written, e, false, post)
        } else {
            post == written
        },
    ensures
        post.lvt == written.lvt,
        e matches Effect::Timer(r, _) ==> (r is InitialCount || r is Dcr) && post == pre,
        match xapic_reg(VERSION, index as nat as u64) {
            Some(reg) => exists|mid: Apic| #[trigger]
                write_allows(pre, mid, reg, false, operand, e) && write_errors(
                    pre.ints.errors,
                    mid,
                    e,
                    false,
                    post,
                ),
            None => {
                &&& e is None
                &&& exists|mid: Apic|
                    #![trigger error_allows(pre.ints.errors, mid, post)]
                    reserved_access_allows(pre, mid) && error_allows(pre.ints.errors, mid, post)
            },
        },
{
    let mid = choose|mid: Apic|
        #![trigger error_allows(pre.ints.errors, mid, written)]
        match xapic_reg(hv_vlapic::regs::VERSION, index) {
            Some(reg) => write_allows(pre, mid, reg, false, (operand as u32) as u64, e),
            None => reserved_access_allows(pre, mid) && e is None,
        } && error_allows(pre.ints.errors, mid, written);
    if let Some(reg) = xapic_reg(VERSION, index) {
        assert(mask(31, 0) == 0xffff_ffff) by (compute);
        assert(((operand as u32) as u64 & 0xffff_ffffu64) as u32 == (operand
            & 0xffff_ffffu64) as u32) by (bit_vector);
        assert(write_allows(pre, mid, reg, false, operand, e));
        if let Effect::Ipi(icr) = e {
            assert(reg is Icr);
            assert(mid == written);
            let sent = choose|sent: Apic|
                #![trigger error_allows(written.ints.errors, sent, post)]
                send_errors(written, icr, false, sent) && error_allows(
                    written.ints.errors,
                    sent,
                    post,
                );
            assert(sent.lvt == post.lvt);
        }
        assert(write_allows(pre, mid, reg, false, operand, e) && write_errors(
            pre.ints.errors,
            mid,
            e,
            false,
            post,
        ));
    } else {
        assert(reserved_access_allows(pre, mid) && error_allows(pre.ints.errors, mid, post));
    }
}

/// A store of `operand` to the xAPIC page at guest-physical address `gpa`, with effect `e`, which
/// takes the vLAPIC's registers from `pre` to `post` as `lemma_page_written` says, and the timer's
/// count from `c` to `after` with the timer's clock at `now`, is one that hv-spec's
/// `exit::apic_allows` allows. It has a query of its own, since `serve`'s holds every other access
/// too.
pub proof fn lemma_page_served(
    pre: Apic,
    post: Apic,
    base: u64,
    deadline: u64,
    c: Count,
    after: Count,
    now: nat,
    width: nat,
    gpa: u64,
    operand: u64,
    e: Effect,
)
    requires
        page_interface(apic_mode(base)),
        count_writes(pre, post, c, now, e, after),
        match xapic_reg(VERSION, spec_page_index(gpa)) {
            Some(reg) => exists|mid: Apic| #[trigger]
                write_allows(pre, mid, reg, false, operand, e) && write_errors(
                    pre.ints.errors,
                    mid,
                    e,
                    false,
                    post,
                ),
            None => {
                &&& e is None
                &&& exists|mid: Apic|
                    #![trigger error_allows(pre.ints.errors, mid, post)]
                    reserved_access_allows(pre, mid) && error_allows(pre.ints.errors, mid, post)
            },
        },
    ensures
        apic_allows(
            pre,
            base,
            deadline,
            c,
            now,
            width,
            access_view(Access::PageWrite(gpa)),
            operand,
            ApicResult::Written {
                apic: post,
                base,
                deadline: deadline_after(pre, post, deadline),
                count: after,
                effect: e,
            },
        ),
{
    // The requires' witnesses are about `post` and `e`, and `apic_allows`'s existentials about
    // the result's fields. A solver links the two only once it weighs those field terms, which the
    // postcondition's unfolding alone may never make it do; naming them here does.
    let result = ApicResult::Written {
        apic: post,
        base,
        deadline: deadline_after(pre, post, deadline),
        count: after,
        effect: e,
    };
    assert(result->apic == post && result->effect == e);
}

/// A register write sets no IRR flag below 16 (`access::write_allows`): only an x2APIC SELF IPI
/// pends a vector here, and receiving an illegal one records an error instead. An ICR write's IPI,
/// the self shorthand's included, leaves as the write's effect, for the sender to deliver after the
/// hold, where receiving an illegal vector records an error too.
proof fn lemma_write_low(pre: Apic, post: Apic, r: Reg, x2apic: bool, value: u64, e: Effect)
    requires
        write_allows(pre, post, r, x2apic, value, e),
        pre.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] pre.ints.irr[w],
    ensures
        post.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] post.ints.irr[w],
{
    if r is SelfIpi {
        let vector = (((value & mask(31, 0)) as u32) & 0xff) as u8;
        let sent = if vector < 16 {
            Lapic { errors: pre.ints.errors | SEND_ILLEGAL_VECTOR, ..pre.ints }
        } else {
            pre.ints
        };
        lemma_receive_low(sent, post.ints, vector, false);
    } else {
        assert(post.ints.irr == pre.ints.irr);
    }
}

/// The error interrupt sets no IRR flag below 16 (`local::error_allows`): it delivers the LVT
/// error entry's vector as a fixed interrupt, and an illegal one pends nothing.
proof fn lemma_error_low(before: u32, mid: Apic, post: Apic)
    requires
        error_allows(before, mid, post),
        mid.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] mid.ints.irr[w],
    ensures
        post.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] post.ints.irr[w],
{
    let entry = mid.lvt[lvt_index(Lvt::Error)];
    if before == 0 && mid.ints.errors != 0 && entry & LVT_MASK == 0 {
        lemma_receive_low(mid.ints, post.ints, (entry & 0xff) as u8, false);
    }
}

/// A write that the vLAPIC with registers `a` allows (`exit::apic_allows`' `Written` result) pends
/// no vector below 16 if none pended before, as every APIC's IRR: so `exit::proofs::
/// lemma_written_irr`'s premise holds of the registers that the write leaves. A change of
/// IA32_APIC_BASE's mode keeps the IRR or clears it, IA32_TSC_DEADLINE and CR8 leave it, a write to
/// a reserved offset of the xAPIC page leaves it but for its error interrupt, and a register's
/// write and its error interrupt (including a send error's) pend only legal vectors.
pub proof fn lemma_written_low(
    a: Apic,
    base: u64,
    deadline: u64,
    count: Count,
    now: nat,
    maxphyaddr: nat,
    access: ApicAccess,
    operand: u64,
    result: ApicResult,
)
    requires
        apic_allows(a, base, deadline, count, now, maxphyaddr, access, operand, result),
        result is Written,
        a.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] a.ints.irr[w],
    ensures
        result->apic.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] result->apic.ints.irr[w],
{
    match access {
        ApicAccess::Write { msr } => if msr != hv_spec::abi::apic::MSR_APIC_BASE && msr
            != hv_spec::abi::apic::MSR_TSC_DEADLINE {
            lemma_reg_written_low(a, x2apic_reg(VERSION, msr as u32)->0, true, operand, result);
        },
        ApicAccess::Page { index, .. } => match xapic_reg(VERSION, index as u64) {
            Some(r) => lemma_reg_written_low(a, r, false, operand, result),
            None => {
                let mid = choose|mid: Apic|
                    #![trigger error_allows(a.ints.errors, mid, result->apic)]
                    reserved_access_allows(a, mid) && error_allows(
                        a.ints.errors,
                        mid,
                        result->apic,
                    );
                lemma_error_low(a.ints.errors, mid, result->apic);
            },
        },
        _ => {},
    }
}

/// A write of register `r`, in x2APIC mode if `x2apic` and in xAPIC mode otherwise, with its send
/// errors and its error interrupt (`exit::write_errors`), pends no vector below 16 if none pended
/// before (`lemma_written_low`).
proof fn lemma_reg_written_low(a: Apic, r: Reg, x2apic: bool, operand: u64, result: ApicResult)
    requires
        exists|mid: Apic| #[trigger]
            write_allows(a, mid, r, x2apic, operand, result->effect) && write_errors(
                a.ints.errors,
                mid,
                result->effect,
                x2apic,
                result->apic,
            ),
        a.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] a.ints.irr[w],
    ensures
        result->apic.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] result->apic.ints.irr[w],
{
    let mid = choose|mid: Apic| #[trigger]
        write_allows(a, mid, r, x2apic, operand, result->effect) && write_errors(
            a.ints.errors,
            mid,
            result->effect,
            x2apic,
            result->apic,
        );
    lemma_write_low(a, mid, r, x2apic, operand, result->effect);
    if let Effect::Ipi(icr) = result->effect {
        let sent = choose|sent: Apic|
            #![trigger error_allows(mid.ints.errors, sent, result->apic)]
            send_errors(mid, icr, x2apic, sent) && error_allows(
                mid.ints.errors,
                sent,
                result->apic,
            );
        lemma_error_low(mid.ints.errors, sent, result->apic);
    } else {
        lemma_error_low(a.ints.errors, mid, result->apic);
    }
}

/// A write whose EOI the vLAPIC broadcasts (`exit::eoi_broadcast`) leaves its IRR: only an EOI
/// broadcasts, which clears an ISR flag, and it records no error, so it raises no error interrupt.
pub proof fn lemma_eoi_irr(
    a: Apic,
    base: u64,
    deadline: u64,
    count: Count,
    now: nat,
    maxphyaddr: nat,
    access: ApicAccess,
    operand: u64,
    result: ApicResult,
)
    requires
        apic_allows(a, base, deadline, count, now, maxphyaddr, access, operand, result),
        eoi_broadcast(result),
    ensures
        result->apic.ints.irr == a.ints.irr,
{
    let reg = match access {
        ApicAccess::Write { msr } => Some((x2apic_reg(VERSION, msr as u32)->0, true)),
        ApicAccess::Page { index, .. } => Some((xapic_reg(VERSION, index as u64)->0, false)),
        _ => None,
    };
    if let Some((r, x2)) = reg {
        let mid = choose|mid: Apic| #[trigger]
            write_allows(a, mid, r, x2, operand, result->effect) && error_allows(
                a.ints.errors,
                mid,
                result->apic,
            );
        assert(r is Eoi);
        assert(hv_hwspec::lapic::eoi(a.ints).0.irr == a.ints.irr);
        assert(result->apic == mid);
    }
}

/// A write that the vLAPIC of tied APIC side `found` allows, which leaves its registers as
/// `after`'s and its events as `exit::apic_events` says, keeps the side tied, and its NMI: an EOI
/// broadcast leaves the IRR and the events, and another write's events, which take the IRR's new
/// vectors from VP `vp` itself (`exit::written_events`), give the IRR, whose vectors are 16 or
/// above, and keep the NMI's events and lack the PIC's.
pub proof fn lemma_written_tied(
    found: LocalView,
    after: LocalView,
    vp: VpRef,
    now: nat,
    width: nat,
    access: ApicAccess,
    operand: u64,
    result: ApicResult,
)
    requires
        tied_view(found),
        apic_allows(
            found.apic,
            found.base,
            found.deadline,
            found.count,
            now,
            width,
            access,
            operand,
            result,
        ),
        result is Written,
        after.apic == result->apic,
        after.events == apic_events(found.events, result, vp),
    ensures
        tied_view(after),
        nmi_pending(after.events) == nmi_pending(found.events),
{
    let (a, base, d, c) = (found.apic, found.base, found.deadline, found.count);
    lemma_low_clear(found);
    if eoi_broadcast(result) {
        lemma_eoi_irr(a, base, d, c, now, width, access, operand, result);
    } else {
        lemma_written_low(a, base, d, c, now, width, access, operand, result);
        lemma_written_irr(found.events, after.apic, vp);
        assert forall|e: Event| #[trigger] after.events.contains(e) implies !(e.source is Pic) && (
        e.vector < 256 || is_init(e) || is_sipi(e)) by {
            if !found.events.contains(e) {
                assert(e.source == IrqSource::Vp { from: vp } && e.vector < 256);
            }
        }
        if nmi_pending(found.events) {
            let e = choose|e: Event| #[trigger] found.events.contains(e) && e.vector == 2;
            assert(after.events.contains(e));
        }
        if nmi_pending(after.events) {
            let e = choose|e: Event| #[trigger] after.events.contains(e) && e.vector == 2;
            assert(found.events.contains(e));
        }
    }
}

} // verus!
