// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a stage B VP's dispatch applies of its latched INIT and SIPI is hv-spec's application
//! (`hypercall::vp::init_applied`, `sipi_applied`) to the VP's model (`Record::view_b`), as T5's
//! `child::Latched::ok` says (`lemma_latched_ok`). The APIC side takes its part
//! (`apic::Local::apply_latches`, `apic::latch::spec::applied`), and the record takes the rest
//! (`signal::child`'s `init` and `start`, whose views are hv-spec's `exit::child_init_state` and
//! `sipi_state`). The model writes the vLAPIC's registers over the record's view's
//! (`side_written`), and neither INIT's state nor a SIPI's writes a name of the vLAPIC's, all of
//! which are above EFER's (`above`), so each part applies to its own registers. INIT's signature
//! is the one that the VP's CPUID table gives, which hv-spec's `exit::cpuid_result` reads
//! (`lemma_signature`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::deadline_after;
use hv_spec::abi::apic::{APIC_IRR0, apic_names, apic_of, init_regs, regs_of, vlapic_events};
use hv_spec::abi::reg;
use hv_spec::abi::xsave::table_result;
use hv_spec::exit::{
    CHILD_CODE_ATTRIBUTES, SIPI_SIGNAL, child_init_state, cpuid_dynamic, cpuid_result, init_state,
    is_init, is_sipi, sipi_state,
};
use hv_spec::hypercall::vp::{init_applied, sipi_applied, sipi_vector};
use hv_spec::prim::{ROOT, RegId, Regs, VpRef};
use hv_spec::state::{Event, State, Vp};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::apic::latch::proofs::{lemma_latch_fields, lemma_started};
use crate::apic::latch::spec::{applied, init_side, sipi_side, started};
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::spec::reads_side;
use crate::apic::state::model::{lemma_apic_of, vlapic_wf};
use crate::apic::{Local, tied, view_of};
use crate::child::Latched;
use crate::record::Record;

verus! {

/// Registers `x` hold none of the names that INIT's state or a SIPI's writes
/// (`exit::init_state`, `sipi_state`), which are all EFER's or below it, nor the PIC origin, which
/// a child's INIT clears (`exit::child_init_state`).
pub open spec fn above(x: Regs) -> bool {
    forall|n: RegId| #[trigger]
        x.contains_key(n) ==> n > name::EFER.0 as nat && n != name::PENDING_INTERRUPTION_ORIGIN.0
}

/// The registers that a stage B VP's model writes from APIC side `apic` over its record's view's
/// (`Record::view_b`, hv-spec's `abi::apic::written_regs`): the vLAPIC's, but the IRR's words,
/// which the events hold; IA32_APIC_BASE; IA32_TSC_DEADLINE; and the x2APIC ID as
/// `InitialApicId`.
pub open spec fn side_written(apic: LocalView) -> Regs {
    regs_of(apic.apic, false).remove_keys(Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8)).insert(
        reg(name::APIC_BASE),
        apic.base as int,
    ).insert(reg(name::TSC_DEADLINE), apic.deadline as int).insert(
        reg(name::INITIAL_APIC_ID),
        apic.apic.x2apic_id as int,
    )
}

/// The vLAPIC's names are above INIT's and a SIPI's.
proof fn lemma_side_above(apic: LocalView)
    ensures
        above(side_written(apic)),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// A stage B VP's model holds its record's view's registers, with its APIC side's written over
/// them.
proof fn lemma_written_over<B: ControlBlock>(rec: Record<B>, apic: LocalView, pic: Option<u8>)
    ensures
        rec.view_b(apic, pic).regs == rec.view(Set::<Event>::empty()).regs.union_prefer_right(
            side_written(apic),
        ),
{
    assert(rec.view_b(apic, pic).regs =~= rec.view(Set::<Event>::empty()).regs.union_prefer_right(
        side_written(apic),
    ));
}

/// INIT's state of a child's registers `r`, with registers `x` above INIT's names written over
/// them, is INIT's state of `r` with `x` written over it.
proof fn lemma_init_over(r: Regs, x: Regs, signature: nat)
    requires
        above(x),
    ensures
        child_init_state(r.union_prefer_right(x), signature) == child_init_state(
            r,
            signature,
        ).union_prefer_right(x),
{
    reveal(init_state);
    assert(!x.contains_key(reg(name::CR0)));
    assert(!x.contains_key(reg(name::PENDING_INTERRUPTION_ORIGIN)));
    assert(child_init_state(r.union_prefer_right(x), signature) =~= child_init_state(
        r,
        signature,
    ).union_prefer_right(x));
}

/// A SIPI's state of registers `r`, with registers `x` above a SIPI's names written over them, is
/// a SIPI's state of `r` with `x` written over it.
proof fn lemma_sipi_over(r: Regs, x: Regs, vector: nat, cs: nat)
    requires
        above(x),
    ensures
        sipi_state(r.union_prefer_right(x), vector, cs) == sipi_state(
            r,
            vector,
            cs,
        ).union_prefer_right(x),
{
    reveal(sipi_state);
    assert(!x.contains_key(reg(name::CS)) && !x.contains_key(reg(name::RIP)));
    assert(sipi_state(r.union_prefer_right(x), vector, cs) =~= sipi_state(
        r,
        vector,
        cs,
    ).union_prefer_right(x));
}

/// The vLAPIC's registers that INIT gives a stage B VP's model `vp` (`abi::apic::init_regs`),
/// whose APIC is side `apic`'s, written over the side's, are those of the side that INIT leaves
/// (`latch::spec::init_side`): INIT's vLAPIC and timer deadline, with the side's IA32_APIC_BASE
/// and ID.
proof fn lemma_init_written(vp: Vp, apic: LocalView)
    requires
        apic_of(vp) == apic.apic,
    ensures
        side_written(apic).union_prefer_right(init_regs(vp)) == side_written(
            LocalView {
                apic: init(apic.apic),
                deadline: deadline_after(apic.apic, init(apic.apic), apic.deadline),
                ..apic
            },
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let after = LocalView {
        apic: init(apic.apic),
        deadline: deadline_after(apic.apic, init(apic.apic), apic.deadline),
        ..apic
    };
    assert(!apic_names().contains(reg(name::APIC_BASE)));
    assert(!apic_names().contains(reg(name::TSC_DEADLINE)));
    assert(!apic_names().contains(reg(name::INITIAL_APIC_ID)));
    assert(side_written(apic).union_prefer_right(init_regs(vp)) =~= side_written(after));
}

/// A child's VP of record `rec` reads its signature, CPUID.01H:EAX, from its CPUID table, as
/// hv-spec's `exit::cpuid_result` gives it to a VP with that table: no register changes it.
pub proof fn lemma_signature<B: ControlBlock>(rec: Record<B>, s: State, v: VpRef)
    requires
        v.partition != ROOT,
        s.vp(v).cpuid == rec.view(Set::<Event>::empty()).cpuid,
    ensures
        cpuid_result(s, v, 1, 0).0 == table_result(rec.view(Set::<Event>::empty()).cpuid, 1, 0).0,
{
    reveal(cpuid_dynamic);
}

/// hv-spec's INIT of stage B VP `v` of state `s`, whose model is record `rec`'s with tied APIC
/// side `apic` and the PIC's vector `pic` (`Record::view_b`), with any window request, gives the
/// model of record `mid` with the side that INIT leaves (`init_side`), where `mid`'s view holds
/// INIT's state of `rec`'s, for the VP's signature, if `apic` latches an INIT, and `rec`'s
/// otherwise.
proof fn lemma_init_b<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    mid: Record<B>,
    apic: LocalView,
    pic: Option<u8>,
)
    requires
        s.vp(v) == (Vp { window: s.vp(v).window, ..rec.view_b(apic, pic) }),
        tied_view(apic),
        vlapic_wf(apic.apic),
        mid.view(Set::<Event>::empty()).regs == if exists|e: Event| #[trigger]
            apic.events.contains(e) && is_init(e) {
            child_init_state(rec.view(Set::<Event>::empty()).regs, cpuid_result(s, v, 1, 0).0)
        } else {
            rec.view(Set::<Event>::empty()).regs
        },
        mid.view(Set::<Event>::empty()).cpuid == rec.view(Set::<Event>::empty()).cpuid,
        mid.run_page == rec.run_page,
    ensures
        init_applied(s, v) == (Vp { window: s.vp(v).window, ..mid.view_b(init_side(apic), pic) }),
{
    reveal(init_applied);
    let vp = s.vp(v);
    let w = init_side(apic);
    let target = Vp { window: vp.window, ..mid.view_b(w, pic) };
    // The PIC's event, below 256, is no latch.
    assert forall|e: Event| #[trigger]
        vp.events.contains(e) && e.vector >= 256 implies apic.events.contains(e) by {}
    if exists|e: Event| #[trigger] apic.events.contains(e) && is_init(e) {
        let e = choose|e: Event| #[trigger] apic.events.contains(e) && is_init(e);
        assert(vp.events.contains(e));
        let (h, x) = (rec.view(Set::<Event>::empty()).regs, side_written(apic));
        lemma_written_over(rec, apic, pic);
        lemma_written_over(mid, w, pic);
        lemma_side_above(apic);
        lemma_init_over(h, x, cpuid_result(s, v, 1, 0).0);
        assert(vlapic_events(vp.events) =~= vlapic_events(apic.events));
        assert(reads_side(vp.regs, apic)) by {
            broadcast use vstd::set_lib::range_set_properties;

        }
        lemma_apic_of(vp, apic);
        lemma_init_written(vp, apic);
        assert(init_applied(s, v).regs =~= target.regs);
        assert(init_applied(s, v).events =~= target.events);
    } else {
        assert(mid.view_b(apic, pic).regs == rec.view_b(apic, pic).regs);
    }
}

/// hv-spec's SIPI of a stage B VP whose model `vp` is record `mid`'s with APIC side `apic`, which
/// holds none of the PIC's events, and the PIC's vector `pic`, with any window request, gives the
/// model of record `after` with the side that the SIPI leaves (`sipi_side`). `after`'s view holds
/// a SIPI's state of `mid`'s for vector `start` if the SIPI starts the VP, which waits for it, and
/// whose every latched SIPI has that vector, and `mid`'s otherwise.
proof fn lemma_sipi_b<B: ControlBlock>(
    vp: Vp,
    mid: Record<B>,
    after: Record<B>,
    apic: LocalView,
    pic: Option<u8>,
    start: Option<u8>,
)
    requires
        vp == (Vp { window: vp.window, ..mid.view_b(apic, pic) }),
        forall|e: Event| #[trigger] apic.events.contains(e) ==> !(e.source is Pic),
        (start is Some) == (apic.activity is WaitForSipi && exists|e: Event| #[trigger]
            apic.events.contains(e) && is_sipi(e)),
        start matches Some(x) ==> forall|e: Event| #[trigger]
            apic.events.contains(e) && is_sipi(e) ==> e.vector == SIPI_SIGNAL + x as nat,
        after.view(Set::<Event>::empty()).regs == match start {
            Some(x) => sipi_state(
                mid.view(Set::<Event>::empty()).regs,
                x as nat,
                CHILD_CODE_ATTRIBUTES,
            ),
            None => mid.view(Set::<Event>::empty()).regs,
        },
        after.view(Set::<Event>::empty()).cpuid == mid.view(Set::<Event>::empty()).cpuid,
        after.run_page == mid.run_page,
    ensures
        sipi_applied(vp) == (Vp { window: vp.window, ..after.view_b(sipi_side(apic), pic) }),
{
    reveal(sipi_applied);
    let w = sipi_side(apic);
    let target = Vp { window: vp.window, ..after.view_b(w, pic) };
    // The PIC's event, below 256, is no latch.
    assert forall|e: Event| #[trigger]
        vp.events.contains(e) && e.vector >= 256 implies apic.events.contains(e) by {}
    if exists|e: Event| #[trigger] apic.events.contains(e) && is_sipi(e) {
        let e = choose|e: Event| #[trigger] apic.events.contains(e) && is_sipi(e);
        assert(vp.events.contains(e));
        assert(sipi_applied(vp).events =~= target.events);
        if let Some(x) = start {
            assert(sipi_vector(vp.events) == x as nat);
            let (h, y) = (mid.view(Set::<Event>::empty()).regs, side_written(apic));
            lemma_written_over(mid, apic, pic);
            lemma_written_over(after, w, pic);
            lemma_side_above(apic);
            lemma_sipi_over(h, y, x as nat, CHILD_CODE_ATTRIBUTES);
            assert(side_written(w) == y);
        }
    } else {
        assert(after.view_b(apic, pic).regs == mid.view_b(apic, pic).regs);
    }
}

/// hv-spec's application of the latches of stage B VP `v` of state `s`, INIT's and then the
/// SIPI's (`init_applied`, `sipi_applied`), whose model is record `rec`'s with tied APIC side `l`
/// and the PIC's vector `pic` (`Record::view_b`), with any window request, gives the model of
/// record `after` with the side that `apply_latches` leaves (`latch::spec::applied`). Of `rec`'s
/// view, `after`'s holds INIT's state, for the VP's signature, if `l` latches an INIT, as record
/// `mid`'s does, and then a SIPI's state for the vector that the SIPI starts the VP with, if it
/// does (`started`).
pub proof fn lemma_latched_b<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    l: Local,
    pic: Option<u8>,
)
    requires
        s.vp(v) == (Vp { window: s.vp(v).window, ..rec.view_b(view_of(Some(l))->Some_0, pic) }),
        tied(l),
        vlapic_wf(l.vlapic@.1),
        mid.view(Set::<Event>::empty()).regs == if l.init {
            child_init_state(rec.view(Set::<Event>::empty()).regs, cpuid_result(s, v, 1, 0).0)
        } else {
            rec.view(Set::<Event>::empty()).regs
        },
        after.view(Set::<Event>::empty()).regs == match started(l) {
            Some(x) => sipi_state(
                mid.view(Set::<Event>::empty()).regs,
                x as nat,
                CHILD_CODE_ATTRIBUTES,
            ),
            None => mid.view(Set::<Event>::empty()).regs,
        },
        mid.view(Set::<Event>::empty()).cpuid == rec.view(Set::<Event>::empty()).cpuid,
        after.view(Set::<Event>::empty()).cpuid == mid.view(Set::<Event>::empty()).cpuid,
        mid.run_page == rec.run_page,
        after.run_page == mid.run_page,
    ensures
        sipi_applied(init_applied(s, v)) == (Vp {
            window: s.vp(v).window,
            ..after.view_b(applied(view_of(Some(l))->Some_0), pic)
        }),
{
    let a = view_of(Some(l))->Some_0;
    assert(tied_view(a));
    lemma_latch_fields(l);
    lemma_init_b(s, v, rec, mid, a, pic);
    lemma_started(l);
    lemma_sipi_b(init_applied(s, v), mid, after, init_side(a), pic, started(l));
}

/// What a stage B VP's dispatch applies of the latches of its tied APIC side `l`, with the PIC's
/// vector `pic` in its run page, is hv-spec's application (T5, `child::Latched::ok`): the side
/// takes its part (`latch::spec::applied`), and of record `rec`'s view, record `after`'s holds
/// INIT's state for `signature`, the VP's CPUID table's (`lemma_signature`), if `l` latches an
/// INIT, as record `mid`'s does, and then a SIPI's state for the vector that the SIPI starts the
/// VP with, if it does (`started`).
pub proof fn lemma_latched_ok<B: ControlBlock>(
    rec: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    l: Local,
    pic: Option<u8>,
    signature: nat,
)
    requires
        tied(l),
        vlapic_wf(l.vlapic@.1),
        signature == table_result(rec.view(Set::<Event>::empty()).cpuid, 1, 0).0,
        mid.view(Set::<Event>::empty()).regs == if l.init {
            child_init_state(rec.view(Set::<Event>::empty()).regs, signature)
        } else {
            rec.view(Set::<Event>::empty()).regs
        },
        after.view(Set::<Event>::empty()).regs == match started(l) {
            Some(x) => sipi_state(
                mid.view(Set::<Event>::empty()).regs,
                x as nat,
                CHILD_CODE_ATTRIBUTES,
            ),
            None => mid.view(Set::<Event>::empty()).regs,
        },
        mid.view(Set::<Event>::empty()).cpuid == rec.view(Set::<Event>::empty()).cpuid,
        after.view(Set::<Event>::empty()).cpuid == mid.view(Set::<Event>::empty()).cpuid,
        mid.run_page == rec.run_page,
        after.run_page == mid.run_page,
    ensures
        (Latched {
            rec,
            apic: view_of(Some(l))->Some_0,
            pic,
            latched: after,
            applied: applied(view_of(Some(l))->Some_0),
        }).ok(),
{
    let a = view_of(Some(l))->Some_0;
    assert forall|s: State, v: VpRef|
        #![trigger init_applied(s, v)]
        v.partition != ROOT && s.vp(v) == (Vp {
            window: s.vp(v).window,
            ..rec.view_b(a, pic)
        }) implies sipi_applied(init_applied(s, v)) == (Vp {
        window: s.vp(v).window,
        ..after.view_b(applied(a), pic)
    }) by {
        lemma_signature(rec, s, v);
        lemma_latched_b(s, v, rec, mid, after, l, pic);
    }
}

} // verus!
