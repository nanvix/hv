// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's local APIC, as the model keeps it in the VP's registers (docs/abi.md, "Stage B:
//! hv's APIC for children"; docs/architecture/vlapic.md). The registers that the vLAPIC holds live
//! in the VP's `regs` under their TLFS names (`HvX64RegisterApic*`, 0008_4800h plus the x2APIC
//! MSR's offset from 800h), or under model-only names above every TLFS name where the TLFS has
//! none, as `xsave::XSAVE_REST` does. A name that the map doesn't hold has its power-up value.
//!
//! Some of the APIC's state follows from other state, so the model doesn't store it:
//! - the ID is `InitialApicId`, whose low byte is the xAPIC ID, since the vLAPIC ignores writes
//!   to the xAPIC ID;
//! - the IRR, which is the VP's pending events of vectors 16 to 255 (`irr`);
//! - the PPR, which the TPR and the ISR give;
//! - the timer's current count, which the end of its count and the timer's clock give (`count`).
//!
//! The registers are hv-vlapic's (`Registers`' view): the stored LDR is 0 in x2APIC mode, whose
//! reads derive the LDR from the ID, and the CMCI entry, which the vLAPIC doesn't have, is masked.
//! `apic_of` gives the whole as hv-hwspec's local-APIC model, for the steps that the model takes
//! from it, and `regs_of` writes such a model back.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::Lapic;
use hv_hwspec::lapic::access::{Apic, LVT_MASK};
use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::{Count, count_power_up, timer_mode};
use hv_hwspec::msr::{ApicMode, apic_mode};

use super::latched;
use super::reg;
use crate::exit::time::scaled;
use crate::prim::*;
use crate::state::{Activity, Event, IrqSource, Partition, Vp};

pub mod proofs;
pub mod state;

verus! {

/// The TPR (HvX64RegisterApicTpr).
pub spec const APIC_TPR: RegId = 0x0008_4808;

/// The LDR in xAPIC mode (HvX64RegisterApicLdr).
pub spec const APIC_LDR: RegId = 0x0008_480d;

/// The spurious-interrupt vector register (HvX64RegisterApicSpurious).
pub spec const APIC_SVR: RegId = 0x0008_480f;

/// The ISR's first 32 vectors (HvX64RegisterApicIsr0); `APIC_ISR0 + n` holds vectors 32n to
/// 32n + 31.
pub spec const APIC_ISR0: RegId = 0x0008_4810;

/// The TMR's first 32 vectors (HvX64RegisterApicTmr0), as `APIC_ISR0`.
pub spec const APIC_TMR0: RegId = 0x0008_4818;

/// The IRR's first 32 vectors (HvX64RegisterApicIrr0), as `APIC_ISR0`. The model derives the IRR
/// from the VP's events (`irr`), so a VP's `regs` never holds these names: a write of them stands
/// for the events that it leaves pending, the NMI's as bit 2 (`regs_of`).
pub spec const APIC_IRR0: RegId = 0x0008_4820;

/// The ESR, as its last write left it (HvX64RegisterApicEse).
pub spec const APIC_ESR: RegId = 0x0008_4828;

/// The ICR, 64 bits (HvX64RegisterApicIcr).
pub spec const APIC_ICR: RegId = 0x0008_4830;

/// The LVT's timer entry (HvX64RegisterApicLvtTimer), which the thermal, performance-counter,
/// LINT0, LINT1, and error entries follow, in that order.
pub spec const APIC_LVT_TIMER: RegId = 0x0008_4832;

/// The timer's initial count (HvX64RegisterApicInitCount).
pub spec const APIC_INIT_COUNT: RegId = 0x0008_4838;

/// The timer's divide configuration register (HvX64RegisterApicDivide).
pub spec const APIC_DIVIDE: RegId = 0x0008_483e;

/// The value of the timer's clock at which the timer's running count ends, plus 1, or 0 while it's
/// stopped (model-only): the current count, which the TLFS names, follows from it.
pub spec const APIC_COUNT_END: RegId = 0x1_0000_0006;

/// The rate of the clock that the timer counts on in its one-shot and periodic modes (model-only):
/// its ticks per tick of the host's TSC, as a 64.64 fixed-point number (`exit::time::scaled`).
/// CreateVp makes it of the partition's frequency for the timer (`hypercall::vp::timer_rate`), and
/// it never changes. It's 0 for a timer without that clock, as in a partition without a frequency.
pub spec const APIC_CLOCK_RATE: RegId = 0x1_0000_0007;

/// The DFR's model field, bits 31:28, in xAPIC mode, which the TLFS names no register for
/// (model-only).
pub spec const APIC_DFR: RegId = 0x1_0000_0001;

/// The errors that the APIC detected since the last ESR write, which the TLFS names no register
/// for (model-only).
pub spec const APIC_ERRORS: RegId = 0x1_0000_0002;

/// The vLAPIC's version register: version 14H, six LVT entries, and no EOI-broadcast suppression
/// (docs/abi.md, "Stage B").
pub spec const VERSION: u32 = 0x0005_0014;

/// The value that `regs` holds for `id`, or `default` if it holds none.
pub open spec fn value_or(regs: Regs, id: RegId, default: int) -> int {
    if regs.contains_key(id) {
        regs[id]
    } else {
        default
    }
}

/// IA32_APIC_BASE.
pub open spec fn base(regs: Regs) -> u64 {
    value_or(regs, reg(name::APIC_BASE), 0) as u64
}

/// The count of the timer's one-shot and periodic modes. One whose names `regs` doesn't hold is
/// stopped, as after power-up (hv-hwspec's `lapic::timer::count_power_up`).
pub open spec fn count(regs: Regs) -> Count {
    let end = value_or(regs, APIC_COUNT_END, 0);
    Count {
        initial: value_or(regs, APIC_INIT_COUNT, 0) as u32,
        dcr: value_or(regs, APIC_DIVIDE, 0) as u32,
        end: if end == 0 {
            None
        } else {
            Some((end - 1) as nat)
        },
    }
}

/// Registers `regs` with the timer's count `c` (`count`).
pub open spec fn with_count(regs: Regs, c: Count) -> Regs {
    regs.insert(APIC_INIT_COUNT, c.initial as int).insert(APIC_DIVIDE, c.dcr as int).insert(
        APIC_COUNT_END,
        match c.end {
            None => 0,
            Some(end) => end as int + 1,
        },
    )
}

/// The rate of the timer's clock (`APIC_CLOCK_RATE`).
pub open spec fn clock_rate(regs: Regs) -> nat {
    value_or(regs, APIC_CLOCK_RATE, 0) as nat
}

/// The value of the timer's clock when the host's TSC reads `tsc`, or `None` for a timer without
/// that clock (`clock_rate`). It follows the host's TSC, not the guest's, so a new TSC offset
/// doesn't move the end of a count.
pub open spec fn timer_clock(regs: Regs, tsc: nat) -> Option<nat> {
    if clock_rate(regs) == 0 {
        None
    } else {
        Some(scaled(tsc, clock_rate(regs)))
    }
}

/// The name `id` is one of those that hold the timer's count (`with_count`).
pub open spec fn count_name(id: RegId) -> bool {
    id == APIC_INIT_COUNT || id == APIC_DIVIDE || id == APIC_COUNT_END
}

/// The mode that IA32_APIC_BASE selects.
pub open spec fn mode(regs: Regs) -> ApicMode {
    apic_mode(base(regs))
}

/// The APIC is in x2APIC mode.
pub open spec fn x2apic(regs: Regs) -> bool {
    mode(regs) is X2Apic
}

/// The APIC is enabled, in xAPIC or x2APIC mode (IA32_APIC_BASE.EN).
pub open spec fn enabled(regs: Regs) -> bool {
    mode(regs) is XApic || mode(regs) is X2Apic
}

/// The x2APIC ID: `InitialApicId`.
pub open spec fn apic_id(regs: Regs) -> u32 {
    value_or(regs, reg(name::INITIAL_APIC_ID), 0) as u32
}

/// The DFR's model field.
pub open spec fn dfr(regs: Regs) -> u32 {
    value_or(regs, APIC_DFR, 0xf000_0000) as u32
}

/// The SVR.
pub open spec fn svr(regs: Regs) -> u32 {
    value_or(regs, APIC_SVR, 0xff) as u32
}

/// The APIC is software-enabled (SVR bit 8).
pub open spec fn software_enabled(regs: Regs) -> bool {
    svr(regs) & 0x100 != 0
}

/// Bit `k` of `x`.
pub open spec fn bit(x: u32, k: nat) -> bool {
    x & (1u32 << (k as u32)) != 0
}

/// Vector `v`'s flag in the eight 32-bit words from name `first` on.
pub open spec fn flag(regs: Regs, first: RegId, v: nat) -> bool {
    bit(value_or(regs, first + v / 32, 0) as u32, v % 32)
}

/// Whether `events` holds an event of vector `v`.
pub open spec fn pending(events: Set<Event>, v: nat) -> bool {
    exists|e: Event| #[trigger] events.contains(e) && e.vector == v
}

/// The IRR: the vectors 16 to 255 of the VP's pending events that the vLAPIC keeps
/// (`vlapic_events`). Vectors 0 to 15 never pend in the IRR; the NMI is the vector-2 event.
pub open spec fn irr(events: Set<Event>) -> Seq<bool> {
    Seq::new(256, |v: int| 16 <= v && pending(vlapic_events(events), v as nat))
}

/// The pending events `events` that the vLAPIC keeps: all but the PIC's, whose vector stays in
/// the run page, outside the IRR (`IrqSource::Pic`).
pub open spec fn vlapic_events(events: Set<Event>) -> Set<Event> {
    events.filter(|e: Event| !(e.source is Pic))
}

/// The names that a stage B VP's vLAPIC owns in its registers: the APIC's (`apic_names`),
/// IA32_APIC_BASE, the initial APIC ID, IA32_TSC_DEADLINE, and the timer's count (`with_count`)
/// and clock (`APIC_CLOCK_RATE`).
pub open spec fn vlapic_names() -> Set<RegId> {
    apic_names().insert(reg(name::APIC_BASE)).insert(reg(name::INITIAL_APIC_ID)).insert(
        reg(name::TSC_DEADLINE),
    ).insert(APIC_INIT_COUNT).insert(APIC_DIVIDE).insert(APIC_COUNT_END).insert(APIC_CLOCK_RATE)
}

/// Registers `regs` with the vLAPIC's names as `before` holds them, present or absent: what a
/// change of the VP's other registers leaves of its vLAPIC.
pub open spec fn with_vlapic_regs(regs: Regs, before: Regs) -> Regs {
    regs.remove_keys(vlapic_names()).union_prefer_right(before.restrict(vlapic_names()))
}

/// The vLAPIC registers that INIT gives VP `vp`: every register at its power-up value but the
/// IDs (hv-hwspec's `lapic::mode::init`), without the pending NMI or the IRR's words, which the
/// VP's events hold, the timer's count stopped (hv-hwspec's `lapic::timer::count_power_up`), and
/// IA32_TSC_DEADLINE 0 if INIT changes the timer's mode, which disarms the timer, as `base_effect`
/// has it. IA32_APIC_BASE, and so the mode, stays.
pub open spec fn init_regs(vp: Vp) -> Regs {
    let a = apic_of(vp);
    let regs = with_count(
        regs_of(init(a), false).remove_keys(Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8)),
        count_power_up(),
    );
    if timer_mode(a) != timer_mode(init(a)) {
        regs.insert(reg(name::TSC_DEADLINE), 0)
    } else {
        regs
    }
}

/// The registers that hold in-service flags `isr`: the ISR's eight words.
pub open spec fn isr_regs(isr: Seq<bool>) -> Regs {
    Map::new(
        Set::<nat>::range(APIC_ISR0, APIC_ISR0 + 8),
        |id: RegId| word(isr, (id - APIC_ISR0) as nat, 32) as int,
    )
}

/// The LVT entry at `index` in hv-hwspec's `Lvt` order (CMCI, timer, thermal, performance
/// counter, LINT0, LINT1, error): the vLAPIC has no CMCI entry, so that one stays masked.
pub open spec fn lvt_entry(regs: Regs, index: int) -> u32 {
    if index == 0 {
        LVT_MASK
    } else {
        value_or(regs, APIC_LVT_TIMER + (index - 1) as nat, LVT_MASK as int) as u32
    }
}

/// VP `vp`'s APIC, as hv-hwspec's model holds it. A name that `vp.regs` doesn't hold has its
/// power-up value (`lapic::mode::power_up`).
pub open spec fn apic_of(vp: Vp) -> Apic {
    let regs = vp.regs;
    let id = apic_id(regs);
    Apic {
        x2apic_id: id,
        xapic_id: id as u8,
        version: VERSION,
        ints: Lapic {
            irr: irr(vp.events),
            isr: Seq::new(256, |v: int| flag(regs, APIC_ISR0, v as nat)),
            tmr: Seq::new(256, |v: int| flag(regs, APIC_TMR0, v as nat)),
            tpr: value_or(regs, APIC_TPR, 0) as u8,
            svr: svr(regs),
            errors: value_or(regs, APIC_ERRORS, 0) as u32,
        },
        esr: value_or(regs, APIC_ESR, 0) as u32,
        ldr: value_or(regs, APIC_LDR, 0) as u32,
        dfr: dfr(regs),
        icr: value_or(regs, APIC_ICR, 0) as u64,
        lvt: Seq::new(7, |i: int| lvt_entry(regs, i)),
    }
}

/// VP `vp`'s fixed-interrupt state (`apic_of`).
pub open spec fn lapic_of(vp: Vp) -> Lapic {
    apic_of(vp).ints
}

/// The VP has a pending NMI: an event of vector 2.
pub open spec fn nmi_pending(events: Set<Event>) -> bool {
    pending(events, 2)
}

/// Word `n` of flags `s`: bit `k` is flag `32n + k`.
pub open spec fn word(s: Seq<bool>, n: nat, k: nat) -> u32
    decreases k,
{
    if k == 0 {
        0
    } else {
        let low = word(s, n, (k - 1) as nat);
        if s[(32 * n + k - 1) as int] {
            (low | (1u32 << ((k - 1) as u32))) as u32
        } else {
            low
        }
    }
}

/// The name `id` is one of the APIC registers that `regs` stores.
pub open spec fn stored(id: RegId) -> bool {
    ||| id == APIC_TPR || id == APIC_LDR || id == APIC_SVR || id == APIC_ESR || id == APIC_ICR
    ||| APIC_ISR0 <= id < APIC_ISR0 + 8
    ||| APIC_TMR0 <= id < APIC_TMR0 + 8
    ||| APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6
    ||| id == APIC_DFR || id == APIC_ERRORS
}

/// The name `id` is one of the IRR's eight words, which the model derives (`irr`).
pub open spec fn irr_word(id: RegId) -> bool {
    APIC_IRR0 <= id < APIC_IRR0 + 8
}

/// The value that APIC state `a`, with a pending NMI if `nmi`, gives name `id`, a stored one or an
/// IRR word: the IRR's first word sets bit 2 for the NMI, as the `APIC` state does.
pub open spec fn value_of(a: Apic, nmi: bool, id: RegId) -> int {
    if id == APIC_TPR {
        a.ints.tpr as int
    } else if id == APIC_LDR {
        a.ldr as int
    } else if id == APIC_SVR {
        a.ints.svr as int
    } else if id == APIC_ESR {
        a.esr as int
    } else if id == APIC_ICR {
        a.icr as int
    } else if APIC_ISR0 <= id < APIC_ISR0 + 8 {
        word(a.ints.isr, (id - APIC_ISR0) as nat, 32) as int
    } else if APIC_TMR0 <= id < APIC_TMR0 + 8 {
        word(a.ints.tmr, (id - APIC_TMR0) as nat, 32) as int
    } else if APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6 {
        a.lvt[(id - APIC_LVT_TIMER + 1) as int] as int
    } else if id == APIC_DFR {
        a.dfr as int
    } else if id == APIC_ERRORS {
        a.ints.errors as int
    } else if id == APIC_IRR0 {
        (word(a.ints.irr, 0, 32) | if nmi {
            4u32
        } else {
            0u32
        }) as int
    } else {
        word(a.ints.irr, (id - APIC_IRR0) as nat, 32) as int
    }
}

/// The names that `regs_of` writes: the stored ones (`stored`) and the IRR's words, with the ISR,
/// TMR, and IRR in one range.
pub open spec fn apic_names() -> Set<RegId> {
    Set::<nat>::range(APIC_ISR0, APIC_IRR0 + 8).union(
        Set::<nat>::range(APIC_LVT_TIMER, APIC_LVT_TIMER + 6),
    ).insert(APIC_TPR).insert(APIC_LDR).insert(APIC_SVR).insert(APIC_ESR).insert(APIC_ICR).insert(
        APIC_DFR,
    ).insert(APIC_ERRORS)
}

/// The registers that write APIC state `a` back, with a pending NMI if `nmi`: every stored name,
/// and the IRR's words (`apic_names`).
pub open spec fn regs_of(a: Apic, nmi: bool) -> Regs {
    Map::new(apic_names(), |id: RegId| value_of(a, nmi, id))
}

/// The registers after the change from xAPIC to x2APIC mode, as the vLAPIC makes it
/// (hv-vlapic's `registers::spec::to_x2apic`): every register keeps its value but the three that
/// the SDM doesn't preserve, which take their power-up values: the LDR, which x2APIC mode derives,
/// the xAPIC ID, and ICR bits 63:32.
pub open spec fn to_x2apic(a: Apic) -> Apic {
    Apic { ldr: 0, xapic_id: a.x2apic_id as u8, icr: a.icr & 0xffff_ffff, ..a }
}

/// What a write of `value` to IA32_APIC_BASE, which the guest's WRMSR would take, does to VP
/// `vp`'s APIC, as the registers that it writes (docs/abi.md, "Stage B"): nothing within a mode;
/// from xAPIC to x2APIC mode, `to_x2apic`, which changes the LDR and the ICR; and to or from the
/// disabled state, INIT's registers (hv-hwspec's `lapic::mode::init`, which keeps both IDs), with
/// the IRR's events dropped but the pending NMI, which the processor keeps, and the timer's count
/// stopped (`lapic::timer::count_power_up`). INIT's LVT timer entry may change the timer's mode,
/// which disarms the timer: IA32_TSC_DEADLINE becomes 0, as hv-hwspec's
/// `lapic::timer::deadline_after` says.
pub open spec fn base_effect(vp: Vp, value: u64) -> Regs {
    let (from, to) = (mode(vp.regs), apic_mode(value));
    let a = apic_of(vp);
    if from == to {
        Map::empty()
    } else if from is XApic && to is X2Apic {
        let b = to_x2apic(a);
        map![APIC_LDR => b.ldr as int, APIC_ICR => b.icr as int]
    } else {
        let regs = with_count(regs_of(init(a), nmi_pending(vp.events)), count_power_up());
        if timer_mode(a) != timer_mode(init(a)) {
            regs.insert(reg(name::TSC_DEADLINE), 0)
        } else {
            regs
        }
    }
}

/// IA32_TSC_DEADLINE as `regs` holds it: the armed deadline, in the guest's TSC, or 0 for none.
pub open spec fn deadline(regs: Regs) -> u64 {
    value_or(regs, reg(name::TSC_DEADLINE), 0) as u64
}

/// The LVT's timer entry selects TSC-deadline mode (bits 18:17 are 10b), in which
/// IA32_TSC_DEADLINE arms the timer.
pub open spec fn deadline_mode(regs: Regs) -> bool {
    (lvt_entry(regs, 1) >> 17u32) & 3 == 2
}

/// IA32_APIC_BASE's MSR index (SDM Vol. 4 Table 2-2; hv-hwspec's `msr::IA32_APIC_BASE`).
pub spec const MSR_APIC_BASE: nat = 0x1b;

/// IA32_TSC_DEADLINE's MSR index (SDM Vol. 4 Table 2-2).
pub spec const MSR_TSC_DEADLINE: nat = 0x6e0;

/// MSR `msr` is one of the APIC's: IA32_APIC_BASE, IA32_TSC_DEADLINE, or an x2APIC register, 800H
/// to BFFH (hv-hwspec's `lapic::mode::apic_msr`). A stage B VP's accesses to them go to its vLAPIC,
/// whatever its partition's MSR policy holds (docs/architecture/vlapic.md, "Running a stage B VP").
pub open spec fn apic_msr(msr: nat) -> bool {
    ||| msr == MSR_APIC_BASE || msr == MSR_TSC_DEADLINE
    ||| msr < 0x1_0000_0000 && hv_hwspec::lapic::mode::apic_msr(msr as u32)
}

/// The APIC that a WRMSR of IA32_APIC_BASE from `from` to `to`, which doesn't fault, leaves of APIC
/// `a`, as hv-vlapic's `set_apic_base` makes it, and as `base_effect` writes it as registers: `a`
/// within a mode, `to_x2apic(a)` from xAPIC to x2APIC mode, and INIT's registers to or from the
/// disabled state (hv-hwspec's `lapic::mode::init`).
pub open spec fn base_change(a: Apic, from: u64, to: u64) -> Apic {
    if apic_mode(from) == apic_mode(to) {
        a
    } else if apic_mode(from) is XApic && apic_mode(to) is X2Apic {
        to_x2apic(a)
    } else {
        init(a)
    }
}

/// The timer's count that a WRMSR of IA32_APIC_BASE from `from` to `to`, which doesn't fault,
/// leaves of count `c`, as `base_effect` writes it: a stopped one to or from the disabled state,
/// and `c` otherwise (hv-hwspec's `lapic::timer::count_transition_allows`).
pub open spec fn count_change(c: Count, from: u64, to: u64) -> Count {
    if apic_mode(from) == apic_mode(to) || apic_mode(from) is XApic && apic_mode(to) is X2Apic {
        c
    } else {
        count_power_up()
    }
}

/// Registers `regs` once a write leaves the APIC as `a` (`regs_of`), with IA32_APIC_BASE `base`,
/// IA32_TSC_DEADLINE `deadline`, and the timer's count `c` (`with_count`). The IRR's words stay out
/// of them, since the VP's events hold the IRR (`irr`), as `init_regs` has it.
pub open spec fn written_regs(regs: Regs, a: Apic, base: u64, deadline: u64, c: Count) -> Regs {
    with_count(
        regs.union_prefer_right(
            regs_of(a, false).remove_keys(Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8)),
        ).insert(reg(name::APIC_BASE), base as int).insert(
            reg(name::TSC_DEADLINE),
            deadline as int,
        ),
        c,
    )
}

/// Marks a stage B set call whose checks failed (model-only): the call's validity rejects every
/// name that it doesn't know, so the call fails with INVALID_REGISTER_VALUE
/// (`decode::vp::folded`).
pub spec const INVALID: RegId = 0x1_0000_0004;

/// The names whose values stage B's decoding checks itself, against the state that the call's
/// earlier entries left, rather than one by one (`decode::vp::folded`, `state::state_valid`):
/// IA32_APIC_BASE, `InitialApicId`, IA32_TSC_DEADLINE, the internal activity state, the latched
/// INIT and SIPI, the APIC's stored registers, the timer's count, and the IRR's words.
pub open spec fn folded_name(id: RegId) -> bool {
    ||| id == reg(name::APIC_BASE)
    ||| id == reg(name::INITIAL_APIC_ID)
    ||| id == reg(name::TSC_DEADLINE)
    ||| id == reg(name::INTERNAL_ACTIVITY_STATE)
    ||| id == reg(name::LATCHED_INIT_SIPI)
    ||| stored(id)
    ||| count_name(id)
    ||| irr_word(id)
}

/// The registers of a set call whose values the call's validity checks one by one: all of them
/// in stage A, and in stage B (`apic`) all but the ones that the decoding checked (`folded_name`).
pub open spec fn checked(apic: bool, regs: Regs) -> Regs {
    if apic {
        regs.restrict(regs.dom().filter(|id: RegId| !folded_name(id)))
    } else {
        regs
    }
}

/// The registers of a stage B set call that the VP stores: all but the IRR's words and the latched
/// INIT and SIPI, which stand for its events (`set_irr`, `latched::write`), and the internal
/// activity state, which its activity holds.
pub open spec fn kept(regs: Regs) -> Regs {
    regs.remove_keys(
        Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8).insert(
            reg(name::INTERNAL_ACTIVITY_STATE),
        ).insert(reg(name::LATCHED_INIT_SIPI)),
    )
}

/// `regs` writes vector `v`'s IRR word, and `v` is one that the words hold: the NMI's, 2, or one
/// from 16 to 255.
pub open spec fn written_vector(regs: Regs, v: nat) -> bool {
    (v == 2 || 16 <= v < 256) && regs.contains_key(APIC_IRR0 + v / 32)
}

/// A VP's pending events `events` once a stage B set call writes `regs`: the IRR's words that
/// `regs` writes replace the vLAPIC's events of their vectors with the VMM's, so the IRR, and the
/// pending NMI in the first word's bit 2, read as written. The PIC's events, which the VMM leaves
/// in the run page outside the IRR (`vlapic_events`), stay.
pub open spec fn set_irr(events: Set<Event>, regs: Regs) -> Set<Event> {
    events.filter(|e: Event| e.source is Pic || !written_vector(regs, e.vector)).union(
        Set::<nat>::range(0, 256).filter(
            |v: nat| written_vector(regs, v) && flag(regs, APIC_IRR0, v),
        ).map_by(|v: nat| Event { source: IrqSource::Vmm, vector: v }, |e: Event| e.vector),
    )
}

/// The registers that a stage B VP's reads derive rather than store (docs/abi.md, "Stage B"): CR8,
/// the TPR's class; IA32_TSC_DEADLINE, which reads 0 outside TSC-deadline mode; the internal
/// activity state, from the VP's activity: bit 0 (startup suspend) while it waits for a SIPI, bit
/// 1 (halt suspend) while it's halted, and 0 otherwise; and the latched INIT and SIPI, from the
/// VP's events (`latched::read`).
pub open spec fn derived(vp: Vp) -> Regs {
    map![
        reg(name::CR8) => value_or(vp.regs, APIC_TPR, 0) / 16,
        reg(name::TSC_DEADLINE) => if deadline_mode(vp.regs) {
            value_or(vp.regs, reg(name::TSC_DEADLINE), 0)
        } else {
            0
        },
        reg(name::INTERNAL_ACTIVITY_STATE) => match vp.activity {
            Activity::WaitForSipi => 1,
            Activity::Halted => 2,
            _ => 0,
        },
        reg(name::LATCHED_INIT_SIPI) => latched::read(vp.events)
    ]
}

/// A new stage B VP's registers, VP `index`'s: IA32_APIC_BASE at FEE0_0000h, in xAPIC mode, with
/// the BSP flag for VP 0, `InitialApicId` the index (docs/abi.md, "Stage B"), and `rate` as the
/// rate of the timer's clock (`APIC_CLOCK_RATE`). Every other APIC register has its power-up value
/// (`proofs::lemma_power_up`).
pub open spec fn defaults(index: nat, rate: nat) -> Regs {
    map![
        reg(name::APIC_BASE) => if index == 0 {
            0xfee0_0900
        } else {
            0xfee0_0800
        },
        reg(name::INITIAL_APIC_ID) => index as int,
        APIC_CLOCK_RATE => rate as int
    ]
}

/// No two VPs of partition `part` have the same APIC ID, which a stage B partition needs before it
/// can be finalized (docs/abi.md, "Stage B"); a stage A partition's VPs hold no ID.
pub open spec fn ids_unique(part: Partition) -> bool {
    part.apic ==> forall|i: VpIndex, j: VpIndex|
        #![trigger part.vps[i], part.vps[j]]
        part.vps.contains_key(i) && part.vps.contains_key(j) && i != j ==> apic_id(part.vps[i].regs)
            != apic_id(part.vps[j].regs)
}

} // verus!
