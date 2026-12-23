// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `APIC` state type of `GET_VP_STATE` and `SET_VP_STATE` in a stage B partition (docs/abi.md,
//! "Stage B"): TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, each register as it reads in
//! the VP's APIC mode. `words` is what `GET_VP_STATE` reports of an APIC, dword for dword as
//! hv-vlapic's `registers::state::spec::state_allows` says, and `timer_words` what it reports of
//! the timer's count, which the APIC's registers don't hold. `state_valid` is what `SET_VP_STATE`
//! takes, with the checks of hv-vlapic's `set_state`, and `state_regs` what it writes: the count
//! goes on with what the state's had left (`restored`), so it stands still from one call to the
//! other.

use vstd::prelude::*;

use hv_hwspec::apic::logical_id;
use hv_hwspec::bits::bits;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, read_allows};
use hv_hwspec::lapic::regs::{Lvt, Reg, reserved_bits};
use hv_hwspec::lapic::timer::{counts_left, divide_value, settled};

use super::*;
use crate::prim::*;
use crate::state::Vp;

verus! {

/// The dwords of the `APIC` state.
pub spec const DWORDS: nat = 44;

/// Dword `j` of the `APIC` state of APIC `a`, in x2APIC mode (if `x2apic`) or in xAPIC mode, with
/// a pending NMI if `nmi`, as hv-vlapic's `state_allows` says:
/// - 0 to 4: the ID, the version, the LDR, the DFR (0 in x2APIC mode, which has none), and the
///   SVR, each as the mode reads it;
/// - 5 to 28: the ISR, the TMR, and the IRR, eight words each, with IRR bit 2 for the NMI;
/// - 29 to 31: the ESR, and the ICR's high and low halves, the low half's delivery status clear
///   in xAPIC mode;
/// - 32 to 38: the LVT's timer, thermal, performance-counter, LINT0, LINT1, and error entries,
///   then 0 for the CMCI entry, which the vLAPIC doesn't have;
/// - 39: the errors detected since the last ESR write;
/// - 40 to 43: 0, for the timer's counts and divide configuration, which `with_timer` puts there,
///   and for the remote-read register.
pub open spec fn word_of(a: Apic, x2apic: bool, nmi: bool, j: int) -> u32 {
    if j == 0 {
        if x2apic {
            a.x2apic_id
        } else {
            (a.xapic_id as u32) << 24u32
        }
    } else if j == 1 {
        a.version
    } else if j == 2 {
        if x2apic {
            logical_id(a.x2apic_id) as u32
        } else {
            a.ldr
        }
    } else if j == 3 {
        if x2apic {
            0
        } else {
            a.dfr | 0x0fff_ffff
        }
    } else if j == 4 {
        a.ints.svr
    } else if 5 <= j < 13 {
        word(a.ints.isr, (j - 5) as nat, 32)
    } else if 13 <= j < 21 {
        word(a.ints.tmr, (j - 13) as nat, 32)
    } else if j == 21 {
        word(a.ints.irr, 0, 32) | if nmi {
            4u32
        } else {
            0u32
        }
    } else if 22 <= j < 29 {
        word(a.ints.irr, (j - 21) as nat, 32)
    } else if j == 29 {
        a.esr
    } else if j == 30 {
        (a.icr >> 32u64) as u32
    } else if j == 31 {
        if x2apic {
            a.icr as u32
        } else {
            (a.icr & 0xffff_efff) as u32
        }
    } else if 32 <= j < 38 {
        a.lvt[j - 31]
    } else if j == 39 {
        a.ints.errors
    } else {
        0
    }
}

/// The `APIC` state of APIC `a` (`word_of`).
pub open spec fn words(a: Apic, x2apic: bool, nmi: bool) -> Seq<u32> {
    Seq::new(DWORDS, |j: int| word_of(a, x2apic, nmi, j))
}

/// The timer's registers in an `APIC` state, its dwords 40 to 42.
pub struct TimerWords {
    /// The initial count.
    pub initial: u32,
    /// The current count.
    pub current: u32,
    /// The divide configuration.
    pub divide: u32,
}

/// `APIC` state `s` with the timer's registers `t` in place of its own.
pub open spec fn with_timer(s: Seq<u32>, t: TimerWords) -> Seq<u32> {
    s.update(40, t.initial).update(41, t.current).update(42, t.divide)
}

/// What the timer's registers read with count `c` on APIC `a` and the timer's clock at `now`
/// (`timer_clock`), as `exit::count_reads` has a guest's reads of them: in the one-shot and
/// periodic modes, the initial count and what's left of the running one, and in the others, which
/// run none, 0 for both. For a timer without a clock, all three read 0.
pub open spec fn timer_words(a: Apic, c: Count, now: Option<nat>) -> TimerWords {
    match now {
        Some(now) => if timer_mode(a) < 2 {
            TimerWords {
                initial: c.initial,
                current: counts_left(settled(a, c, now), now) as u32,
                divide: c.dcr,
            }
        } else {
            TimerWords { initial: 0, current: 0, divide: c.dcr }
        },
        None => TimerWords { initial: 0, current: 0, divide: 0 },
    }
}

/// The timer's registers in `APIC` state `s`.
pub open spec fn timer_of(s: Seq<u32>) -> TimerWords {
    TimerWords { initial: s[40], current: s[41], divide: s[42] }
}

/// `SET_VP_STATE` takes the timer's registers `t` beside LVT timer entry `lvt`, for a timer with a
/// clock if `clock`: a current count of at most the initial count, both 0 unless the entry selects
/// the one-shot or the periodic mode, and no reserved bit in the divide configuration. A timer
/// without a clock takes only what its registers read, 0 for all three.
pub open spec fn timer_valid(t: TimerWords, lvt: u32, clock: bool) -> bool {
    if clock {
        &&& t.current <= t.initial
        &&& t.initial == 0 || bits(lvt as u64, 18, 17) < 2
        &&& t.divide as u64 & reserved_bits(Reg::Dcr, VERSION) == 0
    } else {
        t == TimerWords { initial: 0, current: 0, divide: 0 }
    }
}

/// The count that the timer's registers `t` give, with the timer's clock at `now`: it goes on with
/// the current count that they hold, from a whole step on, and is stopped for a current count of 0.
pub open spec fn restored(t: TimerWords, now: Option<nat>) -> Count {
    Count {
        initial: t.initial,
        dcr: t.divide,
        end: if now is Some && t.current != 0 {
            Some((now->0 + t.current * divide_value(t.divide)) as nat)
        } else {
            None
        },
    }
}

/// VP `vp`'s `APIC` state when the host's TSC reads `tsc`, which `GET_VP_STATE` writes: its APIC
/// (`apic_of`) as its mode reads it, a globally disabled APIC's as xAPIC mode does, with IRR bit 2
/// for its pending NMI, and the timer's registers as they read then (`timer_words`).
pub open spec fn state_of(vp: Vp, tsc: u64) -> Seq<u32> {
    with_timer(
        words(apic_of(vp), x2apic(vp.regs), nmi_pending(vp.events)),
        timer_words(apic_of(vp), count(vp.regs), timer_clock(vp.regs, tsc as nat)),
    )
}

/// The registers that `GET_VP_STATE` reads for the `APIC` state: IA32_APIC_BASE, for the mode,
/// `InitialApicId`, and the stored ones (`stored`) but the TPR, which the state leaves out. The
/// IRR is the VP's events.
pub open spec fn state_ids() -> Set<RegId> {
    Set::<nat>::range(APIC_LDR, APIC_LVT_TIMER + 6).filter(|id: RegId| stored(id)).insert(
        APIC_DFR,
    ).insert(APIC_ERRORS).insert(reg(name::APIC_BASE)).insert(reg(name::INITIAL_APIC_ID))
}

/// LVT entry `e`'s value `v` in an `APIC` state sets no reserved bit, and is masked unless the
/// state's SVR enables the APIC (`enabled`), as the processor forces (hv-vlapic's
/// `registers::state::spec::lvt_valid`).
pub open spec fn lvt_valid(v: u32, e: Lvt, enabled: bool) -> bool {
    &&& v as u64 & reserved_bits(Reg::Lvt(e), VERSION) == 0
    &&& enabled || v & LVT_MASK != 0
}

/// Whether APIC `a`, in x2APIC mode (if `x2apic`) or in xAPIC mode, can hold `APIC` state `s`, as
/// hv-vlapic's `registers::state::spec::state_valid` says, clause for clause: its ID and version
/// are `a`'s, as the mode reads them; it sets no reserved bit, and no vector below 16 but IRR bit
/// 2, a pending NMI; its ESR and errors use bits 7:0 alone, as the SDM's ESR does; in x2APIC mode,
/// its LDR is the one that the ID derives, and its DFR 0; in xAPIC mode, its DFR's bits 27:0 are
/// set, as they read, and its ICR's delivery status is clear; its LVT entries are masked while its
/// SVR doesn't enable the APIC (`lvt_valid`); and it holds 0 for the CMCI entry and the remote-read
/// register. The timer's registers are the count's (`timer_valid`), which hv-vlapic has apart.
pub open spec fn holds(a: Apic, x2apic: bool, s: Seq<u32>) -> bool {
    let enabled = s[4] & 0x100 != 0;
    &&& s.len() == DWORDS
    &&& read_allows(a, Reg::Id, x2apic, s[0] as u64)
    &&& s[1] == a.version
    &&& if x2apic {
        read_allows(a, Reg::Ldr, true, s[2] as u64) && s[3] == 0
    } else {
        s[2] as u64 & reserved_bits(Reg::Ldr, VERSION) == 0 && s[3] & 0x0fff_ffff == 0x0fff_ffff
    }
    &&& s[4] as u64 & reserved_bits(Reg::Svr, VERSION) == 0
    &&& s[5] & 0xffff == 0 && s[13] & 0xffff == 0 && s[21] & 0xfffb == 0
    &&& s[29] & 0xffff_ff00 == 0 && s[39] & 0xffff_ff00 == 0
    &&& s[31] as u64 & reserved_bits(Reg::Icr, VERSION) == 0
    &&& !x2apic ==> s[31] & 0x1000 == 0 && s[30] as u64 & reserved_bits(Reg::IcrHigh, VERSION) == 0
    &&& lvt_valid(s[32], Lvt::Timer, enabled) && lvt_valid(s[33], Lvt::Thermal, enabled)
    &&& lvt_valid(s[34], Lvt::Perf, enabled) && lvt_valid(s[35], Lvt::Lint0, enabled)
    &&& lvt_valid(s[36], Lvt::Lint1, enabled) && lvt_valid(s[37], Lvt::Error, enabled)
    &&& s[38] == 0 && s[43] == 0
}

/// `s` is an `APIC` state that VP `vp` takes, which `SET_VP_STATE` sets (docs/abi.md, "The `APIC`
/// state type"), as hv-vlapic's `Vlapic::set_state` and `Counter::restore` take it: one that its
/// APIC can hold in its mode (`holds`), and its timer (`timer_valid`), or, with IA32_APIC_BASE's
/// EN clear, the state that the VP reports then, when the host's TSC reads `tsc`, which
/// INIT left, but for IRR bit 2, since a VP keeps its pending NMI while its APIC is globally
/// disabled.
pub open spec fn state_valid(vp: Vp, s: Seq<u32>, tsc: u64) -> bool {
    let now = timer_clock(vp.regs, tsc as nat);
    if enabled(vp.regs) {
        holds(apic_of(vp), x2apic(vp.regs), s) && timer_valid(timer_of(s), s[32], now is Some)
    } else {
        s == with_timer(
            words(apic_of(vp), false, bit(s[21], 2)),
            timer_words(apic_of(vp), count(vp.regs), now),
        )
    }
}

/// The value that `APIC` state `s` gives name `id` of `state_regs`.
pub open spec fn state_value(s: Seq<u32>, id: RegId) -> int {
    if id == APIC_LDR {
        s[2] as int
    } else if id == APIC_DFR {
        (s[3] & 0xf000_0000) as int
    } else if id == APIC_SVR {
        s[4] as int
    } else if APIC_ISR0 <= id < APIC_ISR0 + 8 {
        s[5 + id - APIC_ISR0] as int
    } else if APIC_TMR0 <= id < APIC_TMR0 + 8 {
        s[13 + id - APIC_TMR0] as int
    } else if APIC_IRR0 <= id < APIC_IRR0 + 8 {
        s[21 + id - APIC_IRR0] as int
    } else if id == APIC_ESR {
        s[29] as int
    } else if id == APIC_ICR {
        s[30] as int * 0x1_0000_0000 + s[31] as int
    } else if APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6 {
        s[32 + id - APIC_LVT_TIMER] as int
    } else if id == APIC_ERRORS {
        s[39] as int
    } else {
        0
    }
}

/// The registers that `SET_VP_STATE` writes for `APIC` state `s`, which VP `vp` takes when the
/// host's TSC reads `tsc` (`state_valid`), as hv-vlapic's `Vlapic::set_state` does:
/// - always the IRR's words, which stand for the VP's events (`set_irr`), its pending NMI among
///   them, and the latched INIT and SIPI, as 0, which clears them (`latched::write`);
/// - with the APIC enabled, also the SVR, the ISR, the TMR, the ESR, the ICR, the LVT entries, and
///   the errors, and in xAPIC mode the LDR and the DFR's model field; x2APIC mode keeps them, as
///   it keeps the IDs and the TPR, which the state leaves out, since it's CR8;
/// - with the APIC enabled, the timer's count, which goes on with what the state's had left
///   (`restored`), and IA32_TSC_DEADLINE as 0 if the timer's mode changes, which disarms the timer
///   (hv-hwspec's `lapic::timer::deadline_after`).
///
/// With EN clear, the VP keeps every register: the state is the one that it reports.
pub open spec fn state_regs(vp: Vp, s: Seq<u32>, tsc: u64) -> Regs {
    let latched = reg(name::LATCHED_INIT_SIPI);
    let irr = Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8).insert(latched);
    let names = if !enabled(vp.regs) {
        irr
    } else if x2apic(vp.regs) {
        Set::<nat>::range(APIC_SVR, APIC_LVT_TIMER + 6).filter(
            |id: RegId| stored(id) || irr_word(id),
        ).insert(APIC_ERRORS).insert(latched)
    } else {
        Set::<nat>::range(APIC_LDR, APIC_LVT_TIMER + 6).filter(
            |id: RegId| stored(id) || irr_word(id),
        ).insert(APIC_DFR).insert(APIC_ERRORS).insert(latched)
    };
    let regs = Map::new(names, |id: RegId| state_value(s, id));
    // The LVT timer entry's mode, bits 18:17, as hv-hwspec's `lapic::timer::timer_mode` reads it.
    let (from, to) = (bits(lvt_entry(vp.regs, 1) as u64, 18, 17), bits(s[32] as u64, 18, 17));
    let count = restored(timer_of(s), timer_clock(vp.regs, tsc as nat));
    if !enabled(vp.regs) {
        regs
    } else if from != to {
        with_count(regs, count).insert(reg(name::TSC_DEADLINE), 0)
    } else {
        with_count(regs, count)
    }
}

} // verus!
