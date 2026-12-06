// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `vlapic-state` target: the `APIC` state that `SetVpState` restores (abi.md, "Stage B"),
//! through hv-vlapic's `Vlapic::set_state`, which the call uses, in each of the vLAPIC's modes:
//! xAPIC, x2APIC, and globally disabled. Random states almost never carry the vLAPIC's ID, version,
//! and DFR, so each restore starts from the state that the vLAPIC reports, with bits that the
//! fuzzer flips, and a state that the vLAPIC takes is where the next restore starts. Each restore
//! checks that:
//! - the vLAPIC takes the state that it reports, unchanged;
//! - a state that it takes reports back bit for bit, with IRR bit 2 as the pending NMI;
//! - a state that it refuses changes nothing: the registers, and the timer's deadline;
//! - neither changes IA32_APIC_BASE or the TPR, which the state doesn't hold;
//! - a restore that changes the timer's mode disarms the timer, and one that keeps it keeps the
//!   deadline.

use arbitrary::Arbitrary;
use hv_vlapic::registers::state::STATE_DWORDS;
use hv_vlapic::vlapic::Vlapic;

#[cfg(test)]
mod tests;

/// The steps that a run takes at most, so that each input stays quick.
const STEPS: usize = 64;

/// IA32_APIC_BASE's EN flag, the APIC's global enable, and its EXTD flag, x2APIC mode.
const EN: u64 = 0x800;
const EXTD: u64 = 0x400;

/// The VP's physical-address width, for IA32_APIC_BASE's writes.
const MAXPHYADDR: u64 = 46;

/// A VP's vLAPIC at power-up, and the steps that it takes.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// The VP's x2APIC ID.
    pub id: u32,
    /// Whether the VP is the bootstrap processor.
    pub bsp: bool,
    pub steps: Vec<Step>,
}

/// A step: a change of mode, a write of IA32_TSC_DEADLINE, or a restore.
#[derive(Arbitrary, Debug)]
pub enum Step {
    Mode(Mode),
    /// A `WRMSR`, which arms or disarms the timer in TSC-deadline mode only.
    Deadline(u64),
    /// The state that the vLAPIC reports with `nmi`, with each pair's dword (modulo 44) XORed
    /// with its mask.
    Restore {
        nmi: bool,
        flips: Vec<(u8, u32)>,
    },
}

/// The vLAPIC's modes, by IA32_APIC_BASE's EN and EXTD flags.
#[derive(Arbitrary, Clone, Copy, Debug)]
pub enum Mode {
    XApic,
    X2Apic,
    Disabled,
}

/// Switches `v` to `mode`, as a VMM's `ApicBase` writes would, through the modes that `WRMSR`
/// requires: x2APIC mode leaves only for the disabled state, which leaves only for xAPIC mode.
/// The base's address and BSP flag stay.
fn switch(v: &mut Vlapic, mode: Mode) {
    let base = v.apic_base() & !(EN | EXTD);
    let path: &[u64] = match (mode, v.apic_base() & (EN | EXTD)) {
        (Mode::XApic, flags) if flags == EN | EXTD => &[0, EN],
        (Mode::XApic, _) => &[EN],
        (Mode::X2Apic, 0) => &[EN, EN | EXTD],
        (Mode::X2Apic, _) => &[EN | EXTD],
        (Mode::Disabled, _) => &[0],
    };
    for flags in path {
        assert!(v.set_apic_base(base | flags, MAXPHYADDR), "{mode:?}");
    }
}

/// The timer's mode in the LVT's timer entry, `entry` (bits 18:17): 2 is TSC-deadline mode.
fn timer_mode(entry: u32) -> u32 {
    (entry >> 17) & 3
}

/// Restores the state that `v` reports with `nmi`, with `flips`, checks the outcome, and returns
/// `set_state`'s answer.
fn restore(v: &mut Vlapic, nmi: bool, flips: &[(u8, u32)]) -> Option<bool> {
    let reported = v.state(nmi);
    let mut s = reported;
    for &(i, mask) in flips {
        s[usize::from(i) % STATE_DWORDS] ^= mask;
    }
    let before = (v.state(false), v.tsc_deadline(), v.armed_deadline());
    let (base, cr8) = (v.apic_base(), v.cr8());
    let r = v.set_state(&s);
    let timer = (v.tsc_deadline(), v.armed_deadline());
    match r {
        Some(pending) => {
            assert_eq!(pending, s[21] & 4 != 0, "IRR bit 2 is the pending NMI");
            assert_eq!(v.state(pending), s, "a state taken reports back");
            if timer_mode(s[32]) == timer_mode(before.0[32]) {
                assert_eq!(timer, (before.1, before.2), "the deadline stays");
            } else {
                assert_eq!(timer, (0, None), "the timer disarms");
            }
        }
        None => {
            assert_ne!(s, reported, "the reported state is refused");
            assert_eq!((v.state(false), timer.0, timer.1), before);
        }
    }
    assert_eq!((v.apic_base(), v.cr8()), (base, cr8));
    r
}

/// Runs `input`'s steps on a vLAPIC at power-up.
pub fn run(input: Input) {
    let mut v = Vlapic::power_up(input.id, input.bsp);
    for step in input.steps.iter().take(STEPS) {
        match step {
            Step::Mode(mode) => switch(&mut v, *mode),
            Step::Deadline(value) => v.set_tsc_deadline(*value),
            Step::Restore { nmi, flips } => {
                restore(&mut v, *nmi, flips);
            }
        }
    }
}
