// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `vlapic-state` target: the `APIC` state that `SetVpState` restores (abi.md, "Stage B"),
//! through hv-vlapic's `Vlapic::set_state`, which the call uses, in each of the vLAPIC's modes:
//! xAPIC, x2APIC, and globally disabled. A run drives a vLAPIC as a guest, hv, and the VMM would:
//! the guest's MSR, page, and CR8 writes, IPIs, the VMM's interrupts, the timer, dispatches, INIT,
//! and changes of mode. Random states almost never carry the vLAPIC's ID, version, and DFR, so a
//! restore starts from the state that the vLAPIC reports, with bits that the fuzzer flips. Each
//! restore checks that:
//! - a state that the vLAPIC takes reports back bit for bit, with IRR bit 2 as the pending NMI;
//! - a state that it refuses changes nothing: the registers, and the timer's deadline;
//! - neither changes IA32_APIC_BASE or the TPR, which the state doesn't hold;
//! - a restore that changes the timer's mode disarms the timer, and one that keeps it keeps the
//!   deadline.
//!
//! After every step, the vLAPIC takes the state that it reports, unchanged, as `GetVpState` and
//! then `SetVpState` would, and nothing changes. That covers the states that guests' writes
//! reach, which the proofs don't.

use arbitrary::Arbitrary;
use hv_vlapic::local::Pin;
use hv_vlapic::registers::Effect;
use hv_vlapic::registers::state::STATE_DWORDS;
use hv_vlapic::regs::Reg;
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
    /// Whether the VP has a pending NMI when the state is saved after each step.
    pub nmi: bool,
    pub steps: Vec<Step>,
}

/// A step of the guest, of hv, or of the VMM.
#[derive(Arbitrary, Debug)]
pub enum Step {
    /// A change of mode, through IA32_APIC_BASE.
    Mode(Mode),
    /// A `WRMSR` of IA32_TSC_DEADLINE, which arms or disarms the timer in TSC-deadline mode only.
    Deadline(u64),
    /// The timer, at this TSC value.
    Expire(u64),
    /// A guest's `WRMSR` to the APIC's MSR 800H plus the index, and the IPI that it sends.
    Msr(u8, u64),
    /// A guest's write to the xAPIC page's register at the index, and the IPI that it sends.
    Page(u8, u32),
    /// A `MOV` to CR8 of the low 4 bits, the TPR's class.
    Cr8(u8),
    /// An IPI from another VP with this ICR value, sent in x2APIC mode (if set) or xAPIC mode.
    Ipi(u64, bool),
    /// A fixed interrupt that the VMM asserts, level-triggered if set.
    Fixed(u8, bool),
    /// An interrupt at LINT1 (if set) or LINT0.
    Lint(bool),
    /// The dispatch of the pending vector, if any, as hv injects it.
    Dispatch,
    /// An INIT, which resets the registers but the IDs, and keeps the mode.
    Init,
    /// The state that the vLAPIC reports with `nmi`, with each pair's dword (modulo 44) XORed
    /// with its mask.
    Restore { nmi: bool, flips: Vec<(u8, u32)> },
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

/// Records, as hv does, the errors of the IPI that a guest's write of the ICR sends.
fn send(v: &mut Vlapic, effect: Option<Effect>) {
    if let Some(Effect::Ipi(icr)) = effect {
        v.send(icr);
    }
}

/// The timer's mode in the LVT's timer entry, `entry` (bits 18:17): 2 is TSC-deadline mode.
fn timer_mode(entry: u32) -> u32 {
    (entry >> 17) & 3
}

/// The whole TPR, its sub-class included, which CR8 doesn't show.
fn tpr(v: &Vlapic) -> u64 {
    v.registers().read(Reg::Tpr, false)
}

/// Restores state `s` on `v`, checks the outcome, and returns `set_state`'s answer.
fn load(v: &mut Vlapic, s: &[u32; STATE_DWORDS]) -> Option<bool> {
    let before = (v.state(false), v.tsc_deadline(), v.armed_deadline());
    let kept = (v.apic_base(), tpr(v));
    let r = v.set_state(s);
    let timer = (v.tsc_deadline(), v.armed_deadline());
    match r {
        Some(pending) => {
            assert_eq!(pending, s[21] & 4 != 0, "IRR bit 2 is the pending NMI");
            assert_eq!(v.state(pending), *s, "a state taken reports back");
            if timer_mode(s[32]) == timer_mode(before.0[32]) {
                assert_eq!(timer, (before.1, before.2), "the deadline stays");
            } else {
                assert_eq!(timer, (0, None), "the timer disarms");
            }
        }
        None => {
            let after = (v.state(false), timer.0, timer.1);
            assert_eq!(after, before, "a refusal changes nothing");
        }
    }
    assert_eq!(
        (v.apic_base(), tpr(v)),
        kept,
        "IA32_APIC_BASE and the TPR stay"
    );
    r
}

/// Restores the state that `v` reports with `nmi`, with `flips`, and returns `set_state`'s answer.
fn restore(v: &mut Vlapic, nmi: bool, flips: &[(u8, u32)]) -> Option<bool> {
    let mut s = v.state(nmi);
    for &(i, mask) in flips {
        s[usize::from(i) % STATE_DWORDS] ^= mask;
    }
    load(v, &s)
}

/// Runs `input`'s steps on a vLAPIC at power-up.
pub fn run(input: Input) {
    let mut v = Vlapic::power_up(input.id, input.bsp);
    for step in input.steps.iter().take(STEPS) {
        match step {
            Step::Mode(mode) => switch(&mut v, *mode),
            Step::Deadline(value) => v.set_tsc_deadline(*value),
            Step::Expire(tsc) => {
                v.expire(*tsc);
            }
            Step::Msr(index, value) => {
                let effect = v.wrmsr(0x800 + u32::from(*index), *value);
                send(&mut v, effect);
            }
            Step::Page(index, value) => {
                let effect = v.xapic_write(u64::from(*index), *value);
                send(&mut v, effect);
            }
            Step::Cr8(class) => assert!(v.set_cr8(u64::from(class & 0xf))),
            Step::Ipi(icr, x2apic) => v.accept(*icr, *x2apic),
            Step::Fixed(vector, level) => v.assert_fixed(*vector, *level),
            Step::Lint(lint1) => {
                v.lint(if *lint1 { Pin::Lint1 } else { Pin::Lint0 });
            }
            Step::Dispatch => {
                if let Some(vector) = v.pending() {
                    v.dispatch(vector);
                }
            }
            Step::Init => v.init(),
            Step::Restore { nmi, flips } => {
                restore(&mut v, *nmi, flips);
            }
        }
        let saved = v.state(input.nmi);
        assert_eq!(load(&mut v, &saved), Some(input.nmi), "{step:?}");
    }
}
