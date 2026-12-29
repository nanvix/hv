// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use super::*;
use crate::caps::discover;
use crate::filter::Bitmaps;
use crate::fixtures::{ICR_ONLY, NESTED, shadow};

/// The soft registers in the order of their bits in `Vmcs::soft_set`: CR2, DR0 to DR3, and DR6.
type Regs = [u64; 6];

/// Where a `Regs` holds register `r`.
fn slot(r: &Reg) -> usize {
    match r {
        Reg::Dr(6) => 5,
        Reg::Dr(n) => 1 + usize::from(*n),
        _ => 0,
    }
}

fn soft(v: Regs) -> Soft {
    Soft {
        cr2: v[0],
        dr: [v[1], v[2], v[3], v[4]],
        dr6: v[5],
    }
}

fn regs(s: &Soft) -> Regs {
    [s.cr2, s.dr[0], s.dr[1], s.dr[2], s.dr[3], s.dr6]
}

/// `v` as a processor without RTM and bus-lock detection holds it: it fixes all of DR6's bits but
/// B0 to B3, BD, BS, and BT.
fn fixed(mut v: Regs) -> Regs {
    v[5] = (v[5] & 0xe00f) | 0xffff_0ff0;
    v
}

/// A processor that holds `held`, notes the registers that hv writes, by their bits, and enters
/// guests: its next entry ends with `outcome`, and if the guest runs, it notes what the guest finds,
/// and leaves what the guest writes, `writes`, or else what it found. The guest adds 1 to each of
/// its general registers.
struct Fake {
    held: Regs,
    written: u8,
    outcome: Result<Entry, VmFail>,
    writes: Option<Regs>,
    found: Vec<Regs>,
}

impl RegFile for Fake {
    type Hold = ();

    fn read(&mut self, r: Reg) -> u64 {
        self.held[slot(&r)]
    }

    fn write(&mut self, r: Reg, v: u64) {
        assert!(slot(&r) != 5 || v >> 32 == 0, "DR6's bits 63:32 raise #GP");
        self.written |= 1 << slot(&r);
        self.held[slot(&r)] = v;
        self.held = fixed(self.held);
    }

    unsafe fn enter_checked(
        &mut self,
        _hold: &mut (),
        _launched: bool,
        gprs: &mut Gprs,
        _gate: Option<&AtomicU32>,
        _switch: &mut Switch,
        _caps: &Caps,
        _filter: &Filter,
        _prepared: Tracked<Prepared<'_>>,
        _held: &mut Tracked<Held>,
    ) -> (Result<Entry, VmFail>, Tracked<Option<Exited>>) {
        if self.outcome == Ok(Entry::Exited) {
            self.found.push(self.held);
            self.held = fixed(self.writes.unwrap_or(self.held));
            gprs.regs = gprs.regs.map(|r| r + 1);
        }
        (self.outcome, Tracked::assume_new())
    }
}

/// The switch of a processor that holds the root's registers, `held`.
fn processor(held: Regs) -> SoftSwitch<Fake> {
    SoftSwitch::new(Fake {
        held: fixed(held),
        written: 0,
        outcome: Ok(Entry::Exited),
        writes: None,
        found: Vec::new(),
    })
}

/// A shadow whose soft registers are `v`.
fn guest(v: Regs) -> Vmcs {
    let mut vmcs = shadow();
    vmcs.soft = soft(v);
    vmcs
}

/// Enters the guest of `vmcs`, a child's if `child`, which writes `writes` if it runs, and gives the
/// soft registers that hv wrote for it, by their bits. The guest runs on its own general registers,
/// and `vmcs` gets the ones that it leaves.
fn enter(
    cpu: &mut SoftSwitch<Fake>,
    vmcs: &mut Vmcs,
    child: bool,
    outcome: Result<Entry, VmFail>,
    writes: Option<Regs>,
) -> u8 {
    (cpu.regs.outcome, cpu.regs.writes, cpu.regs.written) = (outcome, writes, 0);
    let mut switch = NO_MITIGATIONS;
    vmcs.gprs = std::array::from_fn(|i| 0x100 + i as u64);
    let left = vmcs.gprs.map(|r| r + u64::from(outcome == RAN));
    let caps = discover(&NESTED).unwrap();
    static BITMAPS: Bitmaps = Bitmaps {
        io: [0; 1024],
        msr: ICR_ONLY,
    };
    // SAFETY: the fake enters no guest, so no processor reads the bitmaps.
    let (e, _) = unsafe {
        let filter = Filter::new(&BITMAPS, 0x30_0000);
        let prepared = Tracked::assume_new();
        let held = &mut Tracked::assume_new();
        cpu.enter_checked(
            &mut (),
            vmcs,
            child,
            None,
            &mut switch,
            &caps,
            &filter,
            prepared,
            held,
        )
    };
    assert_eq!((e, vmcs.gprs), (outcome, left));
    cpu.regs.written
}

const NO_MITIGATIONS: Switch = Switch {
    guest_spec_ctrl: 0,
    host_spec_ctrl: 0,
    bhb_outer: 0,
    bhb_inner: 0,
    verw_selector: 0,
    spec_ctrl: false,
    flush_l1d: false,
    verw: false,
    fill_rsb: false,
    clear_bhb: false,
};

const RAN: Result<Entry, VmFail> = Ok(Entry::Exited);
const GATED: Result<Entry, VmFail> = Ok(Entry::Gated);

const ROOT: Regs = [0x7f00_1000, 0x10, 0x11, 0x12, 0x13, 0xffff_0ff1];
const A: Regs = [0x7f00_2000, 0x20, 0x21, 0x22, 0x23, 0xffff_0ff2];
const B: Regs = [0x7f00_3000, 0x30, 0x31, 0x32, 0x33, 0xffff_0ff4];

/// One step of a sequence, by guest: the root is 0, and two children are 1 and 2.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The guest runs and leaves values that no guest had before.
    Run(usize),
    /// The guest runs and leaves the root's first values, which another guest may have too.
    RunAlike(usize),
    /// The guest runs, and hv then puts its block back. The guest is a child: the root's own stay in
    /// the processor.
    PutBack(usize),
    /// The gate holds the guest's entry back.
    Gated(usize),
    /// hv sets one of the guest's, `alone`, to a value that no guest had before.
    Set(usize),
    /// hv sets all six of the guest's, as INIT does, to the root's first values.
    SetAlike(usize),
}

#[test]
fn every_short_sequence_gives_each_guest_its_own() {
    let mut steps = Vec::new();
    for g in 0..3 {
        steps.extend([Step::Run(g), Step::RunAlike(g), Step::Gated(g)]);
        steps.extend([Step::Set(g), Step::SetAlike(g)]);
    }
    steps.extend([Step::PutBack(1), Step::PutBack(2)]);
    let count = steps.len().pow(4);
    for (sequence, alone) in (0..count).flat_map(|s| (0..6).map(move |r| (s, r))) {
        let mut cpu = processor(ROOT);
        let mut guests = [guest([0; 6]), guest(A), guest(B)];
        // What each guest must find next.
        let mut own = [ROOT, A, B];
        let (mut rest, mut taken) = (sequence, Vec::new());
        for i in 1..=4 {
            let step = steps[rest % steps.len()];
            rest /= steps.len();
            taken.push(step);
            let n = i << 8;
            // DR6's bit 32 is reserved, so the processor never holds it.
            let fresh = [n, n + 1, n + 2, n + 3, n + 4, 1 << 32 | 0x4000 | i];
            let (g, outcome, left) = match step {
                Step::Run(g) => (g, RAN, fresh),
                Step::RunAlike(g) => (g, RAN, ROOT),
                Step::PutBack(g) => (g, RAN, fresh),
                Step::Gated(g) => (g, GATED, fresh),
                Step::Set(g) => {
                    let mut v = regs(&guests[g].soft);
                    v[alone] = fresh[alone];
                    own[g][alone] = fresh[alone];
                    guests[g].soft = soft(v);
                    guests[g].soft_set |= 1 << alone;
                    continue;
                }
                Step::SetAlike(g) => {
                    (guests[g].soft, guests[g].soft_set) = (soft(ROOT), SOFT_ALL);
                    own[g] = ROOT;
                    continue;
                }
            };
            let (runs, before) = (cpu.regs.found.len(), guests[g].soft);
            enter(&mut cpu, &mut guests[g], g != 0, outcome, Some(left));
            if outcome == RAN {
                assert_eq!(
                    cpu.regs.found[runs..],
                    [fixed(own[g])],
                    "{taken:?}, {alone}"
                );
                own[g] = fixed(left);
            }
            if let Step::PutBack(_) = step {
                (guests[g].soft, own[g]) = (before, regs(&before));
            }
            if g != 0 {
                assert_eq!(regs(&guests[g].soft), own[g], "{taken:?}, {alone}");
            }
        }
    }
}

#[test]
fn a_register_that_hv_sets_back_reaches_the_root() {
    for gated_first in [false, true] {
        let mut cpu = processor(ROOT);
        let (mut root, mut a) = (guest([0; 6]), guest(A));
        enter(&mut cpu, &mut a, true, RAN, None);
        if gated_first {
            enter(&mut cpu, &mut root, false, GATED, None);
        }
        for r in 0..6 {
            let mut other = ROOT;
            other[r] = 0x77;
            for v in [other, ROOT] {
                (root.soft, root.soft_set) = (soft(v), 1 << r);
                enter(&mut cpu, &mut root, false, GATED, None);
            }
        }
        enter(&mut cpu, &mut root, false, RAN, None);
        assert_eq!(cpu.regs.found.last(), Some(&ROOT), "{gated_first}");
    }
}

#[test]
fn an_entry_that_fails_leaves_each_guest_its_own() {
    for outcome in [Err(VmFail::Invalid), Err(VmFail::Valid)] {
        let mut cpu = processor(ROOT);
        let (mut root, mut a) = (guest([0; 6]), guest(A));
        enter(&mut cpu, &mut a, true, outcome, None);
        enter(&mut cpu, &mut root, false, outcome, None);
        enter(&mut cpu, &mut root, false, RAN, None);
        enter(&mut cpu, &mut a, true, RAN, None);
        assert_eq!(cpu.regs.found, [ROOT, A], "{outcome:?}");
    }
}

#[test]
fn a_register_that_already_holds_the_value_isnt_written() {
    let mut cpu = processor(ROOT);
    let (mut root, mut a) = (guest([0; 6]), guest(A));
    assert_eq!(enter(&mut cpu, &mut root, false, RAN, None), 0);
    assert_eq!(enter(&mut cpu, &mut a, true, RAN, None), SOFT_ALL);
    assert_eq!(enter(&mut cpu, &mut a, true, RAN, None), 0);
    // hv records a page fault's address in the child's CR2, as for a reflected #PF.
    a.soft.cr2 = 0x1234;
    assert_eq!(enter(&mut cpu, &mut a, true, RAN, None), SOFT_CR2);
    // The child sets its DR0 to the root's, and its DR6 to a value that the processor fixes.
    let mut left = A;
    (left[1], left[5]) = (ROOT[1], 0);
    enter(&mut cpu, &mut a, true, RAN, Some(left));
    let all_but_dr0 = SOFT_ALL & !SOFT_DR0;
    assert_eq!(enter(&mut cpu, &mut root, false, RAN, None), all_but_dr0);
    // hv sets DR2 to what the root may hold already: hv doesn't know, so it writes it.
    (root.soft.dr[2], root.soft_set) = (ROOT[3], SOFT_DR2);
    assert_eq!(enter(&mut cpu, &mut root, false, RAN, None), SOFT_DR2);
}
