// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::registers::Effect;
use hv_vlapic::registers::state::STATE_DWORDS;
use hv_vlapic::regs::{Reg, VERSION};
use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Cached, StateRead};
use crate::apic::history::LocalHistory;
use crate::apic::send::Entries;
use crate::apic::timer::Now;
use crate::apic::{Local, LocalCell, LocalPred};

/// VP `index`'s APIC side at power-up, with an INIT and a SIPI latched.
fn latched(index: u32) -> Local {
    let mut l = Local::power_up(index);
    l.init = true;
    l.sipi = Some(0x9a);
    l
}

#[test]
fn a_new_vp_reports_its_power_up_state() {
    let s = Local::power_up(3).state(0);
    // xAPIC mode: the ID in bits 31:24, the flat model, the SVR's spurious vector 0FFh with the
    // APIC software-disabled, and every LVT entry masked.
    assert_eq!(
        (s[0], s[1], s[2], s[3], s[4]),
        (3 << 24, VERSION, 0, 0xffff_ffff, 0xff)
    );
    assert!(s[5..32].iter().all(|&w| w == 0));
    assert!(s[32..38].iter().all(|&w| w == 0x1_0000));
    assert!(s[38..44].iter().all(|&w| w == 0));
}

#[test]
fn a_state_that_the_vlapic_takes_reads_back() {
    let mut l = Local::power_up(1);
    let mut s = l.state(0);
    // Software-enabled, with vector 41h in service, 40h requested, a one-shot timer at vector
    // 30h, an error recorded, and the flat model's logical ID 1.
    s[2] = 1 << 24;
    s[4] = 0x1ff;
    s[7] = 1 << 1;
    s[23] = 1;
    s[29] = 0x40;
    s[32] = 0x30;
    assert!(l.set_state(&s, 0));
    assert_eq!(l.state(0), s);
}

#[test]
fn irr_bit_2_assigns_the_pending_nmi() {
    let mut l = Local::power_up(0);
    l.nmi = true;
    let mut s = l.state(0);
    assert_eq!(s[21], 4);
    // A state without the NMI drops the one pending, rather than keep it.
    s[21] = 0;
    assert!(l.set_state(&s, 0));
    assert!(!l.nmi);
    s[21] = 4;
    assert!(l.set_state(&s, 0));
    assert!(l.nmi);
}

#[test]
fn a_state_that_the_vlapic_cant_hold_changes_nothing() {
    let mut l = latched(1);
    let before = l.state(0);
    // Another version, an ISR vector below 16, and a CMCI entry, which the vLAPIC doesn't have.
    for (j, value) in [(1, VERSION + 1), (5, 1), (38, 0x1_0000)] {
        let mut s = before;
        s[j] = value;
        assert!(!l.set_state(&s, 0));
    }
    assert_eq!(l.state(0), before);
    assert_eq!((l.init, l.sipi), (true, Some(0x9a)));
}

#[test]
fn a_state_that_the_vlapic_takes_drops_the_latches() {
    // Even the state that the VP reports already.
    let mut l = latched(1);
    let s = l.state(0);
    assert!(l.set_state(&s, 0));
    assert_eq!((l.init, l.sipi), (false, None));
}

#[test]
fn a_state_has_the_timers_registers_as_they_read_at_its_tsc() {
    let timer = |l: &Local, tsc: u64| <[u32; 3]>::try_from(&l.state(tsc)[40..43]).unwrap();
    // From 10, two ticks a step, on a clock that ticks once every two cycles, in one-shot mode
    // with the entry masked: the count ends at a TSC of 40, and then stays at 0.
    let mut l = Local::power_up(0);
    l.start_count();
    l.rate = 1 << 63;
    assert_eq!(
        [0, 3, 4, 39, 40].map(|tsc| timer(&l, tsc)[1]),
        [10, 10, 9, 1, 0]
    );
    assert_eq!(timer(&l, 40), [10, 0, 0]);
    // On a clock that stands still, the count stays where it started.
    let mut still = Local::power_up(0);
    still.start_count();
    assert_eq!(timer(&still, u64::MAX), [10, 10, 0]);
    // TSC-deadline mode runs no count, and keeps the divide configuration.
    let mut l = Local::power_up(0);
    l.rate = 1 << 63;
    assert_eq!(l.vlapic.xapic_write(0x32, 0x5_0000), Some(Effect::None));
    l.count.write(l.vlapic.registers(), Reg::Dcr, 0b1011, 0);
    assert_eq!(timer(&l, 0), [0, 0, 0b1011]);
}

#[test]
fn a_count_goes_on_from_the_state_with_what_it_had_left() {
    // From 10, two ticks a step, on a clock that ticks once every two cycles, in periodic mode with
    // vector 60H. The count ends at a TSC of 40, and 4 counts are left at 25.
    let mut l = Local::power_up(0);
    assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(l.vlapic.xapic_write(0x32, 0x2_0060), Some(Effect::None));
    l.start_count();
    l.rate = 1 << 63;
    let s = l.state(25);
    assert_eq!(s[40..43], [10, 4, 0]);
    // Much later, on another CPU, the VP reports the same, and its interrupt comes 4 counts on.
    let mut other = Local::power_up(0);
    other.rate = 1 << 63;
    assert!(other.takes_state(&s, 1000));
    assert_eq!(other.state(1000)[40..43], [0; 3]);
    assert!(other.set_state(&s, 1000));
    assert_eq!(other.state(1000), s);
    let expires = |l: &mut Local, tsc: u64| {
        let now = Now {
            tsc,
            offset: 0,
            floor: 0,
        };
        l.expire(now, Ghost::assume_new())
    };
    assert!(!expires(&mut other, 1015));
    assert!(expires(&mut other, 1016));
    // It takes no more left than the count started from, no reserved bit of the divide
    // configuration, and no count in TSC-deadline mode, and changes nothing then.
    let before = other.state(1016);
    for (j, value) in [(41, 11), (42, 4), (32, 0x4_0060)] {
        let mut refused = s;
        refused[j] = value;
        assert!(!other.takes_state(&refused, 1016) && !other.set_state(&refused, 1016));
        assert_eq!(other.state(1016), before);
    }
}

#[test]
fn on_a_clock_that_stands_still_a_count_stays_where_a_state_put_it() {
    let mut l = Local::power_up(0);
    let stopped = l.state(0);
    let mut s = stopped;
    (s[40], s[41], s[42]) = (10, 4, 0xb);
    assert!(l.set_state(&s, 0));
    assert_eq!(l.state(u64::MAX), s);
    assert!(l.set_state(&stopped, 0));
    assert_eq!(l.state(u64::MAX), stopped);
}

#[test]
fn a_disabled_vlapic_takes_only_the_state_that_it_reports() {
    let mut l = latched(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    let reported = l.state(0);
    // Any other state changes nothing, the latches included.
    let mut s = reported;
    s[4] = 0x1ff;
    assert!(!l.set_state(&s, 0));
    assert_eq!((l.nmi, l.init, l.sipi), (false, true, Some(0x9a)));
    // The pending NMI is the one thing that the state may change.
    let mut s = reported;
    s[21] = 4;
    assert!(l.set_state(&s, 0));
    assert_eq!((l.nmi, l.init, l.sipi), (true, false, None));
}

#[test]
fn a_change_of_the_timers_mode_disarms_it() {
    let mut l = Local::power_up(0);
    assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(l.vlapic.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    l.vlapic.set_tsc_deadline(1000);
    // TSC-deadline mode, with another vector, keeps the deadline; one-shot mode drops it.
    let mut s = l.state(0);
    s[32] = 0x4_0041;
    assert!(l.set_state(&s, 0));
    assert_eq!(l.vlapic.armed_deadline(), Some(1000));
    s[32] = 0x41;
    assert!(l.set_state(&s, 0));
    assert_eq!(l.vlapic.armed_deadline(), None);
}

/// A slot's lock that holds `local`.
fn lock(local: Option<Local>) -> RwLock<LocalCell, LocalPred> {
    RwLock::new(
        LocalCell {
            local,
            clock: Tracked::assume_new(),
        },
        Ghost::assume_new(),
    )
}

/// The port's hold that reads the side (`super::read`), with a mark and a seal that the tests don't
/// keep.
fn read(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
) -> (Option<StateRead>, Tracked<LocalHistory::history>) {
    super::read(
        lock,
        0,
        instance,
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}

/// The port's hold that writes the side (`super::write`), with a mark that the tests don't keep.
fn write(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    s: &[u32; STATE_DWORDS],
    take: bool,
) -> (Option<(bool, Cached, bool)>, Tracked<Entries>) {
    super::write(
        lock,
        0,
        instance,
        s,
        take,
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}

/// Sets the side's dirty bit, as a dispatch's hold or FinalizePartition's `store` leaves it.
fn make_dirty(lock: &RwLock<LocalCell, LocalPred>) {
    let (LocalCell { local, clock }, handle) = lock.acquire_write();
    let mut l = local.expect("an APIC side");
    l.dirty = true;
    handle.release_write(LocalCell {
        local: Some(l),
        clock,
    });
}

/// The side's dirty bit.
fn is_dirty(lock: &RwLock<LocalCell, LocalPred>) -> bool {
    let handle = lock.acquire_read();
    let dirty = handle.borrow().local.as_ref().expect("an APIC side").dirty;
    handle.release_read();
    dirty
}

#[test]
fn a_hold_reads_and_writes_the_state() {
    // The TPR at class 5, which the state doesn't hold: each hold returns it as CR8.
    let mut side = latched(2);
    assert!(side.vlapic.set_cr8(5));
    let lock = lock(Some(side));
    let read_from = || read(&lock, Tracked::assume_new()).0.expect("an APIC side");
    let write_to = |s: &[u32; STATE_DWORDS], take: bool| {
        write(&lock, Tracked::assume_new(), s, take)
            .0
            .map(|(ok, (_, cr8), _)| (ok, cr8))
    };
    let (mut s, (deadline, cr8), _) = read_from();
    assert_eq!((s[0], deadline, cr8), (2 << 24, 0, 5));
    // Each write leaves the side clean, as the port's holds all do, even a refused one, or a check
    // alone.
    s[1] = 0;
    make_dirty(&lock);
    assert_eq!(write_to(&s, true), Some((false, 5)));
    assert!(!is_dirty(&lock));
    s[1] = VERSION;
    s[4] = 0x1ff;
    // A check alone takes nothing, and keeps the latches.
    let before = read_from().0;
    make_dirty(&lock);
    assert_eq!(write_to(&s, false), Some((true, 5)));
    assert!(!is_dirty(&lock));
    assert_eq!(read_from().0, before);
    let handle = lock.acquire_read();
    let l = handle.borrow().local.as_ref().expect("an APIC side");
    assert!(l.init);
    handle.release_read();
    make_dirty(&lock);
    assert_eq!(write_to(&s, true), Some((true, 5)));
    let handle = lock.acquire_read();
    let l = handle.borrow().local.as_ref().expect("an APIC side");
    assert_eq!((l.init, l.sipi, l.dirty), (false, None, false));
    handle.release_read();
    assert_eq!(read_from().0, s);
    let empty = self::lock(None);
    assert!(read(&empty, Tracked::assume_new()).0.is_none());
    assert!(write(&empty, Tracked::assume_new(), &s, true).0.is_none());
}
