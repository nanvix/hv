// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Counter, Entry, divisor};
use crate::registers::Registers;
use crate::regs::{Lvt, Reg};

const ONE_SHOT: u64 = 0 << 17;
const PERIODIC: u64 = 1 << 17;
const TSC_DEADLINE: u64 = 2 << 17;
const RESERVED: u64 = 3 << 17;
const MASKED: u64 = 1 << 16;
/// The DCR values that divide by 1, 2, and 128.
const BY_1: u32 = 0b1011;
const BY_2: u32 = 0b0000;
const BY_128: u32 = 0b1010;

/// The registers of an enabled APIC whose timer entry is `entry`.
fn registers(entry: u64) -> Registers {
    let mut regs = Registers::power_up(0);
    regs.write(Reg::Svr, true, 0x1ff);
    regs.write(Reg::Lvt(Lvt::Timer), true, entry | 0x40);
    regs
}

/// What the current count reads at each of `at`, for a timer entry, and for a count from `initial`
/// that ends at `end`.
fn current<const N: usize>(
    entry: u64,
    initial: u32,
    dcr: u32,
    end: u128,
    at: [u64; N],
) -> [u32; N] {
    let count = Counter {
        initial,
        dcr,
        end: Some(end),
        hold: 0,
    };
    let regs = registers(entry);
    assert_eq!(count.read(&regs, Reg::InitialCount, at[0]), initial);
    assert_eq!(count.read(&regs, Reg::Dcr, at[0]), dcr);
    at.map(|now| count.read(&regs, Reg::CurrentCount, now))
}

#[test]
fn the_divide_values_are_the_manuals() {
    let divide = [2, 4, 8, 16, 32, 64, 128, 1];
    for (k, expected) in divide.into_iter().enumerate() {
        // Bits 3, 1, and 0. Bit 2 is reserved.
        let k = k as u32;
        assert_eq!(divisor((k & 4) << 1 | k & 3), expected);
    }
}

#[test]
fn a_one_shot_count_steps_down_and_stops() {
    let at = [10, 11, 12, 13, 14, 1000];
    assert_eq!(
        current(ONE_SHOT | MASKED, 3, BY_1, 13, at),
        [3, 2, 1, 0, 0, 0]
    );
}

#[test]
fn a_periodic_count_is_loaded_again_as_it_reaches_0() {
    let at: [u64; 13] = core::array::from_fn(|k| 10 + k as u64);
    let read = current(PERIODIC | MASKED, 3, BY_2, 16, at);
    assert_eq!(read, [3, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3]);
    // Nothing drifts, however long nobody looks: a million periods of 6 ticks later.
    assert_eq!(current(PERIODIC | MASKED, 3, BY_2, 16, [6_000_013]), [2]);
}

#[test]
fn a_count_reads_1_from_its_end_until_its_interrupt() {
    for entry in [ONE_SHOT, PERIODIC] {
        assert_eq!(current(entry, 3, BY_1, 13, [12, 13, 14, 1000]), [1; 4]);
    }
}

#[test]
fn the_clock_may_go_back_and_run_out() {
    // Before its start, the count reads what it started from.
    assert_eq!(current(ONE_SHOT, 5, BY_1, 105, [50, 100, 101]), [5, 5, 4]);
    // The longest count, from the clock's last value, ends beyond it.
    let end = u128::from(u64::MAX) + u128::from(u32::MAX) * 128;
    assert_eq!(
        current(PERIODIC, u32::MAX, BY_128, end, [u64::MAX]),
        [u32::MAX]
    );
}

#[test]
fn a_stopped_count_reads_0() {
    for entry in [ONE_SHOT, PERIODIC, TSC_DEADLINE, RESERVED] {
        let count = Counter::power_up();
        for r in [Reg::InitialCount, Reg::CurrentCount, Reg::Dcr] {
            assert_eq!(count.read(&registers(entry), r, 1000), 0);
        }
    }
}

/// A count with the registers that it goes with.
struct Timer {
    regs: Registers,
    count: Counter,
}

impl Timer {
    /// A stopped timer that divides by 1, on an enabled APIC, with timer entry `entry`.
    fn new(entry: u64) -> Self {
        let mut timer = Timer {
            regs: registers(entry),
            count: Counter::power_up(),
        };
        timer.write(Reg::Dcr, BY_1, 0);
        timer
    }

    fn write(&mut self, r: Reg, value: u32, now: u64) {
        self.count.write(&self.regs, r, value, now);
    }

    fn entry(&mut self, value: u64, now: u64) {
        let before = Entry::of(&self.regs);
        self.regs.write(Reg::Lvt(Lvt::Timer), true, value | 0x40);
        self.count
            .follow(before, vstd::prelude::Ghost::assume_new(), &self.regs, now);
    }

    fn read(&self, r: Reg, now: u64) -> u32 {
        self.count.read(&self.regs, r, now)
    }

    fn current(&self, now: u64) -> u32 {
        self.read(Reg::CurrentCount, now)
    }

    fn next(&self) -> Option<u128> {
        self.count.next(&self.regs)
    }

    /// Whether the timer raises its interrupt at `now`, with a floor of `floor` ticks. The VP takes
    /// the interrupt at once.
    fn expire(&mut self, now: u64, floor: u64) -> bool {
        let raised = self.count.expire(&mut self.regs, now, floor);
        assert_eq!(self.regs.pending(), raised.then_some(0x40));
        if raised {
            self.regs.dispatch(0x40);
            self.regs.write(Reg::Eoi, true, 0);
        }
        raised
    }
}

#[test]
fn a_write_starts_a_count_with_a_whole_step() {
    let mut t = Timer::new(ONE_SHOT);
    t.write(Reg::Dcr, BY_2, 0);
    t.write(Reg::InitialCount, 3, 11);
    assert_eq!([11, 12, 13].map(|now| t.current(now)), [3, 3, 2]);
    assert_eq!((t.read(Reg::InitialCount, 13), t.next()), (3, Some(17)));
}

#[test]
fn a_mask_drops_an_interrupt_that_is_due() {
    for mode in [ONE_SHOT, PERIODIC] {
        let mut t = Timer::new(mode);
        t.write(Reg::InitialCount, 3, 10);
        assert_eq!((t.next(), t.current(14)), (Some(13), 1));
        t.entry(mode | MASKED, 14);
        assert_eq!(t.next(), None);
        assert_eq!(t.current(14), if mode == ONE_SHOT { 0 } else { 2 });
    }
}

#[test]
fn an_unmask_brings_no_interrupt_back() {
    let mut t = Timer::new(PERIODIC | MASKED);
    t.write(Reg::InitialCount, 10, 0);
    t.entry(PERIODIC, 25);
    assert_eq!(t.next(), Some(30));
    let mut t = Timer::new(ONE_SHOT | MASKED);
    t.write(Reg::InitialCount, 10, 0);
    t.entry(ONE_SHOT, 25);
    assert_eq!((t.next(), t.current(25)), (None, 0));
}

#[test]
fn a_write_of_0_stops_the_count_and_a_nonzero_one_starts_it_anew() {
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::InitialCount, 10, 0);
    t.write(Reg::InitialCount, 20, 5);
    assert_eq!((t.current(5), t.next()), (20, Some(25)));
    // Also once an end is due: the write drops its interrupt.
    t.write(Reg::InitialCount, 0, 30);
    assert_eq!((t.current(30), t.current(100), t.next()), (0, 0, None));
    assert_eq!(t.read(Reg::InitialCount, 100), 0);
}

#[test]
fn a_dcr_write_goes_on_from_where_the_count_stands() {
    let mut t = Timer::new(ONE_SHOT);
    t.write(Reg::InitialCount, 100, 0);
    assert_eq!(t.current(40), 60);
    t.write(Reg::Dcr, BY_128, 40);
    assert_eq!((t.current(40), t.current(40 + 128)), (60, 59));
    assert_eq!(t.next(), Some(40 + 60 * 128));
    t.write(Reg::Dcr, BY_1, 40 + 128);
    assert_eq!((t.current(168), t.next()), (59, Some(168 + 59)));
    // It doesn't put off an interrupt that's due.
    t.write(Reg::Dcr, BY_128, 1000);
    assert_eq!((t.current(1000), t.next()), (1, Some(227)));
    // A stopped count stays stopped.
    let mut t = Timer::new(ONE_SHOT);
    t.write(Reg::Dcr, BY_2, 5);
    assert_eq!((t.current(5), t.next()), (0, None));
}

#[test]
fn a_switch_between_the_two_modes_keeps_the_count() {
    // From periodic to one-shot, after many periods: the count goes on to its next end.
    let mut t = Timer::new(PERIODIC | MASKED);
    t.write(Reg::InitialCount, 10, 0);
    t.entry(ONE_SHOT | MASKED, 1_000_003);
    assert_eq!((t.current(1_000_003), t.current(1_000_010)), (7, 0));
    // A one-shot count that has ended doesn't start again in periodic mode.
    t.entry(PERIODIC, 1_000_020);
    assert_eq!((t.current(1_000_020), t.next()), (0, None));
    assert_eq!(t.read(Reg::InitialCount, 1_000_020), 10);
}

#[test]
fn the_other_modes_run_no_count() {
    for mode in [TSC_DEADLINE, RESERVED] {
        let mut t = Timer::new(PERIODIC);
        t.write(Reg::InitialCount, 10, 0);
        t.entry(mode, 5);
        assert_eq!((t.current(5), t.next()), (0, None));
        t.write(Reg::InitialCount, 7, 6);
        assert_eq!((t.read(Reg::InitialCount, 6), t.next()), (0, None));
        // The DCR keeps its value, also on the way back, which doesn't start the timer.
        t.entry(ONE_SHOT, 7);
        assert_eq!((t.current(7), t.next()), (0, None));
        assert_eq!(t.read(Reg::Dcr, 7), BY_1);
    }
}

#[test]
fn a_write_may_find_that_the_clock_went_back() {
    let mut t = Timer::new(ONE_SHOT);
    t.write(Reg::InitialCount, 5, 100);
    // Before its start, the count stands at what it started from, also for a DCR write.
    t.write(Reg::Dcr, BY_2, 50);
    assert_eq!((t.current(50), t.next()), (5, Some(60)));
    // The longest count, from the clock's last value.
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::Dcr, BY_128, 0);
    t.write(Reg::InitialCount, u32::MAX, u64::MAX);
    let end = u128::from(u64::MAX) + u128::from(u32::MAX) * 128;
    assert_eq!(t.next(), Some(end));
}

#[test]
fn an_end_raises_one_interrupt() {
    let mut t = Timer::new(ONE_SHOT);
    t.write(Reg::InitialCount, 3, 10);
    assert_eq!(
        [10, 12, 13, 14].map(|now| t.expire(now, 0)),
        [false, false, true, false]
    );
    assert_eq!((t.current(14), t.next()), (0, None));
    // An expired count stays stopped when the entry turns periodic.
    t.entry(PERIODIC, 15);
    assert_eq!((t.expire(1000, 0), t.next()), (false, None));

    // A periodic one goes on, from its end and not from when its interrupt came.
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::InitialCount, 10, 0);
    assert!(t.expire(12, 0));
    assert_eq!((t.current(12), t.next()), (8, Some(20)));
    // One interrupt stands for all the ends since the last.
    assert!(t.expire(57, 0));
    assert_eq!((t.expire(57, 0), t.next()), (false, Some(60)));
    // It comes in the mode of its moment: here the count stops.
    t.entry(ONE_SHOT, 61);
    assert!(t.expire(61, 0));
    assert_eq!((t.current(61), t.next()), (0, None));
}

#[test]
fn a_masked_entry_and_the_other_modes_raise_nothing() {
    for entry in [ONE_SHOT | MASKED, PERIODIC | MASKED, TSC_DEADLINE, RESERVED] {
        let mut t = Timer::new(entry);
        t.write(Reg::InitialCount, 10, 0);
        assert!(!t.expire(10, 0) && !t.expire(1000, 0));
    }
}

#[test]
fn an_illegal_vector_raises_the_error_interrupt() {
    let mut t = Timer::new(ONE_SHOT);
    t.regs.write(Reg::Lvt(Lvt::Error), true, 0x41);
    t.regs.write(Reg::Lvt(Lvt::Timer), true, 0xf);
    t.write(Reg::InitialCount, 10, 0);
    assert!(t.count.expire(&mut t.regs, 10, 0));
    assert_eq!((t.regs.errors(), t.regs.pending()), (1 << 6, Some(0x41)));
}

#[test]
fn a_short_period_ticks_no_faster_than_the_floor() {
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::InitialCount, 10, 0);
    assert!(t.expire(10, 100));
    assert_eq!((t.next(), t.expire(109, 100)), (Some(110), false));
    // The count reads 1 while an interrupt is due, and keeps its phase.
    assert_eq!((t.current(19), t.current(25)), (1, 1));
    assert!(t.expire(113, 100));
    assert_eq!((t.current(113), t.next()), (7, Some(213)));
    // A longer period meets no floor.
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::InitialCount, 1000, 0);
    assert!(t.expire(1050, 100));
    assert_eq!(t.next(), Some(2000));
    // Neither does a count that software starts anew, here at each tick.
    let mut t = Timer::new(ONE_SHOT);
    for now in [0, 10, 20] {
        t.write(Reg::InitialCount, 10, now);
        assert!(t.expire(now + 10, 100));
    }
    // The clock's last value ends the floor.
    let mut t = Timer::new(PERIODIC);
    t.write(Reg::InitialCount, 1, u64::MAX - 11);
    assert!(t.expire(u64::MAX - 10, 100));
    assert_eq!(t.next(), Some(u64::MAX.into()));
    assert!(!t.expire(u64::MAX - 1, 100) && t.expire(u64::MAX, 100));
}

/// The timer's three registers, as `count` reads them at `now` while its entry is `entry`.
fn read(count: &Counter, entry: u64, now: u64) -> [u32; 3] {
    let regs = registers(entry);
    [Reg::InitialCount, Reg::CurrentCount, Reg::Dcr].map(|r| count.read(&regs, r, now))
}

#[test]
fn a_restored_count_goes_on_with_what_it_had_left() {
    // From 10, four ticks a step: it ends at 40, and at 13 it has 7 counts left.
    let by_4 = 0b0001;
    let count = Counter {
        initial: 10,
        dcr: by_4,
        end: Some(40),
        hold: 500,
    };
    let saved = read(&count, PERIODIC, 13);
    assert_eq!(saved, [10, 7, by_4]);
    // On another clock, it reads the same, ends after 7 whole steps, and waits for no floor.
    let [initial, current, dcr] = saved;
    let entry = PERIODIC as u32 | 0x40;
    let mut count = Counter::restore(initial, current, dcr, entry, 1000).unwrap();
    assert_eq!(read(&count, PERIODIC, 1000), saved);
    let mut regs = registers(PERIODIC);
    assert_eq!(count.next(&regs), Some(1028));
    // From there on, each period is a whole one.
    assert!(count.expire(&mut regs, 1028, 0));
    assert_eq!(count.next(&regs), Some(1068));
    // An end whose interrupt was still due reads 1, so the interrupt comes one step later.
    assert_eq!(read(&count, PERIODIC, 1070), [10, 1, by_4]);
    // None left is a stopped timer.
    let stopped = Counter::restore(10, 0, by_4, entry, 1000).unwrap();
    assert_eq!(stopped.next(&regs), None);
    assert_eq!(read(&stopped, PERIODIC, 1000), [10, 0, by_4]);
}

#[test]
fn a_count_is_restored_only_from_what_it_can_read() {
    let takes = |initial, current, dcr, entry: u64| {
        Counter::restore(initial, current, dcr, entry as u32, 0).is_some()
    };
    assert!(takes(10, 10, BY_1, ONE_SHOT) && takes(10, 0, BY_1, PERIODIC | MASKED));
    // More left than it started from, or a reserved bit of the DCR.
    assert!(!takes(10, 11, BY_1, ONE_SHOT) && !takes(10, 10, 0b0100, ONE_SHOT));
    // The other modes run no count, and keep only the DCR.
    for entry in [TSC_DEADLINE, RESERVED] {
        assert!(!takes(10, 0, BY_1, entry) && takes(0, 0, BY_1, entry));
    }
}

/// The timer as the manuals tell it: one step per `divide` ticks, and at 0 a stop, or the initial
/// count again.
struct Ticks {
    initial: u32,
    divide: u32,
    periodic: bool,
    current: u32,
    /// The ticks until the next step.
    wait: u32,
}

impl Ticks {
    /// One tick of the timer's clock. Whether the count reached 0.
    fn tick(&mut self) -> bool {
        if self.current == 0 {
            return false;
        }
        self.wait -= 1;
        if self.wait != 0 {
            return false;
        }
        self.wait = self.divide;
        self.current -= 1;
        let ended = self.current == 0;
        if ended && self.periodic {
            self.current = self.initial;
        }
        ended
    }
}

#[test]
fn a_count_reads_and_raises_as_a_counter_that_ticks() {
    let mut state = 0x2803_u64;
    let mut random = move |below: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % below
    };
    let mut t = Timer::new(ONE_SHOT);
    let mut masked = false;
    let mut ticks = Ticks {
        initial: 0,
        divide: 1,
        periodic: false,
        current: 0,
        wait: 1,
    };
    for now in 1..200_000_u64 {
        let ended = ticks.tick();
        // Nobody has to look at a masked count, however many of its ends pass.
        if !masked {
            assert_eq!(t.expire(now, 0), ended, "at {now}");
        }
        match random(40) {
            0 => {
                let value = random(12) as u32;
                t.write(Reg::InitialCount, value, now);
                (ticks.initial, ticks.current, ticks.wait) = (value, value, ticks.divide);
            }
            1 => {
                let power = random(4) as u32;
                t.write(
                    Reg::Dcr,
                    [BY_1, 0b0000, 0b0001, 0b0010][power as usize],
                    now,
                );
                (ticks.divide, ticks.wait) = (1 << power, 1 << power);
            }
            2 => {
                (ticks.periodic, masked) = (random(2) == 1, random(2) == 1);
                let mode = if ticks.periodic { PERIODIC } else { ONE_SHOT };
                t.entry(mode | if masked { MASKED } else { 0 }, now);
            }
            // The rest of the time, nobody touches the timer, and most ticks go by unread.
            3..=9 => assert_eq!(t.current(now), ticks.current, "at {now}"),
            _ => {}
        }
    }
}
