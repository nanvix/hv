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

/// The masked timer as the manuals tell it: one step per `divide` ticks, and at 0 a stop, or the
/// initial count again.
struct Ticks {
    initial: u32,
    divide: u32,
    periodic: bool,
    current: u32,
    /// The ticks until the next step.
    wait: u32,
}

impl Ticks {
    fn tick(&mut self) {
        if self.current == 0 {
            return;
        }
        self.wait -= 1;
        if self.wait == 0 {
            self.wait = self.divide;
            self.current -= 1;
            if self.current == 0 && self.periodic {
                self.current = self.initial;
            }
        }
    }
}

#[test]
fn a_masked_count_reads_as_a_counter_that_ticks() {
    let mut state = 0x2803_u64;
    let mut random = move |below: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % below
    };
    let mut t = Timer::new(ONE_SHOT | MASKED);
    let mut ticks = Ticks {
        initial: 0,
        divide: 1,
        periodic: false,
        current: 0,
        wait: 1,
    };
    for now in 1..200_000_u64 {
        ticks.tick();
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
                ticks.periodic = random(2) == 1;
                let mode = if ticks.periodic { PERIODIC } else { ONE_SHOT };
                t.entry(mode | MASKED, now);
            }
            // The rest of the time, nobody touches the timer, and most ticks go by unread.
            3..=9 => assert_eq!(t.current(now), ticks.current, "at {now}"),
            _ => {}
        }
    }
}
