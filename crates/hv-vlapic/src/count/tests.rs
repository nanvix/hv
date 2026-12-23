// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Counter, divisor};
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
