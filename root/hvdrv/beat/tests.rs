// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::Beat;

const LEAD: u64 = 10;
/// A tick's period.
const TICK: u64 = 10_000;

/// A beat that hv reported `deadlines` to, each before it passed.
fn after(deadlines: &[u64]) -> Beat {
    let beat = Beat::new();
    for &deadline in deadlines {
        beat.reported(deadline, LEAD);
    }
    beat
}

/// Where the timer goes once the last deadline has passed, at `now`.
fn passes(beat: &Beat, now: u64) -> u64 {
    beat.passed(now, LEAD);
    beat.target(now, LEAD)
}

#[test]
fn nothing_is_expected_before_two_equal_gaps() {
    assert_eq!(passes(&Beat::new(), 5), 0);
    assert_eq!(passes(&after(&[50_000]), 50_001), 0);
    assert_eq!(passes(&after(&[50_000, 60_000]), 60_001), 0);
    // The first one is no gap away from anything, not even where the second comes as far after it.
    assert_eq!(passes(&after(&[50_000, 100_000]), 100_001), 0);
    assert_eq!(passes(&after(&[50_000, 50_005]), 50_006), 0);
    assert_eq!(
        passes(&after(&[50_000, 60_000, 70_000]), 70_001),
        80_000 - LEAD
    );
}

#[test]
fn a_deadline_reported_again_is_one_deadline() {
    let beat = after(&[50_000, 60_000, 60_000, 60_000]);
    assert_eq!(passes(&beat, 60_001), 0);
    let beat = after(&[50_000, 60_000, 60_000, 70_000, 70_000]);
    assert_eq!(passes(&beat, 70_001), 80_000 - LEAD);
}

#[test]
fn the_pace_goes_on_where_hv_only_says_that_the_expected_deadline_passed() {
    let beat = after(&[50_000, 60_000, 70_000]);
    for tick in 8..100 {
        assert_eq!(passes(&beat, (tick - 1) * TICK + 300), tick * TICK - LEAD);
    }
    // hv says it again before it could expire the timer: the pace doesn't run ahead.
    assert_eq!(passes(&beat, 99 * TICK + 400), 100 * TICK - LEAD);
    assert_eq!(passes(&beat, 99 * TICK + 500), 100 * TICK - LEAD);
}

#[test]
fn a_guests_own_deadlines_may_stray_by_the_lead() {
    let beat = after(&[50_004, 60_000, 70_006, 80_003]);
    assert_eq!(passes(&beat, 80_010), 80_003 + 9_997 - LEAD);
    // One that strays further ends the pace, and the next one that fits takes it up again.
    beat.reported(90_000 + 4 * LEAD, LEAD);
    assert_eq!(passes(&beat, 90_100), 0);
    beat.reported(100_000 + 4 * LEAD, LEAD);
    assert_eq!(passes(&beat, 100_100), 110_000 + 4 * LEAD - LEAD - 3);
}

#[test]
fn nothing_is_expected_with_less_than_half_a_period_left() {
    let beat = after(&[50_000, 60_000, 70_000]);
    assert_eq!(passes(&beat, 75_000), 80_000 - LEAD);
    let beat = after(&[50_000, 60_000, 70_000]);
    assert_eq!(passes(&beat, 75_001), 0);
    // Nor for one that has passed as well.
    let beat = after(&[50_000, 60_000, 70_000]);
    assert_eq!(passes(&beat, 81_000), 0);
}

#[test]
fn missed_ticks_keep_the_pace() {
    let beat = after(&[50_000, 60_000, 70_000]);
    assert_eq!(passes(&beat, 96_000), 0);
    beat.reported(100_000, LEAD);
    assert_eq!(passes(&beat, 100_300), 110_000 - LEAD);
    // hv kept this one back for its floor, off the pace, and the next one is on it again.
    beat.reported(113_700, LEAD);
    assert_eq!(passes(&beat, 113_900), 0);
    beat.reported(120_000, LEAD);
    assert_eq!(passes(&beat, 120_300), 0);
    beat.reported(130_000, LEAD);
    assert_eq!(passes(&beat, 130_300), 140_000 - LEAD);
}

#[test]
fn another_pace_takes_two_equal_gaps() {
    let beat = after(&[50_000, 60_000, 70_000]);
    // A guest that goes idle sets a far deadline, or a near one.
    beat.reported(1_234_567, LEAD);
    assert_eq!(passes(&beat, 1_234_600), 0);
    beat.reported(1_238_567, LEAD);
    assert_eq!(passes(&beat, 1_238_600), 0);
    beat.reported(1_242_567, LEAD);
    assert_eq!(passes(&beat, 1_242_600), 1_246_567 - LEAD);
    // One that can't keep up any longer takes every third tick, and later each one again.
    let beat = after(&[50_000, 60_000, 70_000, 100_000, 130_000]);
    assert_eq!(passes(&beat, 130_300), 160_000 - LEAD);
    beat.reported(140_000, LEAD);
    assert_eq!(passes(&beat, 140_300), 0);
    beat.reported(150_000, LEAD);
    assert_eq!(passes(&beat, 150_300), 160_000 - LEAD);
}

#[test]
fn an_earlier_deadline_ends_the_pace() {
    let beat = after(&[50_000, 60_000, 70_000]);
    assert_eq!(passes(&beat, 70_100), 80_000 - LEAD);
    // The guest sets one before the timer, for which hv returns, or a new TSC offset moves them.
    beat.reported(72_000, LEAD);
    assert_eq!(beat.target(70_200, LEAD), 0);
    assert_eq!(passes(&beat, 72_100), 0);
    beat.reported(40_000, LEAD);
    assert_eq!(passes(&beat, 40_100), 0);
    // Nor do deadlines that go back at a steady pace have one.
    beat.reported(8_000, LEAD);
    assert_eq!(passes(&beat, 8_100), 0);
}

#[test]
fn the_timer_goes_nowhere_once_the_expected_deadline_is_near() {
    let beat = after(&[50_000, 60_000, 70_000]);
    beat.passed(70_100, LEAD);
    assert_eq!(beat.target(79_989, LEAD), 80_000 - LEAD);
    assert_eq!(beat.target(79_990, LEAD), 0);
    assert_eq!(beat.target(90_000, LEAD), 0);
}

#[test]
fn deadlines_at_the_end_of_the_tsc_dont_wrap() {
    let end = u64::MAX - 5 * TICK;
    let beat = after(&[
        end,
        end + TICK,
        end + 2 * TICK,
        end + 3 * TICK,
        end + 4 * TICK,
    ]);
    assert_eq!(passes(&beat, end + 4 * TICK + 1), u64::MAX - LEAD);
    beat.passed(u64::MAX, LEAD);
    assert_eq!(beat.target(u64::MAX, LEAD), 0);
}
