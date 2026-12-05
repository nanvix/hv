// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn numbers_the_next_boot_after_the_highest() {
    assert_eq!(next([], 48), Ok(0));
    assert_eq!(next(["0000", "0001", "0003"], 48), Ok(4));
    let others = ["0000", "00001", "abcd", "12a4", "+123", "runs"];
    assert_eq!(next(others, 48), Ok(1), "only four digits count");
    assert_eq!(
        (name(7), param(7)),
        ("0007".into(), "hv.bm.seq=0007".into())
    );
    assert_eq!(cmdline("ro", Some(12)), "ro hv.bm.seq=0012");
    assert_eq!(cmdline("", Some(12)), "hv.bm.seq=0012");
    assert_eq!(cmdline("ro", None), "ro");
}

#[test]
fn stops_at_max_boots_and_at_the_last_number() {
    assert_eq!(next(["0000", "0005"], 2), Err(Full::Boots(2)));
    assert_eq!(next(["0005"], 2), Ok(6));
    assert_eq!(next(["9998"], 48), Ok(9999));
    assert_eq!(next(["9999"], 48), Err(Full::Numbers));
}
