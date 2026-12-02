// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::ApSignal;
use crate::guest::Activity;

const OTHERS: [Activity; 3] = [Activity::Active, Activity::Halted, Activity::Shutdown];

#[test]
fn init_makes_any_vp_wait_for_a_sipi() {
    for a in OTHERS.into_iter().chain([Activity::WaitForSipi]) {
        assert_eq!(ApSignal::Init.next(a), Activity::WaitForSipi);
    }
}

#[test]
fn a_sipi_starts_only_a_waiting_vp() {
    let sipi = ApSignal::Sipi { vector: 0x9a };
    assert_eq!(sipi.next(Activity::WaitForSipi), Activity::Active);
    for a in OTHERS {
        assert_eq!(sipi.next(a), a);
    }
}
