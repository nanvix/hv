// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`StatsScope`]'s associated constants.
use vstd::prelude::*;

use super::StatsScope;

verus! {

pub const HV: StatsScope = StatsScope(0);

pub const PARTITION: StatsScope = StatsScope(1);

pub const VP: StatsScope = StatsScope(2);

pub const EXITS: StatsScope = StatsScope(3);

pub const FRAMES: StatsScope = StatsScope(4);

} // verus!

const _: () = {
    assert!(HV.0 == StatsScope::HV.0);
    assert!(PARTITION.0 == StatsScope::PARTITION.0);
    assert!(VP.0 == StatsScope::VP.0);
    assert!(EXITS.0 == StatsScope::EXITS.0);
    assert!(FRAMES.0 == StatsScope::FRAMES.0);
};
