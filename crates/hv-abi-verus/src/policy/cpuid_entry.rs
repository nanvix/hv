// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`CpuidEntry`]'s associated constants.
use vstd::prelude::*;

use super::CpuidEntry;

verus! {

pub const SUBLEAF_SIGNIFICANT: u32 = 1 << 0;

pub const RESERVED: u32 = !SUBLEAF_SIGNIFICANT;

} // verus!

const _: () = {
    assert!(SUBLEAF_SIGNIFICANT == CpuidEntry::SUBLEAF_SIGNIFICANT);
    assert!(RESERVED == CpuidEntry::RESERVED);
};
