// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The frames that AMD-Vi's identity domain leaves out besides hv's.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether frame `f` lies in FD_0000_0000h to FF_FFFF_FFFFh.
pub open spec fn ht(f: nat) -> bool {
    HT_START <= f < HT_END
}

/// Whether frame `f` is `ones`.
pub open spec fn is_ones(ones: Option<u64>, f: nat) -> bool {
    ones matches Some(o) && o as nat == f
}

} // verus!
