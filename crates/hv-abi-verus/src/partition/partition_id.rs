// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`PartitionId`]'s associated constants.
use vstd::prelude::*;

use super::PartitionId;

verus! {

pub const ROOT: PartitionId = PartitionId(0);

} // verus!

const _: () = assert!(ROOT.0 == PartitionId::ROOT.0);
