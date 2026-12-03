// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What translation's outcome must be.

use hv_hwspec::linear::LinearResult;
use vstd::prelude::*;

use super::*;
use crate::translation::spec::walk_matches;

verus! {

/// Whether `r`, the outcome of translating through `mem`, is `l`, the model's outcome, or a
/// failure to read an entry that `mem` can't read.
pub open spec fn walk_matches_linear<M: GpaReader>(
    mem: &M,
    r: Result<Mapping, Fault>,
    l: LinearResult,
) -> bool {
    match r {
        Ok(Mapping::Unpaged(gpa)) => l == LinearResult::Unpaged(gpa),
        Ok(Mapping::Paged(t)) => l matches LinearResult::Paged(w) && walk_matches(mem, Ok(t), w),
        Err(fault) => l matches LinearResult::Paged(w) && walk_matches(mem, Err(fault), w),
    }
}

} // verus!
