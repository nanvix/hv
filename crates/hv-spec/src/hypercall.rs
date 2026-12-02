// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Hypercalls (§4.8): the root's calls, each a transition of the abstract state.
#[cfg(verus_only)]
use crate::prim::*;
#[cfg(verus_only)]
use crate::state::*;

#[cfg(verus_keep_ghost)]
pub mod memory;
#[cfg(verus_keep_ghost)]
pub mod partition;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(verus_keep_ghost)]
pub mod vp;
