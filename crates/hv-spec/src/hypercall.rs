// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Hypercalls (§4.8): the root's calls, each a transition of the abstract state.

#[cfg(verus_keep_ghost)]
pub mod partition;
