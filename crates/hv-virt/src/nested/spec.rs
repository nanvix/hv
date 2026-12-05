// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::{Frame, Mapping, Perms};

use super::*;

verus! {

/// Rights `r` as hv-spec's permissions.
pub open spec fn perms(r: Rights) -> Perms {
    Perms { read: r.read, write: r.write, execute: r.execute }
}

/// The hv-spec translation of a page that a leaf of format `N` with `attrs` maps to host frame
/// `frame`.
pub open spec fn mapping<N: Nested>(frame: Frame, attrs: N::Attrs) -> Mapping {
    Mapping { frame, perms: perms(N::rights(attrs)) }
}

} // verus!
