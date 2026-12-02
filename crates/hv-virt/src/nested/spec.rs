// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::{Frame, Mapping, Perms};

use super::*;

verus! {

impl View for Rights {
    type V = Perms;

    open spec fn view(&self) -> Perms {
        Perms { read: self.read, write: self.write, execute: self.execute }
    }
}

/// The hv-spec translation of a page that a leaf with `attrs` maps to host frame `frame`.
pub open spec fn mapping<N: NestedPaging>(frame: Frame, attrs: N::Attrs) -> Mapping {
    Mapping { frame, perms: N::rights(attrs)@ }
}

} // verus!
