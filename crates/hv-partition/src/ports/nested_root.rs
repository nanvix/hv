// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whose nested tables a VP runs on (T1, T4). CreateVp reads the root of a child's tables under the
//! partition table's lock, and the child's VPs enter without it. So the address travels with a
//! token that says whose it is, from the table to each entry, and DeleteVp gives the token back to
//! the table.

use core::marker::PhantomData;

use hv_mm::frames::Frames;
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::AddressSpace;

verus! {

/// VP `vp` runs on its child's nested tables (VMX: its EPT; SVM: its NPT), whose root is at physical
/// address `root`. Only `CurrentRoot::keep` makes one, for the VP that CreateVp makes, since the
/// fields are private. The VP's record keeps it, and each entry of the VP shows it (hv-vp's
/// `child::Host::refresh`), until DeleteVp gives it back (`Vps::delete`), as a CreateVp that fails
/// does at once (`Vps::create`). So only a VP that the child has can enter. It stays true all that
/// time: an address space keeps its root table, and a child that has VPs isn't deleted
/// (`Vps::close`).
pub tracked struct NestedRoot {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost vp: VpRef,
    #[allow(dead_code)]
    ghost root: u64,
}

impl NestedRoot {
    /// The VP that runs on them.
    pub closed spec fn vp(self) -> VpRef {
        self.vp
    }

    /// The child whose tables they are.
    pub open spec fn partition(self) -> nat {
        self.vp().partition
    }

    /// The physical address of their root table.
    pub closed spec fn root(self) -> u64 {
        self.root
    }
}

/// The same (`NestedRoot`), as the child's address space has it now: it borrows the space, so the
/// child can't go or change in between, and an old root doesn't compile. CreateVp hands it to the VP
/// that it makes (`Vps::create`).
pub tracked struct CurrentRoot<'a> {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tracked root: NestedRoot,
    #[allow(dead_code)]
    ghost space: PhantomData<&'a ()>,
}

impl<'a> CurrentRoot<'a> {
    /// The VP that is to run on them.
    pub closed spec fn vp(self) -> VpRef {
        self.root.vp()
    }

    /// The physical address of their root table.
    pub closed spec fn root(self) -> u64 {
        self.root.root()
    }

    /// What the new VP's record keeps of it.
    pub proof fn keep(tracked self) -> (tracked root: NestedRoot)
        ensures
            root.vp() == self.vp(),
            root.root() == self.root(),
    {
        self.root
    }

    /// The physical address of the root table of `space`, and the token for VP `i` of child `p` that
    /// says that it's `p`'s: `frames` has the table's frame as `p`'s metadata. That `space` is the
    /// child's own, the one that the partition table keeps, is up to the caller (`create_vp`), and so
    /// is that it takes just one token for each VP that it makes.
    // Only ghost code reads `frames`, `p`, and `i`, and plain builds erase ghost code.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn of<A: AddressSpace>(space: &'a A, frames: &Frames, p: u16, i: u32) -> (r: (
        u64,
        Tracked<Self>,
    ))
        requires
            space.wf(),
            frames@.contains_key(space.root_table()),
            frames@[space.root_table()] == (FrameState::HvPool { user: Some(p as nat) }),
        ensures
            r.0 as nat == space.root_table() * 4096,
            r.0 < space.max_phys(),
            r.1@.vp() == (VpRef { partition: p as nat, index: i as nat }),
            r.1@.root() == r.0,
    {
        let root = space.root();
        let tracked token = NestedRoot { vp: VpRef { partition: p as nat, index: i as nat }, root };
        (root, Tracked(CurrentRoot { root: token, space: PhantomData }))
    }
}

} // verus!
