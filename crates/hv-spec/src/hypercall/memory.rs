// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Memory hypercalls (§4.5, §4.8), one frame at a time, as the reps of rep calls: deposit and
//! withdraw a frame.
use vstd::prelude::*;

use super::spec::*;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// The frame to deposit is root-owned RAM: not shared, reserved, or hv's, and no run page.
pub open spec fn deposit_valid(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && s.frames[f] is Root && !s.in_run_page(f)
}

/// Depositing frame `f` into hv's pool (§4.5). Before hv uses it, it removes the frame from the
/// root's address space and device domains, gives the root the next generation, flushes the root
/// on every CPU that runs it, and drains the IOTLBs. CPUs running a child flush the root when
/// they return to it.
pub open spec fn deposit(s: State, f: Frame) -> State {
    State {
        frames: s.frames.insert(f, FrameState::HvPool { user: None }),
        domains: Map::new(
            s.domains.dom(),
            |d: DomainId| Domain { map: drop_frame(s.domains[d].map, f), ..s.domains[d] },
        ),
        iotlb: s.iotlb.filter(|e: IotlbEntry| e.mapping.frame != f),
        ..s.shrunk(ROOT, drop_frame(s.aspace(ROOT), f))
    }
}

/// The frame to withdraw is a free pool frame. hv picks it: the root asks for frames back, and
/// the call's outputs say which ones it got.
pub open spec fn withdraw_valid(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && s.frames[f] == (FrameState::HvPool { user: None })
}

/// Withdrawing free pool frame `f` returns it to the root: its address space and its identity
/// domain translate it again. Adding a translation needs no invalidation.
pub open spec fn withdraw(s: State, f: Frame) -> State {
    let root = s.partitions[ROOT];
    let domain = s.domains[ROOT_DOMAIN];
    State {
        frames: s.frames.insert(f, FrameState::Root),
        partitions: s.partitions.insert(
            ROOT,
            Partition {
                aspace: root.aspace.insert(f, Mapping { frame: f, perms: Perms::all() }),
                ..root
            },
        ),
        domains: s.domains.insert(
            ROOT_DOMAIN,
            Domain {
                map: domain.map.insert(f, Mapping { frame: f, perms: Perms::dma() }),
                ..domain
            },
        ),
        ..s
    }
}

} // verus!
