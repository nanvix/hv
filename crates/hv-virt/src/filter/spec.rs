// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use crate::block::ControlBlock;

verus! {

/// Which MSR accesses and which byte ports exit.
pub struct Filter {
    /// By MSR, and whether the access is a write.
    pub msr: spec_fn(u32, bool) -> bool,
    pub port: spec_fn(u16) -> bool,
}

impl Filter {
    /// Port I/O of `size` bytes (1, 2, or 4) at `port` exits: one of its byte ports does, or it
    /// wraps past port FFFFh.
    pub open spec fn port_io_exits(self, port: u16, size: u8) -> bool {
        ||| port as int + size as int > 0x1_0000
        ||| (self.port)(port)
        ||| size >= 2 && (self.port)((port + 1) as u16)
        ||| size >= 4 && (self.port)((port + 2) as u16)
        ||| size >= 4 && (self.port)((port + 3) as u16)
    }

    /// The guest reaches MSR `msr` without an exit, by a read or a write.
    pub open spec fn reaches(self, msr: u32) -> bool {
        !(self.msr)(msr, false) || !(self.msr)(msr, true)
    }
}

/// The filter that backend `B` builds from a policy whose view is `policy`: the policy's MSR
/// accesses where `B` can express them, every access to the other MSRs, and the policy's ports.
pub open spec fn built<B: ControlBlock>(policy: Filter) -> Filter {
    Filter {
        msr: |msr: u32, write: bool| !B::msr_covered(msr) || (policy.msr)(msr, write),
        port: policy.port,
    }
}

} // verus!
