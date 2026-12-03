// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

impl Exit {
    /// An exit as a backend decodes it: general registers numbered 0 to 15, and port I/O of 1, 2,
    /// or 4 bytes.
    pub open spec fn wf(self) -> bool {
        match self {
            Exit::CrAccess { op, .. } => match op {
                CrOp::Write { gpr } => gpr < 16,
                CrOp::Read { gpr } => gpr < 16,
                _ => true,
            },
            Exit::PortIo { size, .. } => size == 1 || size == 2 || size == 4,
            _ => true,
        }
    }
}

impl ExitInfo {
    /// A well-formed exit, of an instruction of at most 15 bytes.
    pub open spec fn wf(self) -> bool {
        self.exit.wf() && self.insn_len <= 15
    }
}

} // verus!
