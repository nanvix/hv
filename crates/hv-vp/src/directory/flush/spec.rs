// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why a flush's wait for each target ended (`Directory::flush`).

use super::super::spec::key;
use super::super::{MAX_VPS, Records};
use super::{Directory, Ended, Wait};
use crate::directory::protocol::Status;
use vstd::prelude::*;

verus! {

/// Whether `words` name VP `t`, as a flush's targets do: bit `t % 64` of word `t / 64`.
pub open spec fn named(words: Seq<u64>, t: nat) -> bool {
    words[(t / 64) as int] & (1u64 << ((t % 64) as u64)) != 0
}

/// Whether a flush by VP `caller` with targets `words` kicks the CPU of VP `t`, if another CPU
/// runs it: `words` name it, and it isn't the caller.
pub open spec fn kicked(words: Seq<u64>, caller: nat, t: nat) -> bool {
    t < MAX_VPS && t != caller && named(words, t)
}

impl<R, M: Records<R>> Wait<R, M> {
    /// The wait of a flush on CPU `cpu` for VP `t` ended as `why` says, as its last reads saw the
    /// target's slot word and bits:
    /// - `Unrun`: no CPU but `cpu` ran the target;
    /// - `Left`: the target no longer ran on the CPU that the flush kicked;
    /// - `Taken`: it still ran there, and its stale mark was clear;
    /// - `Flushing`: it still ran there, with its mark set, and its own flush was in progress.
    pub open spec fn ended(self, cpu: nat, t: nat) -> bool {
        let status = self.word.value().status;
        let bit = 1u64 << ((t % 64) as u64);
        match self.why {
            Ended::Unrun => !(status is Running) || status == (Status::Running { cpu }),
            Ended::Left { cpu: c } => c != cpu && status != (Status::Running { cpu: c }),
            Ended::Taken { cpu: c, stale } => {
                &&& c != cpu
                &&& status == (Status::Running { cpu: c })
                &&& stale & bit == 0
            },
            Ended::Flushing { cpu: c, stale, flushing } => {
                &&& c != cpu
                &&& status == (Status::Running { cpu: c })
                &&& stale & bit != 0
                &&& flushing & bit != 0
            },
        }
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    /// A flush on CPU `cpu` waited for VP `t` of partition `p` as `w` says: `w`'s word is the
    /// target slot's, and the wait ended as `w.why` says (`Wait::ended`).
    pub open spec fn waited(&self, p: nat, t: nat, cpu: nat, w: Wait<R, M>) -> bool {
        &&& w.word.instance_id() == self.run_id(p, t)
        &&& w.word.key() == key(p, t)
        &&& w.ended(cpu, t)
    }
}

} // verus!
