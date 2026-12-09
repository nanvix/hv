// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::super::spec::key;
use super::{Directory, Records, Sample};
use crate::directory::protocol::Status;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(crate) open spec fn from_slot<R, M: Records<R>>(
    s: Sample<R, M>,
    run: InstanceId,
    k: nat,
    apic: InstanceId,
    cpus: nat,
) -> bool {
    &&& s.word.instance_id() == run && s.word.key() == k
    &&& s.word.value().status matches Status::Running { cpu } ==> cpu < cpus
    &&& (s.apic is Some) == (s.word.value().status is Running)
    &&& s.apic matches Some(h) ==> h.instance_id() == apic
}

impl<R, M: Records<R>> Sample<R, M> {
    pub(crate) open spec fn target(self) -> Option<nat> {
        match self.word.value().status {
            Status::Running { cpu } if self.apic matches Some(h) && h.value() is Some => Some(cpu),
            _ => None,
        }
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    pub(crate) open spec fn rearm_samples(&self, p: u64, seen: Seq<Sample<R, M>>) -> bool {
        forall|i: int|
            0 <= i < seen.len() ==> from_slot(
                #[trigger] seen[i],
                self.run_id(p as nat, i as nat),
                key(p as nat, i as nat),
                self.history_id(p as nat, i as nat),
                self.cpus(),
            )
    }
}

pub open spec fn marked(words: Seq<u64>, c: nat) -> bool {
    c / 64 < words.len() && (words[(c / 64) as int] >> ((c % 64) as u64)) & 1 == 1
}

pub(crate) open spec fn observed<R, M: Records<R>>(seen: Seq<Sample<R, M>>, c: nat) -> bool {
    exists|i: int| 0 <= i < seen.len() && #[trigger] seen[i].target() == Some(c)
}

pub(crate) open spec fn exact<R, M: Records<R>>(words: Seq<u64>, seen: Seq<Sample<R, M>>) -> bool {
    forall|c: nat| #[trigger] marked(words, c) <==> observed(seen, c)
}

} // verus!
