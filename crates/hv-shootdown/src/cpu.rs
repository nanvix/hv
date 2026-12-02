// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each CPU's side of the protocol: the word that it publishes, which unmaps read.

use vstd::atomic_ghost::AtomicU64;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use crate::protocol::ShootdownProtocol;
#[cfg(verus_keep_ghost)]
use crate::words;

verus! {

struct_with_invariants! {
    /// A CPU's published word: the partition that it dispatches, with the generation that it
    /// last flushed for it.
    pub struct Words {
        pub(crate) word: AtomicU64<_, ShootdownProtocol::word, _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        pub(crate) instance: Tracked<ShootdownProtocol::Instance>,
        #[allow(dead_code)]
        pub(crate) cpu: Ghost<nat>,
    }

    #[verifier::type_invariant]
    pub(crate) open spec fn wf(&self) -> bool {
        invariant on word with (instance, cpu) is (v: u64, g: ShootdownProtocol::word) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == cpu@
            &&& g.value() == words::word_of(v)
        }
    }
}

impl Words {
    /// A CPU's words before it first dispatches, which hold the token `word`.
    pub(crate) fn new(
        Tracked(word): Tracked<ShootdownProtocol::word>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Words)
        requires
            word.instance_id() == instance.id(),
            word.value() == words::word_of(0),
        ensures
            r.cpu() == word.key(),
            r.instance_id() == instance.id(),
    {
        let cpu = Ghost(word.key());
        let instance = Tracked(instance);
        Words { word: AtomicU64::new(Ghost((instance, cpu)), 0, Tracked(word)), instance, cpu }
    }

    /// The CPU whose words these are.
    pub open(crate) spec fn cpu(&self) -> nat {
        self.cpu@
    }

    pub open(crate) spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }
}

} // verus!
