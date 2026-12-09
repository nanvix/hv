// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::vp::WakeSet;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::ipi::{addresses, receivers};
use hv_hwspec::msr::apic_mode;
use hv_spec::prim::VpRef;
use vstd::prelude::*;

use super::{Directory, Records, Scan, Trace};
use crate::apic::Activity;
use crate::apic::history::LocalHistory;
use crate::apic::send::spec::{decoded, observed, pends};
use crate::apic::send::{Entries, Pend, Sender};

verus! {

/// Bit `i % 8` of byte `i / 8` names VP `i` in the run page.
pub open spec fn bits(wake: WakeSet) -> Seq<bool> {
    Seq::new(256, |i: int| (wake.0@[i / 8] >> ((i % 8) as u64)) & 1 == 1)
}

pub open spec fn reported(wake: Option<WakeSet>) -> Seq<bool> {
    match wake {
        Some(w) => bits(w),
        None => Seq::new(256, |_i: int| false),
    }
}

pub open spec fn on_bus(e: LocalHistory::history) -> bool {
    e.value() matches Some(v) && (apic_mode(v.base) is XApic || apic_mode(v.base) is X2Apic)
}

pub open spec fn apics(entries: Seq<LocalHistory::history>) -> Seq<Apic> {
    Seq::new(entries.len(), |i: int| entries[i].value()->Some_0.apic)
}

pub open spec fn wakes(e: Entries, from: Sender, p: Pend) -> bool {
    observed(e.0.value(), from, p, Some(Activity::Halted)) || observed(
        e.0.value(),
        from,
        p,
        Some(Activity::WaitForSipi),
    )
}

pub open spec fn receipt(e: Entries, vp: VpRef, from: Sender, p: Pend) -> bool {
    &&& e.1.instance_id() == e.0.instance_id()
    &&& e.1.key() == e.0.key() + 1
    &&& if observed(e.0.value(), from, p, None) {
        e.1.value() == e.0.value()
    } else {
        &&& e.0.value() is Some && e.1.value() is Some
        &&& pends(e.0.value()->Some_0, e.1.value()->Some_0, vp, from.source(), p)
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Every sample is from this partition's slot. The hardware destination and arbitration
    /// rules apply to those samples, with absent and off-bus slots excluded.
    pub open spec fn scanned(&self, p: u64, s: u8, icr: u64, x2: bool, a: Scan) -> bool {
        &&& a.slots.len() == 256 && a.targets.len() == 256
        &&& forall|t: int|
            0 <= t < 256 ==> #[trigger] a.slots[t].instance_id() == self.history_id(
                p as nat,
                t as nat,
            )
        &&& if on_bus(a.slots[s as int]) {
            &&& forall|t: int|
                0 <= t < 256 ==> if on_bus(a.slots[t]) {
                    addresses(apics(a.slots), s as int, icr, x2, t, #[trigger] a.addressed[t])
                } else {
                    !a.addressed[t]
                }
            &&& receivers(icr, x2, true, a.addressed, a.targets)
        } else {
            a.targets == Seq::new(256, |_i: int| false)
        }
    }

    /// One pair of history entries per selected slot already visited, including drops. Only
    /// activity observed under the delivery lock contributes to the wake set.
    pub open spec fn deliveries(
        &self,
        p: u64,
        from: Sender,
        pend: Pend,
        targets: Seq<bool>,
        receipts: Map<int, Entries>,
        end: int,
        wake: Seq<bool>,
    ) -> bool {
        &&& wake.len() == 256
        &&& forall|t: int| #[trigger] receipts.dom().contains(t) <==> 0 <= t < end && targets[t]
        &&& forall|t: int| #[trigger]
            receipts.dom().contains(t) ==> receipts[t].0.instance_id() == self.history_id(
                p as nat,
                t as nat,
            ) && receipt(receipts[t], VpRef { partition: p as nat, index: t as nat }, from, pend)
        &&& forall|t: int|
            0 <= t < 256 ==> #[trigger] wake[t] == (receipts.dom().contains(t) && wakes(
                receipts[t],
                from,
                pend,
            ))
    }

    pub open spec fn sent(
        &self,
        p: u64,
        s: u8,
        icr: u64,
        x2: bool,
        wake: Seq<bool>,
        log: Trace,
    ) -> bool {
        let from = Sender::Ipi(Ghost(VpRef { partition: p as nat, index: s as nat }));
        &&& wake.len() == 256
        &&& match decoded(icr, x2) {
            None => log.scan is None && log.receipts == Map::<int, Entries>::empty() && wake
                == Seq::new(256, |_i: int| false),
            Some(pend) => log.scan matches Some(a) && {
                &&& self.scanned(p, s, icr, x2, a)
                &&& self.deliveries(p, from, pend, a.targets, log.receipts, 256, wake)
            },
        }
    }
}

} // verus!
