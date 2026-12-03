// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's port to the children's VPs (hv-partition's `Vps`), over the directory
//! that DispatchVp reads without the table's lock (`directory`).
//!
//! The port keeps, under the table's lock, each partition slot's phase, TSC offset, and MSR
//! policy, which it also publishes in the directory for DispatchVp, and each VP's frames and run
//! page. A VP's record, in pool frames that CreateVp takes from its partition's deposits, holds its
//! control block, the registers that hv switches beside it, its XSAVE area, and its CPUID table.
//! The port owns a VP's record while the VP's partition is in setup, and while a call holds the
//! VP: FinalizePartition parks every record in its slot, where DispatchVp takes it.
//!
//! The VPs' view is the lock holder's (hv-partition's `ports::vps`): the port refreshes a VP's
//! registers, activity, and pending events when it holds the VP.

use alloc::vec::Vec;
use vstd::pervasive::unreached;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_write};

use hv_abi_verus::diag::VpStats;
use hv_abi_verus::event::translate_result;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_partition::ports::NoMemory;
use hv_partition::ports::vps::{CpuidEntry, Running, Vps};
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::supported_cpuid;
use hv_spec::prim::Frame;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::CpuidKey;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use crate::directory::slot::{Claim, Observed};
use crate::directory::{self, Directory, MAX_VPS, Records};
use crate::record::{CpuidTable, Record, XsaveArea};

pub mod blocks;
pub mod policy;
pub mod regs;
pub mod xsave;

pub use blocks::Blocks;

verus! {

/// The pool frames of a VP's records: the record, its control block's region, its XSAVE area, and
/// its CPUID table.
pub const VP_FRAMES: u64 = 4;

/// A VP that exists: the pool frames of its records, by page number (`VP_FRAMES`' order), its run
/// page, the XSAVE components that its CPUID table enables, and the claim on its record while the
/// port owns it, as it does in setup.
struct Entry<B, M: Records<Record<B>>> {
    frames: [u64; 4],
    run_page: [u64; 2],
    features: u64,
    claim: Option<Claim<Record<B>, M>>,
}

/// The port.
pub struct Children<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> {
    directory: &'static Directory<Record<B>, M>,
    /// Each partition slot's phase, TSC offset, MSR policy (a set of `policy::HANDLEABLE` bits, if
    /// its VMM set one), and number of VPs.
    phases: Vec<directory::Phase>,
    offsets: Vec<u64>,
    policies: Vec<Option<u64>>,
    counts: Vec<u32>,
    /// The VPs, by their slot's key.
    entries: Vec<Option<Entry<B, M>>>,
    /// The VP that the lock holder holds, and its claim.
    held: Option<(u16, u32, Claim<Record<B>, M>)>,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    vps: Ghost<Map<nat, Map<nat, Vp>>>,
    #[allow(dead_code)]
    metadata: Ghost<Map<nat, Set<Frame>>>,
    #[allow(dead_code)]
    msrs: Ghost<Map<nat, Option<Set<nat>>>>,
}

/// Stops hv on this CPU for good: the directory contradicts the port.
#[verifier::exec_allows_no_decreases_clause]
#[allow(clippy::empty_loop, reason = "verified code has no spin-loop hint, and the CPU stops here")]
fn stop()
    ensures
        false,
{
    loop {
    }
}

/// The slot key of VP `i` of partition `p`.
fn key(p: u16, i: u32) -> (k: usize)
    requires
        i < MAX_VPS,
    ensures
        k == p * MAX_VPS + i,
{
    p as usize * MAX_VPS as usize + i as usize
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The port over `directory`, whose partitions and VPs are none, for the partition slots below
    /// `capacity`.
    #[verifier::external_body]
    pub fn new(directory: &'static Directory<Record<B>, M>, capacity: u16) -> (c: Self)
        requires
            directory.wf(),
            capacity <= directory.len(),
        ensures
            c.wf(),
            c.held() is None,
            c.cpus() == directory.cpus(),
            forall|p: nat| #[trigger] c.phase(p) is None,
            forall|p: nat| #[trigger] c.vps(p).is_empty(),
            forall|p: nat| #[trigger] c.metadata(p).is_empty(),
    {
        let n = capacity as usize;
        let mut phases = Vec::with_capacity(n);
        let mut offsets = Vec::with_capacity(n);
        let mut policies = Vec::with_capacity(n);
        let mut counts = Vec::with_capacity(n);
        let mut p: usize = 0;
        while p < n {
            phases.push(directory::Phase::None);
            offsets.push(0);
            policies.push(None);
            counts.push(0);
            p += 1;
        }
        let keys = n * MAX_VPS as usize;
        let mut entries = Vec::with_capacity(keys);
        let mut k: usize = 0;
        while k < keys {
            entries.push(None);
            k += 1;
        }
        Children {
            directory,
            phases,
            offsets,
            policies,
            counts,
            entries,
            held: None,
            vps: Ghost(Map::empty()),
            metadata: Ghost(Map::empty()),
            msrs: Ghost(Map::empty()),
        }
    }

    /// The XSAVE components that the CPUID table of VP `i` of partition `p`, which exists, enables.
    #[verifier::external_body]
    fn features(&self, p: u16, i: u32) -> u64 {
        match &self.entries[key(p, i)] {
            Some(entry) => entry.features,
            None => {
                stop();
                unreached()
            },
        }
    }

    /// Whether the lock holder holds VP `i` of partition `p`.
    #[verifier::external_body]
    fn holds(&self, p: u16, i: u32) -> bool {
        matches!(&self.held, Some((q, j, _)) if *q == p && *j == i)
    }

    /// The record of VP `i` of partition `p`, which the port owns.
    #[verifier::external_body]
    fn record(&self, p: u16, i: u32) -> &Record<B> {
        let claim = if self.holds(p, i) {
            self.held.as_ref().map(|(_, _, claim)| claim)
        } else {
            self.entries[key(p, i)].as_ref().and_then(|entry| entry.claim.as_ref())
        };
        match claim {
            Some(claim) => claim.get(),
            None => {
                stop();
                unreached()
            },
        }
    }

    /// The record of VP `i` of partition `p`, which the port owns, to change it.
    #[verifier::external_body]
    fn record_mut(&mut self, p: u16, i: u32) -> &mut Record<B> {
        let claim = if self.holds(p, i) {
            self.held.as_mut().map(|(_, _, claim)| claim)
        } else {
            self.entries[key(p, i)].as_mut().and_then(|entry| entry.claim.as_mut())
        };
        match claim {
            Some(claim) => claim.get_mut(),
            None => {
                stop();
                unreached()
            },
        }
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Vps for Children<
    B,
    M,
> {
    closed spec fn phase(&self, p: nat) -> Option<hv_spec::state::Phase> {
        if p < self.phases.len() {
            match self.phases[p as int] {
                directory::Phase::Setup => Some(hv_spec::state::Phase::Setup),
                directory::Phase::Finalized => Some(hv_spec::state::Phase::Finalized),
                directory::Phase::None => None,
            }
        } else {
            None
        }
    }

    closed spec fn vps(&self, p: nat) -> Map<nat, Vp> {
        if self.vps@.contains_key(p) {
            self.vps@[p]
        } else {
            Map::empty()
        }
    }

    closed spec fn metadata(&self, p: nat) -> Set<Frame> {
        if self.metadata@.contains_key(p) {
            self.metadata@[p]
        } else {
            Set::empty()
        }
    }

    closed spec fn held(&self) -> Option<VpRef> {
        match self.held {
            Some((p, i, _)) => Some(VpRef { partition: p as nat, index: i as nat }),
            None => None,
        }
    }

    closed spec fn cpus(&self) -> nat {
        self.directory.cpus()
    }

    closed spec fn tsc_offset(&self, p: nat) -> u64 {
        if p < self.offsets.len() {
            self.offsets[p as int]
        } else {
            0
        }
    }

    closed spec fn msrs(&self, p: nat) -> Option<Set<nat>> {
        if self.msrs@.contains_key(p) {
            self.msrs@[p]
        } else {
            None
        }
    }

    open spec fn handleable() -> Set<nat> {
        handleable_msrs()
    }

    open spec fn cpuid_allowed(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
        hv_spec::hypercall::vp::cpuid_allowed(key, result)
    }

    open spec fn supported(query: (nat, nat)) -> (nat, nat, nat, nat) {
        supported_cpuid(query)
    }

    open spec fn known(n: nat) -> bool {
        known_register(n)
    }

    open spec fn reset_value(n: nat) -> int {
        abi::reset_value(n)
    }

    open spec fn value_valid(
        cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
        n: nat,
        value: int,
    ) -> bool {
        policy::value_valid(cpuid, n, value)
    }

    closed spec fn wf(&self) -> bool {
        &&& self.directory.wf()
        &&& self.phases.len() <= self.directory.len()
        &&& self.offsets.len() == self.phases.len()
        &&& self.policies.len() == self.phases.len()
        &&& self.counts.len() == self.phases.len()
        &&& self.entries.len() == self.phases.len() * MAX_VPS
    }

    proof fn lemma_abi() {
    }

    #[verifier::external_body]
    fn open(&mut self, p: u16) {
        let q = p as usize;
        self.phases.set(q, directory::Phase::Setup);
        self.offsets.set(q, 0);
        self.policies.set(q, None);
        self.directory.set_tsc_offset(p as u64, 0);
        self.directory.set_msrs(p as u64, policy::ALL);
        self.directory.set_phase(p as u64, directory::Phase::Setup);
    }

    #[verifier::external_body]
    fn finalize(&mut self, p: u16) {
        let mut i: u32 = 0;
        while i < MAX_VPS as u32 {
            let claim = self.entries[key(p, i)].as_mut().and_then(|entry| entry.claim.take());
            if let Some(claim) = claim {
                self.directory.slot(p as u64, i as u64).park(claim);
            }
            i += 1;
        }
        self.phases.set(p as usize, directory::Phase::Finalized);
        self.directory.set_phase(p as u64, directory::Phase::Finalized);
    }

    #[verifier::external_body]
    fn close(&mut self, p: u16) {
        self.phases.set(p as usize, directory::Phase::None);
        self.policies.set(p as usize, None);
        self.directory.set_phase(p as u64, directory::Phase::None);
    }

    #[verifier::external_body]
    fn is_empty(&self, p: u16) -> (empty: bool) {
        (p as usize) >= self.counts.len() || self.counts[p as usize] == 0
    }

    #[verifier::external_body]
    fn exists(&self, p: u16, i: u32) -> (exists: bool) {
        (p as usize) < self.phases.len() && i < MAX_VPS as u32 && self.entries[key(p, i)].is_some()
    }

    #[verifier::external_body]
    fn vp_count(&self, p: u16) -> u32 {
        if (p as usize) < self.counts.len() {
            self.counts[p as usize]
        } else {
            0
        }
    }

    #[verifier::external_body]
    fn vp_frames(&self, p: u16) -> u64 {
        self.vp_count(p) as u64 * VP_FRAMES
    }

    #[verifier::external_body]
    fn stats(&self, p: u16, i: u32) -> VpStats {
        let s = self.directory.slot(p as u64, i as u64).stats();
        VpStats {
            dispatches: s.dispatches,
            vmm_exits: s.vmm_exits,
            interrupted: s.interrupted,
            hv_exits: s.hv_exits,
        }
    }

    #[verifier::external_body]
    fn in_run_page(&self, frame: u64) -> (r: bool) {
        let mut k: usize = 0;
        while k < self.entries.len() {
            let found = self.entries[k].as_ref().is_some_and(
                |entry| entry.run_page.contains(&frame),
            );
            if found {
                return true;
            }
            k += 1;
        }
        false
    }

    #[verifier::external_body]
    fn create(&mut self, frames: &mut Frames, p: u16, i: u32, ept: u64, run_page: [u64; 2]) -> (r:
        Result<(), NoMemory>) {
        let mut taken = [0u64;4];
        let mut k: usize = 0;
        while k < 4 {
            match frames.take(p) {
                Ok(f) => taken[k] = f,
                Err(_) => {
                    while k > 0 {
                        k -= 1;
                        let _ = frames.release(taken[k], p);
                    }
                    return Err(NoMemory);
                },
            }
            k += 1;
        }
        let pa = [taken[0] << 12, taken[1] << 12, taken[2] << 12, taken[3] << 12];
        // SAFETY: the frames were just taken from the pool for these records, one each.
        let xsave_perm = unsafe { M::take::<XsaveArea>(pa[2]) };
        // SAFETY: as above.
        let cpuid_perm = unsafe { M::take::<CpuidTable>(pa[3]) };
        // SAFETY: as above, for the control block's region.
        let record = unsafe {
            regs::build::<B, M>(pa[1], ept, run_page, pa[2], xsave_perm, pa[3], cpuid_perm)
        };
        // SAFETY: as above, for the record.
        let Tracked(mut perm): Tracked<PointsTo<Record<B>>> = unsafe { M::take::<Record<B>>(pa[0])
        };
        ptr_mut_write(M::exec_page::<Record<B>>(pa[0]), Tracked(&mut perm), record);
        match self.directory.slot(p as u64, i as u64).create(pa[0], Tracked(perm)) {
            Ok(claim) => {
                self.entries.set(
                    key(p, i),
                    Some(
                        Entry {
                            frames: taken,
                            run_page,
                            features: xsave::RESET_FEATURES,
                            claim: Some(claim),
                        },
                    ),
                );
                let count = self.counts[p as usize];
                self.counts.set(p as usize, count + 1);
                Ok(())
            },
            Err(_) => {
                let mut k: usize = 4;
                while k > 0 {
                    k -= 1;
                    let _ = frames.release(taken[k], p);
                }
                Err(NoMemory)
            },
        }
    }

    #[verifier::external_body]
    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32, me: u32) -> (r: Result<(), Running>) {
        let slot = self.directory.slot(p as u64, i as u64);
        let k = key(p, i);
        let owned = self.entries[k].as_mut().and_then(|entry| entry.claim.take());
        let claim = match owned {
            Some(claim) => claim,
            None => match slot.hold(me as u64) {
                Ok(claim) => claim,
                Err(Observed::Running { cpu }) => return Err(Running { cpu: cpu as u32 }),
                Err(_) => {
                    stop();
                    unreached()
                },
            },
        };
        let _ = slot.discard(claim);
        if let Some(entry) = self.entries[k].take() {
            let mut f: usize = 0;
            while f < 4 {
                let _ = frames.release(entry.frames[f], p);
                f += 1;
            }
        }
        let count = self.counts[p as usize];
        self.counts.set(p as usize, count - 1);
        Ok(())
    }

    #[verifier::external_body]
    fn hold(&mut self, p: u16, i: u32, me: u32) -> (r: Result<(), Running>) {
        match self.directory.slot(p as u64, i as u64).hold(me as u64) {
            Ok(claim) => {
                self.held = Some((p, i, claim));
                Ok(())
            },
            Err(Observed::Running { cpu }) => Err(Running { cpu: cpu as u32 }),
            Err(_) => {
                stop();
                unreached()
            },
        }
    }

    #[verifier::external_body]
    fn release(&mut self) {
        if let Some((p, i, claim)) = self.held.take() {
            self.directory.slot(p as u64, i as u64).park(claim);
        }
    }

    #[verifier::external_body]
    fn copy_registers(&self, p: u16, i: u32, page: &mut Page) {
        if let Some(entry) = &self.entries[key(p, i)] {
            M::read_root(entry.run_page[1], page);
        }
    }

    #[verifier::external_body]
    fn get(&self, p: u16, i: u32, n: u32) -> (value: u128) {
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        regs::get::<B, M>(self.record(p, i), self.features(p, i), n, vp)
    }

    #[verifier::external_body]
    fn tsc(&self) -> u64 {
        M::tsc()
    }

    #[verifier::external_body]
    fn translate(&self, p: u16, i: u32, gva_page: u64, flags: u64) -> (u32, u64) {
        let _ = (p, i, gva_page, flags);
        (translate_result::GPA_UNMAPPED.0, 0)
    }

    #[verifier::external_body]
    fn set_tsc_offset(&mut self, p: u16, offset: u64) {
        self.offsets.set(p as usize, offset);
        self.directory.set_tsc_offset(p as u64, offset);
    }

    #[verifier::external_body]
    fn check(&self, p: u16, i: u32, n: u32, value: u128) -> (ok: bool) {
        let cpuid = Ghost(self.vps(p as nat)[i as nat].cpuid);
        policy::check::<B, M>(self.features(p, i), n, value, cpuid)
    }

    #[verifier::external_body]
    fn set(&mut self, p: u16, i: u32, n: u32, value: u128) {
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        let features = self.features(p, i);
        regs::set::<B, M>(self.record_mut(p, i), features, n, value, vp);
    }

    #[verifier::external_body]
    fn activate(&mut self, p: u16, i: u32) {
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        let features = self.features(p, i);
        regs::activate::<B, M>(self.record_mut(p, i), features, vp);
    }

    #[verifier::external_body]
    fn assert(&mut self, p: u16, i: u32, vector: u32) {
        let slot = self.directory.slot(p as u64, i as u64);
        if vector == 2 {
            slot.assert_nmi();
        } else {
            slot.assert_interrupt(vector as u8);
        }
    }

    #[verifier::external_body]
    fn handles(&self, first: u32, last: u32) -> (r: bool) {
        policy::handles(first, last)
    }

    #[verifier::external_body]
    fn set_msr_policy(&mut self, p: u16, ranges: &[(u32, u32)]) {
        let bits = policy::bits(ranges);
        self.policies.set(p as usize, Some(bits));
        self.directory.set_msrs(p as u64, bits);
    }

    #[verifier::external_body]
    fn allowed(&self, entry: CpuidEntry) -> (r: bool) {
        policy::allowed(entry)
    }

    #[verifier::external_body]
    fn supported_cpuid(&self, leaf: u32, subleaf: u32) -> (r: [u32; 4]) {
        policy::supported::<B, M>(leaf, subleaf)
    }

    #[verifier::external_body]
    fn set_cpuid(&mut self, frames: &mut Frames, p: u16, i: u32, entries: &[CpuidEntry]) -> (r:
        Result<(), NoMemory>) {
        let _ = frames;
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        let features = self.features(p, i);
        match xsave::set_cpuid::<B, M>(self.record_mut(p, i), features, entries, vp) {
            Some(after) => {
                if let Some(entry) = self.entries[key(p, i)].as_mut() {
                    entry.features = after;
                }
                Ok(())
            },
            None => Err(NoMemory),
        }
    }

    #[verifier::external_body]
    fn state_size(&self, p: u16, i: u32) -> (n: u64) {
        xsave::size::<B, M>(self.features(p, i), Ghost(self.vps(p as nat)[i as nat]))
    }

    #[verifier::external_body]
    fn read_root(&self, frames: &Frames, page: u64, out: &mut Page) {
        let _ = frames;
        M::read_root(page, out);
    }

    #[verifier::external_body]
    fn write_state(&self, frames: &Frames, p: u16, i: u32, dirty: &[(u32, u128)], page: u64) -> (r:
        Ghost<Seq<u8>>) {
        let _ = frames;
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        // SAFETY: the partition table checked that `page` is the root's RAM.
        unsafe { xsave::write::<B, M>(self.record(p, i), self.features(p, i), dirty, page, vp) }
    }

    #[verifier::external_body]
    fn takes_state(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        xsave::takes(self.features(p, i), state, Ghost(self.vps(p as nat)[i as nat]))
    }

    #[verifier::external_body]
    fn state_valid(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        xsave::valid(self.features(p, i), state, Ghost(self.vps(p as nat)[i as nat]))
    }

    #[verifier::external_body]
    fn set_state(&mut self, p: u16, i: u32, state: &Page) {
        let vp = Ghost(self.vps(p as nat)[i as nat]);
        let features = self.features(p, i);
        xsave::set_state::<B, M>(self.record_mut(p, i), features, state, vp);
    }
}

} // verus!
