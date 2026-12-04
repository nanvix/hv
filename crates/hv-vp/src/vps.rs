// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's port to the children's VPs (hv-partition's `Vps`), over the directory
//! that DispatchVp reads without the table's lock (`directory`).
//!
//! The port keeps, under the table's lock, each partition slot's phase, TSC offset, and MSR
//! policy, which it also publishes in the directory for DispatchVp, and each VP's slot, frames,
//! and run page. A VP's record, in pool frames that CreateVp takes from its partition's deposits,
//! holds its control block, the registers that hv switches beside it, its XSAVE area, and its
//! CPUID table. The port owns a VP's record while the VP's partition is in setup, and while a call
//! holds the VP: FinalizePartition parks every record in its slot, where DispatchVp takes it.
//!
//! The VPs' view is the lock holder's (hv-partition's `ports::vps`): the port refreshes a VP's
//! registers and activity from its record when it holds the VP. The proofs (`spec`, `proofs`)
//! keep each VP's view the one that its record gives while the port owns the record
//! (`regs::spec::agrees`), each partition's metadata the frames of its VPs, and every record that
//! the port parks one that any of hv's CPUs may load.

use alloc::vec::Vec;
use vstd::pervasive::unreached;
use vstd::prelude::*;

use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
use hv_spec::prim::Frame;
#[cfg(verus_only)]
use hv_spec::state::FrameState;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use crate::directory::slot::{Claim, ShutRecord, Slot};
#[cfg(verus_only)]
use crate::directory::spec::key as slot_key;
use crate::directory::{self, Directory, MAX_VPS, Records};
use crate::record::Record;
#[cfg(verus_only)]
use policy::spec::limits_ok;
#[cfg(verus_only)]
use spec::{distinct, with_frames};
#[cfg(verus_only)]
use xsave::spec::{features_ok, lemma_limits_features};

pub mod blocks;
pub mod page;
pub mod policy;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod regs;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod translate;
pub mod xsave;

pub use blocks::Blocks;
use policy::Limits;
use translate::Paging;

verus! {

/// The pool frames of a VP's records: the record, its control block's region, its XSAVE area, and
/// its CPUID table.
pub const VP_FRAMES: u64 = 4;

/// A VP that exists: its slot in the directory, the pool frames of its records, by page number
/// (`VP_FRAMES`' order), its run page, the limits that its CPUID table sets, and the claim on its
/// record while the port owns it: in setup, and while the lock holder holds the VP. A VP that a
/// triple fault shut down parks shut, and its entry keeps the slot's token for the parked record
/// (`shut`), which the next hold redeems. Its view may be `stale` if a dispatch, not the port,
/// parked the record: the port hasn't seen the run that shut the VP down.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, makes entries")]
struct Entry<B: 'static, M: Records<Record<B>> + 'static> {
    slot: &'static Slot<Record<B>, M>,
    frames: [u64; 4],
    run_page: [u64; 2],
    limits: Limits,
    claim: Option<Claim<Record<B>, M>>,
    shut: bool,
    stale: bool,
    token: Tracked<Option<ShutRecord<Record<B>, M>>>,
}

/// The port.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, reads the fields")]
pub struct Children<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> {
    directory: &'static Directory<Record<B>, M>,
    /// Each partition slot's phase and TSC offset.
    phases: Vec<directory::Phase>,
    offsets: Vec<u64>,
    /// The VPs, by their slot's key.
    entries: Vec<Option<Entry<B, M>>>,
    /// Each partition slot's VP high-water mark: its VPs' indices are below it.
    tops: Vec<u32>,
    /// The partition high-water mark: only the partition slots below it have VPs. With `tops`, it
    /// keeps the scans of every VP to the slots that VPs may hold.
    ptop: usize,
    /// The VP that the lock holder holds, whose entry holds the claim on its record.
    held: Option<(u16, u32)>,
    /// The paging features of hv's CPUs, with which TranslateGva walks.
    paging: Paging,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    vps: Ghost<Map<nat, Map<nat, Vp>>>,
    /// Each partition's metadata: its VPs' pool frames, and the VP that each belongs to.
    #[allow(dead_code)]
    owners: Ghost<Map<nat, Map<Frame, nat>>>,
    #[allow(dead_code)]
    msrs: Ghost<Map<nat, Option<Set<nat>>>>,
}

/// Stops hv on this CPU for good: the directory contradicts the port.
#[verifier::exec_allows_no_decreases_clause]
#[allow(clippy::empty_loop, reason = "verified code has no spin-loop hint, and the CPU stops here")]
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls it")]
fn stop()
    ensures
        false,
{
    loop {
    }
}

/// The slot key of VP `i` of partition `p`.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls it")]
fn key(p: u16, i: u32) -> (k: usize)
    requires
        i < MAX_VPS,
    ensures
        k == slot_key(p as nat, i as nat),
{
    p as usize * MAX_VPS as usize + i as usize
}

/// Gives frame `f`, which partition `p`'s pool holds, back to the free pool.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls its callers")]
fn release_one(frames: &mut Frames, p: u16, f: u64)
    requires
        old(frames).wf(),
        p < PARTITIONS,
        old(frames)@.contains_key(f as nat),
        old(frames)@[f as nat] == (FrameState::HvPool { user: Some(p as nat) }),
    ensures
        final(frames).wf(),
        final(frames).capacity() == old(frames).capacity(),
        final(frames)@ == old(frames)@.insert(f as nat, FrameState::HvPool { user: None }),
{
    let _ = frames.release(f, p);
}

/// Takes a free frame of the pool for partition `p`, whose physical address a slot word can hold,
/// or nothing, changing nothing. A frame that a slot word can't hold, which only frame 0 can be,
/// goes back on top of the pool's free frames, so takes then fail, as from an empty pool, until
/// the root deposits frames above it.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls its callers")]
fn take_one(frames: &mut Frames, p: u16) -> (r: Option<u64>)
    requires
        old(frames).wf(),
        p < PARTITIONS,
    ensures
        final(frames).wf(),
        final(frames).capacity() == old(frames).capacity(),
        match r {
            Some(f) => {
                &&& 0 < f < 0x100_0000_0000
                &&& old(frames)@.contains_key(f as nat)
                &&& old(frames)@[f as nat] == (FrameState::HvPool { user: None })
                &&& final(frames)@ == old(frames)@.insert(
                    f as nat,
                    FrameState::HvPool { user: Some(p as nat) },
                )
            },
            None => final(frames)@ == old(frames)@,
        },
{
    match frames.take(p) {
        Ok(f) => {
            if f == 0 || f >= 0x100_0000_0000 {
                release_one(frames, p, f);
                proof {
                    assert(frames@ =~= old(frames)@);
                }
                None
            } else {
                Some(f)
            }
        },
        Err(_) => None,
    }
}

/// Takes `VP_FRAMES` distinct free frames of the pool for partition `p`, whose physical addresses
/// a slot word can hold, or nothing, changing nothing.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls it")]
fn take_frames(frames: &mut Frames, p: u16) -> (r: Option<[u64; 4]>)
    requires
        old(frames).wf(),
        p < PARTITIONS,
    ensures
        final(frames).wf(),
        final(frames).capacity() == old(frames).capacity(),
        match r {
            Some(t) => {
                &&& distinct(t)
                &&& forall|j: int|
                    0 <= j < 4 ==> 0 < #[trigger] t[j] < 0x100_0000_0000 && old(
                        frames,
                    )@.contains_key(t[j] as nat) && old(frames)@[t[j] as nat] == (
                    FrameState::HvPool { user: None })
                &&& final(frames)@ == with_frames(
                    old(frames)@,
                    t,
                    FrameState::HvPool { user: Some(p as nat) },
                )
            },
            None => final(frames)@ == old(frames)@,
        },
{
    let ghost orig = frames@;
    let f0 = take_one(frames, p)?;
    let f1 = match take_one(frames, p) {
        Some(f) => f,
        None => {
            release_one(frames, p, f0);
            proof {
                assert(frames@ =~= orig);
            }
            return None;
        },
    };
    let f2 = match take_one(frames, p) {
        Some(f) => f,
        None => {
            release_one(frames, p, f1);
            release_one(frames, p, f0);
            proof {
                assert(frames@ =~= orig);
            }
            return None;
        },
    };
    let f3 = match take_one(frames, p) {
        Some(f) => f,
        None => {
            release_one(frames, p, f2);
            release_one(frames, p, f1);
            release_one(frames, p, f0);
            proof {
                assert(frames@ =~= orig);
            }
            return None;
        },
    };
    let mut t = [0u64;4];
    t[0] = f0;
    t[1] = f1;
    t[2] = f2;
    t[3] = f3;
    Some(t)
}

/// Gives frames `fs`, distinct, which partition `p`'s pool holds, back to the free pool.
#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls it")]
fn release_frames(frames: &mut Frames, p: u16, fs: [u64; 4])
    requires
        old(frames).wf(),
        p < PARTITIONS,
        distinct(fs),
        forall|j: int|
            0 <= j < 4 ==> old(frames)@.contains_key(#[trigger] fs[j] as nat) && old(
                frames,
            )@[fs[j] as nat] == (FrameState::HvPool { user: Some(p as nat) }),
    ensures
        final(frames).wf(),
        final(frames).capacity() == old(frames).capacity(),
        final(frames)@ == with_frames(old(frames)@, fs, FrameState::HvPool { user: None }),
{
    proof {
        assert(old(frames)@.contains_key(fs[0] as nat));
        assert(old(frames)@.contains_key(fs[1] as nat));
        assert(old(frames)@.contains_key(fs[2] as nat));
        assert(old(frames)@.contains_key(fs[3] as nat));
    }
    release_one(frames, p, fs[0]);
    release_one(frames, p, fs[1]);
    release_one(frames, p, fs[2]);
    release_one(frames, p, fs[3]);
}

#[allow(dead_code, reason = "the port's implementation, the top of this stack, calls them")]
impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The XSAVE components of VP `i` of partition `p`, which exists.
    fn features(&self, p: u16, i: u32) -> (f: u64)
        requires
            self.inv(),
            self.present(p as nat, i as nat),
        ensures
            f == self.entry(p as nat, i as nat).limits.features,
            features_ok(self.vps_of(p as nat)[i as nat].cpuid, f),
    {
        self.limits(p, i).features
    }

    /// The limits that the CPUID table of VP `i` of partition `p`, which exists, sets.
    fn limits(&self, p: u16, i: u32) -> (l: Limits)
        requires
            self.inv(),
            self.present(p as nat, i as nat),
        ensures
            l == self.entry(p as nat, i as nat).limits,
            limits_ok(self.vps_of(p as nat)[i as nat].cpuid, l),
            features_ok(self.vps_of(p as nat)[i as nat].cpuid, l.features),
    {
        proof {
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
            assert(self.part_wf(p as nat));
            assert(self.entry_wf(p as nat, i as nat));
            lemma_limits_features(
                self.vps_of(p as nat)[i as nat].cpuid,
                self.entry(p as nat, i as nat).limits,
            );
        }
        match &self.entries[key(p, i)] {
            Some(e) => e.limits,
            None => unreached(),
        }
    }

    /// The record of VP `i` of partition `p`, which the port owns.
    fn record(&self, p: u16, i: u32) -> (r: &Record<B>)
        requires
            self.inv(),
            self.present(p as nat, i as nat),
            self.owned(p as nat, i as nat),
        ensures
            *r == self.entry(p as nat, i as nat).claim->Some_0.record(),
    {
        proof {
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
            assert(self.part_wf(p as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        match &self.entries[key(p, i)] {
            Some(e) => match &e.claim {
                Some(c) => c.get(),
                None => unreached(),
            },
            None => unreached(),
        }
    }
}

} // verus!
