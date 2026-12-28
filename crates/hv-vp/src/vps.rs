// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's port to the children's VPs (hv-partition's `Vps`), over the directory
//! that DispatchVp reads without the table's lock (`directory`).
//!
//! The port keeps, under the table's lock, each partition slot's phase, TSC offset, MSR policy,
//! and synthetic MSRs, which it also publishes in the directory for DispatchVp, and each VP's slot,
//! frames, and run page. A VP's record, in pool frames that CreateVp takes from its partition's
//! deposits, holds its control block, the registers that hv switches beside it, its XSAVE area,
//! and its CPUID table. The port owns a VP's record while the VP's partition is in setup, and
//! while a call holds the VP: FinalizePartition parks every record in its slot, where DispatchVp
//! takes it.
//!
//! The VPs' view is the lock holder's (hv-partition's `ports::vps`): the port refreshes a VP's
//! registers and activity from its record when it holds the VP. The proofs (`spec`, `proofs`)
//! keep each VP's view the one that its record gives while the port owns the record
//! (`regs::spec::agrees`), each partition's metadata the frames of its VPs, and every record that
//! the port parks one that any of hv's CPUs may load.

use alloc::vec::Vec;
use vstd::pervasive::unreached;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_read, ptr_mut_write};

use hv_abi_verus::diag::VpStats;
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_mm::table::PARTITIONS;
use hv_partition::guest::SpaceMemory;
#[cfg(verus_only)]
use hv_partition::ports::HostRam;
#[cfg(verus_only)]
use hv_partition::ports::spec::{
    apic_fold, apic_held, apic_read, apic_written, cpuid_of, held_regs, keeps_page_of,
    keeps_tsc_page_of, marked, msr_set, pool_of, retabled, set_regs, stage_b, tsc_stored,
};
use hv_partition::ports::vps::{APIC_STATE_DWORDS, ApicRegs, CpuidEntry, Running, Vps};
use hv_partition::ports::{AddressSpace, CurrentRoot, NestedRoot, NoMemory, Stores};
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::apic::state::{
    state_of as apic_state_of, state_regs as apic_state_regs, state_valid as apic_state_valid,
};
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xsave_regs};
#[cfg(verus_only)]
use hv_spec::abi::held;
#[cfg(verus_only)]
use hv_spec::exit::maxphyaddr;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::supported_cpuid;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{cpuid_reset_regs, page_registers};
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use hv_spec::prim::{Frame, Gfn, Mapping, Regs};
use hv_spec::state::{Activity, Receipt, Vp};
#[cfg(verus_only)]
use hv_spec::state::{Backend, CpuidKey, Event, FrameState, HypercallPage, IrqSource};
use hv_virt::block::ControlBlock;
use hv_virt::processor::Processor;

use crate::apic::Local;
use crate::apic::history::{LocalHistory, LocalView};
#[cfg(verus_only)]
use crate::apic::history::{keeps, marks};
use crate::apic::regs::Cached;
#[cfg(verus_only)]
use crate::apic::regs::spec::{
    cached, held as side_held, read as side_read, written as side_written,
};
#[cfg(verus_only)]
use crate::apic::state::model::vlapic_wf;
#[cfg(verus_only)]
use crate::apic::state::spec::{reported, set as side_set};
#[cfg(verus_only)]
use crate::apic::{from_child, view_of};
use crate::directory::count::CountProtocol;
#[cfg(verus_only)]
use crate::directory::count::unwritten;
use crate::directory::events::protocol::EventProtocol;
#[cfg(verus_only)]
use crate::directory::slot::MAX_CPUS;
use crate::directory::slot::{Claim, Observed, ShutRecord, Slot};
#[cfg(verus_only)]
use crate::directory::spec::key as slot_key;
use crate::directory::{self, Directory, MAX_VPS, Records};
#[cfg(verus_only)]
use crate::record::spec::enterable;
use crate::record::{CpuidTable, Record, XsaveArea};
use crate::time;
#[cfg(verus_only)]
use policy::spec::{lemma_limits_reset, limits_ok};
#[cfg(verus_only)]
use regs::spec::{
    lemma_agrees, lemma_agrees_events, lemma_agrees_new_vp, lemma_refreshed, lemma_refreshed_b,
    lemma_refreshed_side, new_vp, refreshed, refreshed_b, refreshed_side, side_base,
};
#[cfg(verus_only)]
use spec::{distinct, frame_set, keeps_of, sealed, side_view, side_wf, unclaimed, with_frames};
#[cfg(verus_only)]
use xsave::spec::{features_ok, lemma_limits_features};

mod addressed;
pub mod blocks;
pub mod interrupt;
pub mod page;
pub mod pages;
pub mod policy;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod regs;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;
pub(crate) mod translate;
pub mod xsave;

pub use blocks::Blocks;
use policy::Limits;
pub use translate::Paging;
use translate::{VpRegs, translate_gva};

verus! {

/// The pool frames of a VP's records: the record, its control block's region, its XSAVE area, and
/// its CPUID table.
pub const VP_FRAMES: u64 = 4;

/// A VP that exists: its slot in the directory, the pool frames of its records, by page number
/// (`VP_FRAMES`' order), its run page, the limits that its CPUID table sets, its stage (`apic`,
/// its record's, for good), and the claim on its record while the port owns it: in setup, when a
/// stage B VP's record also holds its APIC side, which FinalizePartition moves into the VP's slot
/// (`Record::side`), and while the lock holder holds the VP. A VP that a triple fault shut down
/// parks shut, and its entry keeps the slot's token for the parked record (`shut`), which the next
/// hold redeems. Its view may be `stale` if a dispatch, not the port, parked the record: the port
/// hasn't seen the run that shut the VP down. A stage B VP's entry also keeps its view's
/// IA32_TSC_DEADLINE while the port owns its record (`deadline`), which its record doesn't hold:
/// its APIC side's, as CreateVp made it or as the last hold that read the side found it, or what
/// `set` wrote to the view since, which doesn't reach the side. Likewise, it keeps its view's CR8
/// (`cr8`), the class of the TPR that its APIC side holds, as CreateVp made it or as the last hold
/// that read or wrote the side left it, which the VP's register page shows (`rewrite_page`). And
/// every VP's entry keeps the mark of its slot's APIC side (`mark`), which its slot gave CreateVp
/// and gets back from DeleteVp: each hold of a stage B VP's side marks the side with the events
/// that the view then takes (`apic::history::LocalHistory::clean`), so that the side of a VP that
/// the port holds, or parked shut, keeps the view's events, but a latched SIPI, while it isn't
/// dirty. And it keeps the seal of the side (`seal`, `apic::history::LocalHistory::sealed`), which
/// every write of the side but a delivery needs unsealed, while the lock holder holds a finalized
/// VP, or the VP is parked shut; in setup, the claim keeps it, and while the VP is parked, its slot
/// does. Each hold of the side by the port seals it, and a sealed side's history isn't dirty
/// (`apic::history::LocalHistory::sealed_clean`), so it keeps the mark. Every VP's entry also keeps
/// the mark of its slot's event words (`words`, `EventProtocol::mark`), which its slot gave
/// CreateVp and gets back from DeleteVp too. A stage A VP's view takes its pending events from that
/// mark, which follows the port's assertions. Each hold of the VP looks at the words
/// (`Slot::look`), which seals them, so they hold the view's events while the port owns the VP's
/// record, or the VP is parked shut with a view that isn't stale.
struct Entry<B: 'static, M: Records<Record<B>> + 'static> {
    slot: &'static Slot<Record<B>, M>,
    frames: [u64; 4],
    run_page: [u64; 2],
    limits: Limits,
    apic: bool,
    claim: Option<Claim<Record<B>, M>>,
    shut: bool,
    stale: bool,
    token: Tracked<Option<ShutRecord<Record<B>, M>>>,
    deadline: u64,
    cr8: u64,
    mark: Tracked<LocalHistory::mark>,
    seal: Tracked<Option<LocalHistory::sealed>>,
    words: Tracked<EventProtocol::mark>,
}

/// A partition slot's synthetic MSRs, which the directory mirrors for DispatchVp: the hypercall
/// page's guest OS ID and hypercall MSR, and the reference TSC MSR, with the sequence number of the
/// reference TSC page that hv last wrote for the partition, 0 for none.
#[derive(Clone, Copy)]
struct PageMsrs {
    guest_os_id: u64,
    hypercall: u64,
    reference_tsc: u64,
    sequence: u32,
}

/// A new partition's synthetic MSRs.
const NO_PAGE_MSRS: PageMsrs = PageMsrs {
    guest_os_id: 0,
    hypercall: 0,
    reference_tsc: 0,
    sequence: 0,
};

/// The port.
pub struct Children<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> {
    directory: &'static Directory<Record<B>, M>,
    /// Each partition slot's phase, TSC offset, and synthetic MSRs, which the directory mirrors
    /// for DispatchVp.
    phases: Vec<directory::Phase>,
    offsets: Vec<u64>,
    pages: Vec<PageMsrs>,
    /// Scratch for a changed TSC offset's target mask, reserved once, under the table lock.
    rearm_words: Vec<u64>,
    /// Each partition slot's flags of whether hv keeps its hypercall page and its reference TSC
    /// page: whether its MSR policy holds the page's MSRs, and reference time's.
    keeps: Vec<(bool, bool)>,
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
    /// The VP states that hv can enter a child's VP in, which the backend's checks fix at boot
    /// (`record::spec::enterable`).
    #[allow(dead_code)]
    enterable: Ghost<ISet<(Regs, Activity)>>,
    /// The entry of each stage B VP's slot's history that FinalizePartition's write of the VP's
    /// APIC side made, by the VP's slot key, which holds the VP's view as setup left it
    /// (`Vps::handed`).
    #[allow(dead_code)]
    starts: Tracked<Map<nat, LocalHistory::history>>,
    /// The right to write each partition slot's words in the directory (`Directory::set_words`),
    /// which the port, under the table's lock, takes from the directory once.
    #[allow(dead_code)]
    writers: Tracked<Map<nat, CountProtocol::writing>>,
}

/// The slot key of VP `i` of partition `p`.
fn key(p: u16, i: u32) -> (k: usize)
    requires
        i < MAX_VPS,
    ensures
        k == slot_key(p as nat, i as nat),
{
    p as usize * MAX_VPS as usize + i as usize
}

/// The APIC side of stage B VP `i` of partition `p`, whose slot is `s`, read in one hold:
/// IA32_TSC_DEADLINE as its vLAPIC keeps it, and the side, whose activity is never a shutdown and
/// whose pending events come from sources that hv-spec permits at the VP. FinalizePartition writes
/// a stage B VP's side before the port first holds the VP, and DeleteVp writes none only once the
/// VP is gone, so a slot that holds none contradicts the port. The deadline comes with CR8, the
/// TPR's class, as the port keeps both (`Cached`). The hold marks the side with the VP's `mark`,
/// which then holds the side's events and activity (`apic::history::LocalHistory::clean`), and
/// doesn't check the dirty bit, which every write but a delivery sets. `hold` comes here to refresh
/// a VP's view after writes that set it: a parked VP's runs, or FinalizePartition's `store` before
/// the VP's first hold, and the run that shut a VP down. The side of a VP that shut down (`shut`),
/// which only its record holds, is left not halted first (`apic::shut::refresh`), with the VP's
/// `seal` of the side. Either hold then seals the side with that seal, as the port holds the VP.
fn side<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    s: &'static Slot<Record<B>, M>,
    Ghost(p): Ghost<nat>,
    Ghost(i): Ghost<nat>,
    shut: bool,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    seal: &mut Tracked<Option<LocalHistory::sealed>>,
) -> (r: (Cached, Ghost<LocalView>))
    requires
        s.key() == slot_key(p, i),
        i < MAX_VPS,
        old(mark).instance_id() == s.apic_id(),
        old(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
    ensures
        r.0 == cached(r.1@),
        !(r.1@.activity is Shutdown),
        shut ==> !(r.1@.activity is Halted),
        forall|ev: Event| #[trigger] r.1@.events.contains(ev) ==> from_child(ev, p),
        final(mark).instance_id() == s.apic_id(),
        final(mark).value() == marks(r.1@),
        final(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
        sealed(final(seal)@),
{
    proof {
        reveal(sealed);
    }
    let (lock, history) = s.local();
    proof {
        proofs::lemma_key(lock.pred().vp.partition, lock.pred().vp.index, p, i);
    }
    let tracked mut t = seal.borrow_mut().tracked_take();
    if shut {
        let (refreshed, Tracked(seen)) = crate::apic::shut::refresh(
            lock,
            history,
            Tracked(mark),
            Tracked(&mut t),
        );
        *seal = Tracked(Some(t));
        return match refreshed {
            Some(c) => {
                let ghost l = seen.1.value()->Some_0;
                proof {
                    crate::apic::lemma_sourced_events(l.events, p);
                }
                (c, Ghost(l))
            },
            None => {
                M::stop();
                unreached()
            },
        };
    }
    let (read, Tracked(found)) = crate::apic::regs::read(
        lock,
        history,
        Tracked(mark),
        Tracked(&mut t),
    );
    *seal = Tracked(Some(t));
    match read {
        Some((values, d, _)) => {
            let ghost l = found.value()->Some_0;
            proof {
                crate::apic::lemma_sourced_events(l.events, p);
                assert(side_held(name::CR8.0 as nat));
            }
            ((d, values.cr8), Ghost(l))
        },
        None => {
            M::stop();
            unreached()
        },
    }
}

/// The registers that stage B VP `i` of partition `p`'s APIC side holds, whose slot is `s`, as
/// GetVpRegisters reads them, read in one hold, with IA32_TSC_DEADLINE as the vLAPIC keeps it, and
/// the side, as `side` gives it, which the hold marks with the VP's `mark`. As there, a slot that
/// holds no side contradicts the port. The hold seals the side with the VP's `seal` of it, and a
/// side that the port sealed took no write but deliveries since, so it kept the mark
/// (`apic::history::keeps`).
fn side_values<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    s: &'static Slot<Record<B>, M>,
    Ghost(p): Ghost<nat>,
    Ghost(i): Ghost<nat>,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    seal: &mut Tracked<Option<LocalHistory::sealed>>,
) -> (r: (ApicRegs, u64, Ghost<LocalView>))
    requires
        s.key() == slot_key(p, i),
        i < MAX_VPS,
        old(mark).instance_id() == s.apic_id(),
        old(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
    ensures
        r.1 == r.2@.deadline,
        forall|n: nat| #[trigger] side_held(n) ==> r.0.value(n) == side_read(r.2@, n),
        !(r.2@.activity is Shutdown),
        forall|ev: Event| #[trigger] r.2@.events.contains(ev) ==> from_child(ev, p),
        final(mark).instance_id() == s.apic_id(),
        final(mark).value() == marks(r.2@),
        sealed(old(seal)@) ==> keeps(old(mark).value(), r.2@),
        final(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
        sealed(final(seal)@),
{
    proof {
        reveal(sealed);
    }
    let (lock, history) = s.local();
    let tracked mut t = seal.borrow_mut().tracked_take();
    let (read, Tracked(found)) = crate::apic::regs::read(
        lock,
        history,
        Tracked(mark),
        Tracked(&mut t),
    );
    *seal = Tracked(Some(t));
    proof {
        proofs::lemma_key(lock.pred().vp.partition, lock.pred().vp.index, p, i);
    }
    match read {
        Some((values, d, _)) => {
            let ghost l = found.value()->Some_0;
            proof {
                crate::apic::lemma_sourced_events(l.events, p);
            }
            (values, d, Ghost(l))
        },
        None => {
            M::stop();
            unreached()
        },
    }
}

/// Writes SetVpRegisters' `entries` to the registers that stage B VP `i` of partition `p`'s APIC
/// side holds, whose slot is `s`, in one write hold, on a VP whose physical addresses have `width`
/// bits (`apic::regs::write`): whether the side took them, IA32_TSC_DEADLINE as the vLAPIC keeps
/// it after the hold, the side as the hold found it, and the side that the hold left, which is
/// the found one's once the entries apply to it (`apic::regs::spec::written`), or the found one if
/// they don't. Both sides' activities are never a shutdown, and their pending events come from
/// sources that hv-spec permits at the VP; the found one's events are tied. As in `side`, a slot
/// that holds no side contradicts the port, and the deadline comes with CR8, and the hold marks
/// the side that it left with the VP's `mark`. It writes the side with the VP's `seal` of it, and
/// seals it again: as in `side_values`, a side that the port sealed kept the mark, which only a
/// caller that passes `shut` gets, as only a shut-down VP's view needs it.
#[allow(clippy::too_many_arguments, reason = "the side's slot, the VP, the write, mark and seal")]
fn side_write<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    s: &'static Slot<Record<B>, M>,
    Ghost(p): Ghost<nat>,
    Ghost(i): Ghost<nat>,
    entries: &[(u32, u128)],
    width: u64,
    Ghost(shut): Ghost<bool>,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    seal: &mut Tracked<Option<LocalHistory::sealed>>,
) -> (r: (bool, Cached, Ghost<LocalView>, Ghost<LocalView>))
    requires
        s.key() == slot_key(p, i),
        i < MAX_VPS,
        width < 64,
        old(mark).instance_id() == s.apic_id(),
        old(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
    ensures
        r.0 == (side_written(r.2@, width, entries@, entries@.len()) is Some),
        r.3@ == if r.0 {
            side_written(r.2@, width, entries@, entries@.len())->Some_0
        } else {
            r.2@
        },
        r.1 == cached(r.3@),
        !(r.2@.activity is Shutdown),
        !(r.3@.activity is Shutdown),
        forall|ev: Event| #[trigger] r.2@.events.contains(ev) ==> from_child(ev, p),
        forall|ev: Event| #[trigger] r.3@.events.contains(ev) ==> from_child(ev, p),
        forall|ev: Event| #[trigger] r.2@.events.contains(ev) ==> !(ev.source is Pic),
        final(mark).instance_id() == s.apic_id(),
        final(mark).value() == marks(r.3@),
        shut && sealed(old(seal)@) ==> keeps(old(mark).value(), r.2@),
        final(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
        sealed(final(seal)@),
{
    proof {
        reveal(sealed);
    }
    let (lock, history) = s.local();
    let tracked mut t = seal.borrow_mut().tracked_take();
    let (wrote, Tracked(seen)) = crate::apic::regs::write(
        lock,
        history,
        entries,
        width,
        Tracked(mark),
        Tracked(&mut t),
    );
    *seal = Tracked(Some(t));
    proof {
        proofs::lemma_key(lock.pred().vp.partition, lock.pred().vp.index, p, i);
    }
    match wrote {
        Some((ok, d, _)) => {
            let ghost (l, m) = (seen.0.value()->Some_0, seen.1.value()->Some_0);
            proof {
                crate::apic::lemma_sourced_events(l.events, p);
                if ok {
                    crate::apic::regs::proofs::lemma_entries_sourced(l, width, entries@, p);
                }
                crate::apic::lemma_sourced_events(m.events, p);
            }
            (ok, d, Ghost(l), Ghost(m))
        },
        None => {
            M::stop();
            unreached()
        },
    }
}

/// The `APIC` state of stage B VP `i` of partition `p`'s APIC side, whose slot is `s`, as
/// GetVpState reads it at root TSC `tsc`, in one hold (`apic::state::read`), with IA32_TSC_DEADLINE
/// as the vLAPIC keeps it, and the side, as `side` gives it: its activity is never a shutdown, its
/// events are tied and come from sources that hv-spec permits at the VP, and its registers are as
/// hv-vlapic's always are. As in `side_values`, a slot that holds no side contradicts the port,
/// the deadline comes with CR8, the hold marks the side with the VP's `mark` and seals it with the
/// VP's `seal`, and a side that the port sealed kept the mark.
fn side_state<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    s: &'static Slot<Record<B>, M>,
    Ghost(p): Ghost<nat>,
    Ghost(i): Ghost<nat>,
    tsc: u64,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    seal: &mut Tracked<Option<LocalHistory::sealed>>,
) -> (r: ([u32; APIC_STATE_DWORDS], Cached, Ghost<LocalView>))
    requires
        s.key() == slot_key(p, i),
        i < MAX_VPS,
        old(mark).instance_id() == s.apic_id(),
        old(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
    ensures
        reported(r.2@, r.0@, tsc),
        r.1 == cached(r.2@),
        !(r.2@.activity is Shutdown),
        crate::apic::plan::spec::tied_view(r.2@),
        vlapic_wf(r.2@.apic),
        forall|ev: Event| #[trigger] r.2@.events.contains(ev) ==> from_child(ev, p),
        final(mark).instance_id() == s.apic_id(),
        final(mark).value() == marks(r.2@),
        sealed(old(seal)@) ==> keeps(old(mark).value(), r.2@),
        final(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
        sealed(final(seal)@),
{
    proof {
        reveal(sealed);
    }
    let (lock, history) = s.local();
    let tracked mut t = seal.borrow_mut().tracked_take();
    let (read, Tracked(found)) = crate::apic::state::read(
        lock,
        tsc,
        history,
        Tracked(mark),
        Tracked(&mut t),
    );
    *seal = Tracked(Some(t));
    proof {
        proofs::lemma_key(lock.pred().vp.partition, lock.pred().vp.index, p, i);
    }
    match read {
        Some((state, d, _)) => {
            let ghost l = found.value()->Some_0;
            proof {
                crate::apic::lemma_sourced_events(l.events, p);
            }
            (state, d, Ghost(l))
        },
        None => {
            M::stop();
            unreached()
        },
    }
}

/// Writes `APIC` state `state` to stage B VP `i` of partition `p`'s APIC side, whose slot is `s`,
/// at root TSC `tsc`, in one write hold (`apic::state::write`), if `take`, or only checks it
/// otherwise: whether the side takes it, IA32_TSC_DEADLINE as the vLAPIC keeps it after the hold,
/// the side as the hold found it, and the side that the hold left, which is the found one's once it
/// takes the state (`apic::state::spec::set`), or the found one if it doesn't or only checks it.
/// Both sides' activities are never a shutdown, and their pending events come from sources that
/// hv-spec permits at the VP; the found one's events are tied, and its registers are as hv-vlapic's
/// always are. As in `side_write`, a slot that holds no side contradicts the port, the deadline
/// comes with CR8, and the hold marks the side that it left with the VP's `mark`, and writes it
/// with the VP's `seal` of it and seals it again, and a side that the port sealed kept the mark.
#[allow(clippy::too_many_arguments, reason = "the side's slot, the VP, the state, mark and seal")]
fn side_set_state<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    s: &'static Slot<Record<B>, M>,
    Ghost(p): Ghost<nat>,
    Ghost(i): Ghost<nat>,
    tsc: u64,
    state: &[u32; APIC_STATE_DWORDS],
    take: bool,
    Tracked(mark): Tracked<&mut LocalHistory::mark>,
    seal: &mut Tracked<Option<LocalHistory::sealed>>,
) -> (r: (bool, Cached, Ghost<LocalView>, Ghost<LocalView>))
    requires
        s.key() == slot_key(p, i),
        i < MAX_VPS,
        old(mark).instance_id() == s.apic_id(),
        old(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
    ensures
        r.0 == (side_set(r.2@, state@, tsc) is Some),
        r.3@ == if r.0 && take {
            side_set(r.2@, state@, tsc)->Some_0
        } else {
            r.2@
        },
        r.1 == cached(r.3@),
        !(r.2@.activity is Shutdown),
        !(r.3@.activity is Shutdown),
        crate::apic::plan::spec::tied_view(r.2@),
        vlapic_wf(r.2@.apic),
        forall|ev: Event| #[trigger] r.2@.events.contains(ev) ==> from_child(ev, p),
        forall|ev: Event| #[trigger] r.3@.events.contains(ev) ==> from_child(ev, p),
        final(mark).instance_id() == s.apic_id(),
        final(mark).value() == marks(r.3@),
        sealed(old(seal)@) ==> keeps(old(mark).value(), r.2@),
        final(seal)@ matches Some(t) && t.instance_id() == s.apic_id(),
        sealed(final(seal)@),
{
    proof {
        reveal(sealed);
    }
    let (lock, history) = s.local();
    let tracked mut t = seal.borrow_mut().tracked_take();
    let (wrote, Tracked(seen)) = crate::apic::state::write(
        lock,
        tsc,
        history,
        state,
        take,
        Tracked(mark),
        Tracked(&mut t),
    );
    *seal = Tracked(Some(t));
    proof {
        proofs::lemma_key(lock.pred().vp.partition, lock.pred().vp.index, p, i);
    }
    match wrote {
        Some((ok, d, _)) => {
            let ghost (l, m) = (seen.0.value()->Some_0, seen.1.value()->Some_0);
            proof {
                crate::apic::lemma_sourced_events(l.events, p);
                crate::apic::lemma_sourced_events(m.events, p);
            }
            (ok, d, Ghost(l), Ghost(m))
        },
        None => {
            M::stop();
            unreached()
        },
    }
}

/// Makes stage B VP `vp`, which is shut down, whose record is `rec`, and whose XSAVE components are
/// `features`, active again (`regs::activate`), as a write of its internal activity state does. The
/// record then agrees with the view with activity `activity`, which the VP's APIC side holds, and
/// still parks in the slot whose key and VP tag are `at`. Its own function, so that `set_apic`'s
/// proof doesn't look into the record's state.
fn revive_record<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static>(
    rec: &mut Record<B>,
    features: u64,
    Ghost(at): Ghost<(nat, nat)>,
    Ghost(vp): Ghost<Vp>,
    Ghost(activity): Ghost<Activity>,
)
    requires
        spec::parks_parkable::<B, M>(),
        M::parked(at.0, at.1, *old(rec)),
        old(rec).apic,
        regs::spec::agrees(vp, features, *old(rec)),
        !(activity is Shutdown),
    ensures
        M::parked(at.0, at.1, *final(rec)),
        final(rec).apic,
        final(rec).limits == old(rec).limits,
        regs::spec::agrees(Vp { activity, ..vp }, features, *final(rec)),
{
    proof {
        proofs::lemma_parked::<B, M>(*rec);
    }
    regs::activate::<B, M>(rec, features, Ghost(vp));
    proof {
        proofs::lemma_parked::<B, M>(*rec);
        regs::spec::lemma_agrees_activity(
            Vp { activity: Activity::Active, ..vp },
            activity,
            features,
            *rec,
        );
    }
}

/// Gives frame `f`, which partition `p`'s pool holds, back to the free pool.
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
/// or nothing, changing nothing. Frame 0 is the only free frame that a slot word can't hold. A take
/// that finds such a frame on top of the pool's free frames takes the next one instead, and puts
/// the first back on top, so a frame 0 that the root deposits keeps no other frame from its VPs.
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
    let f = match frames.take(p) {
        Ok(f) => f,
        Err(_) => return None,
    };
    if 0 < f && f < 0x100_0000_0000 {
        return Some(f);
    }
    let ghost mid = frames@;
    let next = frames.take(p);
    proof {
        if let Ok(g) = next {
            assert(mid[g as nat] == (FrameState::HvPool { user: None }));
            assert(g != f);
        }
    }
    release_one(frames, p, f);
    match next {
        Ok(g) => {
            if 0 < g && g < 0x100_0000_0000 {
                proof {
                    assert(frames@ =~= old(frames)@.insert(
                        g as nat,
                        FrameState::HvPool { user: Some(p as nat) },
                    ));
                }
                Some(g)
            } else {
                release_one(frames, p, g);
                proof {
                    assert(frames@ =~= old(frames)@);
                }
                None
            }
        },
        Err(_) => {
            proof {
                assert(frames@ =~= old(frames)@);
            }
            None
        },
    }
}

/// Takes `VP_FRAMES` distinct free frames of the pool for partition `p`, whose physical addresses
/// a slot word can hold, or nothing, changing nothing.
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

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The port over `directory`, whose partitions and VPs are none, for the partition slots below
    /// `capacity`. `M` deems a record parked in a slot when it can be an idle VP's that hv's CPUs
    /// may run, it reaches its areas, its XSAVE state is one that the CPUs load
    /// (`Record::parkable`), and it carries the slot's VP tag (`Record::parked_under`), as
    /// DispatchVp requires. The VP states that hv can enter a VP in are those that processors
    /// `P` with entry capabilities `caps` accept, and whose switched MSRs the directory's CPUs take
    /// by its rules (`record::spec::enterable`, `Directory::rules`): the children's CPUs' shared
    /// capabilities, and the rules that hv fixes when it starts the directory, which DispatchVp
    /// checks the VPs by. The set calls check STAR by the same rules (`abi::star_low_reserved`).
    /// The port takes the right to write the words of each slot (`Directory::writer`), which
    /// only one port can hold, and stops hv if another took it first.
    pub fn new<P: Processor>(
        directory: &'static Directory<Record<B>, M>,
        capacity: u16,
        Ghost(caps): Ghost<P::EntryCaps>,
    ) -> (c: Self)
        requires
            directory.wf(),
            directory.cpus() <= MAX_CPUS,
            directory.rules().star_low_reserved == abi::star_low_reserved(),
            capacity <= directory.len(),
            forall|k: nat, t: nat, r: Record<B>| #[trigger]
                M::parked(k, t, r) == r.parked_under::<M>(M::caps(), k, t),
        ensures
            c.wf(),
            c.held() is None,
            c.cpus() == directory.cpus(),
            c.enterable() == enterable::<P>(caps, directory.rules()),
            forall|p: nat| #[trigger] c.phase(p) is None,
            forall|p: nat| #[trigger] c.vps(p).is_empty(),
            forall|p: nat| #[trigger] c.metadata(p).is_empty(),
    {
        let n = capacity as usize;
        let mut phases: Vec<directory::Phase> = Vec::with_capacity(n);
        let mut offsets: Vec<u64> = Vec::with_capacity(n);
        let mut pages: Vec<PageMsrs> = Vec::with_capacity(n);
        let mut keeps: Vec<(bool, bool)> = Vec::with_capacity(n);
        let mut tops: Vec<u32> = Vec::with_capacity(n);
        let tracked mut writers: Map<nat, CountProtocol::writing> = Map::tracked_empty();
        let mut p: usize = 0;
        while p < n
            invariant
                p <= n,
                n <= directory.len(),
                phases@.len() == p,
                offsets@.len() == p,
                pages@.len() == p,
                keeps@.len() == p,
                tops@.len() == p,
                forall|q: int| 0 <= q < p ==> #[trigger] phases@[q] == directory::Phase::None,
                forall|q: int| 0 <= q < p ==> #[trigger] keeps@[q] == (false, false),
                forall|q: int| 0 <= q < p ==> #[trigger] tops@[q] == 0,
                forall|q: int| 0 <= q < p ==> #[trigger] offsets@[q] == 0,
                forall|q: int| 0 <= q < p ==> #[trigger] pages@[q] == NO_PAGE_MSRS,
                forall|q: nat|
                    q < p ==> #[trigger] writers.contains_key(q) && directory.writes(q, writers[q])
                        && writers[q].value() == unwritten(),
            decreases n - p,
        {
            let writer = directory.writer(p as u64);
            if writer.is_none() {
                M::stop();
            }
            let Tracked(writer) = writer.unwrap();
            proof {
                writers.tracked_insert(p as nat, writer);
            }
            phases.push(directory::Phase::None);
            offsets.push(0);
            pages.push(NO_PAGE_MSRS);
            keeps.push((false, false));
            tops.push(0);
            p += 1;
        }
        proof {
            assert(n * MAX_VPS <= 0xffff * MAX_VPS) by (nonlinear_arith)
                requires
                    n <= 0xffff,
            ;
        }
        let keys = n * MAX_VPS as usize;
        let mut entries: Vec<Option<Entry<B, M>>> = Vec::with_capacity(keys);
        let mut k: usize = 0;
        while k < keys
            invariant
                k <= keys,
                entries@.len() == k,
                forall|j: int| 0 <= j < k ==> #[trigger] entries@[j] is None,
            decreases keys - k,
        {
            entries.push(None);
            k += 1;
        }
        let tracked starts = Map::tracked_empty();
        let c = Children {
            directory,
            phases,
            offsets,
            pages,
            rearm_words: Vec::with_capacity(directory.rearm_word_count()),
            keeps,
            entries,
            tops,
            ptop: 0,
            held: None,
            paging: Paging::new::<B, M>(),
            vps: Ghost(Map::empty()),
            owners: Ghost(Map::empty()),
            msrs: Ghost(Map::empty()),
            enterable: Ghost(enterable::<P>(caps, directory.rules())),
            starts: Tracked(starts),
            writers: Tracked(writers),
        };
        proof {
            reveal(spec::parks_parkable);
            assert forall|q: nat, i: nat| !#[trigger] c.present(q, i) by {
                if q < c.phases@.len() && i < MAX_VPS {
                    proofs::lemma_key_range(q, i, c.phases@.len());
                }
            }
            assert forall|q: nat| #[trigger] c.part_wf(q) by {
                assert forall|i: nat| !#[trigger] c.present(q, i) by {}
            }
            assert forall|q: nat| #[trigger] c.vps(q).is_empty() by {
                assert(c.vps(q).dom() =~= Set::empty());
            }
            assert forall|q: nat| #[trigger] c.metadata(q).is_empty() by {
                assert(c.metadata(q) =~= Set::empty());
            }
            proofs::lemma_default_keeps_no_page();
            proofs::lemma_default_keeps_no_tsc_page();
            assert forall|q: int| 0 <= q < c.keeps@.len() implies #[trigger] c.keeps@[q]
                == keeps_of(c.policy_of(q as nat)) by {}
            assert forall|q: nat| q < c.phases@.len() implies #[trigger] c.writers@[q].value()
                == c.words(q) by {
                assert(c.writers@.contains_key(q));
                assert(c.offsets@[q as int] == 0 && c.pages@[q as int] == NO_PAGE_MSRS);
            }
        }
        c
    }

    /// Kicks the CPUs that run partition `p`'s VPs, once it's finalized, to rearm their timers by
    /// its new TSC offset, which the directory holds, once the table unlocks.
    fn rearm_tsc(&mut self, p: u16)
        requires
            old(self).wf(),
            old(self).phase(p as nat) is Some,
        ensures
            *final(self) == (Self { rearm_words: final(self).rearm_words, ..*old(self) }),
    {
        if matches!(self.phases[p as usize], directory::Phase::Finalized) {
            let top = self.tops[p as usize];
            let _scan = self.directory.rearm_targets(p as u64, top, &mut self.rearm_words);
            let ghost cpus;
            proof {
                cpus = self.directory.rearm_cpus(p as u64, top, _scan@);
            }
            M::defer_tsc_rearms(self.rearm_words.as_slice(), Ghost(cpus));
        }
    }

    /// Sets those of partition `p`'s words in the directory that are given
    /// (`Directory::set_words`), with the port's right to write them.
    fn set_words(
        &mut self,
        p: u16,
        offset: Option<u64>,
        page: Option<(u64, u64)>,
        reference_tsc: Option<u64>,
    )
        requires
            old(self).writers_held(),
            p < old(self).phases@.len() <= old(self).directory.len(),
        ensures
            *final(self) == (Self { writers: final(self).writers, ..*old(self) }),
            final(self).writers_held(),
            final(self).writers@[p as nat].value() == directory::written(
                old(self).writers@[p as nat].value(),
                offset,
                page,
                reference_tsc,
            ),
            forall|q: nat|
                q != p && q < old(self).phases@.len() ==> #[trigger] final(self).writers@[q] == old(
                    self,
                ).writers@[q],
            old(self).inv() ==> final(self).inv(),
            old(self).keeps_wf() ==> final(self).keeps_wf(),
    {
        let ghost before = *self;
        proof {
            assert(self.writers@.contains_key(p as nat));
        }
        let tracked mut writer = self.writers.borrow_mut().tracked_remove(p as nat);
        self.directory.set_words(p as u64, offset, page, reference_tsc, Tracked(&mut writer));
        proof {
            self.writers.borrow_mut().tracked_insert(p as nat, writer);
            assert forall|q: nat|
                q < self.phases@.len() implies #[trigger] self.writers@.contains_key(q)
                && self.directory.writes(q, self.writers@[q]) by {
                if q != p {
                    assert(before.writers@.contains_key(q));
                }
            }
            if before.inv() {
                Self::lemma_unchanged(before, *self);
            }
        }
    }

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

    /// Deliver a legal fixed vector to an already selected stage B VP in setup. Its activity
    /// is returned on acceptance, even for an already pending vector; a disabled APIC drops it.
    fn receive_setup_fixed(&mut self, p: u16, i: u32, vector: u8, level: bool) -> (r: (
        Option<crate::apic::Activity>,
        Ghost<Receipt>,
    ))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Setup),
            old(self).vps(p as nat).contains_key(i as nat),
            stage_b(old(self).vps(p as nat)[i as nat]),
            vector >= 16,
        ensures
            final(self).wf(),
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).held() == old(self).held(),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                let v = VpRef { partition: p as nat, index: i as nat };
                let ev = Event { source: IrqSource::Vmm, vector: vector as nat };
                let after = hv_spec::env::received(vp, v, ev, r.1@);
                &&& hv_spec::env::fixed_receipt(vp, vector, level, r.1@)
                &&& (r.0 is None) == (r.1@ is Dropped)
                &&& r.0 matches Some(a) ==> crate::apic::activity_view(a) == vp.activity
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(i as nat, after)
                &&& stage_b(after)
            }),
    {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        let ghost target = VpRef { partition: p as nat, index: i as nat };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            reveal(side_wf);
            reveal(side_view);
        }
        let e = self.entries[key(p, i)].as_mut().unwrap();
        let c = e.claim.as_mut().unwrap();
        let ghost rec = c.record();
        let mut l = c.get_mut().take_side().unwrap();
        let ghost first = l;
        let took = l.pend_fixed(
            vector,
            level,
            Ghost(target),
            Ghost(crate::apic::send::Sender::Vmm),
        );
        let ghost receipt = proofs::lemma_setup_fixed(vp, target, first, l, vector, level, took);
        let ghost ev = Event { source: IrqSource::Vmm, vector: vector as nat };
        let ghost after = hv_spec::env::received(vp, target, ev, receipt);
        let ghost side = Some(l);
        proof {
            regs::spec::lemma_agrees_names(vp, after, e.limits.features, rec);
            crate::apic::lemma_sourced_events(l.events@, p as nat);
        }
        c.get_mut().set_side(Some(l));
        self.vps = Ghost(
            before.vps@.insert(p as nat, before.vps_of(p as nat).insert(i as nat, after)),
        );
        proof {
            proofs::lemma_side_moved::<B, M>(rec, side);
            proofs::lemma_side_agrees(rec, side);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, after);
            Self::lemma_keeps_writers_kept(before, *self);
        }
        (took, Ghost(receipt))
    }

    /// `Vps::set_apic_state` for a stage B VP in setup, whose APIC side its claimed record holds, at
    /// the value `tsc` of the host's TSC. It returns whether the VP takes the state.
    fn set_setup_state(
        &mut self,
        p: u16,
        i: u32,
        s: &[u32; APIC_STATE_DWORDS],
        take: bool,
        tsc: u64,
    ) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Setup),
            old(self).vps(p as nat).contains_key(i as nat),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).wf(),
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).held() == old(self).held(),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                &&& ok == apic_state_valid(vp, s@, tsc)
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    if ok && take {
                        apic_written(vp, apic_state_regs(vp, s@, tsc), vp.activity)
                    } else {
                        vp
                    },
                )
            }),
    {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            reveal(side_wf);
            reveal(side_view);
        }
        let ghost features = self.entry(p as nat, i as nat).limits.features;
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        let (ok, Ghost(end)) = match &mut self.entries[key(p, i)] {
            Some(Entry { claim: Some(c), deadline, cr8, .. }) => {
                let l = c.get_mut().side.as_mut().unwrap();
                let ok = l.restore_state(s, take, tsc, Ghost(p as nat));
                let (d, class) = l.cached();
                *deadline = d;
                *cr8 = class;
                proof {
                    proofs::lemma_side_moved::<B, M>(rec, Some(*l));
                    proofs::lemma_side_agrees(rec, Some(*l));
                }
                (ok, Ghost(view_of(Some(*l))->Some_0))
            },
            _ => unreached(),
        };
        let ghost vp2 = if ok && take {
            apic_written(vp, apic_state_regs(vp, s@, tsc), vp.activity)
        } else {
            vp
        };
        self.vps = Ghost(
            before.vps@.insert(p as nat, before.vps_of(p as nat).insert(i as nat, vp2)),
        );
        proof {
            crate::apic::state::model::lemma_setup_state_set(
                vp,
                view_of(rec.side)->Some_0,
                s@,
                tsc,
            );
            if ok && take {
                crate::apic::lemma_sourced_events(end.events, p as nat);
                regs::spec::lemma_agrees_names(vp, vp2, features, rec);
            }
            crate::apic::regs::setup::lemma_reads_class(vp2.regs, end);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
        ok
    }

    /// `Vps::set_apic` for a stage B VP in setup, whose APIC side its claimed record holds, and
    /// whose physical addresses have `width` bits (hv-spec's `exit::maxphyaddr`). Only the port's
    /// calls reach the record, so the write takes effect at the call, on the view, which holds the
    /// side. It returns whether the side takes the entries. Its own function, so that `set_apic`'s
    /// proof carries only the write of a finalized VP's side.
    fn set_setup_apic(&mut self, p: u16, i: u32, entries: &[(u32, u128)], width: u64) -> (ok: bool)
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Setup),
            old(self).vps(p as nat).contains_key(i as nat),
            stage_b(old(self).vps(p as nat)[i as nat]),
            width as nat == maxphyaddr(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).wf(),
            final(self).cpus() == old(self).cpus(),
            final(self).enterable() == old(self).enterable(),
            final(self).held() == old(self).held(),
            forall|q: nat| q != p ==> #[trigger] final(self).vps(q) == old(self).vps(q),
            forall|q: nat| #[trigger] final(self).phase(q) == old(self).phase(q),
            forall|q: nat| #[trigger] final(self).metadata(q) == old(self).metadata(q),
            forall|q: nat| #[trigger] final(self).tsc_offset(q) == old(self).tsc_offset(q),
            forall|q: nat| #[trigger] final(self).hypercall_page(q) == old(self).hypercall_page(q),
            forall|q: nat| #[trigger] final(self).msrs(q) == old(self).msrs(q),
            forall|q: nat, j: nat| #[trigger]
                final(self).parked_shut(q, j) == old(self).parked_shut(q, j),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                let fold = apic_fold(vp, entries@, entries@.len());
                &&& ok == (fold is Some)
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(
                    i as nat,
                    match fold {
                        Some((w, activity)) => apic_written(vp, w, activity),
                        None => vp,
                    },
                )
            }),
    {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            reveal(side_wf);
        }
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        let (ok, Ghost(start), Ghost(end)) = match &mut self.entries[key(p, i)] {
            Some(Entry { claim: Some(c), deadline, cr8, .. }) => {
                let mut l = match c.get_mut().take_side() {
                    Some(l) => l,
                    None => unreached(),
                };
                let ghost start = view_of(Some(l))->Some_0;
                let ok = l.set_registers(entries, width);
                *deadline = l.vlapic.deadline();
                *cr8 = l.vlapic.cr8();
                let ghost end = view_of(Some(l))->Some_0;
                let ghost side = l;
                proof {
                    proofs::lemma_side_moved::<B, M>(rec, Some(side));
                    proofs::lemma_side_agrees(rec, Some(side));
                }
                c.get_mut().set_side(Some(l));
                (ok, Ghost(start), Ghost(end))
            },
            _ => unreached(),
        };
        let ghost vp2 = if ok {
            let (w, act) = apic_fold(vp, entries@, entries@.len())->Some_0;
            apic_written(vp, w, act)
        } else {
            vp
        };
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            reveal(side_view);
            crate::apic::regs::setup::lemma_setup_fold(vp, start, width, entries@);
            if ok {
                crate::apic::regs::proofs::lemma_entries_sourced(start, width, entries@, p as nat);
                crate::apic::lemma_sourced_events(end.events, p as nat);
                regs::spec::lemma_agrees_names(vp, vp2, rec.limits.features, rec);
            }
            crate::apic::regs::setup::lemma_reads_class(vp2.regs, end);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
        ok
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
        self.vps_of(p)
    }

    closed spec fn metadata(&self, p: nat) -> Set<Frame> {
        self.owners_of(p).dom()
    }

    closed spec fn held(&self) -> Option<VpRef> {
        match self.held {
            Some((p, i)) => Some(VpRef { partition: p as nat, index: i as nat }),
            None => None,
        }
    }

    closed spec fn cpus(&self) -> nat {
        self.directory.cpus()
    }

    closed spec fn enterable(&self) -> ISet<(Regs, Activity)> {
        self.enterable@
    }

    closed spec fn tsc_offset(&self, p: nat) -> u64 {
        if p < self.offsets.len() {
            self.offsets[p as int]
        } else {
            0
        }
    }

    closed spec fn hypercall_page(&self, p: nat) -> HypercallPage {
        if p < self.pages.len() {
            HypercallPage {
                guest_os_id: self.pages[p as int].guest_os_id as nat,
                msr: self.pages[p as int].hypercall as nat,
                reference_tsc: self.pages[p as int].reference_tsc as nat,
            }
        } else {
            HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 }
        }
    }

    closed spec fn msrs(&self, p: nat) -> Option<Set<nat>> {
        self.policy_of(p)
    }

    open spec fn handleable() -> Set<nat> {
        handleable_msrs()
    }

    /// 2 to the physical-address width of hv's CPUs (`Blocks::caps`), or 0, which no nested root
    /// is below, for a width that no CPU has.
    open spec fn nested_bound() -> u64 {
        if M::caps().phys_width < 64 {
            1u64 << M::caps().phys_width
        } else {
            0
        }
    }

    open spec fn backend() -> Backend {
        M::backend()
    }

    open spec fn gave(addr: u64, value: u64) -> bool {
        exists|ram: M::Ram| #[trigger] ram.gave(addr, value)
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
        self.inv() && self.keeps_wf() && self.writers_wf()
    }

    type Shut = Claim<Record<B>, M>;

    closed spec fn shut_claim(&self, p: nat, i: nat, c: Claim<Record<B>, M>) -> bool {
        &&& self.present(p, i)
        &&& self.entry(p, i).slot.owns(c)
        &&& M::parked(self.entry(p, i).slot.key(), self.entry(p, i).slot.tag(), c.record())
        &&& c.sealed() is Some
        &&& c.words() is Some
    }

    closed spec fn parked_shut(&self, p: nat, i: nat) -> bool {
        self.parked(p, i)
    }

    /// The port keeps the entry of FinalizePartition's write of the VP's APIC side into its slot
    /// (`starts`), which is of the slot's history, and holds `vp`'s side (`spec::agrees_side`).
    closed spec fn handed(&self, p: nat, i: nat, vp: Vp) -> bool {
        &&& self.present(p, i)
        &&& self.phases@[p as int] == directory::Phase::Finalized
        &&& self.entry(p, i).apic
        &&& self.started(slot_key(p, i), self.entry(p, i).slot.apic_id(), vp)
    }

    proof fn lemma_abi() {
    }

    proof fn lemma_known_only() {
    }

    proof fn lemma_known_pages() {
        assert forall|n: nat| #[trigger] Self::known(n) implies !page_registers().contains(n) by {
            if page_registers().contains(n) {
                assert(n == 0x0009_0001 || n == 0x0009_0002 || n == 0x0009_0017);
                assert(!known_register(0x0009_0001) && !known_register(0x0009_0002));
                assert(!known_register(0x0009_0017));
            }
        }
    }

    fn open(&mut self, p: u16) {
        if p as usize >= self.phases.len() {
            M::stop();
        }
        let ghost before = *self;
        self.phases.set(p as usize, directory::Phase::Setup);
        self.offsets.set(p as usize, 0);
        self.pages.set(p as usize, NO_PAGE_MSRS);
        self.keeps.set(p as usize, (false, false));
        self.msrs = Ghost(self.msrs@.insert(p as nat, None));
        proof {
            Self::lemma_writers_kept(before, *self);
        }
        self.set_words(p, Some(0), Some((0, 0)), Some(0));
        proof {
            Self::lemma_words_written(before, *self, p as nat);
        }
        self.directory.set_msrs(p as u64, policy::default());
        self.directory.set_phase(p as u64, directory::Phase::Setup);
        proof {
            let q = p as nat;
            assert(before.part_wf(q));
            assert forall|i: nat| !#[trigger] before.present(q, i) by {
                if before.present(q, i) {
                    assert(before.entry_wf(q, i));
                }
            }
            assert forall|f: Frame| !#[trigger] before.owners_of(q).contains_key(f) by {
                if before.owners_of(q).contains_key(f) {
                    assert(before.owned_frame(q, f));
                }
            }
            assert forall|i: nat| !#[trigger] self.present(q, i) by {
                assert(!before.present(q, i));
            }
            assert forall|i: nat| !#[trigger] self.vps_of(q).contains_key(i) by {
                assert(before.vps_of(q).contains_key(i) == before.present(q, i));
            }
            assert forall|f: Frame| !#[trigger] self.owners_of(q).contains_key(f) by {
                assert(!before.owners_of(q).contains_key(f));
            }
            assert(self.part_wf(q));
            Self::lemma_others(before, *self, q);
            assert forall|q2: nat| #[trigger] self.part_wf(q2) by {
                if q2 != q {
                    assert(self.part_wf(q2));
                }
            }
            if let Some((hp, hi)) = self.held {
                assert(before.present(hp as nat, hi as nat));
            }
            assert forall|q2: nat, j: nat| #[trigger] self.present(q2, j) implies before.present(
                q2,
                j,
            ) by {}
            Self::lemma_bounds_kept(before, *self);
            proofs::lemma_default_keeps_no_page();
            proofs::lemma_default_keeps_no_tsc_page();
            assert forall|q2: int| 0 <= q2 < self.keeps@.len() implies #[trigger] self.keeps@[q2]
                == keeps_of(self.policy_of(q2 as nat)) by {
                if q2 != p {
                    assert(before.keeps@[q2] == keeps_of(before.policy_of(q2 as nat)));
                }
            }
        }
    }

    fn finalize(&mut self, p: u16) {
        let ghost before = *self;
        let ghost q = p as nat;
        let mut i: u32 = 0;
        while i < MAX_VPS as u32
            invariant
                i <= MAX_VPS,
                before.inv(),
                q == p,
                q < before.phases@.len(),
                before.phases@[q as int] == directory::Phase::Setup,
                self.directory == before.directory,
                self.phases@ == before.phases@,
                self.offsets@ == before.offsets@,
                self.pages@ == before.pages@,
                self.keeps@ == before.keeps@,
                self.tops@ == before.tops@,
                self.ptop == before.ptop,
                self.held == before.held,
                self.vps@ == before.vps@,
                self.owners@ == before.owners@,
                self.msrs@ == before.msrs@,
                self.entries@.len() == before.entries@.len(),
                forall|k: int|
                    0 <= k < before.entries@.len() && !(slot_key(q, 0) <= k < slot_key(q, 0)
                        + MAX_VPS) ==> #[trigger] self.entries@[k] == before.entries@[k],
                forall|j: nat|
                    i <= j < MAX_VPS ==> #[trigger] self.entries@[slot_key(q, j) as int]
                        == before.entries@[slot_key(q, j) as int],
                forall|j: nat|
                    j < i ==> #[trigger] self.entries@[slot_key(q, j) as int] == unclaimed(
                        before.entries@[slot_key(q, j) as int],
                    ),
                forall|j: nat|
                    j < i && #[trigger] before.present(q, j) && before.entry(q, j).apic
                        ==> self.started(
                        slot_key(q, j),
                        before.entry(q, j).slot.apic_id(),
                        before.vps_of(q)[j],
                    ),
            decreases MAX_VPS - i,
        {
            proof {
                proofs::lemma_key_range(q, i as nat, before.phases@.len());
                assert(before.part_wf(q));
                if before.present(q, i as nat) {
                    assert(before.entry_wf(q, i as nat));
                }
            }
            let ghost mid = *self;
            let k = key(p, i);
            let taken = self.entries[k].take();
            if let Some(mut e) = taken {
                if let Some(mut c) = e.claim.take() {
                    let ghost rec = c.record();
                    proof {
                        assert((rec.side is Some) == rec.apic) by {
                            reveal(side_wf);
                        }
                    }
                    // The VP's APIC side moves from its record into its slot, as the VP's view
                    // has it, before the VP can first be dispatched: the port keeps that write's
                    // entry of the slot's history.
                    if let Some(l) = c.get_mut().take_side() {
                        let (lock, history) = e.slot.local();
                        proof {
                            proofs::lemma_key(
                                lock.pred().vp.partition,
                                lock.pred().vp.index,
                                q,
                                i as nat,
                            );
                            assert(crate::apic::tied(l) && crate::apic::sourced(l.events@, q)) by {
                                reveal(side_wf);
                            }
                            proofs::lemma_agrees_side(before.vps_of(q)[i as nat], l);
                        }
                        let Tracked(mut seal) = c.take_seal();
                        let Tracked(start) = crate::apic::store(
                            lock,
                            history,
                            Some(l),
                            Tracked(&mut seal),
                        );
                        c.put_seal(Tracked(seal));
                        proof {
                            self.starts.borrow_mut().tracked_insert(k as nat, start);
                        }
                    }
                    proof {
                        proofs::lemma_side_moved::<B, M>(rec, None);
                    }
                    e.slot.park(c);
                }
                self.entries.set(k, Some(e));
            }
            proof {
                assert forall|k2: int|
                    0 <= k2 < before.entries@.len() && !(slot_key(q, 0) <= k2 < slot_key(q, 0)
                        + MAX_VPS) implies #[trigger] self.entries@[k2] == before.entries@[k2] by {
                    assert(k2 != k);
                }
                assert forall|j: nat|
                    i + 1 <= j < MAX_VPS implies #[trigger] self.entries@[slot_key(q, j) as int]
                    == before.entries@[slot_key(q, j) as int] by {
                    proofs::lemma_key_range(q, j, before.phases@.len());
                }
                assert forall|j: nat| j < i + 1 implies #[trigger] self.entries@[slot_key(
                    q,
                    j,
                ) as int] == unclaimed(before.entries@[slot_key(q, j) as int]) by {
                    proofs::lemma_key_range(q, j, before.phases@.len());
                }
                assert forall|j: nat|
                    j < i + 1 && #[trigger] before.present(q, j) && before.entry(
                        q,
                        j,
                    ).apic implies self.started(
                    slot_key(q, j),
                    before.entry(q, j).slot.apic_id(),
                    before.vps_of(q)[j],
                ) by {
                    if j < i {
                        assert(mid.started(
                            slot_key(q, j),
                            before.entry(q, j).slot.apic_id(),
                            before.vps_of(q)[j],
                        ));
                    }
                }
            }
            i += 1;
        }
        self.phases.set(p as usize, directory::Phase::Finalized);
        self.directory.set_phase(p as u64, directory::Phase::Finalized);
        proof {
            assert(before.part_wf(q));
            assert forall|j: nat| !#[trigger] self.holds_vp(q, j) by {
                if let Some((hp, hi)) = self.held {
                    if hp as nat == q {
                        assert(before.phases@[hp as int] == directory::Phase::Finalized);
                    }
                }
            }
            assert forall|j: nat|
                #![trigger self.vps_of(q).contains_key(j)]
                #![trigger self.present(q, j)]
                self.vps_of(q).contains_key(j) == self.present(q, j) by {
                assert(before.vps_of(q).contains_key(j) == before.present(q, j));
                if j < MAX_VPS {
                    assert(self.entries@[slot_key(q, j) as int] == unclaimed(
                        before.entries@[slot_key(q, j) as int],
                    ));
                }
            }
            assert forall|j: nat| #[trigger] self.present(q, j) implies self.entry_wf(q, j) by {
                assert(self.entries@[slot_key(q, j) as int] == unclaimed(
                    before.entries@[slot_key(q, j) as int],
                ));
                assert(before.present(q, j));
                assert(before.entry_wf(q, j));
            }
            assert forall|f: Frame| #[trigger]
                self.owners_of(q).contains_key(f) implies self.owned_frame(q, f) by {
                assert(before.owned_frame(q, f));
                let j = before.owners_of(q)[f];
                assert(self.entries@[slot_key(q, j) as int] == unclaimed(
                    before.entries@[slot_key(q, j) as int],
                ));
            }
            assert(self.part_wf(q));
            Self::lemma_others(before, *self, q);
            assert forall|q2: nat| #[trigger] self.part_wf(q2) by {
                if q2 != q {
                    assert(self.part_wf(q2));
                }
            }
            if let Some((hp, hi)) = self.held {
                assert(before.present(hp as nat, hi as nat));
                assert(hp as nat != q);
                proofs::lemma_key_range(hp as nat, hi as nat, before.phases@.len());
                proofs::lemma_key_range(q, 0, before.phases@.len());
                assert(self.entries@[slot_key(hp as nat, hi as nat) as int]
                    == before.entries@[slot_key(hp as nat, hi as nat) as int]);
            }
            assert forall|q2: nat, j: nat| #[trigger] self.present(q2, j) implies before.present(
                q2,
                j,
            ) by {
                proofs::lemma_key_range(q2, j, before.phases@.len());
                proofs::lemma_key_range(q, 0, before.phases@.len());
                if q2 == q {
                    assert(self.entries@[slot_key(q, j) as int] == unclaimed(
                        before.entries@[slot_key(q, j) as int],
                    ));
                } else {
                    assert(self.entries@[slot_key(q2, j) as int] == before.entries@[slot_key(
                        q2,
                        j,
                    ) as int]);
                }
            }
            assert forall|q2: nat, j: nat| #[trigger]
                self.parked(q2, j) == before.parked(q2, j) by {
                if q2 < before.phases@.len() && j < MAX_VPS {
                    proofs::lemma_key_range(q2, j, before.phases@.len());
                    proofs::lemma_key_range(q, 0, before.phases@.len());
                    if q2 == q {
                        assert(self.entries@[slot_key(q, j) as int] == unclaimed(
                            before.entries@[slot_key(q, j) as int],
                        ));
                    } else {
                        assert(self.entries@[slot_key(q2, j) as int] == before.entries@[slot_key(
                            q2,
                            j,
                        ) as int]);
                    }
                }
            }
            Self::lemma_bounds_kept(before, *self);
        }
    }

    fn close(&mut self, p: u16) {
        let ghost before = *self;
        proof {
            let q = p as nat;
            assert(before.part_wf(q));
            assert forall|i: nat| !#[trigger] before.present(q, i) by {
                if before.present(q, i) {
                    assert(before.vps_of(q).contains_key(i));
                    assert(before.vps_of(q).dom().contains(i));
                }
            }
        }
        self.phases.set(p as usize, directory::Phase::None);
        self.directory.set_phase(p as u64, directory::Phase::None);
        // The partition slot has no VPs: lower the high-water marks past the slots without any.
        self.tops.set(p as usize, 0);
        let mut top = self.ptop;
        while top > 0 && self.tops[top - 1] == 0
            invariant
                top <= self.ptop <= self.tops@.len(),
                forall|q: nat, j: nat| #[trigger]
                    before.present(q, j) ==> q < top && j < self.tops@[q as int],
            decreases top,
        {
            top -= 1;
        }
        self.ptop = top;
        proof {
            let q = p as nat;
            assert forall|f: Frame| !#[trigger] before.owners_of(q).contains_key(f) by {
                if before.owners_of(q).contains_key(f) {
                    assert(before.owned_frame(q, f));
                }
            }
            assert forall|i: nat| !#[trigger] self.present(q, i) by {
                assert(!before.present(q, i));
            }
            assert forall|i: nat| !#[trigger] self.vps_of(q).contains_key(i) by {
                assert(before.vps_of(q).contains_key(i) == before.present(q, i));
            }
            assert forall|f: Frame| !#[trigger] self.owners_of(q).contains_key(f) by {
                assert(!before.owners_of(q).contains_key(f));
            }
            assert(self.part_wf(q));
            Self::lemma_others(before, *self, q);
            assert forall|q2: nat| #[trigger] self.part_wf(q2) by {
                if q2 != q {
                    assert(self.part_wf(q2));
                }
            }
            if let Some((hp, hi)) = self.held {
                assert(before.present(hp as nat, hi as nat));
            }
            assert forall|q2: nat, j: nat| #[trigger] self.present(q2, j) implies q2 < self.ptop
                && j < self.tops@[q2 as int] by {
                assert(before.present(q2, j));
            }
            Self::lemma_keeps_writers_kept(before, *self);
        }
    }

    fn is_empty(&self, p: u16) -> (empty: bool) {
        proof {
            assert(self.part_wf(p as nat));
        }
        if p as usize >= self.phases.len() {
            proof {
                assert(self.vps_of(p as nat).dom() =~= Set::empty()) by {
                    assert forall|i: nat| !#[trigger] self.vps_of(p as nat).contains_key(i) by {
                        assert(!self.present(p as nat, i));
                    }
                }
            }
            return true;
        }
        let mut i: u32 = 0;
        while i < MAX_VPS as u32
            invariant
                i <= MAX_VPS,
                self.inv(),
                p < self.phases@.len(),
                forall|j: nat| j < i ==> !#[trigger] self.present(p as nat, j),
            decreases MAX_VPS - i,
        {
            proof {
                proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
            }
            if self.entries[key(p, i)].is_some() {
                proof {
                    assert(self.present(p as nat, i as nat));
                    assert(self.part_wf(p as nat));
                    assert(self.vps_of(p as nat).dom().contains(i as nat));
                }
                return false;
            }
            i += 1;
        }
        proof {
            assert(self.vps_of(p as nat).dom() =~= Set::empty()) by {
                assert forall|j: nat| !#[trigger] self.vps_of(p as nat).contains_key(j) by {
                    assert(self.vps_of(p as nat).contains_key(j) == self.present(p as nat, j));
                }
            }
        }
        true
    }

    fn exists(&self, p: u16, i: u32) -> (exists: bool) {
        proof {
            assert(self.part_wf(p as nat));
        }
        if (p as usize) < self.phases.len() && i < MAX_VPS as u32 {
            proof {
                proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
            }
            let r = self.entries[key(p, i)].is_some();
            proof {
                assert(r == self.present(p as nat, i as nat));
            }
            r
        } else {
            proof {
                assert(!self.present(p as nat, i as nat));
            }
            false
        }
    }

    fn vp_count(&self, p: u16) -> (n: u32) {
        let ghost vps = self.vps_of(p as nat).dom();
        proof {
            assert(self.part_wf(p as nat));
        }
        if p as usize >= self.phases.len() {
            proof {
                assert(vps =~= Set::<nat>::empty());
            }
            return 0;
        }
        let mut n: u32 = 0;
        let mut i: u32 = 0;
        proof {
            assert(vps.filter(|j: nat| j < 0) =~= Set::<nat>::empty());
        }
        while i < MAX_VPS as u32
            invariant
                i <= MAX_VPS,
                n <= i,
                self.inv(),
                p < self.phases@.len(),
                vps == self.vps_of(p as nat).dom(),
                n == vps.filter(|j: nat| j < i).len(),
            decreases MAX_VPS - i,
        {
            proof {
                proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
                assert(self.part_wf(p as nat));
                let (below, next) = (vps.filter(|j: nat| j < i), vps.filter(|j: nat| j < i + 1));
                if self.present(p as nat, i as nat) {
                    assert(next =~= below.insert(i as nat));
                } else {
                    assert(next =~= below);
                }
            }
            if self.entries[key(p, i)].is_some() {
                n += 1;
            }
            i += 1;
        }
        proof {
            assert(vps.filter(|j: nat| j < MAX_VPS) =~= vps);
        }
        n
    }

    fn empty_destinations(&self, p: u16) -> u64 {
        self.directory.empty_destinations(p as u64)
    }

    fn vp_frames(&self, p: u16) -> (n: u64) {
        let ghost owners = self.owners_of(p as nat);
        proof {
            assert(self.part_wf(p as nat));
            assert(spec::below(owners, 0) =~= Set::<Frame>::empty());
        }
        if p as usize >= self.phases.len() {
            proof {
                assert(owners.dom() =~= Set::<Frame>::empty());
            }
            return 0;
        }
        let mut n: u64 = 0;
        let mut i: u32 = 0;
        while i < MAX_VPS as u32
            invariant
                i <= MAX_VPS,
                n <= i as u64 * VP_FRAMES,
                self.inv(),
                p < self.phases@.len(),
                owners == self.owners_of(p as nat),
                spec::below(owners, i as nat).finite(),
                n as nat == spec::below(owners, i as nat).len(),
            decreases MAX_VPS - i,
        {
            proof {
                proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
                Self::lemma_frames_below(*self, p as nat, i as nat);
            }
            if self.entries[key(p, i)].is_some() {
                n += VP_FRAMES;
            }
            i += 1;
        }
        proof {
            assert(spec::below(owners, MAX_VPS as nat) =~= owners.dom()) by {
                assert forall|f: Frame| #[trigger] owners.contains_key(f) implies owners[f]
                    < MAX_VPS by {
                    assert(self.owned_frame(p as nat, f));
                }
            }
        }
        n
    }

    fn stats(&self, p: u16, i: u32) -> VpStats {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
        }
        let s = self.directory.slot(p as u64, i as u64).stats();
        VpStats {
            dispatches: s.dispatches,
            vmm_exits: s.vmm_exits,
            interrupted: s.interrupted,
            hv_exits: s.hv_exits,
        }
    }

    fn in_run_page(&self, frame: u64) -> (r: bool) {
        let mut p: usize = 0;
        while p < self.ptop
            invariant
                p <= self.ptop,
                self.inv(),
                forall|q: nat, j: nat|
                    q < p && #[trigger] self.vps_of(q).contains_key(j) ==> !self.vps_of(
                        q,
                    )[j].run_page.contains(frame as nat),
            decreases self.ptop - p,
        {
            proof {
                assert(self.part_wf(p as nat));
            }
            let top = self.tops[p];
            let mut i: u32 = 0;
            while i < top
                invariant
                    i <= top <= MAX_VPS,
                    top == self.tops@[p as int],
                    p < self.ptop,
                    self.inv(),
                    self.part_wf(p as nat),
                    forall|j: nat|
                        j < i && #[trigger] self.vps_of(p as nat).contains_key(j) ==> !self.vps_of(
                            p as nat,
                        )[j].run_page.contains(frame as nat),
                decreases top - i,
            {
                proof {
                    proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
                }
                if let Some(e) = &self.entries[key(p as u16, i)] {
                    proof {
                        assert(self.present(p as nat, i as nat));
                        assert(self.entry_wf(p as nat, i as nat));
                    }
                    if e.run_page[0] == frame || e.run_page[1] == frame {
                        proof {
                            assert(self.vps(p as nat).contains_key(i as nat));
                            assert(self.vps(p as nat)[i as nat].run_page.contains(frame as nat));
                        }
                        return true;
                    }
                }
                i += 1;
            }
            proof {
                assert forall|j: nat| #[trigger]
                    self.vps_of(p as nat).contains_key(j) implies !self.vps_of(
                    p as nat,
                )[j].run_page.contains(frame as nat) by {
                    assert(self.present(p as nat, j));
                }
            }
            p += 1;
        }
        proof {
            assert forall|q: nat, j: nat| #[trigger] self.vps(q).contains_key(j) implies !self.vps(
                q,
            )[j].run_page.contains(frame as nat) by {
                assert(self.part_wf(q));
                assert(self.present(q, j));
            }
        }
        false
    }

    #[allow(clippy::manual_map, reason = "Verus doesn't prove what Option::map returns here")]
    fn create(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        nested_root: (u64, Tracked<CurrentRoot<'_>>),
        run_page: [u64; 2],
        apic: Option<u64>,
    ) -> (r: Result<(), (NoMemory, Tracked<NestedRoot>)>) {
        let ghost before = *self;
        let ghost fbefore = frames@;
        proof {
            assert(before.part_wf(p as nat));
            assert(!before.present(p as nat, i as nat));
        }
        let (root, Tracked(token)) = nested_root;
        let t = match take_frames(frames, p) {
            Some(t) => t,
            None => return Err((NoMemory, Tracked(token.keep()))),
        };
        let (record_at, block_at, xsave_at, cpuid_at) = (
            t[0] << 12,
            t[1] << 12,
            t[2] << 12,
            t[3] << 12,
        );
        proof {
            proofs::lemma_address(t[0]);
            let w = M::caps().phys_width;
            assert(root >> w == 0) by (bit_vector)
                requires
                    root < 1u64 << w,
                    w < 64,
            ;
        }
        // SAFETY: the frames were just taken from the pool for these records, one each.
        let xsave_perm = unsafe { M::take::<XsaveArea>(xsave_at) };
        // SAFETY: as above.
        let cpuid_perm = unsafe { M::take::<CpuidTable>(cpuid_at) };
        let side = match apic {
            Some(rate) => Some(Local::power_up(i).with_clock(rate)),
            None => None,
        };
        // SAFETY: as above, for the control block's region.
        let record = unsafe {
            regs::build::<B, M>(
                block_at,
                (root, Tracked(token.keep())),
                self.directory.own_tags(),
                p,
                i,
                run_page,
                xsave_at,
                xsave_perm,
                cpuid_at,
                cpuid_perm,
                side,
            )
        };
        let ghost rec = record;
        // SAFETY: as above, for the record.
        let Tracked(mut perm): Tracked<PointsTo<Record<B>>> = unsafe {
            M::take::<Record<B>>(record_at)
        };
        ptr_mut_write(M::exec_page::<Record<B>>(record_at), Tracked(&mut perm), record);
        let slot = self.directory.slot(p as u64, i as u64);
        match slot.create(record_at, Tracked(perm)) {
            Ok((claim, mark, words)) => {
                let k = key(p, i);
                proof {
                    proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
                }
                self.entries.set(
                    k,
                    Some(
                        Entry {
                            slot,
                            frames: t,
                            run_page,
                            limits: policy::RESET_LIMITS,
                            apic: apic.is_some(),
                            claim: Some(claim),
                            shut: false,
                            stale: false,
                            token: Tracked(None),
                            deadline: 0,
                            cr8: 0,
                            mark,
                            seal: Tracked(None),
                            words,
                        },
                    ),
                );
                if self.tops[p as usize] <= i {
                    self.tops.set(p as usize, i + 1);
                }
                if self.ptop <= p as usize {
                    self.ptop = p as usize + 1;
                }
                let ghost vp = new_vp(run_page, apic, i as nat);
                self.vps = Ghost(
                    self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp)),
                );
                self.owners = Ghost(
                    self.owners@.insert(
                        p as nat,
                        self.owners_of(p as nat).insert(t[0] as nat, i as nat).insert(
                            t[1] as nat,
                            i as nat,
                        ).insert(t[2] as nat, i as nat).insert(t[3] as nat, i as nat),
                    ),
                );
                proof {
                    let (q, j) = (p as nat, i as nat);
                    lemma_limits_reset();
                    xsave::spec::lemma_table_ok(Map::empty(), rec);
                    lemma_agrees_new_vp(run_page, apic, j, xsave::RESET_FEATURES, rec);
                    assert(side_wf(rec.side, rec.apic, q)) by {
                        reveal(side_wf);
                        reveal(crate::apic::sourced);
                    }
                    assert(side_view(vp.regs, vp.activity, rec.side)) by {
                        if let Some(l) = rec.side {
                            proofs::lemma_view_created(i, l);
                        } else {
                            reveal(side_view);
                        }
                    }
                    assert(stage_b(vp) == apic is Some);
                    assert forall|m: int| 0 <= m < 4 implies !before.owners_of(q).contains_key(
                        #[trigger] t[m] as nat,
                    ) by {
                        if before.owners_of(q).contains_key(t[m] as nat) {
                            assert(pool_of(fbefore, q).contains(t[m] as nat));
                        }
                    }
                    proofs::lemma_parked::<B, M>(rec);
                    directory::proofs::lemma_vp_of(q, j);
                    assert(self.entry_wf(q, j));
                    Self::lemma_bounds_grown(before, *self, q, j);
                    Self::lemma_created(before, *self, q, j, vp);
                    Self::lemma_parked_kept(before, *self, q, j);
                    let (from, to) = (before.owners_of(q).dom(), self.owners_of(q).dom());
                    assert forall|f: Frame| #[trigger]
                        to.contains(f) && !from.contains(f) implies fbefore.contains_key(f)
                        && fbefore[f] == (FrameState::HvPool { user: None }) by {
                        assert(frame_set(t).contains(f));
                    }
                    assert(retabled(fbefore, frames@, q, from, to));
                    Self::lemma_writers_kept(before, *self);
                }
                Ok(())
            },
            Err(back) => {
                // The slot gives the record back, which holds the VP's token, and its block, which
                // no CPU runs, goes before its frames do.
                let Tracked(mut perm) = back;
                let page = M::exec_page::<Record<B>>(record_at);
                let mut record = ptr_mut_read(page, Tracked(&mut perm));
                let root = record.take_root();
                M::retire(record.block);
                release_frames(frames, p, t);
                proof {
                    assert(frames@ =~= fbefore);
                }
                Err((NoMemory, root))
            },
        }
    }

    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32, me: u32) -> (r: Result<
        Tracked<NestedRoot>,
        Running,
    >) {
        let ghost before = *self;
        let ghost fbefore = frames@;
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        let e = match self.entries[k].take() {
            Some(e) => e,
            None => unreached(),
        };
        let Entry {
            slot: s,
            frames: owned,
            run_page: rp,
            limits: lim,
            apic: stage,
            claim: cl,
            shut: sh,
            stale: st,
            token: tok,
            deadline: dl,
            cr8: c8,
            mark: mk,
            seal: sl,
            words: wm,
        } = e;
        let mut claim = match cl {
            Some(c) => c,
            None => if sh {
                let Tracked(opt) = tok;
                let tracked t = opt.tracked_unwrap();
                s.hold_shut(Tracked(t))
            } else {
                match s.hold(me as u64) {
                    Ok(c) => c,
                    Err(Observed::Running { cpu }) => {
                        self.entries.set(
                            k,
                            Some(
                                Entry {
                                    slot: s,
                                    frames: owned,
                                    run_page: rp,
                                    limits: lim,
                                    apic: stage,
                                    claim: None,
                                    shut: sh,
                                    stale: st,
                                    token: tok,
                                    deadline: dl,
                                    cr8: c8,
                                    mark: mk,
                                    seal: sl,
                                    words: wm,
                                },
                            ),
                        );
                        proof {
                            assert(self.entries@ =~= before.entries@);
                            Self::lemma_unchanged(before, *self);
                            Self::lemma_keeps_writers_kept(before, *self);
                        }
                        return Err(Running { cpu: cpu as u32 });
                    },
                    Err(_) => {
                        M::stop();
                        unreached()
                    },
                }
            },
        };
        // The VP's token goes back to the caller, so its record can't be parked or entered again.
        proof {
            proofs::lemma_parked::<B, M>(claim.record());
            directory::proofs::lemma_vp_of(p as nat, i as nat);
        }
        let root = claim.get_mut().take_root();
        // The claim takes the seal of the VP's APIC side from the entry, unless it has it, as in
        // setup. The side's write of none comes before the slot's discard, which gives the slot
        // back the seal: the port holds the slot until then, so no dispatch runs the VP, and
        // senders find no side either way.
        claim.fill_seal(sl);
        let apic = claim.get().apic;
        if apic {
            let (lock, history) = s.local();
            let Tracked(mut seal) = claim.take_seal();
            let _ = crate::apic::store(lock, history, None, Tracked(&mut seal));
            claim.put_seal(Tracked(seal));
        }
        let (at, Tracked(mut perm)) = s.discard(claim, mk, wm);
        // The block, which no CPU runs, goes before its frames do.
        let record = ptr_mut_read(M::exec_page::<Record<B>>(at), Tracked(&mut perm));
        M::retire(record.block);
        proof {
            let q = p as nat;
            assert(before.owns_frame(q, owned[0], i as nat));
            assert(before.owns_frame(q, owned[1], i as nat));
            assert(before.owns_frame(q, owned[2], i as nat));
            assert(before.owns_frame(q, owned[3], i as nat));
            assert forall|j: int| 0 <= j < 4 implies fbefore.contains_key(
                #[trigger] owned[j] as nat,
            ) && fbefore[owned[j] as nat] == (FrameState::HvPool { user: Some(q) }) by {
                assert(pool_of(fbefore, q).contains(owned[j] as nat));
            }
        }
        release_frames(frames, p, owned);
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).remove(i as nat)));
        self.owners = Ghost(
            self.owners@.insert(p as nat, self.owners_of(p as nat).remove_keys(frame_set(owned))),
        );
        proof {
            let q = p as nat;
            Self::lemma_deleted(before, *self, q, i as nat);
            Self::lemma_parked_kept(before, *self, q, i as nat);
            let (from, to) = (before.owners_of(q).dom(), self.owners_of(q).dom());
            assert(to =~= from.difference(frame_set(owned)));
            assert(retabled(fbefore, frames@, q, from, to));
            assert(self.vps(q).is_empty() ==> self.metadata(q).is_empty());
        }
        Ok(root)
    }

    fn hold(&mut self, p: u16, i: u32, me: u32) -> (r: Result<(), Running>) {
        let ghost before = *self;
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        let mut e = match self.entries[k].take() {
            Some(e) => e,
            None => unreached(),
        };
        if e.shut {
            // The VP is parked shut: its token redeems the record that was parked, which no
            // dispatch ran since. A view that the port parked agrees with it, and stays, events
            // included: IPIs may still pend at a stage B VP's side, which the call that revives
            // the VP reads.
            let Entry {
                slot: s,
                frames: owned,
                run_page: rp,
                limits: lim,
                apic: stage,
                claim: _,
                shut: _,
                stale: stale_view,
                token: tok,
                deadline: mut dl,
                cr8: mut c8,
                mark: mark_token,
                seal: mut seal_token,
                words: words_token,
            } = e;
            let Tracked(opt) = tok;
            let tracked t = opt.tracked_unwrap();
            let Tracked(mut mk) = mark_token;
            let Tracked(mut wm) = words_token;
            let mut c = s.hold_shut(Tracked(t));
            // No write but SetVpCpuid's, which sets the entry's limits too, changes a record's
            // limits, and none changes its stage. The parked record went through a dispatch's run,
            // and its `Host`, since the port last held it, so a mismatch is the directory's or the
            // glue's.
            if !c.get().limits.same(&lim) || c.get().apic != stage {
                M::stop();
            }
            let ghost vp = before.vps_of(p as nat)[i as nat];
            let ghost mut vp2 = vp;
            // A stale view hasn't seen the run that shut the VP down: the record and the APIC
            // side, or a stage A VP's event words, give it. The side's hold marks the side, which
            // the run left dirty, and leaves it not halted if the record shut down, as the run's
            // dispatch did.
            if stale_view {
                if c.get().apic {
                    let activity = c.get().block.activity();
                    let shut = matches!(activity, hv_virt::guest::Activity::Shutdown);
                    let ((d, cr8), Ghost(l)) = side(
                        s,
                        Ghost(p as nat),
                        Ghost(i as nat),
                        shut,
                        Tracked(&mut mk),
                        &mut seal_token,
                    );
                    dl = d;
                    c8 = cr8;
                    proof {
                        vp2 = refreshed_b(vp, lim.features, c.record(), l);
                        lemma_refreshed_b(vp, lim.features, c.record(), l);
                    }
                } else {
                    s.look(&mut c, Tracked(&mut wm));
                    proof {
                        let events = wm.value().events;
                        let fresh = refreshed(vp, lim.features, c.record());
                        vp2 = Vp { events, ..fresh };
                        lemma_refreshed(vp, lim.features, c.record());
                        lemma_agrees_events(fresh, events, lim.features, c.record());
                    }
                }
            }
            self.entries.set(
                k,
                Some(
                    Entry {
                        slot: s,
                        frames: owned,
                        run_page: rp,
                        limits: lim,
                        apic: stage,
                        claim: Some(c),
                        shut: false,
                        stale: false,
                        token: Tracked(None),
                        deadline: dl,
                        cr8: c8,
                        mark: Tracked(mk),
                        seal: seal_token,
                        words: Tracked(wm),
                    },
                ),
            );
            self.held = Some((p, i));
            self.vps = Ghost(
                self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)),
            );
            proof {
                assert(self.entry_wf(p as nat, i as nat));
                Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
                Self::lemma_keeps_writers_kept(before, *self);
                proofs::lemma_from_child(vp2.events, p as nat);
            }
            return Ok(());
        }
        match e.slot.hold(me as u64) {
            Ok(mut c) => {
                // The port keeps the seal of the VP's APIC side while it holds the VP.
                let Tracked(t) = c.take_seal();
                e.seal = Tracked(Some(t));
                // As above, for a record that a dispatch parked.
                if !c.get().limits.same(&e.limits) || c.get().apic != e.apic {
                    M::stop();
                }
                let ghost vp = before.vps_of(p as nat)[i as nat];
                let ghost mut vp2 = refreshed(vp, e.limits.features, c.record());
                if c.get().apic {
                    let activity = c.get().block.activity();
                    let shut = matches!(activity, hv_virt::guest::Activity::Shutdown);
                    let ((d, cr8), Ghost(l)) = side(
                        e.slot,
                        Ghost(p as nat),
                        Ghost(i as nat),
                        shut,
                        Tracked(e.mark.borrow_mut()),
                        &mut e.seal,
                    );
                    e.deadline = d;
                    e.cr8 = cr8;
                    proof {
                        vp2 = refreshed_b(vp, e.limits.features, c.record(), l);
                        lemma_refreshed_b(vp, e.limits.features, c.record(), l);
                    }
                } else {
                    e.slot.look(&mut c, Tracked(e.words.borrow_mut()));
                    proof {
                        let events = e.words@.value().events;
                        let fresh = refreshed(vp, e.limits.features, c.record());
                        vp2 = Vp { events, ..fresh };
                        lemma_refreshed(vp, e.limits.features, c.record());
                        lemma_agrees_events(fresh, events, e.limits.features, c.record());
                    }
                }
                e.claim = Some(c);
                self.entries.set(k, Some(e));
                self.held = Some((p, i));
                self.vps = Ghost(
                    self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)),
                );
                proof {
                    assert(self.entry_wf(p as nat, i as nat));
                    Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
                    Self::lemma_keeps_writers_kept(before, *self);
                    proofs::lemma_from_child(vp2.events, p as nat);
                }
                Ok(())
            },
            Err(Observed::Running { cpu }) => {
                self.entries.set(k, Some(e));
                proof {
                    assert(self.entries@ =~= before.entries@);
                    Self::lemma_unchanged(before, *self);
                    Self::lemma_keeps_writers_kept(before, *self);
                }
                Err(Running { cpu: cpu as u32 })
            },
            Err(_) => {
                M::stop();
                unreached()
            },
        }
    }

    fn release(&mut self) {
        let ghost before = *self;
        let (p, i) = match self.held {
            Some(h) => h,
            None => unreached(),
        };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        let mut e = match self.entries[k].take() {
            Some(e) => e,
            None => unreached(),
        };
        if let Some(c) = e.claim.take() {
            // A VP that a triple fault shut down parks shut: no dispatch takes it until a call
            // revives it, and the port keeps the token for the record.
            let a = c.get().block.activity();
            proof {
                lemma_agrees(before.vps_of(p as nat)[i as nat], e.limits.features, c.record());
            }
            if let hv_virt::guest::Activity::Shutdown = a {
                let Tracked(t) = e.slot.park_shut(c, Tracked(e.mark.borrow()));
                e.shut = true;
                e.stale = false;
                e.token = Tracked(Some(t));
            } else {
                // The seal of the VP's APIC side goes back to its slot with the record.
                let mut c = c;
                let tracked t = e.seal.borrow_mut().tracked_take();
                c.put_seal(Tracked(t));
                e.slot.park(c);
            }
        }
        self.entries.set(k, Some(e));
        self.held = None;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp)));
        proof {
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp);
            Self::lemma_keeps_writers_kept(before, *self);
            Self::lemma_same_view(before, p as nat, i as nat);
        }
    }

    fn park_shut(&mut self, p: u16, i: u32, c: Claim<Record<B>, M>) {
        let ghost before = *self;
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        let mut e = match self.entries[k].take() {
            Some(e) => e,
            None => unreached(),
        };
        if e.shut {
            // A dispatch ran the VP, so it wasn't parked shut.
            M::stop();
        }
        let mut c = c;
        // The entry keeps the seal of the VP's APIC side, which the dispatch gave back to the
        // claim, while the VP is parked shut.
        let Tracked(sl) = c.take_seal();
        e.seal = Tracked(Some(sl));
        let Tracked(t) = e.slot.park_shut(c, Tracked(e.mark.borrow()));
        e.shut = true;
        e.stale = true;
        e.token = Tracked(Some(t));
        self.entries.set(k, Some(e));
        let ghost vp = before.vps_of(p as nat)[i as nat];
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp)));
        proof {
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp);
            Self::lemma_keeps_writers_kept(before, *self);
            Self::lemma_same_view(before, p as nat, i as nat);
        }
    }

    fn copy_registers(&self, p: u16, i: u32, page: &mut Page) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
        }
        if let Some(e) = &self.entries[key(p, i)] {
            M::read_root(e.run_page[1], page);
        }
    }

    fn rewrite_page(&self, p: u16, i: u32) -> (r: Ghost<Seq<u8>>) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
        }
        let rec = self.record(p, i);
        proof {
            proofs::lemma_parked::<B, M>(*rec);
        }
        // A stage B VP's CR8 is the class of the TPR that its APIC side holds, which its entry
        // keeps as the view has it, rather than its record's.
        let cr8 = if rec.apic {
            match &self.entries[key(p, i)] {
                Some(e) => e.cr8,
                None => unreached(),
            }
        } else {
            rec.cr8 as u64
        };
        // SAFETY: CreateVp checked that the VP's run page is the root's RAM, and the partition
        // table keeps it the root's while the VP exists (`in_run_page`).
        let r = unsafe { page::show::<B, M>(rec, cr8) };
        proof {
            let vp = self.vps_of(p as nat)[i as nat];
            lemma_agrees(vp, self.entry(p as nat, i as nat).limits.features, *rec);
            assert(known_register(name::CR8.0 as nat));
            page::lemma_page_cr8(vp);
            page::lemma_shows_view(r@, *rec, cr8, vp);
        }
        r
    }

    fn get(&self, p: u16, i: u32, n: u32) -> (value: u128) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
        }
        let features = self.features(p, i);
        let rec = self.record(p, i);
        proof {
            proofs::lemma_parked::<B, M>(*rec);
        }
        if n == name::TSC_DEADLINE.0 && rec.apic {
            // A stage B VP's deadline isn't its record's: the entry keeps it as the view has it.
            return match &self.entries[key(p, i)] {
                Some(e) => e.deadline as u128,
                None => unreached(),
            };
        }
        regs::get::<B, M>(rec, features, n, Ghost(self.vps_of(p as nat)[i as nat]))
    }

    fn get_apic(&mut self, p: u16, i: u32) -> (r: ApicRegs) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        if matches!(self.phases[p as usize], directory::Phase::Setup) {
            // In setup, the VP's record holds its APIC side, which only the port's calls reach:
            // the read takes effect at the call, and the view, which holds the side, stays.
            proof {
                reveal(side_wf);
            }
            let values = match &self.record(p, i).side {
                Some(l) => l.values(),
                None => unreached(),
            };
            proof {
                let l = self.entry(p as nat, i as nat).claim->Some_0.record().side->Some_0;
                reveal(side_view);
                assert forall|n: nat| #[trigger] apic_held(n) implies values.value(n) == apic_read(
                    vp,
                    n,
                ) by {
                    assert(side_held(n));
                    crate::apic::regs::setup::lemma_reads_read(vp, view_of(Some(l))->Some_0, n);
                }
                Self::lemma_same_view(before, p as nat, i as nat);
                proofs::lemma_from_child(vp.events, p as nat);
            }
            return values;
        }
        let ghost features = self.entry(p as nat, i as nat).limits.features;
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        // GetVpRegisters reads a shut-down VP's internal activity state as 0, as hv-spec derives it
        // from the activity, which only the record holds. Such a VP's view keeps its registers but
        // its vLAPIC's, which the side's replace.
        let shut = matches!(self.record(p, i).block.activity(), hv_virt::guest::Activity::Shutdown);
        let k = key(p, i);
        let (mut values, d, Ghost(l)) = match &mut self.entries[k] {
            Some(e) => side_values(
                e.slot,
                Ghost(p as nat),
                Ghost(i as nat),
                Tracked(e.mark.borrow_mut()),
                &mut e.seal,
            ),
            None => unreached(),
        };
        let ghost read = values;
        if shut {
            values.activity = 0;
        }
        if let Some(e) = &mut self.entries[k] {
            e.deadline = d;
            e.cr8 = values.cr8;
        }
        let ghost vp2 = refreshed_side(vp, features, rec, l);
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            lemma_agrees(vp, features, rec);
            lemma_refreshed_side(vp, features, rec, l);
            lemma_agrees(vp2, features, rec);
            assert(shut == (vp2.activity is Shutdown));
            assert(side_held(name::CR8.0 as nat));
            assert forall|n: nat| #[trigger] apic_held(n) implies values.value(n) == apic_read(
                vp2,
                n,
            ) by {
                assert(side_held(n));
                assert(read.value(n) == side_read(l, n));
                crate::apic::regs::fold::lemma_read_side(vp2, side_base(vp, features, rec), l, n);
                if n == name::INTERNAL_ACTIVITY_STATE.0 {
                    if !shut {
                        assert(vp2.activity == l.activity);
                    }
                } else {
                    assert(values.value(n) == read.value(n));
                }
            }
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
            proofs::lemma_from_child(vp2.events, p as nat);
        }
        values
    }

    #[verifier::spinoff_prover]
    fn set_apic(&mut self, p: u16, i: u32, entries: &[(u32, u128)]) -> (r: (bool, Ghost<Vp>)) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        let ghost n = entries@.len();
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let ghost features = self.entry(p as nat, i as nat).limits.features;
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        let ghost slot = self.entry(p as nat, i as nat).slot;
        // The VP's physical-address width, from its CPUID table, capped at 63, as hv-spec's
        // `exit::maxphyaddr` has it.
        let physical = self.limits(p, i).physical;
        let width: u64 = if physical > 63 {
            63
        } else {
            physical as u64
        };
        proof {
            // Only the width: the limits say more of the CPUID table than this proof needs.
            assert(width as nat == maxphyaddr(vp)) by {
                policy::spec::lemma_limits_ok(vp.cpuid, self.entry(p as nat, i as nat).limits);
            }
        }
        if matches!(self.phases[p as usize], directory::Phase::Setup) {
            let ok = self.set_setup_apic(p, i, entries, width);
            proof {
                proofs::lemma_from_child(vp.events, p as nat);
            }
            return (ok, Ghost(vp));
        }
        // Once the partition is finalized, the write takes effect in one write hold of the side's
        // lock, on the view refreshed from the side as the hold found it, since IPIs may have
        // changed it since the view last read it: a shut-down VP's view keeps its registers but
        // its vLAPIC's. A write of the internal activity state revives a shut-down VP, whose record
        // holds its shutdown.

        let k = key(p, i);
        let shut = matches!(self.record(p, i).block.activity(), hv_virt::guest::Activity::Shutdown);
        let revive = shut && crate::apic::regs::writes_activity(entries);
        let (ok, (d, class), Ghost(found), Ghost(after)) = match &mut self.entries[k] {
            Some(e) => side_write(
                e.slot,
                Ghost(p as nat),
                Ghost(i as nat),
                entries,
                width,
                Ghost(shut),
                Tracked(e.mark.borrow_mut()),
                &mut e.seal,
            ),
            None => unreached(),
        };
        let ghost found_view = refreshed_side(vp, features, rec, found);
        proof {
            lemma_agrees(vp, features, rec);
            lemma_refreshed_side(vp, features, rec, found);
            lemma_refreshed_side(vp, features, rec, after);
            crate::apic::regs::fold::lemma_fold(
                found_view,
                side_base(vp, features, rec),
                found,
                width,
                entries@,
            );
        }
        let ghost vp2 = if ok {
            let (w, act) = apic_fold(found_view, entries@, n)->Some_0;
            apic_written(found_view, w, act)
        } else {
            found_view
        };
        if let Some(Entry { claim: Some(c), limits, deadline, cr8, .. }) = &mut self.entries[k] {
            *deadline = d;
            *cr8 = class;
            if ok && revive {
                revive_record::<B, M>(
                    c.get_mut(),
                    limits.features,
                    Ghost((slot.key(), slot.tag())),
                    Ghost(refreshed_side(vp, features, rec, after)),
                    Ghost(vp2.activity),
                );
            }
        }
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            lemma_agrees(vp, features, rec);
            lemma_agrees(found_view, features, rec);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
            proofs::lemma_from_child(found_view.events, p as nat);
        }
        (ok, Ghost(found_view))
    }

    fn get_apic_state(&mut self, p: u16, i: u32) -> (r: [u32; APIC_STATE_DWORDS]) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            assert(before.held_wf());
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let tsc = M::tsc();
        if matches!(self.phases[p as usize], directory::Phase::Setup) {
            proof {
                reveal(side_wf);
                reveal(side_view);
            }
            let l = self.record(p, i).side.as_ref().unwrap();
            let state = l.state(tsc);
            proof {
                l.vlapic.lemma_wf();
                l.vlapic.lemma_ids();
                crate::apic::proofs::lemma_tied_view(*l);
                crate::apic::state::model::lemma_state_of(
                    vp,
                    view_of(Some(*l))->Some_0,
                    state@,
                    tsc,
                );
                Self::lemma_same_view(before, p as nat, i as nat);
                proofs::lemma_from_child(vp.events, p as nat);
            }
            return state;
        }
        let ghost features = self.entry(p as nat, i as nat).limits.features;
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        // The state and the view come from the same hold, since IPIs may have pended events since
        // the view last read the side. As in `get_apic`, a shut-down VP's view keeps its registers
        // but its vLAPIC's.
        let k = key(p, i);
        let (state, (d, class), Ghost(l)) = match &mut self.entries[k] {
            Some(e) => side_state(
                e.slot,
                Ghost(p as nat),
                Ghost(i as nat),
                tsc,
                Tracked(e.mark.borrow_mut()),
                &mut e.seal,
            ),
            None => unreached(),
        };
        if let Some(e) = &mut self.entries[k] {
            e.deadline = d;
            e.cr8 = class;
        }
        let ghost vp2 = refreshed_side(vp, features, rec, l);
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            lemma_agrees(vp, features, rec);
            lemma_refreshed_side(vp, features, rec, l);
            lemma_agrees(vp2, features, rec);
            crate::apic::regs::fold::lemma_side_regs(side_base(vp, features, rec), l);
            crate::apic::state::model::lemma_holds_reads(vp2.regs, l);
            crate::apic::state::model::lemma_state_of(vp2, l, state@, tsc);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
            proofs::lemma_from_child(vp2.events, p as nat);
        }
        state
    }

    fn set_apic_state(&mut self, p: u16, i: u32, s: &[u32; APIC_STATE_DWORDS], take: bool) -> (r: (
        bool,
        Ghost<Vp>,
        Ghost<u64>,
    )) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            assert(before.held_wf());
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let tsc = M::tsc();
        if matches!(self.phases[p as usize], directory::Phase::Setup) {
            let ok = self.set_setup_state(p, i, s, take, tsc);
            proof {
                proofs::lemma_from_child(vp.events, p as nat);
            }
            return (ok, Ghost(vp), Ghost(tsc));
        }
        let ghost features = self.entry(p as nat, i as nat).limits.features;
        let ghost rec = self.entry(p as nat, i as nat).claim->Some_0.record();
        let k = key(p, i);
        // The write, or the check alone, takes effect in one write hold of the side's lock, on the
        // view refreshed from the side as the hold found it, as `set_apic`'s. The side drops its
        // latched INIT and SIPI if it takes the state, and the record, which holds only whether the
        // VP shut down, doesn't change.

        let (ok, (d, class), Ghost(found), Ghost(after)) = match &mut self.entries[k] {
            Some(e) => side_set_state(
                e.slot,
                Ghost(p as nat),
                Ghost(i as nat),
                tsc,
                s,
                take,
                Tracked(e.mark.borrow_mut()),
                &mut e.seal,
            ),
            None => unreached(),
        };
        if let Some(e) = &mut self.entries[k] {
            e.deadline = d;
            e.cr8 = class;
        }
        let ghost found_view = refreshed_side(vp, features, rec, found);
        let ghost vp2 = refreshed_side(vp, features, rec, after);
        proof {
            lemma_agrees(vp, features, rec);
            lemma_refreshed_side(vp, features, rec, found);
            lemma_refreshed_side(vp, features, rec, after);
            crate::apic::state::model::lemma_state_set(
                found_view,
                side_base(vp, features, rec),
                found,
                s@,
                tsc,
            );
        }
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            lemma_agrees(vp, features, rec);
            lemma_agrees(found_view, features, rec);
            lemma_agrees(vp2, features, rec);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
            proofs::lemma_from_child(found_view.events, p as nat);
        }
        (ok, Ghost(found_view), Ghost(tsc))
    }

    fn tsc(&self) -> u64 {
        M::tsc()
    }

    fn translate<A: AddressSpace>(
        &self,
        space: &A,
        p: u16,
        i: u32,
        dirty: &[(u32, u128)],
        gva_page: u64,
        flags: u64,
    ) -> (r: (u32, u64)) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        let features = self.features(p, i);
        let rec = self.record(p, i);
        proof {
            proofs::lemma_parked::<B, M>(*rec);
        }
        let mem = SpaceMemory::new(space, M::ram());
        let ghost vp = self.vps_of(p as nat)[i as nat];
        let pkru = xsave::pkru::<B, M>(rec, features, Ghost(vp));
        let regs = VpRegs::of::<B, M>(rec, pkru, dirty);
        let r = translate_gva(self.paging.features(), &mem, &regs, gva_page, flags);
        proof {
            lemma_agrees(vp, features, *rec);
            xsave::spec::lemma_features_ok(vp.cpuid, features);
            translate::proofs::lemma_translated(
                &mem,
                vp,
                *rec,
                features,
                pkru,
                dirty@,
                gva_page,
                flags,
                r,
            );
            assert forall|a: u64, v: u64| mem.ram().gave(a, v) implies #[trigger] Self::gave(
                a,
                v,
            ) by {
                assert(mem.ram().gave(a, v));
            }
            translate::proofs::lemma_read_through(&mem, |a: u64, v: u64| Self::gave(a, v));
        }
        r
    }

    fn set_tsc_offset(&mut self, p: u16, offset: u64) {
        if self.offsets[p as usize] == offset {
            return;
        }
        let ghost before = *self;
        self.set_words(p, Some(offset), None, None);
        self.offsets.set(p as usize, offset);
        proof {
            Self::lemma_unchanged(before, *self);
            Self::lemma_words_written(before, *self, p as nat);
        }
        let ghost written = *self;
        self.rearm_tsc(p);
        proof {
            Self::lemma_unchanged(before, *self);
            Self::lemma_writers_kept(written, *self);
        }
    }

    fn page_msrs(&self, p: u16) -> (r: (u64, u64)) {
        let msrs = self.pages[p as usize];
        (msrs.guest_os_id, msrs.hypercall)
    }

    fn keeps_page(&self, p: u16) -> (r: bool) {
        self.keeps[p as usize].0
    }

    fn keeps_tsc_page(&self, p: u16) -> (r: bool) {
        self.keeps[p as usize].1
    }

    fn set_page_msrs(
        &mut self,
        frames: &Frames,
        p: u16,
        page: (u64, u64),
        reference_tsc: u64,
        tsc_page: Option<u64>,
        offset: Option<u64>,
        tsc_hz: u64,
        aspace: Ghost<Map<Gfn, Mapping>>,
    ) -> (r: Option<Stores>) {
        let _ = aspace;
        let ghost before = *self;
        let mut msrs = self.pages[p as usize];
        let mut stores = None;
        if let Some(tsc_page) = tsc_page {
            let _ = frames;
            msrs.sequence = time::next_sequence(msrs.sequence);
            let scale = time::scale(tsc_hz);
            // SAFETY: the partition table checked that `tsc_page` is the root's RAM.
            let written = unsafe { pages::write_tsc_page::<B, M>(tsc_page, msrs.sequence, scale) };
            assert(written.log() == abi::pages::tsc_stores(msrs.sequence, scale));
            assert(scale == hv_spec::exit::time::scale(tsc_hz as nat) as u64);
            assert(tsc_stored(written, tsc_hz as nat));
            stores = Some(written);
        }
        self.set_words(p, offset, Some(page), Some(reference_tsc));
        let rearm = match offset {
            Some(offset) if self.offsets[p as usize] != offset => {
                self.offsets.set(p as usize, offset);
                true
            },
            _ => false,
        };
        msrs.guest_os_id = page.0;
        msrs.hypercall = page.1;
        msrs.reference_tsc = reference_tsc;
        self.pages.set(p as usize, msrs);
        proof {
            Self::lemma_unchanged(before, *self);
            Self::lemma_words_written(before, *self, p as nat);
        }
        if rearm {
            let ghost written = *self;
            self.rearm_tsc(p);
            proof {
                Self::lemma_unchanged(before, *self);
                Self::lemma_writers_kept(written, *self);
            }
        }
        stores
    }

    fn tsc_page_msr(&self, p: u16) -> (r: u64) {
        self.pages[p as usize].reference_tsc
    }

    fn check(&self, p: u16, i: u32, n: u32, value: u128) -> (ok: bool) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        let limits = self.limits(p, i);
        let star_low_reserved = self.directory.msr_rules().star_low_reserved;
        policy::check(
            &limits,
            n,
            value,
            star_low_reserved,
            Ghost(self.vps_of(p as nat)[i as nat].cpuid),
        )
    }

    fn set(&mut self, p: u16, i: u32, n: u32, value: u128) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        let ghost vp2 = Vp {
            regs: if known_register(n as nat) {
                set_regs(vp, n as nat, value as int)
            } else {
                vp.regs.insert(n as nat, marked(vp.regs, value as int))
            },
            ..vp
        };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            lemma_limits_features(vp.cpuid, before.entry(p as nat, i as nat).limits);
        }
        let k = key(p, i);
        if let Some(Entry { claim: Some(c), limits, deadline, .. }) = &mut self.entries[k] {
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
            regs::set::<B, M>(c.get_mut(), limits.features, n, value, Ghost(vp));
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
            if n == name::TSC_DEADLINE.0 {
                proof {
                    regs::proofs::lemma_valid_fits(vp.cpuid, n as nat, value as int);
                }
                *deadline = value as u64;
                // In setup, a stage B VP's record holds its APIC side, whose deadline its view
                // holds: 0, the only value that `set` takes for it.
                let ghost mid = c.record();
                let side = match c.get_mut().take_side() {
                    Some(mut l) => {
                        l.vlapic.disarm();
                        Some(l)
                    },
                    None => None,
                };
                let ghost after = side;
                c.get_mut().set_side(side);
                proof {
                    proofs::lemma_side_moved::<B, M>(mid, after);
                    proofs::lemma_side_agrees(mid, after);
                    if before.phases@[p as int] == directory::Phase::Setup {
                        if let Some(l) = mid.side {
                            let m = after->Some_0;
                            proofs::lemma_side_wf_kept(l, m, mid.apic, p as nat);
                            proofs::lemma_view_disarmed(vp.regs, vp.activity, l, m);
                        } else {
                            proofs::lemma_view_none(vp2.regs, vp2.activity);
                        }
                    }
                }
            }
        }
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            Self::lemma_held_frame(before, *self);
            // `n` names none of the APIC side's registers but IA32_TSC_DEADLINE, so neither
            // IA32_APIC_BASE nor `InitialApicId`, which mark a stage B VP.
            crate::apic::regs::setup::lemma_names();
            assert(crate::apic::regs::spec::side_name(abi::reg(name::APIC_BASE)));
            assert(crate::apic::regs::spec::side_name(abi::reg(name::INITIAL_APIC_ID)));
            if n != name::TSC_DEADLINE.0 && before.phases@[p as int] == directory::Phase::Setup {
                let c = before.entry(p as nat, i as nat).claim->Some_0;
                proofs::lemma_view_kept(vp.regs, vp2.regs, vp.activity, c.record().side);
            }
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
    }

    // Only ghost code reads an entry's mark, `words`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    fn held_events(&self, p: u16, i: u32) -> (r: (u128, u128)) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, self.phases@.len());
        }
        match &self.entries[key(p, i)] {
            Some(Entry { slot, claim: Some(c), words, .. }) => slot.held_events(
                c,
                Tracked(words.borrow()),
            ),
            _ => unreached(),
        }
    }

    // As above.
    #[allow(unused_variables)]
    fn set_held_events(&mut self, p: u16, i: u32, low: Option<u128>, high: Option<u128>) {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        if let Some(Entry { slot, claim: Some(c), words, .. }) = &mut self.entries[k] {
            slot.set_held_events(low, high, c, Tracked(words.borrow_mut()));
        }
        let ghost events = held::write(vp.events, held_regs(low, high));
        let ghost vp2 = Vp { events, ..vp };
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            let e = self.entry(p as nat, i as nat);
            lemma_agrees_events(vp, events, e.limits.features, e.claim->Some_0.record());
            Self::lemma_held_frame(before, *self);
            // During setup, a stage A VP's record has no APIC side whose events the view must have.
            assert(before.phases@[p as int] == directory::Phase::Setup
                ==> e.claim->Some_0.record().side is None) by {
                reveal(side_wf);
            }
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
    }

    fn activate(&mut self, p: u16, i: u32) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        let ghost vp2 = Vp { activity: hv_spec::state::Activity::Active, ..vp };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let k = key(p, i);
        if let Some(Entry { claim: Some(c), limits, .. }) = &mut self.entries[k] {
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
            regs::activate::<B, M>(c.get_mut(), limits.features, Ghost(vp));
            proof {
                proofs::lemma_parked::<B, M>(c.record());
                reveal(side_wf);
                proofs::lemma_view_none(vp2.regs, vp2.activity);
            }
        }
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
            assert(self.wf());
        }
    }

    fn assert(&mut self, p: u16, i: u32, vector: u32, me: u32) -> Ghost<(Vp, Receipt)> {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        let ghost target = VpRef { partition: p as nat, index: i as nat };
        let ghost ev = Event { source: IrqSource::Vmm, vector: vector as nat };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
        }
        let setup = matches!(self.phases[p as usize], directory::Phase::Setup);
        let k = key(p, i);
        let apic = self.entries[k].as_ref().unwrap().apic;
        if apic && !setup {
            return self.receive_addressed(p, i, vector as u8, me).0;
        }
        if apic && vector != 2 {
            let (_, Ghost(t)) = self.receive_setup_fixed(p, i, vector as u8, false);
            return Ghost((vp, t));
        }
        let e = self.entries[k].as_mut().unwrap();
        if apic {
            let c = e.claim.as_mut().unwrap();
            let ghost rec = c.record();
            proof {
                reveal(side_wf);
                reveal(side_view);
            }
            let mut l = c.get_mut().take_side().unwrap();
            l.pend_nmi(Ghost(p as nat), Ghost(IrqSource::Vmm));
            let ghost side = Some(l);
            c.get_mut().set_side(Some(l));
            proof {
                proofs::lemma_side_moved::<B, M>(rec, side);
                proofs::lemma_side_agrees(rec, side);
                reveal(side_view);
                reveal(side_wf);
            }
        } else {
            e.slot.assert(vector as u8, Tracked(e.words.borrow_mut()));
        }
        let ghost vp2 = hv_spec::env::received(vp, target, ev, Receipt::Pend);
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            let e = self.entry(p as nat, i as nat);
            if let Some(c) = e.claim {
                lemma_agrees_events(vp, vp.events.insert(ev), e.limits.features, c.record());
                reveal(side_view);
                reveal(side_wf);
            }
            if let Some(t) = e.token@ {
                lemma_agrees_events(vp, vp.events.insert(ev), e.limits.features, t.value().1);
            }
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
        Ghost((vp, Receipt::Pend))
    }

    fn handles(&self, first: u32, last: u32) -> (r: bool) {
        let r = policy::handles(first, last);
        proof {
            assert(Self::handleable() == handleable_msrs());
        }
        r
    }

    fn set_msr_policy(&mut self, p: u16, ranges: &[(u32, u32)]) {
        let ghost before = *self;
        let bits = policy::bits(ranges);
        let keeps = (policy::keeps_page(ranges), policy::keeps_tsc_page(ranges));
        self.keeps.set(p as usize, keeps);
        self.msrs = Ghost(self.msrs@.insert(p as nat, Some(msr_set(ranges@))));
        self.directory.set_msrs(p as u64, bits);
        proof {
            Self::lemma_unchanged(before, *self);
            assert forall|q: int| 0 <= q < self.keeps@.len() implies #[trigger] self.keeps@[q]
                == keeps_of(self.policy_of(q as nat)) by {
                if q != p {
                    assert(before.keeps@[q] == keeps_of(before.policy_of(q as nat)));
                }
            }
        }
    }

    fn set_hypercall_policy(&self, p: u16, calls: u64) {
        self.directory.set_calls(p as u64, calls);
    }

    fn allowed(&self, entry: CpuidEntry) -> (r: bool) {
        policy::allowed::<B, M>(entry)
    }

    fn supported_cpuid(&self, leaf: u32, subleaf: u32) -> (r: [u32; 4]) {
        policy::supported::<B, M>(leaf, subleaf)
    }

    fn keeps_pkru(&self, p: u16, i: u32, entries: &[CpuidEntry]) -> (r: bool) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        let rec = self.record(p, i);
        proof {
            proofs::lemma_parked::<B, M>(*rec);
        }
        xsave::keeps_pkru::<B, M>(rec, entries, Ghost(self.vps_of(p as nat)[i as nat]))
    }

    fn set_cpuid(&mut self, frames: &mut Frames, p: u16, i: u32, entries: &[CpuidEntry]) -> (r:
        Result<(), NoMemory>) {
        let _ = frames;
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            lemma_limits_features(vp.cpuid, before.entry(p as nat, i as nat).limits);
        }
        let k = key(p, i);
        let mut result: Option<Limits> = None;
        if let Some(Entry { claim: Some(c), limits, .. }) = &mut self.entries[k] {
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
            result = xsave::set_cpuid::<B, M>(c.get_mut(), limits.features, entries, Ghost(vp));
            if let Some(l) = result {
                *limits = l;
                proof {
                    proofs::lemma_limits_kept(c.record(), l);
                }
                c.get_mut().set_limits(l);
            }
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
        }
        match result {
            Some(_) => {
                let ghost cpuid = vp.cpuid.union_prefer_right(cpuid_of(entries@));
                let ghost vp2 = Vp {
                    cpuid,
                    regs: vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid)),
                    ..vp
                };
                self.vps = Ghost(
                    self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)),
                );
                proof {
                    Self::lemma_held_frame(before, *self);
                    crate::apic::regs::setup::lemma_reset_names(vp.cpuid, cpuid);
                    assert(crate::apic::regs::spec::side_name(abi::reg(name::TSC_DEADLINE))
                        && crate::apic::regs::spec::side_name(abi::reg(name::APIC_BASE))
                        && crate::apic::regs::spec::side_name(abi::reg(name::INITIAL_APIC_ID)));
                    assert(!cpuid_reset_regs(vp.cpuid, cpuid).contains(name::TSC_DEADLINE.0 as nat)
                        && !cpuid_reset_regs(vp.cpuid, cpuid).contains(abi::reg(name::APIC_BASE))
                        && !cpuid_reset_regs(vp.cpuid, cpuid).contains(
                        abi::reg(name::INITIAL_APIC_ID),
                    ));
                    if before.phases@[p as int] == directory::Phase::Setup {
                        let c = before.entry(p as nat, i as nat).claim->Some_0;
                        proofs::lemma_view_kept(vp.regs, vp2.regs, vp.activity, c.record().side);
                    }
                    assert(self.entry_wf(p as nat, i as nat));
                    Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
                    Self::lemma_keeps_writers_kept(before, *self);
                    assert(self.wf());
                    let m = before.owners_of(p as nat).dom();
                    assert(retabled(frames@, frames@, p as nat, m, m));
                }
                Ok(())
            },
            None => {
                self.vps = Ghost(
                    self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp)),
                );
                proof {
                    Self::lemma_held_frame(before, *self);
                    assert(self.entry_wf(p as nat, i as nat));
                    Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp);
                    Self::lemma_same_view(before, p as nat, i as nat);
                    Self::lemma_keeps_writers_kept(before, *self);
                    assert(self.wf());
                }
                Err(NoMemory)
            },
        }
    }

    fn state_size(&self, p: u16, i: u32) -> (n: u64) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        xsave::size::<B, M>(self.features(p, i), Ghost(self.vps_of(p as nat)[i as nat]))
    }

    fn read_root(&self, frames: &Frames, page: u64, out: &mut Page) {
        let _ = frames;
        M::read_root(page, out);
    }

    fn write_hypercall_page(
        &self,
        frames: &Frames,
        page: u64,
        aspace: Ghost<Map<Gfn, Mapping>>,
        msr: Ghost<nat>,
    ) -> (r: Stores) {
        let _ = (frames, aspace, msr);
        // SAFETY: the partition table checked that `page` is the root's RAM.
        unsafe { pages::write_hypercall_page::<B, M>(page) }
    }

    fn write_root(&self, frames: &Frames, page: u64, bytes: &[u8]) -> (r: Ghost<Seq<u8>>) {
        let _ = frames;
        // SAFETY: the partition table checked that `page` is the root's RAM, and `bytes` fits a
        // page.
        unsafe { M::write_root(page, bytes) };
        Ghost(bytes@)
    }

    fn write_state(&self, frames: &Frames, p: u16, i: u32, dirty: &[(u32, u128)], page: u64) -> (r:
        Ghost<Seq<u8>>) {
        let _ = frames;
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        let features = self.features(p, i);
        let rec = self.record(p, i);
        proof {
            proofs::lemma_parked::<B, M>(*rec);
        }
        // SAFETY: the partition table checked that `page` is the root's RAM.
        unsafe {
            xsave::write::<B, M>(rec, features, dirty, page, Ghost(self.vps_of(p as nat)[i as nat]))
        }
    }

    fn takes_state(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        xsave::takes(self.features(p, i), state, Ghost(self.vps_of(p as nat)[i as nat]))
    }

    fn state_valid(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        proof {
            assert(self.part_wf(p as nat));
            assert(self.present(p as nat, i as nat));
            assert(self.entry_wf(p as nat, i as nat));
        }
        xsave::valid(self.features(p, i), state, Ghost(self.vps_of(p as nat)[i as nat]))
    }

    fn set_state(&mut self, p: u16, i: u32, state: &Page) {
        let ghost before = *self;
        let ghost vp = self.vps_of(p as nat)[i as nat];
        let ghost vp2 = Vp {
            regs: vp.regs.union_prefer_right(xsave_regs(vp, state@)->Some_0),
            ..vp
        };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            lemma_limits_features(vp.cpuid, before.entry(p as nat, i as nat).limits);
        }
        let k = key(p, i);
        if let Some(Entry { claim: Some(c), limits, .. }) = &mut self.entries[k] {
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
            xsave::set_state::<B, M>(c.get_mut(), limits.features, state, Ghost(vp));
            proof {
                proofs::lemma_parked::<B, M>(c.record());
            }
        }
        self.vps = Ghost(self.vps@.insert(p as nat, self.vps_of(p as nat).insert(i as nat, vp2)));
        proof {
            Self::lemma_held_frame(before, *self);
            // The XSAVE state names the XMM registers and the rest of the area, none of the APIC
            // side's names, IA32_APIC_BASE and `InitialApicId` among them, which mark a stage B VP.
            crate::apic::regs::setup::lemma_xsave_names(vp, state@);
            assert(crate::apic::regs::spec::side_name(abi::reg(name::APIC_BASE)));
            assert(crate::apic::regs::spec::side_name(abi::reg(name::INITIAL_APIC_ID)));
            if before.phases@[p as int] == directory::Phase::Setup {
                let c = before.entry(p as nat, i as nat).claim->Some_0;
                proofs::lemma_view_kept(vp.regs, vp2.regs, vp.activity, c.record().side);
            }
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, vp2);
            Self::lemma_keeps_writers_kept(before, *self);
        }
    }
}

} // verus!

// Last in the crate: Verus orders a module's declarations by a walk of the crate's call graph, and
// the scan's specs, declared under `vps::interrupt`, moved the declarations of the port's other
// proofs enough to break `set_page_msrs` (#2487). Declared last, they leave those proofs under 70%
// of their budget.
pub mod scan;
