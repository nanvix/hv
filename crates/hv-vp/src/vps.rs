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
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_write};

use hv_abi_verus::diag::VpStats;
use hv_abi_verus::event::translate_result;
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::{Page, read_u32, read_u64};
use hv_mm::frames::Frames;
use hv_partition::ports::NoMemory;
use hv_partition::ports::vps::{CpuidEntry, Running, Vps};
use hv_partition::root::cr::{actual_cr0, actual_cr4};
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
#[cfg(verus_only)]
use hv_virt::caps::CHILD_EXCEPTIONS;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::caps::Intercepts;
#[cfg(verus_only)]
use hv_virt::guest::CHILD_CR4;
use hv_virt::guest::{Activity, CHILD_CR0, Owned, Reg, Segment};
use vstd::pervasive::unreached;

use crate::directory::slot::{Claim, Observed};
use crate::directory::{self, Directory, MAX_VPS, Records};
use crate::dispatch::CHILD_VPID;
use crate::exits::{OWNED_CR0, OWNED_CR4};
use crate::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};

pub mod regs;

verus! {

/// The MSRs that hv can handle for a child (hv-abi's `handleable_msrs`), by their bit in a
/// partition's MSR policy word in the directory: the SYSENTER MSRs, IA32_DEBUGCTL (reads),
/// IA32_PAT, IA32_SPEC_CTRL, IA32_XSS, IA32_EFER, the SYSCALL MSRs, the FS and GS bases, the
/// kernel GS base, and IA32_TSC_AUX.
pub const HANDLEABLE: [u32; 16] = [
    0x174,
    0x175,
    0x176,
    0x1d9,
    0x277,
    0x48,
    0xda0,
    0xc000_0080,
    0xc000_0081,
    0xc000_0082,
    0xc000_0083,
    0xc000_0084,
    0xc000_0100,
    0xc000_0101,
    0xc000_0102,
    0xc000_0103,
];

/// The pool frames of a VP's records: the record, its control block's region, its XSAVE area, and
/// its CPUID table.
pub const VP_FRAMES: u64 = 4;

/// CR0 as a VP reads it at reset: CD, NW, and ET (SDM Vol. 3A, Table 10-1).
pub const RESET_CR0: u64 = 0x6000_0010;

/// The intercepts that hv runs a child's VP with, where hv's CPUs force the exits `forced` on:
/// those, NMIs, and the exits that every child needs (`Intercepts::for_child`).
pub open spec fn child_intercepts(forced: Intercepts) -> Intercepts {
    Intercepts {
        external_interrupt: true,
        nmi: true,
        rdpmc: true,
        cr8: true,
        exceptions: forced.exceptions | CHILD_EXCEPTIONS,
        ..forced
    }
}

/// What the port needs of hv beside the directory's records, which hv's glue implements: a new
/// control block and the exits that the CPUs force, on which the verified `child_block` builds a
/// child VP's control block, the root's memory, and the TSC.
pub trait Blocks<B: ControlBlock> {
    /// The capabilities of hv's CPUs, which every CPU that runs a VP has.
    spec fn caps() -> Caps;

    /// A new control block in the frame at physical address `region`, for a child's VP: inactive
    /// and never launched, with the children's shared filter (hv-vmx's verified `Block::new`).
    ///
    /// # Safety
    ///
    /// `region` is a frame that the caller just took from hv's pool for the block.
    unsafe fn fresh(region: u64) -> (b: B)
        ensures
            b.placement().id == region,
            b.placement().cpu is None,
            !b.placement().launched,
            b.placement().child,
    ;

    /// The exits that hv's CPUs force on, which hv checked at boot that its CPUs allow together
    /// with the exits that a child needs.
    fn forced() -> (x: Intercepts)
        ensures
            Self::caps().allows(child_intercepts(x)),
    ;

    /// Copies the root's page `page`, by page number, into `out`. The root may write the page at
    /// any time, so the copy may hold any bytes.
    fn read_root(page: u64, out: &mut Page);

    /// Copies `bytes`, at most a page of them, to the start of the root's page `page`, by page
    /// number.
    ///
    /// # Safety
    ///
    /// `page` is the root's RAM, which the partition table checks against its frame table.
    unsafe fn write_root(page: u64, bytes: &[u8]);

    /// CPUID leaf `leaf`, subleaf `subleaf`, on this CPU: EAX, EBX, ECX, and EDX. hv's CPUs report
    /// the same XSAVE layout.
    fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4];

    /// The host's TSC, now.
    fn tsc() -> u64;
}

/// A child VP's control block in the frame at physical address `region`, inactive and never
/// launched, for the partition whose nested tables' root is at physical address `ept`: with the
/// intercepts that a child can't turn off, which hv's CPUs allow, hv owning the child's bits of CR0
/// and CR4, CR0 and CR4 as a VP reads them at reset, and the children's shared filter and VP tag,
/// on top of what hv's glue provides (`Blocks::fresh`, `Blocks::forced`). The port sets the rest of
/// the reset state.
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
pub unsafe fn child_block<B: ControlBlock, K: Blocks<B>>(region: u64, ept: u64) -> (b: B)
    ensures
        b.placement().id == region,
        b.placement().cpu is None,
        !b.placement().launched,
        b.placement().child,
        b.guest().intercepts.child_safe(),
        K::caps().allows(b.guest().intercepts),
        b.guest().child_owned(),
        b.guest().nested_root == ept,
        b.guest().vp_tag == CHILD_VPID,
{
    // SAFETY: as the caller guarantees.
    let mut b = unsafe { K::fresh(region) };
    b.set_translation(ept, CHILD_VPID);
    b.set_intercepts(Intercepts { nmi: true, ..K::forced() }.for_child());
    b.set_cr_ownership(
        Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 },
        Owned { mask: OWNED_CR4, shadow: 0 },
    );
    b.set_reg(Reg::Cr0, actual_cr0(RESET_CR0 & !CHILD_CR0));
    b.set_reg(Reg::Cr4, actual_cr4(0));
    proof {
        assert(OWNED_CR0 & CHILD_CR0 == CHILD_CR0) by (compute_only);
        assert(OWNED_CR4 & CHILD_CR4 == CHILD_CR4) by (compute_only);
    }
    b
}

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
    /// Each partition slot's phase, TSC offset, MSR policy (a set of `HANDLEABLE` bits, if its VMM
    /// set one), and number of VPs.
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

/// Sets the reset state of a new VP's control block (Intel SDM Vol. 3A, Table 10-1, as hv-abi's
/// `reset_value` gives it) but CR0 and CR4, which `Blocks::block` sets.
#[verifier::external_body]
fn reset<B: ControlBlock>(b: &mut B) {
    b.set_reg(Reg::Rip, 0xfff0);
    b.set_reg(Reg::Rflags, 2);
    b.set_reg(Reg::Dr6, 0xffff_0ff0);
    b.set_reg(Reg::Dr7, 0x400);
    b.set_reg(Reg::Pat, 0x0007_0406_0007_0406);
    let segments = [
        (Segment::Es, 0x93),
        (Segment::Cs, 0x9b),
        (Segment::Ss, 0x93),
        (Segment::Ds, 0x93),
        (Segment::Fs, 0x93),
        (Segment::Gs, 0x93),
        (Segment::Ldtr, 0x82),
        (Segment::Tr, 0x8b),
    ];
    let mut k: usize = 0;
    while k < 8 {
        let (s, attributes) = segments[k];
        b.set_reg(Reg::Limit(s), 0xffff);
        b.set_reg(Reg::Attributes(s), attributes);
        k += 1;
    }
    b.set_reg(Reg::Selector(Segment::Cs), 0xf000);
    b.set_reg(Reg::Base(Segment::Cs), 0xffff_0000);
    b.set_reg(Reg::GdtrLimit, 0xffff);
    b.set_reg(Reg::IdtrLimit, 0xffff);
    b.set_activity(Activity::Active);
}

/// The XSAVE area of a VP whose CPUID table enables components `e` (hv-spec's `xsave::features`),
/// in its reset state: MXCSR's power-up value, SSE's state present, and XCOMP_BV for `e`.
#[verifier::external_body]
fn reset_area(e: u64) -> XsaveArea {
    let mut area = [0u8;4096];
    area[24] = 0x80;
    area[25] = 0x1f;
    area[512] = 2;
    let xcomp = e | 0x8000_0000_0000_0000;
    let mut k: usize = 0;
    while k < 8 {
        area[520 + k] = (xcomp >> (8 * k as u64)) as u8;
        k += 1;
    }
    area
}

/// The XSAVE components that the CPUID table `table`'s first `len` entries enable (hv-spec's
/// `xsave::features`): x87 and SSE, and those of leaf 0Dh, subleaf 0, EAX, that a child may
/// enable.
#[verifier::external_body]
fn features(table: &CpuidTable, len: usize) -> u64 {
    let mut eax: u64 = 0;
    let mut k: usize = 0;
    while k < len {
        let e = table[k];
        if e.leaf == 0xd && (!e.significant || e.subleaf == 0) {
            eax = e.result[0] as u64;
            if e.significant {
                break;
            }
        }
        k += 1;
    }
    (3 | eax) & crate::switch::CHILD_XSTATE
}

/// The size of a compacted XSAVE area with components `e` (hv-spec's `xsave::area_size`): the
/// legacy area and the XSAVE header, and then each component from 2 on in `e`, in order, with the
/// CPU's size for it, from an offset aligned to 64 bytes if the CPU says so (CPUID leaf 0Dh). A
/// child's components fit a page.
#[verifier::external_body]
fn area_size<B: ControlBlock, M: Blocks<B>>(e: u64) -> u64 {
    let mut end: u64 = 576;
    let mut c: u32 = 2;
    while c <= 9 {
        if e & (1 << c) != 0 {
            let r = M::cpuid(0xd, c);
            if r[2] & 2 != 0 {
                end = (end + 63) & !63;
            }
            end += r[0] as u64;
        }
        c += 1;
    }
    if end > 4096 {
        stop();
    }
    end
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

    closed spec fn value_valid(
        cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
        n: nat,
        value: int,
    ) -> bool {
        n == abi::reg(name::INTERNAL_ACTIVITY_STATE) || n == abi::reg(name::TSC_DEADLINE) || n
            == abi::reg(name::PENDING_EVENT1) ==> value == 0
    }

    closed spec fn wf(&self) -> bool {
        &&& self.directory.wf()
        &&& self.phases.len() <= self.directory.len()
        &&& self.offsets.len() == self.phases.len()
        &&& self.policies.len() == self.phases.len()
        &&& self.counts.len() == self.phases.len()
        &&& self.entries.len() == self.phases.len() * MAX_VPS
    }

    #[verifier::external_body]
    proof fn lemma_abi() {
    }

    #[verifier::external_body]
    fn open(&mut self, p: u16) {
        let q = p as usize;
        self.phases.set(q, directory::Phase::Setup);
        self.offsets.set(q, 0);
        self.policies.set(q, None);
        self.directory.set_tsc_offset(p as u64, 0);
        self.directory.set_msrs(p as u64, 0);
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
        let Tracked(mut xsave_perm) = unsafe { M::take::<XsaveArea>(pa[2]) };
        ptr_mut_write(M::exec_page::<XsaveArea>(pa[2]), Tracked(&mut xsave_perm), reset_area(3));
        // SAFETY: as above.
        let Tracked(mut cpuid_perm) = unsafe { M::take::<CpuidTable>(pa[3]) };
        let none = CpuidEntry { leaf: 0, subleaf: 0, significant: false, result: [0;4] };
        ptr_mut_write(
            M::exec_page::<CpuidTable>(pa[3]),
            Tracked(&mut cpuid_perm),
            [none;CPUID_ENTRIES],
        );
        // SAFETY: as above, for the control block's region.
        let mut block = unsafe { child_block::<B, M>(pa[1], ept) };
        reset(&mut block);
        let record = Record::new(
            block,
            run_page,
            pa[2],
            Tracked(xsave_perm),
            pa[3],
            Tracked(cpuid_perm),
        );
        // SAFETY: as above, for the record.
        let Tracked(mut perm): Tracked<PointsTo<Record<B>>> = unsafe { M::take::<Record<B>>(pa[0])
        };
        ptr_mut_write(M::exec_page::<Record<B>>(pa[0]), Tracked(&mut perm), record);
        match self.directory.slot(p as u64, i as u64).create(pa[0], Tracked(perm)) {
            Ok(claim) => {
                self.entries.set(
                    key(p, i),
                    Some(Entry { frames: taken, run_page, features: 3, claim: Some(claim) }),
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
        regs::read::<B, M>(self.record(p, i), n)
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
        // The values that DispatchVp's `exits::loadable` refuses fail here first, so a dispatch
        // never refuses what a call took.
        let v = value as u64;
        if n == name::INTERNAL_ACTIVITY_STATE.0 || n == name::TSC_DEADLINE.0 || n
            == name::PENDING_EVENT1.0 || n == name::XSS.0 {
            value == 0
        } else if n == name::CR8.0 {
            value < 16
        } else if n == name::CR0.0 || n == name::SFMASK.0 || n == name::TSC_AUX.0 {
            value >> 32 == 0
        } else if n == name::CR4.0 {
            value >> 32 == 0 && !crate::exits::mov_to_cr4(v)
        } else if n == name::XFEM.0 {
            let host = M::cpuid(0xd, 0);
            let supported = host[0] as u64 | (host[3] as u64) << 32;
            value >> 64 == 0 && crate::exits::xsetbv(0, v, self.features(p, i), supported).is_some()
        } else if n == name::LSTAR.0 || n == name::CSTAR.0 || n == name::KERNEL_GS_BASE.0 {
            value >> 64 == 0 && (v >> 47 == 0 || v >> 47 == 0x1_ffff)
        } else {
            true
        }
    }

    #[verifier::external_body]
    fn set(&mut self, p: u16, i: u32, n: u32, value: u128) {
        let rec = self.record_mut(p, i);
        regs::write::<B, M>(rec, n, value);
        rec.last_cpu = None;
    }

    #[verifier::external_body]
    fn activate(&mut self, p: u16, i: u32) {
        let rec = self.record_mut(p, i);
        rec.block.set_activity(Activity::Active);
        rec.last_cpu = None;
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
        let mut found: u64 = 0;
        let mut k: usize = 0;
        while k < 16 {
            if first <= HANDLEABLE[k] && HANDLEABLE[k] <= last {
                found += 1;
            }
            k += 1;
        }
        found == last as u64 - first as u64 + 1
    }

    #[verifier::external_body]
    fn set_msr_policy(&mut self, p: u16, ranges: &[(u32, u32)]) {
        let mut bits: u64 = 0;
        let mut k: usize = 0;
        while k < 16 {
            let mut r: usize = 0;
            while r < ranges.len() {
                if ranges[r].0 <= HANDLEABLE[k] && HANDLEABLE[k] <= ranges[r].1 {
                    bits |= 1 << k as u64;
                }
                r += 1;
            }
            k += 1;
        }
        self.policies.set(p as usize, Some(bits));
        self.directory.set_msrs(p as u64, bits);
    }

    #[verifier::external_body]
    fn allowed(&self, entry: CpuidEntry) -> (r: bool) {
        (0x4000_0000 <= entry.leaf && entry.leaf <= 0x4fff_ffff) || entry.result == [0u32;4]
    }

    #[verifier::external_body]
    fn supported_cpuid(&self, leaf: u32, subleaf: u32) -> (r: [u32; 4]) {
        let _ = (leaf, subleaf);
        [0;4]
    }

    #[verifier::external_body]
    fn set_cpuid(&mut self, frames: &mut Frames, p: u16, i: u32, entries: &[CpuidEntry]) -> (r:
        Result<(), NoMemory>) {
        let _ = frames;
        let rec = self.record_mut(p, i);
        let table: &mut CpuidTable = vstd::raw_ptr::ptr_mut_ref(
            M::exec_page::<CpuidTable>(rec.cpuid),
            Tracked(rec.cpuid_perm.borrow_mut()),
        );
        let len = rec.cpuid_len as usize;
        let mut added: usize = 0;
        let mut k: usize = 0;
        while k < entries.len() {
            let mut j: usize = 0;
            let mut found = false;
            while j < len {
                let t = table[j];
                if t.leaf == entries[k].leaf && t.significant == entries[k].significant && t.subleaf
                    == entries[k].subleaf {
                    found = true;
                }
                j += 1;
            }
            if !found {
                added += 1;
            }
            k += 1;
        }
        if len + added > CPUID_ENTRIES {
            return Err(NoMemory);
        }
        let before = features(table, len);
        let mut n = len;
        let mut k: usize = 0;
        while k < entries.len() {
            let mut j: usize = 0;
            let mut at = n;
            while j < n {
                let t = table[j];
                if t.leaf == entries[k].leaf && t.significant == entries[k].significant && t.subleaf
                    == entries[k].subleaf {
                    at = j;
                }
                j += 1;
            }
            table[at] = entries[k];
            if at == n {
                n += 1;
            }
            k += 1;
        }
        let after = features(table, n);
        rec.cpuid_len = n as u32;
        if after != before {
            let area: &mut XsaveArea = vstd::raw_ptr::ptr_mut_ref(
                M::exec_page::<XsaveArea>(rec.xsave),
                Tracked(rec.xsave_perm.borrow_mut()),
            );
            *area = reset_area(after);
        }
        if let Some(entry) = self.entries[key(p, i)].as_mut() {
            entry.features = after;
        }
        Ok(())
    }

    #[verifier::external_body]
    fn state_size(&self, p: u16, i: u32) -> (n: u64) {
        area_size::<B, M>(self.features(p, i))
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
        let rec = self.record(p, i);
        let area: &XsaveArea = vstd::raw_ptr::ptr_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow()),
        );
        let mut out = *area;
        // The XMM registers are in their initial configuration, zeros, if XSTATE_BV doesn't have
        // SSE's state; the state that hv-spec's `xsave::area` describes always has it.
        if out[512] & 2 == 0 {
            out[160..416].fill(0);
            out[512] |= 2;
        }
        let mut k: usize = 0;
        while k < dirty.len() {
            let (n, value) = dirty[k];
            if (name::XMM0.0..name::XMM0.0 + 16).contains(&n) {
                let off = 160 + 16 * (n - name::XMM0.0) as usize;
                out[off..off + 16].copy_from_slice(&value.to_le_bytes());
            }
            k += 1;
        }
        let size = area_size::<B, M>(self.features(p, i)) as usize;
        // SAFETY: the partition table checked that `page` is the root's RAM.
        unsafe { M::write_root(page, &out[..size]) };
        Ghost::assume_new()
    }

    #[verifier::external_body]
    fn takes_state(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        let e = self.features(p, i);
        let mut header: u64 = 0;
        let mut k: usize = 528;
        while k < 576 {
            header |= state[k] as u64;
            k += 1;
        }
        let (xcomp, xstate) = (read_u64(state, 520), read_u64(state, 512));
        xcomp == e | 0x8000_0000_0000_0000 && xstate & !e == 0 && header == 0 && read_u32(state, 24)
            & 0xffff_0000 == 0
    }

    #[verifier::external_body]
    fn state_valid(&self, p: u16, i: u32, state: &Page) -> (ok: bool) {
        // Every register value that an area that XRSTORS takes gives is valid (world-switch's
        // `register_value_valid`).
        let _ = (p, i, state);
        true
    }

    #[verifier::external_body]
    fn set_state(&mut self, p: u16, i: u32, state: &Page) {
        let size = area_size::<B, M>(self.features(p, i)) as usize;
        let rec = self.record_mut(p, i);
        let area: &mut XsaveArea = vstd::raw_ptr::ptr_mut_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow_mut()),
        );
        area[..size].copy_from_slice(&state[..size]);
        rec.last_cpu = None;
    }
}

} // verus!
