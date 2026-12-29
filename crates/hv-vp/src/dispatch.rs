// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DispatchVp's run of a child's VP on the calling CPU (docs/architecture/
//! partitions-and-world-switch.md, "VP run ownership" and "VMCS migration").
//!
//! A dispatch holds the VP through its slot while it takes the VMM's inputs and checks the VP,
//! runs it only if they're valid and the checks pass, and, for a stage B VP, applies its latched
//! INIT and SIPI, and runs one that's halted or waits for a SIPI only if hv decides that it wakes
//! (`latch`), with hv's software-switched state switched to the VP's around the run, and parks it
//! again once its control block is clear. A dispatch that fails changes nothing: the VMM's
//! register-page fields go into the VP's record only for the entry checks, which see them, and come
//! out again if the checks fail (`inputs`); a stage B VP's latches apply only if the state that
//! they give passes the checks too (`latch`); and the host clears the fields' dirty bits, and the
//! dispatch takes the VMM's event (`take_injection`), only for a dispatch that succeeds
//! (`Host::took`), whether or not its run enters the VP. So a control block moves to another CPU
//! only after its old CPU cleared it, and the next dispatch starts it with a launch. A VP runs under
//! a VP tag (VMX: its VPID): one of its own, which no other VP of its partition has, or the one that
//! the children's VPs share (`CHILD_VP_TAG`). The flush rule concerns the VP's guest-linear
//! translations, which a CPU caches under the tag and the partition's nested root together (VMX:
//! combined mappings, under the VPID and the EPT root; SVM: hv-svm takes an ASID of the CPU's own
//! for the pair), and uses only where it cached them itself; the guest-physical ones, which VMX
//! tags with the nested root alone, are T4's flushes' concern. A dispatch flushes the VP's tag on
//! its CPU unless the VP last ran on that CPU, and its translations there are still current,
//! with no stale mark that a remote TLB flush left for it, which the dispatch takes
//! (`Directory::take_stale`), and, under the shared tag, no other VP ran on the CPU since. So the
//! VP enters with its tag dropped from the CPU's guest-linear tags (`Processor::linear`) unless
//! they're current for it.

use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_ref, ptr_ref};
use vstd::tokens::InstanceId;

use hv_abi_verus::hypercall::{Status, status as codes};
use hv_abi_verus::vp::WakeSet;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::flush::{CheckSlot, Flush};
#[cfg(verus_only)]
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Activity, Reg};
use hv_virt::held::Held;
use hv_virt::processor::Processor;

use crate::apic::history::{LocalHistory, LocalView};
use crate::apic::timer::deadline;
#[cfg(verus_keep_ghost)]
use crate::child::calls::Call;
use crate::child::calls::Calls;
#[cfg(verus_keep_ghost)]
use crate::child::proofs::{lemma_same_guest, lemma_shut};
use crate::child::steps::Steps;
use crate::child::{
    ApicBus, HeldBus, Host, Last, Stop, Write, delivery_ok, run, stop_of, take_event, timer_now,
};
#[cfg(verus_keep_ghost)]
use crate::child::{LatchRefused, Refused, Shown, Unhalted, given_writes, held_back, turned_away};
use crate::directory::Records;
use crate::directory::events::Entry;
#[cfg(verus_only)]
use crate::directory::events::spec::{gave, vector_of};
use crate::directory::slot::{Claim, Observed, Slot};
use crate::exits::{MsrRules, msrs_loadable};
use crate::inputs::{Inputs, event_ok, restore, take};
#[cfg(verus_only)]
use crate::inputs::{
    field, lemma_kept_idle, lemma_kept_same, lemma_kept_trans, lemma_undoes_same, took,
};
#[cfg(verus_only)]
use crate::record::proofs::lemma_active;
#[cfg(verus_only)]
use crate::record::spec::{checkable, lemma_derived_cr8, ready};
use crate::record::{Record, XsaveArea};
use crate::switch::area_header_ok;
use crate::switch::held::RootHeld;
#[cfg(verus_keep_ghost)]
use crate::switch::held::{Switched, given_back, stands, switched_in};
#[cfg(verus_only)]
use crate::switch::proofs::lemma_spec_ctrl_apart;
#[cfg(verus_only)]
use crate::switch::spec::{header_ok, spec_ctrl_apart};
use crate::vps::blocks::Blocks;
#[cfg(verus_only)]
use crate::vps::blocks::filtered;
#[cfg(verus_only)]
use crate::vps::policy::spec::limits_ok;
#[cfg(verus_only)]
use crate::vps::policy::value_valid;
use crate::vps::policy::{Limits, check};
#[cfg(verus_only)]
use crate::vps::regs::spec::{area as area_of, at, kept};
use crate::vps::xsave::reset_keeping_xmms;
#[cfg(verus_only)]
use crate::vps::xsave::spec::{features_hosted, xcr0_ok, xstate_ok};
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::xsave::{area_size, area_valid};
use hv_spec::state::CpuidKey;

#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
pub mod cpus;
pub mod latch;
#[cfg(verus_keep_ghost)]
pub mod model;
pub mod ran;
#[cfg(verus_keep_ghost)]
pub mod spec;

#[cfg(verus_keep_ghost)]
use spec::{checks_fail, msrs_take};

use ran::Ran;
#[cfg(verus_keep_ghost)]
use ran::{loaded, reported, saved};

verus! {

/// The VP tag that children's VPs share where they have none of their own (VMX: their VPID; SVM:
/// hv-svm maps it to an ASID on each CPU). The root's VPs have their own.
pub const CHILD_VP_TAG: u64 = 2;

/// What CPU `cpu` remembers of the children that it ran: the key of the VP that it ran last,
/// whose translations it may hold under `CHILD_VP_TAG`. A CPU has one binding, which every dispatch
/// on it takes, so `last` names the last VP that ran on the CPU: the flush decision for the shared
/// tag relies on that, and a second binding for the same CPU would miss the VPs that ran through
/// the other one (DispatchVp's glue keeps one binding per CPU, which only that CPU uses).
pub struct Binding {
    pub cpu: u64,
    pub last: Option<u64>,
}

/// Why a dispatch didn't run the VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The CPU doesn't switch IA32_SPEC_CTRL (`Processor::spec_ctrl_switched`), which the children
    /// reach without an exit (`Blocks::child_filter`), so none may run on it. hv's glue makes the
    /// filter and each CPU's mitigations from one value, so this never comes while it does.
    Cpu,
    /// The slot has no idle VP: what it has instead.
    Slot(Observed),
    /// The VMM's inputs for the dispatch are invalid (`Host::inputs`, `inputs::event_ok`,
    /// `inputs::take`).
    Inputs,
    /// The VP shut down, as on a triple fault, and its VMM hasn't made it active again.
    Shutdown,
    /// The VP's control block fails the entry checks, its guest is in 32-bit PAE paging mode
    /// (`pae_paging`), or its switched MSRs hold values that the CPUs wouldn't load
    /// (`exits::msrs_loadable`), with the VMM's inputs, or with a stage B VP's latches, applied
    /// (`latch::latch_hold`); or the VMM's inputs hold a value that the VP can't hold
    /// (`values_ok`).
    Invalid,
    /// The VP has both a delivery to redo and a pending exception event (`child::both_pending`).
    Events,
}

/// The status that DispatchVp returns for refusal `f`, with `bad` the one that the glue has for the
/// VMM's invalid inputs (`Host::inputs`). For a VP that the dispatch held, hv-spec explains it
/// (`model::lemma_status`); for the CPU and the slot, the glue's checks before the dispatch tie it
/// to hv-spec's model.
pub fn status(f: Refusal, bad: Status) -> (r: Status)
    ensures
        r == spec::status(f, bad),
{
    match f {
        Refusal::Cpu => codes::FEATURE_UNAVAILABLE,
        Refusal::Slot(Observed::Empty) => codes::INVALID_VP_INDEX,
        Refusal::Slot(Observed::Setup) => codes::INVALID_PARTITION_STATE,
        Refusal::Slot(_) | Refusal::Shutdown => codes::INVALID_VP_STATE,
        Refusal::Inputs => bad,
        Refusal::Invalid | Refusal::Events => codes::INVALID_REGISTER_VALUE,
    }
}

impl Binding {
    /// The CPU may hold guest-linear translations under the tag of the VP of key `key`, which last
    /// ran on `last_cpu`, that aren't current for the VP: a remote TLB flush marked the VP stale
    /// (`marked`), or the VP ran elsewhere since, or its registers were set, which leaves its
    /// `last_cpu` none (`vps::regs::set`, `regs::activate`, `vps::xsave::set_state`), or, under
    /// the shared tag (`!own`), another VP ran on the CPU last. Under a tag of its own (`own`), the
    /// guest-linear translations that other VPs cached on the CPU since are none that the VP can
    /// use: none of its partition's VPs has the tag, and another partition's carry that partition's
    /// nested root. That needs a tag that no other VP of the partition has; that stays the VP's for
    /// its life, so that `last_cpu` speaks of the tag that the VP runs under; and that, once the
    /// tag passes to another VP, each CPU drops its old translations under the tag and the nested
    /// root before the new VP uses them there: for a nested root that another partition had, the
    /// retire protocol's purge did so on every CPU before hv reused the root (T4); for a VP created
    /// again in the slot, its first dispatch on each CPU flushes the tag there before it enters,
    /// since its `last_cpu` is none on the first CPU and names another CPU on each one after.
    /// CreateVp and the VP directory meet the first two and CreateVp's part of the last, which is
    /// proven: each VP slot has its VP's tag for good (`directory::slot::Slot::tag`), VP `i` of
    /// partition `p`'s own `tags::own_vp_tag(p, i)`, which no other VP index of the partition takes
    /// as its own (`tags::proofs::lemma_child_apart`), or the shared one; CreateVp's
    /// `vps::regs::build` gives a new VP its slot's tag and a record whose `last_cpu` is none; and
    /// the slots' run-owner protocol parks and hands out a VP's record only under its slot's tag
    /// (`directory::Records::parked`), which DispatchVp's run keeps through each iteration of its
    /// loop (`record::Record::keeps_areas`) and asserts of each entry (`child::enter_planned`), so a
    /// VP keeps its tag for its life, and runs under it at each entry.
    pub fn stale(&self, key: u64, last_cpu: Option<u64>, marked: bool, own: bool) -> (s: bool)
        ensures
            s == (marked || !(last_cpu == Some(self.cpu) && (own || self.last == Some(key)))),
    {
        marked || match last_cpu {
            Some(c) => c != self.cpu || !(own || self.last == Some(key)),
            None => true,
        }
    }
}

/// CR0.PG.
pub const CR0_PG: u64 = 1 << 31;

/// CR4.PAE.
pub const CR4_PAE: u64 = 1 << 5;

/// EFER.LMA.
pub const EFER_LMA: u64 = 1 << 10;

/// A guest in 32-bit PAE paging mode (CR0.PG and CR4.PAE set, EFER.LMA clear), whose
/// page-directory pointers v0 doesn't keep: VM entry would load them from the control block,
/// stale since a VMM's paging write. DispatchVp refuses it (docs/abi.md, a v0 restriction).
pub open spec fn spec_pae_paging(g: Guest) -> bool {
    &&& g.reg(Reg::Cr0) & CR0_PG != 0
    &&& g.reg(Reg::Cr4) & CR4_PAE != 0
    &&& g.reg(Reg::Efer) & EFER_LMA == 0
}

/// `spec_pae_paging` of `block`'s guest.
pub fn pae_paging<B: ControlBlock>(block: &B) -> (r: bool)
    ensures
        r == spec_pae_paging(block.guest()),
{
    block.reg(Reg::Cr0) & CR0_PG != 0 && block.reg(Reg::Cr4) & CR4_PAE != 0 && block.reg(Reg::Efer)
        & EFER_LMA == 0
}

/// DispatchVp refuses the VP of record `rec` for its state (`Refusal::Invalid`): its guest is in
/// 32-bit PAE paging mode (`pae_paging`), its control block fails `cpu`'s entry checks, its first
/// delivery is one that VM entry can't make (`child::delivery_ok`), or its switched MSRs hold
/// values that the CPUs, with rules `rules`, wouldn't load (`exits::msrs_loadable`). The dispatch
/// checks the record that the VMM's inputs give, and a stage B VP's that its latches then give
/// (`latch::latch_hold`). It refuses exactly where one of the checks fails (`spec::checks_fail`).
fn invalid<P: Processor>(cpu: &P, rec: &Record<P::Block>, rules: MsrRules) -> (r: bool)
    ensures
        r == checks_fail(cpu, *rec, rules),
{
    pae_paging(&rec.block) || !cpu.check(&rec.block) || !delivery_ok(
        rec.block.reg(Reg::Cr0),
        rec.redo,
        rec.event0,
    ) || !msrs_loadable(&rec.msrs, rules)
}

/// DispatchVp refuses the VP for the VMM's inputs `inputs` (`Refusal::Invalid`) unless each of
/// their fields holds a value that the VP can hold, as SetVpRegisters takes it: hv-vp's verified
/// `vps::policy::check` decides it for `limits`, those of the VP's CPUID table `table`, and with
/// `star_low_reserved` hv-spec's rule for STAR. It's the check of the values that hv-spec's
/// DispatchVp makes (`values_valid`, `model::lemma_values`).
fn values_ok(
    inputs: &Inputs,
    limits: &Limits,
    star_low_reserved: bool,
    Ghost(table): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (r: bool)
    requires
        inputs.wf(),
        limits_ok(table, *limits),
        star_low_reserved == abi::star_low_reserved(),
    ensures
        r == spec::fields_valid(table, *inputs),
{
    let mut k: usize = 0;
    while k < inputs.len
        invariant
            inputs.wf(),
            limits_ok(table, *limits),
            star_low_reserved == abi::star_low_reserved(),
            k <= inputs.len,
            forall|j: int|
                0 <= j < k ==> value_valid(
                    table,
                    #[trigger] inputs.fields@[j].0 as nat,
                    inputs.fields@[j].1 as int,
                ),
        decreases inputs.len - k,
    {
        let (n, value) = inputs.fields[k];
        proof {
            assert(field(inputs.fields@[k as int].0, inputs.fields@[k as int].1));
        }
        if !check(limits, n, value, star_low_reserved, Ghost(table)) {
            return false;
        }
        k += 1;
    }
    true
}

/// What a dispatch returns: its outcome, the claim on a VP that shut down, which the caller
/// hands to the VP port, which parks it shut (`Slot::park_shut`), and, for the proofs, what the
/// dispatch saw of a VP that it held (`Seen`).
pub type Dispatched<B, M> = (
    Result<Stop, Refusal>,
    Option<Claim<Record<B>, M>>,
    Ghost<Option<Seen<B>>>,
);

/// What a dispatch that held the VP saw of it, for the proofs: the VP's record as the dispatch
/// found it (`found`), the VMM's inputs if it read them (`inputs`, `Host::inputs`), the record
/// with them taken (`taken`, `inputs::take`), a stage B VP's record with its latches applied
/// (`latched`, `latch::latch_hold`), the view of its APIC side that the latches applied to, if
/// they did (`side`), whether hv then decided that the VP sleeps (`sleeps`), the entries of the
/// history of a stage A VP's event words that the give of its run page's event found and left, if
/// the dispatch gave one (`given`, `take_injection`), the record that the run starts from (`start`),
/// and what the run did, if the VP ran (`ran`, `Ran::ok`).
/// `spec::refusal` says why the dispatch refuses the VP, and `spec::made` what it made of the
/// record. That these are the VP's own records, and the host's answer, rests on the code that
/// threads them, as `dispatch`'s ghost code takes them: `found` right after `Slot::hold`, `inputs`
/// from `Host::inputs`' answer, and `start` right before `Slot::run`, ahead of the block's load, the
/// tag's flush, and the software state's switch, which keep the record but for what the block holds
/// beyond its view, and the SYSCALL MSRs in it where the backend switches them (`Host::enter`,
/// `ran::loaded`).
pub struct Seen<B> {
    pub found: Record<B>,
    pub inputs: Option<Inputs>,
    pub taken: Record<B>,
    pub latched: Record<B>,
    pub side: Option<LocalView>,
    pub sleeps: bool,
    pub given: Option<(Entry, Entry)>,
    pub start: Record<B>,
    pub ran: Option<Ran<B>>,
}

/// Takes `event`, which the VP's run page asks hv to inject, for a dispatch that runs the VP, as
/// DispatchVp does (docs/abi.md, the run page's injection): for a stage A VP, the dispatch asserts
/// it in the slot's event words on its bus, with the words' seal in `last` (`HeldBus::give`), as
/// AssertInterrupt would, and returns the entries of the words' history that the write found and
/// left, by which the VMM's event with its vector joined the slot's events. For a stage B VP (`apic`), an external interrupt is the VMM's PIC's,
/// whose vector it returns: that vector stays in the run page until the VP's run injects it
/// (`child::run`), and the dispatch hands back what's left of it as it ends (`Host::ended`). A stage
/// B VP's NMI pends from its VMM in the hold in which hv applies the VP's latches and decides
/// whether it sleeps (`latch::latch_hold`), so that DispatchVp takes it and decides in one hold, as
/// its one hv-spec step does.
fn take_injection<B: ControlBlock, H: Host<B>>(
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    last: &mut Tracked<Last>,
    apic: bool,
    event: Option<Injection>,
) -> (r: (Option<u8>, Ghost<Option<(Entry, Entry)>>))
    requires
        event_ok(event),
        bus.of_side(old(last)@),
        old(last)@.writes.made() == Seq::<Write>::empty(),
    ensures
        bus.of_side(final(last)@),
        final(last)@.side == old(last)@.side,
        final(last)@.words == old(last)@.words,
        final(last)@.writes.made() == given_writes(event, r.1@),
        r.0 matches Some(v) ==> 16 <= v,
        !apic ==> r.0 is None,
        apic ==> r.0 == spec::pic_of(event),
        r.1@ is Some <==> !apic && event is Some,
        r.1@ matches Some(g) ==> g.0.instance_id() == bus.events_id() && gave(
            g.0,
            g.1,
            vector_of(event->Some_0),
        ),
{
    match event {
        Some(e) if !apic => {
            let Tracked(entries) = bus.give(e, Tracked(None), last);
            (None, Ghost(Some(entries)))
        },
        Some(Injection::Interrupt { vector }) => (Some(vector), Ghost(None)),
        _ => (None, Ghost(None)),
    }
}

/// The deadline that the run page reports as a dispatch of the VP that `host` holds returns
/// (docs/abi.md): when a stage B VP's (`apic`) timer is due next, read in one hold of its lock, in
/// the root's TSC (`apic::timer::deadline`), and 0 for a stage A VP's.
fn run_page_deadline<B: ControlBlock, H: Host<B>>(
    host: &H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    apic: bool,
) -> u64 {
    if apic {
        let (lock, _) = bus.local();
        deadline(lock, timer_now(host))
    } else {
        0
    }
}

/// The CR8 that the register page and the exit message show as a dispatch of the VP whose record
/// is `rec` returns: a stage B VP's TPR's class, which its APIC side on the dispatch's bus `bus`
/// holds, read in one hold of its lock that only reads (`apic::regs::cr8`), with the history's
/// entry for the side that it read, which is `last`'s, the last entry of the dispatch's holds of
/// the side before it, if any, or a later one, and the history's instance; and otherwise, or for a
/// slot that holds no side, the record's CR8. The record holds it once the dispatch writes it there
/// (`Host::shown`).
fn shown_cr8<B: ControlBlock, H: Host<B>>(
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    rec: &Record<B>,
    Tracked(last): Tracked<&Last>,
) -> (r: (u8, Ghost<(LocalHistory::history, InstanceId)>))
    requires
        bus.of_side(*last),
    ensures
        rec.cr8 < 16 ==> r.0 < 16,
        !rec.apic ==> r.0 == rec.cr8,
        (Shown {
            rec: (Record { cr8: r.0, ..*rec }),
            seen: r.1@.0,
            inst: r.1@.1,
            last: last.side,
        }).ok(),
{
    let ghost mut seen: (LocalHistory::history, InstanceId) = arbitrary();
    let cr8 = if rec.apic {
        let (lock, instance) = bus.local();
        let (class, Tracked(entry)) = crate::apic::regs::cr8(lock, instance, Tracked(&last.side));
        proof {
            seen = (entry, instance@.id());
        }
        match class {
            Some(c) => c,
            None => rec.cr8,
        }
    } else {
        rec.cr8
    };
    proof {
        if let Some(l) = seen.0.value() {
            lemma_derived_cr8(Record { cr8, ..*rec }, l);
        }
    }
    (cr8, Ghost(seen))
}

/// The dispatch took the VMM's inputs into the VP's record, for a run: the host clears the
/// register page's dirty bits (`Host::took`). It sets `called`, which says to the proofs of a
/// refusal that it did (`Host::unchanged`).
fn took_inputs<B: ControlBlock, H: Host<B>>(host: &mut H, called: &mut Ghost<bool>)
    ensures
        final(called)@,
{
    host.took();
    *called = Ghost(true);
}

/// From `before` to `after`, the CPU got back what the host kept, `root`, in the registers that hv
/// switched for the VP (`given_back`), or holds the same if the host switched nothing.
pub open spec fn handed_back<B: ControlBlock>(
    root: Option<Held>,
    before: Held,
    after: Held,
) -> bool {
    match root {
        Some(kept) => given_back::<B>(kept, after),
        None => after == before,
    }
}

/// Shows the VMM the record `rec` of the VP that `host` holds, as its run ends. A stage B VP's CR8
/// is the class of the TPR that its APIC side holds, which the guest's and the VMM's writes of CR8
/// and the TPR reach rather than its record: the record takes it now, after the run (`shown_cr8`,
/// `Host::shown`), read at or after `last`, the last entry of the side's history that the
/// dispatch's holds of the side found or wrote before, its run's among them. The host then switches
/// the CPU back if `switched` (`Host::leave`), to what `root` says that it kept, or, without a switch,
/// only shows the record (`Host::publish`).
fn show_record<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    switched: bool,
    Tracked(last): Tracked<&Last>,
    regs: &mut Tracked<Held>,
    root: &mut Tracked<RootHeld>,
)
    requires
        old(rec).cr8 < 16,
        bus.of_side(*last),
        switched == old(root)@.root() is Some,
        switched ==> Switched::of(old(regs)@, *old(rec)).current(),
    ensures
        *final(rec) == (Record {
            cr8: final(rec).cr8,
            msrs: final(rec).msrs,
            xsave_perm: final(rec).xsave_perm,
            ..*old(rec)
        }),
        final(rec).keeps_areas(*old(rec)),
        final(rec).cr8 < 16,
        !old(rec).apic ==> final(rec).cr8 == old(rec).cr8,
        switched ==> stands(*final(rec), old(regs)@),
        handed_back::<B>(old(root)@.root(), old(regs)@, final(regs)@),
        final(root)@.root() is None,
{
    let (cr8, Ghost(seen)) = shown_cr8::<B, H>(bus, rec, Tracked(last));
    rec.cr8 = cr8;
    proof {
        host.shown(Shown { rec: *rec, seen: seen.0, inst: seen.1, last: last.side });
    }
    if switched {
        host.leave(rec, regs, root);
    } else {
        host.publish(rec);
    }
}

/// Leaves the VP of record `rec` an XSAVE state that the CPUs load (T7), after a run that found the
/// record as `pre`. The run and the host's switch kept the limits, and an XCR0 that XSETBV loads
/// for them (`child::run`, `Host::leave`). The area that the run's XSAVEC wrote is the one that the
/// VP's next run loads, so hv checks that XRSTORS takes its header and MXCSR for the VP's
/// components, and returns whether it does, and so kept it. No processor writes one that it
/// doesn't. If one did, hv gives the area its initial configuration but for the XMM registers,
/// which keep the values that the host's register page published as it left, so that no parked VP
/// holds an area that hv can't load. Its own function, since what it says of the area's bytes is
/// dear in a query with more than that.
fn settle_area<B: ControlBlock, M: Records<Record<B>>>(
    rec: &mut Record<B>,
    Ghost(pre): Ghost<Record<B>>,
) -> (kept: bool)
    requires
        old(rec).areas::<M>(),
        xstate_ok(pre),
        old(rec).limits == pre.limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features),
    ensures
        final(rec).areas::<M>(),
        xstate_ok(*final(rec)),
        *final(rec) == (Record { xsave_perm: final(rec).xsave_perm, ..*old(rec) }),
        kept ==> *final(rec) == *old(rec),
        kept == header_ok(old(rec).limits.features, area_of(*old(rec))),
{
    let e = rec.limits.features;
    let area: &XsaveArea = ptr_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow()),
    );
    let kept = area_header_ok(area, e);
    if !kept {
        let bytes: &mut XsaveArea = ptr_mut_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow_mut()),
        );
        reset_keeping_xmms(bytes, e);
    }
    proof {
        assert(area_size(e) <= area_of(pre).len());
        assert(area_valid(e, area_of(*rec)));
    }
    kept
}

/// How `finish_run` ended a run: the stop that the dispatch reports, and for the proofs, the record as
/// the host saved it, and whether hv lost its XSAVE area (`ran::saved`).
type Finished<B> = (Stop, Ghost<(Record<B>, bool)>);

/// Ends the run of the VP of record `rec` once it stopped for `stop`, whether or not it entered the
/// VP: `cpu` holds the VP's control block loaded, and if `switched`, the state that hv switches in
/// software is still the VP's, which the host switched in from `pre` (`Host::enter`); a stage B VP
/// that sleeps never has it switched in, and its record, `pre` but for its CR8, holds all of it.
/// The host shows the record, and switches the CPU back (`show_record`), hv checks the XSAVE area
/// that the run wrote (`settle_area`), a stage B VP that shut down has its APIC side left not
/// halted (`apic::shut::unhalt`, `Host::unhalted`), and `cpu` clears the control block, so that the
/// record parks again (`Record::parkable`). Returns the stop that the dispatch reports: `stop`, or
/// a shutdown for an area that XRSTORS wouldn't take, unless `stop` is one that hv's fatal path
/// takes, and for the proofs, the record as the host saved it, and whether hv lost its area so
/// (`ran::saved`). Its own function, so that `dispatch`'s proof doesn't carry these steps.
#[allow(clippy::too_many_arguments, reason = "the run's stop and switch, and its ghost facts")]
fn finish_run<P: Processor, H: Host<P::Block>, M: Records<Record<P::Block>> + Blocks<P::Block>>(
    cpu: &mut P,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, H::Memory, H::Kicks>,
    stop: Stop,
    switched: bool,
    Ghost(pre): Ghost<Record<P::Block>>,
    Tracked(last): Tracked<&Last>,
    regs: &mut Tracked<Held>,
    root: &mut Tracked<RootHeld>,
) -> (r: Finished<P::Block>)
    requires
        switched == old(root)@.root() is Some,
        switched ==> Switched::of(old(regs)@, *old(rec)).current(),
        old(rec).wf(),
        old(rec).block.placement().cpu == Some(old(cpu).cpu()),
        old(cpu).current() == Some(old(rec).block.placement().id),
        old(cpu).caps().allows(old(rec).block.guest().intercepts),
        checkable(*old(rec), old(cpu).caps()),
        filtered::<P::Block, M>(old(rec).block.guest().filter),
        old(rec).areas::<M>(),
        xstate_ok(pre),
        old(rec).limits == pre.limits,
        xcr0_ok(old(rec).xcr0, old(rec).limits.features),
        features_hosted(*old(rec)),
        limits_ok(old(rec).table(), old(rec).limits),
        bus.of_side(*last),
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).runs() == old(cpu).runs(),
        final(cpu).current() is None,
        final(rec).parkable::<M>(old(cpu).caps()),
        final(rec).runs_as(*old(rec)),
        r.0 == reported(stop, r.1@.1),
        saved(*old(rec), r.1@.0, *final(rec), r.1@.1),
        switched ==> stands(r.1@.0, old(regs)@),
        handed_back::<P::Block>(old(root)@.root(), old(regs)@, final(regs)@),
        final(root)@.root() is None,
{
    let ghost caps = cpu.caps();
    proof {
        reveal(saved);
    }
    show_record::<P::Block, H>(rec, host, bus, switched, Tracked(last), regs, root);
    let ghost shown = *rec;
    // A run whose area hv lost ends as a shutdown. A machine check or malformed nested tables
    // still take hv's fatal path.
    let ghost run_left = rec.block;
    let lost = !settle_area::<P::Block, M>(rec, Ghost(pre));
    if lost {
        rec.block.set_activity(Activity::Shutdown);
    }
    let ghost mut wrote: Option<(LocalHistory::history, LocalHistory::history)> = None;
    let ghost mut inst: InstanceId = arbitrary();
    // A stage B VP that shut down, in the run or just now, isn't halted, though its APIC side may
    // still say so, from a halt before the shutdown, which only the record holds: the side becomes
    // active, so that no destination-based interrupt wakes the VP (`apic::shut`). Any other VP's
    // side stays as the run left it.
    if rec.apic && matches!(rec.block.activity(), Activity::Shutdown) {
        let (lock, instance) = bus.local();
        let Tracked(entries) = crate::apic::shut::unhalt(lock, instance, bus.seal());
        proof {
            wrote = Some((entries.0, entries.1));
            inst = instance@.id();
        }
    }
    proof {
        host.unhalted(Unhalted { rec: *rec, wrote, inst });
    }
    let ghost left = rec.block;
    cpu.clear(&mut rec.block);
    proof {
        // The run and the host's switch leave the block ready, and a shutdown and the clearing
        // keep it so.
        assert(ready(run_left, caps));
        if lost {
            lemma_shut(run_left, left, caps);
        }
        lemma_same_guest(left, rec.block, caps);
    }
    let stop = match stop {
        Stop::MachineCheck | Stop::Reset => stop,
        _ => if lost {
            Stop::Shutdown
        } else {
            stop
        },
    };
    (stop, Ghost((shown, lost)))
}

/// Flushes the tag of the VP of record `rec`, of slot key `key`, on `cpu`, the CPU that `binding`
/// describes, where the CPU's guest-linear translations under it may not be current for the VP
/// (`Binding::stale`, with the VP's stale mark `marked`), and says whether it did: the VP then
/// enters with its tag dropped from the CPU's guest-linear tags. The tag is the VP's own unless it's
/// the children's shared one, and an own tag's fast path rests on what `Binding::stale` says such a
/// tag must be. Its contract names each of the rule's conditions, so that dropping one fails
/// verification, and `run_held` asserts each of them, for the VP as it was before the run. Its own
/// function, so that `run_held`'s proof doesn't carry the flush.
fn flush_stale<P: Processor>(
    cpu: &mut P,
    binding: &Binding,
    key: u64,
    rec: &Record<P::Block>,
    marked: bool,
) -> (stale: bool)
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).entry_caps() == old(cpu).entry_caps(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        final(cpu).runs() == old(cpu).runs(),
        final(cpu).current() == old(cpu).current(),
        marked ==> stale,
        rec.last_cpu != Some(binding.cpu) ==> stale,
        rec.block.guest().vp_tag == CHILD_VP_TAG && binding.last != Some(key) ==> stale,
        stale ==> !final(cpu).linear().contains(rec.block.guest().vp_tag),
{
    let tag = rec.block.vp_tag();
    let stale = binding.stale(key, rec.last_cpu, marked, tag != CHILD_VP_TAG);
    if stale {
        cpu.flush(Flush::Vp(tag));
    }
    stale
}

/// How a dispatch's run ended (`run_loaded`): the stop that the dispatch reports, the PIC's vector
/// that's left in the run page, the wake set of a run that hv ended for its receivers, and, for the
/// proofs, what the run did if the VP ran (`Ran`), and the record as the host saved it, whether hv
/// lost its XSAVE area (`ran::saved`), and the record that the dispatch hands back, which a VP that
/// sleeps has from them alone.
type RunEnd<B> = (
    Stop,
    Option<u8>,
    Option<WakeSet>,
    Ghost<Option<Ran<B>>>,
    Ghost<(Record<B>, bool, Record<B>)>,
);

/// Runs the VP of record `rec`, in slot `slot`, whose control block `run_held` made current on
/// `cpu`, the CPU that `binding` describes, until hv returns the CPU to the root (`child::run`), ends
/// the run (`finish_run`), notes the CPU as the VP's last, and counts a run that entered the VP. A
/// stage B VP that sleeps, which `asleep` ends, never enters. `pic`, `last`, and `checks` are
/// `run_held`'s. It returns how the run ended, with what it did from record `start`, which `rec` was
/// before `run_held` loaded it (`loaded`), and its log, `calls`, has the calls of the host that this
/// asks for (`ran::calls`). Its own function, so that `run_held`'s proof doesn't carry the run.
#[allow(clippy::too_many_arguments, reason = "`run_held`'s, once it loaded the VP")]
fn run_loaded<
    P: Processor,
    H: Host<P::Block, Memory = M>,
    M: Records<Record<P::Block>> + Blocks<P::Block>,
>(
    cpu: &mut P,
    binding: &Binding,
    slot: &Slot<Record<P::Block>, M>,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, M, H::Kicks>,
    asleep: Option<Stop>,
    pic: Option<u8>,
    last: &mut Tracked<Last>,
    Ghost(written): Ghost<Seq<Write>>,
    checks: &mut CheckSlot,
    Ghost(start): Ghost<Record<P::Block>>,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
    root: &mut Tracked<RootHeld>,
) -> (r: RunEnd<P::Block>)
    requires
        asleep is None == old(root)@.root() is Some,
        asleep is None ==> switched_in(start, *old(rec), old(regs)@),
        old(calls)@.made() == Seq::<Call>::empty(),
        loaded(start, *old(rec)),
        old(checks).cpu() == old(cpu).cpu(),
        old(cpu).current() == Some(old(rec).block.placement().id),
        old(rec).block.placement().cpu == Some(old(cpu).cpu()),
        old(cpu).caps().allows(old(rec).block.guest().intercepts),
        old(rec).wf(),
        checkable(*old(rec), old(cpu).caps()),
        filtered::<P::Block, M>(old(rec).block.guest().filter),
        spec_ctrl_apart::<P>(old(rec).block.guest().filter, old(cpu).runs_on()),
        old(rec).areas::<M>(),
        xstate_ok(*old(rec)),
        features_hosted(*old(rec)),
        limits_ok(old(rec).table(), old(rec).limits),
        old(rec).rooted(bus@.sender()),
        old(rec).block.guest().activity is Active,
        pic matches Some(v) ==> 16 <= v,
        bus.of_side(old(last)@),
        old(last)@.writes.made() == written,
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).current() is None,
        final(rec).parkable::<M>(old(cpu).caps()),
        final(rec).runs_as(*old(rec)),
        final(rec).last_cpu == Some(binding.cpu),
        r.2 is Some ==> r.0 is Interrupted || r.0 is Shutdown,
        r.3@ is None <==> asleep is Some,
        r.3@ matches Some(n) ==> n.of(start, pic, r.0, r.1, *final(rec)),
        r.4@.2 == *final(rec),
        r.3@ is None ==> saved(*old(rec), r.4@.0, r.4@.2, r.4@.1),
        final(calls)@.made() == ran::calls(r.3@),
        final(cpu).runs_on() == old(cpu).runs_on(),
        ran::on_own::<P>(old(cpu).runs_on(), old(cpu).runs(), final(cpu).runs(), r.3@),
        r.3@ matches Some(n) ==> n.steps.gated() ==> held_back::<P>(n.end.block),
        r.3@ matches Some(n) ==> n.steps.refused() ==> turned_away::<P>(
            old(cpu).entry_caps(),
            n.end,
        ),
        bus.of_side(final(last)@),
        handed_back::<P::Block>(old(root)@.root(), old(regs)@, final(regs)@),
        final(root)@.root() is None,
{
    let ghost first = *rec;
    proof {
        if asleep is None {
            ran::lemma_current(start, first, regs@);
        }
    }
    let mut steps: Ghost<Steps<P::Block>> = Ghost(
        Steps::begin(first, pic, (cpu.cpu(), cpu.runs().len()), written),
    );
    let (stop, handled, entered, untaken, wake) = match asleep {
        Some(stop) => (stop, 0, false, pic, None),
        None => run(cpu, rec, host, bus, pic, last, checks, &mut steps, calls, regs),
    };
    let ghost (end, ended, has) = (*rec, stop, regs@);
    let (stop, Ghost(shown)) = finish_run::<P, H, M>(
        cpu,
        rec,
        host,
        bus,
        stop,
        asleep.is_none(),
        Ghost(first),
        Tracked(last.borrow()),
        regs,
        root,
    );
    let ghost left = *rec;
    rec.last_cpu = Some(binding.cpu);
    if entered {
        slot.count(matches!(stop, Stop::Interrupted), handled);
    }
    let ghost mut ran = None;
    proof {
        reveal(ran::on_own);
        ran::lemma_saved_cpu(end, shown.0, left, *rec, shown.1);
        if asleep is None {
            ran =
            Some(
                Ran::new(
                    steps@,
                    start,
                    first,
                    pic,
                    end,
                    untaken,
                    ended,
                    shown.0,
                    shown.1,
                    *rec,
                    old(regs)@,
                    has,
                ),
            );
        }
    }
    (stop, untaken, wake, Ghost(ran), Ghost((shown.0, shown.1, *rec)))
}

/// Runs the VP of record `rec`, which the dispatch holds as running on `cpu`, the CPU that `binding`
/// describes, in slot `slot` of key `key`, and which it found fit to run: it makes the VP's control
/// block current, drops the VP's guest-linear translations where the CPU's may not be its own
/// (`flush_stale`), switches the state that hv switches in software to the VP's (`Host::enter`), and
/// runs it (`run_loaded`), after which the record parks again (`Record::parkable`). A stage B VP
/// that sleeps, which `asleep` ends, never enters. `pic` is the PIC's vector in the run page of a
/// stage B VP, `last` the last entry of its APIC history that the dispatch's holds of its side found
/// or wrote, `inited` whether a latched INIT of its applied, and `found` the VP's last CPU and the
/// CPU's last VP as the dispatch found them, which the flush rule is about; `checks` is the CPU's
/// slot for its checks before each entry (`Host::refresh`), and `calls` the run's log. Returns how the
/// run ended (`RunEnd`), and the deadline for the run page (`run_page_deadline`). Its own function, so
/// that `dispatch`'s proof doesn't carry these steps.
// Only ghost code reads the flush's `stale`, and plain builds erase ghost code.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[allow(clippy::too_many_arguments, reason = "what the dispatch found of the VP before its run")]
fn run_held<
    P: Processor,
    H: Host<P::Block, Memory = M>,
    M: Records<Record<P::Block>> + Blocks<P::Block>,
>(
    cpu: &mut P,
    binding: &Binding,
    slot: &Slot<Record<P::Block>, M>,
    key: u64,
    rec: &mut Record<P::Block>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<P::Block>, M, H::Kicks>,
    rules: MsrRules,
    asleep: Option<Stop>,
    pic: Option<u8>,
    last: &mut Tracked<Last>,
    Ghost(written): Ghost<Seq<Write>>,
    Ghost(inited): Ghost<bool>,
    Ghost(found): Ghost<(Option<u64>, Option<u64>)>,
    checks: &mut CheckSlot,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
    root: &mut Tracked<RootHeld>,
) -> (r: (RunEnd<P::Block>, u64))
    requires
        old(root)@.root() is None,
        old(calls)@.made() == Seq::<Call>::empty(),
        binding.cpu as nat == old(cpu).cpu(),
        old(checks).cpu() == old(cpu).cpu(),
        old(rec).parkable::<M>(old(cpu).caps()),
        spec_ctrl_apart::<P>(old(rec).block.guest().filter, old(cpu).runs_on()),
        old(rec).rooted(bus@.sender()),
        old(rec).block.guest().activity is Active,
        asleep is None ==> msrs_take(*old(rec), rules),
        // What the flush rule reads (`Binding::stale`) is as the dispatch found it, but for the
        // VP's last CPU, which a latched INIT drops.
        old(rec).last_cpu == if inited {
            None
        } else {
            found.0
        },
        binding.last == found.1,
        pic matches Some(v) ==> 16 <= v,
        bus.of_side(old(last)@),
        old(last)@.writes.made() == written,
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(cpu).current() is None,
        final(rec).parkable::<M>(old(cpu).caps()),
        final(rec).runs_as(*old(rec)),
        final(rec).last_cpu == Some(binding.cpu),
        r.0.2 is Some ==> r.0.0 is Interrupted || r.0.0 is Shutdown,
        r.0.3@ is None <==> asleep is Some,
        r.0.3@ matches Some(n) ==> n.of(*old(rec), pic, r.0.0, r.0.1, *final(rec)),
        r.0.4@.2 == *final(rec),
        r.0.3@ is None ==> saved(*old(rec), r.0.4@.0, r.0.4@.2, r.0.4@.1),
        final(calls)@.made() == ran::calls(r.0.3@),
        final(cpu).runs_on() == old(cpu).runs_on(),
        ran::on_own::<P>(old(cpu).runs_on(), old(cpu).runs(), final(cpu).runs(), r.0.3@),
        r.0.3@ matches Some(n) ==> n.steps.gated() ==> held_back::<P>(n.end.block),
        r.0.3@ matches Some(n) ==> n.steps.refused() ==> turned_away::<P>(
            old(cpu).entry_caps(),
            n.end,
        ),
        bus.of_side(final(last)@),
        given_back::<P::Block>(old(regs)@, final(regs)@),
{
    let ghost caps = cpu.caps();
    // A checkable record stays checkable through the run: loading and clearing the block keep
    // its guest state, canonical form, and filter, the host's switch changes only the SYSCALL MSRs
    // in it, if any, and the run keeps it checkable (`child::run`).
    let ghost parked = rec.block;
    cpu.load(&mut rec.block);
    proof {
        lemma_same_guest(parked, rec.block, caps);
    }
    // The run is published (`Slot::run`) before the dispatch takes the VP's stale mark, so a
    // remote TLB flush that marks the VP later sees the run. A stage B VP that sleeps keeps
    // its mark, as hv-spec's `vp::halt_now` keeps it stale.
    let marked = asleep.is_none() && bus.take_stale();
    let ghost tag = rec.block.guest().vp_tag;
    let stale = flush_stale(cpu, binding, key, rec, marked);
    proof {
        // An INIT that applied dropped the VP's translations, as a processor's INIT flushes
        // its TLBs (`latch::latch_hold`), so the flush comes whatever CPU the VP ran on last.
        assert(inited ==> stale);
        // hv-spec's `fresh`: a VP that a remote TLB flush marked enters only after the flush.
        assert(marked ==> stale);
        // So does one that ran elsewhere since it last ran here, or whose registers were set, and
        // under the shared tag, one after which another VP ran here (`Binding::stale`).
        assert(old(rec).last_cpu != Some(binding.cpu) ==> stale);
        assert(tag == CHILD_VP_TAG && binding.last != Some(key) ==> stale);
    }
    let ghost pre = *rec;
    // The record's XSAVE state is one that the CPUs load: every parked record's is, and the
    // VMM's fields keep it so (`inputs::take`). So the host's switch loads it unchecked. Its
    // switched MSRs passed the checks (`invalid`), as a stage B VP's latched record's did
    // (`latch::latch_hold`), and taking the event keeps them, so WRMSR takes them. It
    // keeps the record but for the SYSCALL MSRs that the block may hold, so a checkable record
    // stays checkable. A stage B VP that sleeps never enters, so hv switches none of its
    // state, which saves a spurious wake the XSAVE switch and the mitigations' IBPB.
    if asleep.is_none() {
        host.enter(rec, Ghost(rules), regs, root);
    }
    proof {
        lemma_same_guest(pre.block, rec.block, caps);
        // So the VP enters with no guest-linear translation under its tag on the CPU
        // (`Processor::linear`) unless the CPU ran it last and they're still current.
        assert(stale ==> !cpu.linear().contains(tag));
        ran::lemma_loaded(*old(rec), *rec);
    }
    let ghost first = *rec;
    let (stop, untaken, wake, ran, Ghost(back)) = run_loaded::<P, H, M>(
        cpu,
        binding,
        slot,
        rec,
        host,
        bus,
        asleep,
        pic,
        last,
        Ghost(written),
        checks,
        Ghost(*old(rec)),
        calls,
        regs,
        root,
    );
    // A VP that sleeps never entered, so the host saved the record that the dispatch held, as the
    // CPU loaded it, which keeps its guest.
    let ghost shown = Record { block: old(rec).block, ..back.0 };
    proof {
        if asleep is Some {
            ran::lemma_saved_loaded(*old(rec), first, back.0, back.2, back.1);
        }
    }
    let deadline = run_page_deadline::<P::Block, H>(host, bus, rec.apic);
    ((stop, untaken, wake, ran, Ghost((shown, back.1, back.2))), deadline)
}

/// Ends the dispatch of the VP that `claim` holds in slot `slot`, whose run ended as `end` says: the
/// host ends it while hv holds the VP (`Host::ended`), with the VP's timer deadline, `deadline`, and
/// then hv parks the VP, or returns the claim on one that shut down. Its precondition says that both
/// get what the run left, if the VP ran (`Ran`): the VP is parked with the record, and its run page
/// takes the PIC's vector. A VP that sleeps is parked with the record that the end of its run saved
/// (`ran::saved`). `dispatch`'s own contract can't say so, since its caller doesn't see a parked
/// record.
fn end_run<P: Processor, H: Host<P::Block, Memory = M>, M: Records<Record<P::Block>>>(
    slot: &Slot<Record<P::Block>, M>,
    claim: Claim<Record<P::Block>, M>,
    host: &mut H,
    end: RunEnd<P::Block>,
    deadline: u64,
) -> (r: Option<Claim<Record<P::Block>, M>>)
    requires
        end.3@ matches Some(n) ==> n.left == claim.record() && n.pic == end.1,
        end.3@ is None ==> end.4@.2 == claim.record(),
        end.2 is Some ==> end.0 is Interrupted || end.0 is Shutdown,
        slot.owns(claim),
        M::parked(slot.key(), slot.tag(), claim.record()),
        claim.sealed() is Some,
        claim.words() is Some,
    ensures
        r is Some == end.0 is Shutdown,
        r matches Some(c) ==> c == claim,
{
    let (stop, pic, wake, _, _) = end;
    // A shutdown may supersede the interrupted stop, but not a receiver's completed delivery.
    host.ended(stop, pic, deadline, wake.unwrap_or(WakeSet([0;32])));
    if let Stop::Shutdown = stop {
        Some(claim)
    } else {
        slot.park(claim);
        None
    }
}

/// Holds the idle VP of `slot` for a dispatch on `cpu`, by the CPU's number `me`. Before it looks
/// at the slot, it refuses a CPU that doesn't switch IA32_SPEC_CTRL, if the children reach the MSR
/// without an exit. So no VP that it holds finds another guest's value there, or leaves its own
/// (`spec_ctrl_apart`, T6). Its own function, so that `dispatch`'s proof doesn't look into what the
/// directory says of a VP's filter.
fn hold<P: Processor, M: Records<Record<P::Block>> + Blocks<P::Block>>(
    cpu: &P,
    slot: &Slot<Record<P::Block>, M>,
    me: u64,
    Ghost(caps): Ghost<Caps>,
) -> (r: Result<Claim<Record<P::Block>, M>, Refusal>)
    requires
        forall|k: nat, t: nat, r: Record<P::Block>| #[trigger]
            M::parked(k, t, r) == r.parked_under::<M>(caps, k, t),
    ensures
        r matches Ok(c) ==> {
            &&& slot.owns(c)
            &&& c.status() is Held
            &&& M::parked(slot.key(), slot.tag(), c.record())
            &&& c.sealed() is Some
            &&& c.words() is Some
            &&& spec_ctrl_apart::<P>(c.record().block.guest().filter, cpu.runs_on())
        },
        r matches Err(refusal) ==> refusal is Cpu || refusal is Slot || refusal is Shutdown,
        r matches Err(Refusal::Cpu) <==> M::filter().spec_ctrl && !P::switches_spec_ctrl(
            cpu.runs_on(),
        ),
{
    if M::child_filter().spec_ctrl && !cpu.spec_ctrl_switched() {
        return Err(Refusal::Cpu);
    }
    match slot.hold(me) {
        Ok(claim) => {
            proof {
                lemma_spec_ctrl_apart::<P, M>(claim.record().block.guest().filter, cpu.runs_on());
            }
            Ok(claim)
        },
        Err(Observed::Shutdown) => Err(Refusal::Shutdown),
        Err(observed) => Err(Refusal::Slot(observed)),
    }
}

/// Dispatches the VP that APIC bus `bus` names, in the slot of its directory that the bus selects
/// (`ApicBus::slot`), on `cpu`, the CPU that `binding` describes and that the bus names too, and
/// runs it until hv returns the CPU to the root, with the partition's TSC offset that `host` gives
/// before each entry. Every hold of the VP's own APIC side, the dispatch's and its run's, takes
/// that slot's side, through the bus checked against the dispatch's claim on the slot
/// (`child::HeldBus`), which hands out only that side and never the bus, and the VP's ICRs send
/// through it, to the VPs of the bus's partition, the VP's own. It refuses a CPU that
/// doesn't switch IA32_SPEC_CTRL where a child reaches the MSR (`hold`).
/// It holds the VP while it takes the VMM's inputs for the dispatch and checks
/// the VP: not shut down, not in 32-bit PAE paging mode (`pae_paging`), its first delivery one that
/// VM entry can make (`child::delivery_ok`), its switched MSRs ones that the CPUs, with rules
/// `rules`, take (`exits::msrs_loadable`), and its control block, with the VMM's register-page
/// fields in it, passes the entry checks. It runs the VP only if the inputs are valid, the run
/// page's event among them (`inputs::event_ok`), with values that the VP can hold (`values_ok`, by
/// `rules`' STAR rule, which is hv-spec's), and the checks pass, taking that event first
/// (`take_injection`), with the state that hv switches in software switched to the VP's. A stage B
/// VP's latched INIT and SIPI then apply, in the hold of its lock in which hv decides for it, and
/// the state that they give must pass the checks too, or the dispatch refuses the VP as invalid
/// with its latches still latched (`latch::latch_hold`). A stage B VP that's halted, or waits for a
/// SIPI, runs only if hv then decides that it wakes, and otherwise the dispatch ends with the VMM's
/// window exit or `Stop::Halted` without entering it, and without the state that hv switches in
/// software switched to the VP's: the host's `publish` rewrites its register page and reads its
/// registers for the exit message from its record. Either way, a stage B VP's record first takes
/// its CR8, the class of its TPR, from its APIC side, in a hold that only reads, for `leave` or
/// `publish` to show (`shown_cr8`, `Host::shown`). If it refuses the VP
/// once it took the VMM's fields, `inputs::restore` puts back what they replaced, so that every
/// register of its record holds what it held before. It refuses a VP that has both a
/// pending exception event and a delivery to redo (`child::both_pending`), which the VMM's fields
/// don't change. Once it knows that the VP runs, it takes that event into the delivery that the
/// entry makes first (`child::take_event`); a stage B VP that sleeps keeps it pending. Either way it
/// parks the VP again with its control block clear, so that any CPU may load it next, unless the VP
/// shut down. The host ends the dispatch before then, while the VP is still held (`Host::refused`,
/// `Host::ended`), and a run's end reports a stage B VP's timer deadline in the run page
/// (`run_page_deadline`). A VP that a triple fault shut down, in the run or before it, comes back
/// to the caller instead, claimed as running on `cpu`, and refused before anything in its record
/// changes if it was shut down before; so does one whose XSAVE area, after the run, has a header or
/// MXCSR that XRSTORS wouldn't take (`switch::area_header_ok`), which no processor's XSAVEC writes.
/// Its area is then always reset but for its XMM registers, and the run ends as a shutdown, unless
/// its stop is one that hv's fatal path takes (a machine check or a reset), which stays. A stage B
/// VP that shut down either way leaves its APIC side not halted (`finish_run`). The caller
/// hands either VP to the VP port, which parks it shut (`Slot::park_shut`) and keeps its token,
/// and until then a partition call
/// finds it running rather than waiting for it. A slot whose VP is parked shut refuses the dispatch
/// with nothing to return. It counts the runs that entered the VP in the slot. The directory keeps
/// every parked record idle for CPUs with capabilities `caps`, with the areas that it reaches, and
/// an XSAVE state that the CPUs load (`Record::parkable`), which the host's switch then loads
/// unchecked. Since the slot's key names its VP in the directory, `binding`, the CPU's only one,
/// keeps telling apart the VPs that ran on the CPU. A refusal once it holds the VP, but a shut-down
/// VP's, tells the proofs that it changed nothing of the VP (`Host::unchanged`). It also returns,
/// for the proofs, what it saw of a VP that it held (`Seen`): it refuses the VP exactly as
/// `spec::refusal` says, from what it made of the VP's record (`spec::made`), and a VP that it runs
/// starts from the record that `spec::started` says, takes its run's steps from there, and is handed
/// back as they left it (`Ran::ok`, `end_run`). `checks` is the CPU's slot for its checks before
/// each entry (`Host::refresh`), which its caller lends it, and `calls` an empty log, which has, at the
/// end, exactly the calls of the host that the run's steps ask for (`ran::calls`). Where the run's last
/// step says that the gate held an entry back, the run ended with the block of such an entry
/// (`child::held_back`), and at a refused one, with a VP whose state hv's checks don't admit, unless it
/// has a delivery to redo (`child::turned_away`). The runs of guests that the CPU made for the dispatch
/// are the ones of its run's entries, and in each the VP ran on its own registers (`ran::on_own`, T6).
/// `regs` says what the CPU holds in the registers that hv switches itself, and `root` that the host
/// keeps nothing of the root's yet. The CPU then holds the same there as before (`given_back`).
// Its own prover, so that the module's other queries don't crowd its own (#3036).
#[allow(clippy::too_many_arguments, reason = "the CPU, the VP, and what the glue lends the dispatch")]
#[verifier::spinoff_prover]
pub fn dispatch<
    P: Processor,
    H: Host<P::Block, Memory = M>,
    M: Records<Record<P::Block>> + Blocks<P::Block>,
>(
    cpu: &mut P,
    binding: &mut Binding,
    bus: &ApicBus<'_, Record<P::Block>, M, H::Kicks>,
    host: &mut H,
    rules: MsrRules,
    Ghost(caps): Ghost<Caps>,
    checks: &mut CheckSlot,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
    root: &mut Tracked<RootHeld>,
) -> (r: Dispatched<P::Block, M>)
    requires
        old(root)@.root() is None,
        old(calls)@.made() == Seq::<Call>::empty(),
        old(checks).cpu() == old(cpu).cpu(),
        rules.star_low_reserved == abi::star_low_reserved(),
        bus.wf(),
        bus.cpu() == old(binding).cpu,
        old(binding).cpu as nat == old(cpu).cpu(),
        old(cpu).caps() == caps,
        forall|k: nat, t: nat, r: Record<P::Block>| #[trigger]
            M::parked(k, t, r) == r.parked_under::<M>(caps, k, t),
    ensures
        final(cpu).cpu() == old(cpu).cpu(),
        final(cpu).caps() == old(cpu).caps(),
        final(binding).cpu == old(binding).cpu,
        r.0 is Ok ==> final(cpu).current() is None && final(binding).last == Some(bus.key() as u64),
        r.0 is Err ==> final(cpu).current() == old(cpu).current() && final(binding).last == old(
            binding,
        ).last,
        r.0 matches Ok(Stop::Shutdown) ==> r.1 is Some,
        r.1 is Some ==> (r.0 matches Ok(Stop::Shutdown)) || (r.0 matches Err(Refusal::Shutdown)),
        r.1 matches Some(c) ==> bus.holds(c) && c.status() is Running && M::parked(
            bus.key(),
            bus.directory().tag(bus.partition() as nat, bus.vp() as nat),
            c.record(),
        ) && c.sealed() is Some && c.words() is Some,
        r.2@ is None ==> (r.0 matches Err(Refusal::Slot(_))) || (r.0 matches Err(Refusal::Shutdown))
            || (r.0 matches Err(Refusal::Cpu)),
        r.0 matches Err(Refusal::Cpu) <==> M::filter().spec_ctrl && !P::switches_spec_ctrl(
            old(cpu).runs_on(),
        ),
        r.2@ is None ==> final(calls)@.made() == Seq::<Call>::empty(),
        final(cpu).runs_on() == old(cpu).runs_on(),
        given_back::<P::Block>(old(regs)@, final(regs)@),
        r.2@ is None ==> final(cpu).runs() == old(cpu).runs(),
        r.2@ matches Some(s) ==> {
            &&& final(calls)@.made() == ran::calls(s.ran)
            &&& ran::on_own::<P>(old(cpu).runs_on(), old(cpu).runs(), final(cpu).runs(), s.ran)
            &&& s.ran matches Some(n) ==> n.steps.gated() ==> held_back::<P>(n.end.block)
            &&& s.ran matches Some(n) ==> n.steps.refused() ==> turned_away::<P>(
                old(cpu).entry_caps(),
                n.end,
            )
            &&& spec::made(s)
            &&& r.0 matches Err(f) ==> spec::refusal(old(cpu), s, rules) == Some(f)
            &&& r.0 is Ok ==> spec::refusal(old(cpu), s, rules) is None && spec::started(s)
            &&& r.0 is Ok ==> spec::injected(
                s,
                bus.directory().events_id(bus.partition() as nat, bus.vp() as nat),
            )
            &&& r.0 matches Ok(stop) ==> if s.sleeps {
                s.ran is None
            } else {
                &&& s.ran matches Some(n) && n.ok(s.start, stop)
                &&& s.ran->Some_0.steps.first().left == spec::page_pic(s)
                &&& r.1 matches Some(c) ==> s.ran->Some_0.left == c.record()
            }
        },
{
    // What each step says of the record's places and of its XSAVE area's bytes goes on as it is, to
    // the next step, `made`, and `Host::unchanged`. So this proof doesn't look into it: those
    // quantifiers were most of its query.
    hide(area_valid);
    hide(at);
    hide(kept);
    hide(took);
    let (slot, key) = bus.slot();
    let mut claim = match hold::<P, M>(cpu, slot, binding.cpu, Ghost(caps)) {
        Ok(c) => c,
        Err(refusal) => {
            return (Err(refusal), None, Ghost(None));
        },
    };
    // The dispatch writes the VP's APIC side and its event words with the claim's seals, which it
    // unseals, and gives back to the claim before it parks the VP, or returns it. Its `HeldBus`
    // borrows the side's, so the bus ends there too.
    let (Tracked(seal), words) = slot.take_unsealed(&mut claim);
    // The last entry of the VP's APIC history that the dispatch's holds of the side found or wrote,
    // which the run's holds then replace, and which the dispatch's read of the TPR's class comes at
    // or after (`Host::shown`), with the event words' seal, which the run writes the words with, and
    // the writes of the words, none yet.
    let (bus, mut last) = HeldBus::new(bus, Ghost(claim), Tracked(&seal), words);
    // The PIC's vector in a stage B VP's run page, which stays there until the VP's run injects
    // it (`take_injection`).
    let mut pic: Option<u8> = None;
    // How the dispatch of a stage B VP that sleeps ends without its run (`latch::latch_hold`).
    let mut asleep: Option<Stop> = None;
    // Whether a stage B VP's latched INIT applied, which drops its cached translations.
    let ghost mut inited = false;
    // The VP's record as the dispatch found it, and what a stage B VP's latch hold that refused it
    // found and wrote (`Host::unchanged`).
    let ghost found = claim.record();
    // Whether the dispatch had the host take the VMM's inputs (`took_inputs`).
    let mut called = Ghost(false);
    let ghost mut latched: Option<LatchRefused> = None;
    // What the dispatch saw of the VP (`Seen`): the VMM's inputs, and the record with them taken
    // and then with a stage B VP's latches applied, which are the one that it found until then.
    let ghost mut seen_inputs: Option<Inputs> = None;
    let ghost mut taken_seen = found;
    let ghost mut latched_seen = found;
    let ghost mut side_seen: Option<LocalView> = None;
    let ghost mut given_seen: Option<(Entry, Entry)> = None;
    // The writes of the VP's slot's event words that the dispatch made before its run (#3292).
    let ghost mut written = Seq::<Write>::empty();
    let refusal = {
        let rec = claim.get_mut();
        if let Activity::Shutdown = rec.block.activity() {
            Some(Refusal::Shutdown)
        } else if rec.event0 & 1 == 1 && rec.redo.is_some() {
            Some(Refusal::Events)
        } else {
            match host.inputs(rec) {
                None => Some(Refusal::Inputs),
                Some(inputs) => if !event_ok(inputs.event) {
                    proof {
                        seen_inputs = Some(inputs);
                    }
                    Some(Refusal::Inputs)
                } else {
                    proof {
                        seen_inputs = Some(inputs);
                    }
                    let ghost before = *rec;
                    let limits = rec.limits;
                    match take::<P::Block, M>(rec, &inputs) {
                        None => Some(Refusal::Inputs),
                        Some(undo) => {
                            proof {
                                lemma_kept_idle(before, *rec, caps);
                            }
                            let ghost taken = *rec;
                            proof {
                                taken_seen = taken;
                                latched_seen = taken;
                            }
                            let refused = if !values_ok(
                                &inputs,
                                &limits,
                                rules.star_low_reserved,
                                Ghost(found.table()),
                            ) || invalid(cpu, rec, rules) {
                                Some(Refusal::Invalid)
                            } else if rec.event0 & 1 == 1 && rec.redo.is_some() {
                                Some(Refusal::Events)
                            } else if rec.apic {
                                // A stage B VP's latches apply, and hv decides for it, in one hold
                                // of its lock, which refuses a latched state that fails the checks
                                // and then changes nothing (`latch::latch_hold`).
                                pic =
                                take_injection::<P::Block, H>(
                                    &bus,
                                    &mut last,
                                    true,
                                    inputs.event,
                                ).0;
                                let nmi = matches!(inputs.event, Some(Injection::Nmi));
                                let window = host.windows().interrupt;
                                let now = timer_now(host);
                                let (lock, instance) = bus.local();
                                let hold = latch::latch_hold::<P, H, M>(
                                    cpu,
                                    rec,
                                    host,
                                    lock,
                                    instance,
                                    bus.seal(),
                                    nmi,
                                    pic,
                                    window,
                                    now,
                                    rules,
                                );
                                let ghost kept_rec = Record { last_cpu: taken.last_cpu, ..*rec };
                                proof {
                                    lemma_kept_trans(before, taken, kept_rec);
                                    lemma_kept_idle(before, kept_rec, caps);
                                }
                                proof {
                                    inited = hold.1;
                                    latched_seen = hold.3@;
                                    side_seen = hold.2@.1.value();
                                    assert(side_seen matches Some(l) ==> latch::spec::latched_as(
                                        taken,
                                        l,
                                        spec::nmi_of(inputs.event),
                                        spec::pic_of(inputs.event),
                                        latched_seen,
                                    ));
                                }
                                match hold.0 {
                                    Some(d) => {
                                        let Tracked(entries) = hold.2;
                                        proof {
                                            last.borrow_mut().side = Some(entries.2);
                                        }
                                        asleep =
                                        match d {
                                            Some(d) => stop_of(d),
                                            None => None,
                                        };
                                        None
                                    },
                                    None => {
                                        proof {
                                            lemma_undoes_same(undo, before, taken, *rec);
                                            latched =
                                            Some(
                                                LatchRefused {
                                                    found: hold.2@.0,
                                                    expiry: hold.2@.1,
                                                    last: hold.2@.2,
                                                    inst: instance@.id(),
                                                    vp: lock.pred().vp,
                                                    now,
                                                },
                                            );
                                        }
                                        Some(Refusal::Invalid)
                                    },
                                }
                            } else {
                                None
                            };
                            if refused.is_some() {
                                restore::<P::Block, M>(rec, &undo, Ghost(before));
                                proof {
                                    lemma_kept_idle(before, *rec, caps);
                                }
                            } else {
                                took_inputs::<P::Block, H>(host, &mut called);
                                if !rec.apic {
                                    let given = take_injection::<P::Block, H>(
                                        &bus,
                                        &mut last,
                                        false,
                                        inputs.event,
                                    );
                                    pic = given.0;
                                    proof {
                                        given_seen = given.1@;
                                        written = given_writes(inputs.event, given.1@);
                                    }
                                }
                                if asleep.is_none() {
                                    // Only a VP that runs takes its pending exception event: one
                                    // that sleeps keeps it pending, as hv-spec's `kept` does.
                                    take_event(rec);
                                }
                            }
                            refused
                        },
                    }
                },
            }
        }
    };
    let ghost seen = Some(
        Seen {
            found,
            inputs: seen_inputs,
            taken: taken_seen,
            latched: latched_seen,
            side: side_seen,
            sleeps: asleep.is_some(),
            given: given_seen,
            start: claim.record(),
            ran: None,
        },
    );
    proof {
        assert(spec::made(seen->Some_0));
        assert(spec::refusal(&*cpu, seen->Some_0, rules) == refusal);
        assert(refusal is None ==> spec::started(seen->Some_0));
        assert(refusal is None ==> pic == spec::page_pic(seen->Some_0));
        ran::lemma_not_run::<P>(cpu.runs_on(), cpu.runs());
    }
    if let Some(refused) = refusal {
        claim.put_seal(Tracked(seal));
        claim.put_words(Tracked(last.get().words));
        if let Refusal::Shutdown = refused {
            return (Err(refused), Some(slot.run(claim, binding.cpu)), Ghost(seen));
        }
        proof {
            lemma_kept_same(found);
            host.unchanged(
                Refused { found, left: claim.record(), refusal: refused, took: called@, latched },
            );
        }
        host.refused();
        slot.park(claim);
        return (Err(refused), None, Ghost(seen));
    }
    let mut claim = slot.run(claim, binding.cpu);
    proof {
        // The dispatch found the VP not shut down, and kept its activity since.
        lemma_active(claim.record(), caps);
    }
    let (end, deadline) = run_held::<P, H, M>(
        cpu,
        binding,
        slot,
        key,
        claim.get_mut(),
        host,
        &bus,
        rules,
        asleep,
        pic,
        &mut last,
        Ghost(written),
        Ghost(inited),
        Ghost((found.last_cpu, old(binding).last)),
        checks,
        calls,
        regs,
        root,
    );
    let stop = end.0;
    let ghost seen = Some(Seen { ran: end.3@, ..seen->Some_0 });
    proof {
        spec::lemma_ran(old(cpu), seen->Some_0, rules);
    }
    claim.put_seal(Tracked(seal));
    claim.put_words(Tracked(last.get().words));
    binding.last = Some(key);
    let shut = end_run::<P, H, M>(slot, claim, host, end, deadline);
    (Ok(stop), shut, Ghost(seen))
}

} // verus!
