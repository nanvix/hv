// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a stage B VP's accesses to its vLAPIC do once they exited to hv (hv-spec's `Exit::Apic`):
//! a RDMSR or a WRMSR of one of the APIC's MSRs (`switch::spec::apic_msr`), a MOV from or to
//! CR8, or a 4-byte MOV from or to a register of its xAPIC page (docs/architecture/vlapic.md,
//! "Running a stage B VP"). hv serves each from the VP's vLAPIC under the slot's lock (`apic`'s
//! rules), a read under a read hold and a write under a write hold, and completes the instruction,
//! raises #GP, or ends the run for an EOI broadcast after it releases the lock. Outside xAPIC mode,
//! the xAPIC page isn't the APIC's, and its accesses are the VMM's (`Outcome::Unclaimed`), as
//! are those of a page that the APIC's base doesn't give: the hold checks both, where the access
//! linearizes.
//!
//! The count of the timer's one-shot and periodic modes (`Local::count`) goes with the vLAPIC's
//! registers: the hold that serves a write takes both through it (`follow`), so one that changes the
//! timer's mode stops the count. The count goes by the timer's clock, which follows the root's TSC
//! (`Local::clock`).
//!
//! An access makes one write of the VP's APIC history if the vLAPIC takes it as a write, where
//! the model's `Exit::Apic` step linearizes, and none otherwise: a read's hold only reads, a fault
//! or an unclaimed access changes nothing, and a hold that finds no APIC side, which a dispatch
//! never does (`apic`), leaves it so, and the run ends as hv's own return (hv-spec's `Exit::Yield`).

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_hwspec::lapic::access::Apic;
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{Count, count_power_up};
#[cfg(verus_only)]
use hv_spec::exit::{apic_allows, apic_events, count_writes};
use hv_spec::prim::VpRef;
use hv_vlapic::count::{Counter, Entry};
use hv_vlapic::registers::{Effect, Registers};
use hv_vlapic::vlapic::Vlapic;

use super::history::LocalHistory;
use super::send::Entries;
#[cfg(verus_only)]
use super::view_of;
use super::{LocalCell, LocalPred};
#[cfg(verus_only)]
use crate::switch::spec::apic_msr as spec_apic_msr;

#[cfg(verus_keep_ghost)]
use super::timer::spec::clock_view;
#[cfg(verus_keep_ghost)]
use spec::{access_view, applies, result_of, side_result, spec_page_index, unclaimed};

verus! {

/// IA32_APIC_BASE's MSR index.
pub const IA32_APIC_BASE: u32 = 0x1b;

/// IA32_TSC_DEADLINE's MSR index.
pub const IA32_TSC_DEADLINE: u32 = 0x6e0;

/// Whether MSR `msr` is one of the APIC's (`switch::spec::apic_msr`): IA32_APIC_BASE,
/// IA32_TSC_DEADLINE, or an x2APIC register (800H to BFFH).
pub fn apic_msr(msr: u32) -> (r: bool)
    ensures
        r == spec_apic_msr(msr),
{
    msr == IA32_APIC_BASE || msr == IA32_TSC_DEADLINE || (0x800..=0xbff).contains(&msr)
}

/// A stage B VP's access to its vLAPIC (hv-spec's `ApicAccess`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// RDMSR of this MSR.
    Read(u32),
    /// WRMSR of this MSR.
    Write(u32),
    /// MOV from CR8.
    Cr8Read,
    /// MOV to CR8.
    Cr8Write,
    /// A 4-byte MOV from guest-physical address `gpa`, if the xAPIC page holds it: its register
    /// `page_index(gpa)`, at a multiple of 16 in the page.
    PageRead(u64),
    /// A 4-byte MOV to guest-physical address `gpa`, if the xAPIC page holds it.
    PageWrite(u64),
}

/// The register of the xAPIC page at guest-physical address `gpa`: its offset in the page, over
/// 16, below 256.
pub fn page_index(gpa: u64) -> (i: u64)
    ensures
        i == spec_page_index(gpa),
        i < 256,
{
    (gpa % 4096) / 16
}

/// What the vLAPIC made of an access (hv-spec's `ApicResult`, with the vLAPIC's state after it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The access raises #GP(0), and the vLAPIC is as it was.
    Fault,
    /// A read, of this value.
    Read(u64),
    /// A write, with what the vLAPIC asks of hv beyond its registers: an EOI broadcast, which ends
    /// the run, an IPI to send, or a timer register's write. A write may change more than its
    /// effect says, `Effect::None` included: IA32_TSC_DEADLINE, the LVT timer entry, or a change of
    /// IA32_APIC_BASE's mode may arm, move, or disarm the timer, and the TPR, CR8, an EOI, or the
    /// SVR may change which pending interrupt the vLAPIC lets through. So after every write, the
    /// caller reads the timer again (`Vlapic::armed_deadline`) and plans the next entry anew.
    Written(Effect),
    /// The slot holds no APIC side, which a dispatch never finds (`apic`): nothing changed, and
    /// the run ends as hv's own return, with the VP as it was, to execute the access again at its
    /// next dispatch.
    Gone,
    /// An access to the xAPIC page outside xAPIC mode, where the page isn't the APIC's (hv-hwspec's
    /// `mode::page_interface`), or to a page that IA32_APIC_BASE doesn't give: nothing changed,
    /// and the access is the VMM's, as the nested fault that it is.
    Unclaimed,
}

/// Takes the timer's count `count` through a register write with effect `effect`, with the timer's
/// clock at `now` (`Local::clock`), which found the registers `pre`, with the LVT timer entry
/// `entry`, and left `regs`: one that changes the timer's mode may stop the count. Without a clock,
/// the count stays stopped, and a write of the timer's own registers leaves it so far (#2803).
fn follow(
    count: &mut Counter,
    entry: Entry,
    Ghost(pre): Ghost<Apic>,
    regs: &Registers,
    effect: Effect,
    now: Option<u64>,
)
    requires
        entry.describes(pre),
        old(count).wf(pre),
        now is None ==> old(count)@ == count_power_up(),
        effect is Timer ==> regs@ == pre,
    ensures
        final(count).wf(regs@),
        now is None ==> final(count)@ == count_power_up(),
        count_writes(pre, regs@, old(count)@, clock_view(now), effect@, final(count)@),
{
    match (effect, now) {
        (Effect::Timer(..), _) | (_, None) => {},
        (_, Some(now)) => count.follow(entry, Ghost(pre), regs, now),
    }
}

/// Serves read `access`, a RDMSR, a MOV from CR8 or a load from the xAPIC page, from `vlapic`,
/// which a read leaves as it is, whatever the timer's count and clock, the VP's physical-address
/// width, and a write's value would be. A load outside xAPIC mode, or off the page that
/// IA32_APIC_BASE gives, is `Outcome::Unclaimed` (`spec::unclaimed`).
pub fn read(vlapic: &Vlapic, access: Access) -> (o: Outcome)
    requires
        access is Read || access is Cr8Read || access is PageRead,
        access matches Access::Read(msr) ==> spec_apic_msr(msr),
    ensures
        o is Read || o is Fault || o is Unclaimed,
        o is Unclaimed <==> unclaimed(access, vlapic@.0),
        !(o is Unclaimed) ==> forall|c: Count, now: Option<nat>, w: nat, operand: u64| #[trigger]
            apic_allows(
                vlapic@.1,
                vlapic@.0,
                vlapic@.2,
                c,
                now,
                w,
                access_view(access),
                operand,
                result_of(o, vlapic@.0, vlapic@.1, vlapic@.2, c),
            ),
{
    if let Access::PageRead(gpa) = access {
        if vlapic.apic_base() / 4096 != gpa / 4096 {
            return Outcome::Unclaimed;
        }
        return match vlapic.xapic_read(page_index(gpa)) {
            Some(value) => Outcome::Read(value as u64),
            None => Outcome::Unclaimed,
        };
    }
    match access {
        Access::Read(msr) => if msr == IA32_APIC_BASE {
            Outcome::Read(vlapic.apic_base())
        } else if msr == IA32_TSC_DEADLINE {
            Outcome::Read(vlapic.tsc_deadline())
        } else {
            match vlapic.rdmsr(msr) {
                Some(value) => Outcome::Read(value),
                None => Outcome::Fault,
            }
        },
        _ => Outcome::Read(vlapic.cr8()),
    }
}

/// Serves `access` from `vlapic` and the timer's count `count`, with the timer's clock at `now`
/// (`Local::clock`), where `operand` is a write's value (EDX:EAX, the register of a MOV to CR8, or
/// a store's register or immediate) and `maxphyaddr` the VP's physical-address width, as hv-spec's
/// `exit::apic_allows` allows it. A read, a fault and an access to the xAPIC page that the vLAPIC
/// doesn't claim (`Outcome::Unclaimed`, `spec::unclaimed`) leave both as they were. Without a
/// clock, the count stays stopped.
pub fn serve(
    vlapic: &mut Vlapic,
    count: &mut Counter,
    access: Access,
    operand: u64,
    maxphyaddr: u64,
    now: Option<u64>,
) -> (o: Outcome)
    requires
        maxphyaddr < 64,
        access matches Access::Read(msr) ==> spec_apic_msr(msr),
        access matches Access::Write(msr) ==> spec_apic_msr(msr),
        old(count).wf(old(vlapic)@.1),
        now is None ==> old(count)@ == count_power_up(),
    ensures
        !(o is Gone),
        o is Fault || o is Read || o is Unclaimed ==> final(vlapic)@ == old(vlapic)@
            && *final(count) == *old(count),
        final(count).wf(final(vlapic)@.1),
        now is None ==> final(count)@ == count_power_up(),
        o is Unclaimed <==> unclaimed(access, old(vlapic)@.0),
        !(o is Unclaimed) ==> apic_allows(
            old(vlapic)@.1,
            old(vlapic)@.0,
            old(vlapic)@.2,
            old(count)@,
            clock_view(now),
            maxphyaddr as nat,
            access_view(access),
            operand,
            result_of(o, final(vlapic)@.0, final(vlapic)@.1, final(vlapic)@.2, final(count)@),
        ),
{
    let ghost pre = vlapic@.1;
    let entry = Entry::of(vlapic.registers());
    match access {
        Access::Write(msr) => if msr == IA32_APIC_BASE {
            let from = vlapic.apic_base();
            if vlapic.set_apic_base(operand, maxphyaddr) {
                if Vlapic::base_write_resets(from, operand) {
                    *count = Counter::power_up();
                }
                Outcome::Written(Effect::None)
            } else {
                Outcome::Fault
            }
        } else if msr == IA32_TSC_DEADLINE {
            vlapic.set_tsc_deadline(operand);
            Outcome::Written(Effect::None)
        } else {
            match vlapic.wrmsr(msr, operand) {
                Some(effect) => {
                    let ghost written = vlapic@.1;
                    if let Effect::Ipi(icr) = effect {
                        vlapic.send(icr);
                    }
                    proof {
                        proofs::lemma_written_mid(pre, written, vlapic@.1, msr, operand, effect@);
                    }
                    follow(count, entry, Ghost(pre), vlapic.registers(), effect, now);
                    Outcome::Written(effect)
                },
                None => Outcome::Fault,
            }
        },
        Access::Cr8Write => if vlapic.set_cr8(operand) {
            Outcome::Written(Effect::None)
        } else {
            Outcome::Fault
        },
        Access::PageWrite(gpa) => {
            if vlapic.apic_base() / 4096 != gpa / 4096 {
                return Outcome::Unclaimed;
            }
            let index = page_index(gpa);
            match vlapic.xapic_write(index, operand as u32) {
                Some(effect) => {
                    let ghost written = vlapic@.1;
                    if let Effect::Ipi(icr) = effect {
                        vlapic.send(icr);
                    }
                    proof {
                        proofs::lemma_page_written(
                            pre,
                            written,
                            vlapic@.1,
                            index,
                            operand,
                            effect@,
                        );
                    }
                    follow(count, entry, Ghost(pre), vlapic.registers(), effect, now);
                    Outcome::Written(effect)
                },
                None => Outcome::Unclaimed,
            }
        },
        _ => read(vlapic, access),
    }
}

/// Serves stage B VP `vp`'s access `access` from its APIC side, which `lock` holds, with history
/// `instance`, where `operand` is a write's value, `width` the VP's physical-address width as
/// hv-spec's `exit::maxphyaddr` has it: its CPUID table's, capped at 63, not the host's, and `tsc`
/// the root's TSC, which the timer's clock follows (`Local::clock`). A read goes under a read hold,
/// and a write under a write hold, which writes the history once if the vLAPIC takes the write
/// (`spec::applies`), and not if it faults or doesn't claim the xAPIC page's access. It returns the
/// outcome, with the history's entries for the APIC side that the access found, at the hold's
/// linearization point, and for the one that it left, which are one and the same but after a write.
/// A slot that holds no APIC side gives `Outcome::Gone`, and the hold changes nothing. `vp` is the
/// VP whose slot holds `lock` (`LocalPred::vp`): a write's new vectors pend from it.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments, reason = "the lock with its ghost state, the access, and what it depends on")]
pub fn apply(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(seal): Tracked<&LocalHistory::sealed>,
    Ghost(vp): Ghost<VpRef>,
    access: Access,
    operand: u64,
    width: u64,
    tsc: u64,
) -> (r: (Outcome, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        seal.instance_id() == instance@.id(),
        !seal.value(),
        vp == lock.pred().vp,
        width < 64,
        access matches Access::Read(msr) ==> spec_apic_msr(msr),
        access matches Access::Write(msr) ==> spec_apic_msr(msr),
    ensures
        r.1@.0.instance_id() == instance@.id(),
        r.1@.1.instance_id() == instance@.id(),
        r.0 is Gone <==> r.1@.0.value() is None,
        r.1@.0.value() is None <==> r.1@.1.value() is None,
        r.0 is Written ==> r.1@.1.key() == r.1@.0.key() + 1,
        !(r.0 is Written) ==> r.1@.1 == r.1@.0,
        r.1@.0.value() is Some ==> applies(
            r.1@.0.value()->Some_0,
            r.1@.1.value()->Some_0,
            vp,
            access,
            operand,
            width,
            tsc,
            r.0,
        ),
{
    reveal(applies);
    if matches!(access, Access::Read(_) | Access::Cr8Read | Access::PageRead(_)) {
        let handle = lock.acquire_read();
        let cell = handle.borrow();
        let tracked found = instance.borrow().observe(cell.clock.borrow());
        let o = match &cell.local {
            Some(l) => {
                proof {
                    l.vlapic.lemma_wf();
                    l.vlapic.lemma_ids();
                }
                read(&l.vlapic, access)
            },
            None => Outcome::Gone,
        };
        handle.release_read();
        return (o, Tracked((found, found)));
    }
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (Outcome::Gone, Tracked((found, found)));
        },
    };
    l.dirty = true;
    let ghost (first, before) = (l, view_of(Some(l))->Some_0);
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
        super::proofs::lemma_counted(l.count, l.vlapic@.1, l.rate);
    }
    let now = l.clock(tsc);
    let o = serve(&mut l.vlapic, &mut l.count, access, operand, width, now);
    proof {
        super::proofs::lemma_counted(l.count, l.vlapic@.1, l.rate);
    }
    if let Outcome::Written(_) = o {
        let ghost result = side_result(o, view_of(Some(l))->Some_0);
        l.events = Ghost(apic_events(l.events@, result, vp));
        proof {
            super::proofs::lemma_apic_events_sourced(before.events, result, vp);
            proofs::lemma_written_tied(
                before,
                view_of(Some(l))->Some_0,
                vp,
                clock_view(now),
                width as nat,
                access_view(access),
                operand,
                result,
            );
        }
        let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
        proof {
            super::proofs::lemma_apic_events_latches(before.events, result, vp);
            super::proofs::lemma_tied_kept(first, l);
        }
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        return (o, Tracked((found, written)));
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (o, Tracked((found, found)))
}

} // verus!
