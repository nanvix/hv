// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's accesses to its xAPIC page in its run (docs/architecture/vlapic.md, "The assists,
//! in order"): the page stays unmapped in the partition's nested tables, so each access is a nested
//! fault, which `route` returns to the root, and which hv takes back where the vLAPIC claims the
//! page (`page_exit`). hv fetches the VP's instruction on its CPU (`fetch::fetch_on`), decodes the
//! MOV in the VP's code (`code_mode`, `hv_guest::mov::decode`), and serves an aligned 4-byte access
//! from the VP's vLAPIC (`vlapic_access`), as hv-spec's `Exit::Apic` with `ApicAccess::Page` says,
//! with the bytes that it fetched after the exit (`spec::page_op`).

use vstd::prelude::*;
use vstd::slice::slice_subrange;

use hv_abi_verus::vp::WakeSet;
use hv_guest::mov::decode;
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::Mov;
#[cfg(verus_keep_ghost)]
use hv_hwspec::insn::mov::encodes;
#[cfg(verus_keep_ghost)]
use hv_hwspec::linear::Features;
#[cfg(verus_keep_ghost)]
use hv_spec::exit::{ApicAccess, mov_size};
#[cfg(verus_keep_ghost)]
use hv_spec::prim::CpuId;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
#[cfg(verus_keep_ghost)]
use hv_virt::event::spec::len_fits;
#[cfg(verus_keep_ghost)]
use hv_virt::exit::Exit;
use hv_virt::exit::ExitInfo;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
#[cfg(verus_keep_ghost)]
use hv_virt::processor::returned;
use hv_vlapic::registers::Effect;

use super::steps::Steps;
#[cfg(verus_keep_ghost)]
use super::steps::{Did, Own, Phase, Point, Step, displaced};
use super::{HeldBus, Host, Last, Stop, fetch, keep, vlapic_access};
#[cfg(verus_keep_ghost)]
use super::{Probed, concluded, redone, spec};
#[cfg(verus_keep_ghost)]
use crate::apic::access::spec::{page_gpa, spec_page_index};
use crate::apic::access::{Access, Outcome, apply};
#[cfg(verus_only)]
use crate::directory::ipi::spec::bits;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::spec::{child_guest, ready};
#[cfg(verus_keep_ghost)]
use crate::root::hvctl::spec::operand;
use crate::root::hvctl::store_value;
#[cfg(verus_keep_ghost)]
use crate::switch::exited::reports;
#[cfg(verus_keep_ghost)]
use crate::vps::policy::spec::limits_ok;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;

verus! {

/// The code that the VP of `block` runs (`spec::code_mode`): 64-bit code with IA32_EFER.LMA and
/// CS.L, and otherwise code whose default operand size CS.D gives.
fn code_mode<B: ControlBlock>(block: &B) -> (m: Mode)
    ensures
        m == spec::code_mode(block.guest()),
{
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    if block.reg(Reg::Efer) & 0x400 != 0 && cs & 0x2000 != 0 {
        Mode::Long
    } else {
        Mode::Legacy { d: cs & 0x4000 != 0 }
    }
}

/// MOV `mov`, `len` bytes long, which bytes `insn` encode in the code of guest `g`, and which hv
/// fetched there as `at` says, with the paging features `f`, is access `access` to the xAPIC page
/// (`spec::page_op`). Apart from `page_exit`, whose query otherwise has to find `f` among all that the
/// call of `vlapic_access` asks for, and may not.
proof fn lemma_page_op(
    g: Guest,
    access: Access,
    index: nat,
    mov: Mov,
    len: u8,
    insn: Seq<u8>,
    gpr: u8,
    value: u64,
    at: (CpuId, nat),
    f: Features,
)
    requires
        access is PageRead || access is PageWrite,
        page_gpa(access) % 16 == 0,
        index == spec_page_index(page_gpa(access)) as nat,
        mov_size(mov) == 4,
        (mov is Load) == (access is PageRead),
        encodes(spec::code_mode(g), insn, mov, len as nat),
        fetch::spec::fetched_at(f, at.0, at.1, g, insn),
        mov matches Mov::Load { dst, .. } ==> dst.index == gpr,
        value == operand(g, mov),
    ensures
        spec::page_op(
            g,
            access,
            ApicAccess::Page { index, mov, len: len as nat, insn },
            gpr,
            len,
            value,
            at,
        ),
{
}

/// Handles exit `info` of the stage B VP of record `rec`, a nested fault of its final translation
/// at `gpa`, which `route` returns to the root, if the access is the VP's MOV from or to its xAPIC
/// page; otherwise it returns None, with the VP as it was, and `handle_exit` takes the exit. A read
/// hold of the VP's APIC side first checks that the vLAPIC claims the page, outside 32-bit PAE
/// paging, whose PDPTEs hv doesn't keep, for a read or a write (`access`) that no event's delivery
/// made (`info.interrupted`), and that the nested tables still refuse (`Host::spurious`). hv then
/// fetches the instruction at the VP's RIP and decodes it, and:
/// - a MOV whose direction isn't the exit's resumes the VP, which runs the instruction again: the
///   partition's other VPs changed its bytes since the exit;
/// - bytes that encode no MOV that the decoder knows, and a MOV other than an aligned 4-byte one,
///   which hv-hwspec doesn't model, or one that faults at the page's reserved offset 0, as one that
///   starts before the page does, return None, with the VP as it was: the VMM takes the access
///   (docs/architecture/vlapic.md, "Edge cases");
/// - and the vLAPIC serves the others (`vlapic_access`), with the MOV's register or immediate, and
///   the VP runs on, or the run ends as `handle_exit` ends it after an access to the vLAPIC: for
///   the receivers that an IPI woke (`wake`), the VMM's IOAPIC, or a slot that holds no APIC side.
///   A vLAPIC that no longer claims the page resumes the VP, as a MOV of the wrong direction does.
///
/// The delivery to redo is `held`: the exit cut no delivery short, since `handle_exit` takes a
/// fault that did, so nothing is displaced. It keeps `handle_exit`'s frame of the record, and
/// `last` takes the last entry of its holds of the APIC side. A run that it ends for the root
/// without a stop of its own is `handle_exit`'s forwarded one (`redone`). The access is the run's
/// next step (`steps`), with the run page's PIC vector `left`, and the guest that hv keeps a ready
/// block's (`record::spec::child_guest`).
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments, reason = "`handle_exit`'s, with the fault's address and rights")]
pub(super) fn page_exit<P: Processor<Block = B>, B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    bus: &HeldBus<'_, '_, Record<B>, H::Memory, H::Kicks>,
    info: ExitInfo,
    gpa: u64,
    access: Rights,
    held: Option<Injection>,
    carried: Option<u8>,
    wake: &mut Option<WakeSet>,
    cpu: &P,
    last: &mut Tracked<Last>,
    steps: &mut Ghost<Steps<B>>,
    Ghost(left): Ghost<Option<u8>>,
) -> (r: Option<Option<(Stop, bool)>>)
    requires
        old(rec).wf(),
        old(rec).apic,
        child_guest(*old(rec)),
        info.wf(),
        info.exit matches Exit::NestedFault {
            gpa: g,
            access: a,
            final_translation: true,
            reserved: false,
            ..
        } && g == gpa && a == access,
        reports(info, old(rec).block.exit_report()),
        info.exit.described(old(rec).block.exit_report()),
        returned(*cpu, old(rec).block, info),
        len_fits(info.interrupted),
        len_fits(held),
        *old(wake) == None,
        bus.of_side(old(last)@),
        old(last)@.writes.made() == old(steps)@.writes(),
        limits_ok(old(rec).table(), old(rec).limits),
        old(steps)@.at_exit(*old(rec), left, info, held, carried),
        old(steps)@.did().own is Not,
        old(steps)@.now() == (cpu.cpu(), cpu.runs().len()),
    ensures
        r is None ==> final(steps)@.did().own.undone(),
        r matches Some(r) ==> final(steps)@.finishes(*final(rec), info, held, r),
        r matches Some(Some((_, false))) ==> final(steps)@.did().own is Ends,
        final(steps)@.quiet_since(old(steps)@),
        final(steps)@.at_exit(final(steps)@.rec(), left, info, held, carried),
        r is None ==> final(steps)@.did() == (Did {
            own: final(steps)@.did().own,
            ..old(steps)@.did()
        }),
        r is Some ==> final(steps)@.gave(
            old(steps)@,
            displaced(info.interrupted, held, carried, final(rec).redo),
        ),
        final(steps)@.rec().apic == old(rec).apic,
        r is None || (r matches Some(Some((_, false)))) ==> final(steps)@.rec() == *old(rec),
        r is None ==> *final(rec) == *old(rec) && *final(wake) == None,
        *final(wake) != None ==> r == Some(Some((Stop::Interrupted, true))),
        *final(wake) matches Some(w) ==> bits(w).contains(true),
        final(rec).wf(),
        final(rec).keeps_areas(*old(rec)),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        forall|caps: Caps| #[trigger] ready(old(rec).block, caps) ==> ready(final(rec).block, caps),
        final(rec).limits == old(rec).limits,
        r matches Some(None) ==> final(rec).block.guest().activity == old(
            rec,
        ).block.guest().activity,
        final(rec).xcr0 == old(rec).xcr0 && final(rec).msrs == old(rec).msrs,
        bus.of_side(final(last)@),
        final(last)@.writes.made() == final(steps)@.writes(),
        r matches Some(Some((stop, true))) ==> stop is Interrupted || stop is ApicEoi,
        r matches Some(Some((stop, false))) ==> stop is Interrupted && redone(
            *old(rec),
            *final(rec),
            info,
            held,
        ),
{
    reveal(redone);
    reveal(concluded);
    // A fault of an event's delivery isn't the instruction's access.
    if access.execute || info.interrupted.is_some() || fetch::pae_mode(&rec.block) {
        return None;
    }
    let (lock, instance) = bus.local();
    // Only whether the vLAPIC claims the page counts here, not what the register reads, so the
    // timer's clock doesn't either.
    let (probe, Tracked(entries)) = apply(
        lock,
        instance,
        bus.seal(),
        Ghost(lock.pred().vp),
        Access::PageRead(gpa),
        0,
        0,
        0,
    );
    proof {
        let p = Probed {
            gpa,
            outcome: probe,
            found: entries.0,
            inst: instance@.id(),
            vp: lock.pred().vp,
        };
        let did = steps@.did();
        let phase = Phase::Exited { info, held, carried, did };
        let after = Phase::Exited { info, held, carried, did: Did { own: p.own(), ..did } };
        steps@ = steps@.add(
            *rec,
            left,
            phase,
            Step::Probed(p),
            Point { rec: *rec, left, phase: after },
        );
    }
    proof {
        last.borrow_mut().side = Some(entries.1);
    }
    match probe {
        // Tables that now allow the access leave it to `handle_exit`, which runs the VP again.
        Outcome::Read(_) => if host.spurious(gpa, access) {
            return None;
        },
        // The run ends as hv's own return, and the VP makes the access again.
        Outcome::Gone => {
            rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
            return Some(Some((Stop::Interrupted, false)));
        },
        _ => return None,
    }
    let features = host.features();
    let f = fetch::fetch_on(&rec.block, &*host, cpu, &features);
    let mode = code_mode(&rec.block);
    let bytes = slice_subrange(&f.bytes, 0, f.len);
    let found = decode(&mode, bytes)?;
    proof {
        crate::root::hvctl::proofs::lemma_gprs(mode, bytes@, found.mov, found.len as nat);
        let at = (cpu.cpu(), cpu.runs().len());
        assert(fetch::spec::fetched_at(features@, at.0, at.1, rec.block.guest(), bytes@));
    }
    let (load, size, gpr, store) = match found.mov {
        Mov::Load { size, dst } => (true, size, dst.index, 0),
        Mov::Store { size, src } => (
            false,
            size,
            0,
            store_value(size, &src, rec.block.reg(Reg::Gpr(src.index))),
        ),
        Mov::StoreImm { size, imm } => (false, size, 0, imm),
    };
    if load == access.write {
        rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
        return Some(None);
    }
    if size != 4 || !gpa.is_multiple_of(16) || gpa.is_multiple_of(4096) {
        // An access that starts before the page faults at its offset 0, which is reserved.
        return None;
    }
    let page = if load {
        Access::PageRead(gpa)
    } else {
        Access::PageWrite(gpa)
    };
    let ghost index = spec_page_index(gpa) as nat;
    let ghost op = ApicAccess::Page { index, mov: found.mov, len: found.len as nat, insn: bytes@ };
    proof {
        let at = (cpu.cpu(), cpu.runs().len());
        let g = rec.block.guest();
        lemma_page_op(g, page, index, found.mov, found.len, bytes@, gpr, store, at, features@);
    }
    let (outcome, receivers, _) = vlapic_access::<P, _, _, _>(
        rec,
        bus,
        page,
        Ghost(op),
        gpr,
        found.len,
        store,
        host.tsc(),
        Ghost(info),
        Ghost(*cpu),
        last,
        steps,
        Ghost((left, held, carried)),
    );
    rec.redo = keep(bus, rec.apic, carried, info.interrupted, held, last, steps);
    if let Some(w) = receivers {
        *wake = Some(w);
        return Some(Some((Stop::Interrupted, true)));
    }
    match outcome {
        // hv completed the EOI, which the VMM's IOAPIC takes.
        Outcome::Written(Effect::EoiBroadcast(vector)) => Some(
            Some((Stop::ApicEoi { vector }, true)),
        ),
        Outcome::Gone => Some(Some((Stop::Interrupted, false))),
        // A completed access, or one to a page that the vLAPIC no longer claims, which the VP
        // makes again.
        _ => Some(None),
    }
}

} // verus!
