// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's own handling of a child's exit does (`child::own::handle`), exit by exit.

use vstd::prelude::*;

use hv_hwspec::cr::xsetbv_faults;
use hv_spec::abi::host_cpuid;
use hv_spec::exit::handled::msr::has_ibpb;
use hv_virt::block::ControlBlock;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;

use crate::child::Handled;
use crate::child::calls::Call;
use crate::child::spec::{gp, msr_answered};
use crate::exits::IA32_PRED_CMD;
use crate::record::Record;
use crate::root::spec::edx_eax;
use crate::switch::stage_b::hlt::completes;
use crate::switch::{CHILD_XSTATE, IA32_XSS};

verus! {

/// The XSAVE components that hv's CPUs support in XCR0: CPUID.(0Dh, 0):EAX, as `vps::Blocks::cpuid`
/// gives it (hv-spec's `abi::host_cpuid`), which every CPU that runs children shares, and x87 and
/// SSE, which hv's boot checks that XSAVE manages there.
pub open spec fn hosted() -> u64 {
    host_cpuid((0xd, 0)).0 as u32 as u64 | 3
}

/// hv handled exit `info` of the VP of record `before`, of an instruction `info.insn_len` bytes
/// long (`len`), which left it as `after`, with `h`:
/// - XSETBV loads EDX:EAX into XCR0 and completes (`stage_b::hlt::completes`), where XSETBV takes
///   it for the components that the record's limits enable and hv's CPUs support (`hosted`), of
///   those that a child may (`CHILD_XSTATE`), and raises #GP(0) elsewhere;
/// - an RDMSR of IA32_XSS answers the record's value (`child::spec::msr_answered`), and a WRMSR
///   sets it to 0 and completes, or raises #GP(0) for any other value;
/// - a WRMSR of 0 or 1 to IA32_PRED_CMD completes where the children's CPUID announces IBPB
///   (hv-spec's `has_ibpb`), where the CPU has it too (`Host::has_ibpb`), and every other access
///   to it raises #GP(0);
/// - RDPMC raises #GP(0), and MWAIT, MONITOR, GETSEC, and the virtualization instructions #UD;
/// - INVD, WBINVD, and PAUSE complete;
/// - every other exit goes to the VMM.
///
/// A raise changes nothing: the run raises the fault (`child::handle_exit`).
#[verifier::opaque]
pub open spec fn effect<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    info: ExitInfo,
    h: Handled,
) -> bool {
    let g = before.block.guest();
    let v = edx_eax(g);
    let ud = Handled::Raise { vector: 6, error_code: None };
    let len = info.insn_len;
    match info.exit {
        Exit::Xsetbv => if xsetbv_faults(
            g.reg(Reg::Gpr(1)) as u32,
            v,
            before.limits.features & hosted() & CHILD_XSTATE,
        ) {
            h == gp() && after == before
        } else {
            h is Done && completes(Record { xcr0: v, ..before }, after, len)
        },
        Exit::Msr { msr, write } => if msr == IA32_XSS && !write {
            &&& h is Done
            &&& after == Record { block: after.block, ..before }
            &&& exists|mid: B| msr_answered(before.block, mid, after.block, before.msrs[6], len)
        } else if msr == IA32_XSS && v == 0 {
            &&& h is Done
            &&& after.msrs@ == before.msrs@.update(6, 0)
            &&& completes(Record { msrs: after.msrs, ..before }, after, len)
        } else if msr == IA32_PRED_CMD && write && has_ibpb() && v <= 1 {
            h is Done && completes(before, after, len)
        } else if msr == IA32_XSS || msr == IA32_PRED_CMD {
            h == gp() && after == before
        } else {
            h is Vmm && after == before
        },
        Exit::Rdpmc => h == gp() && after == before,
        Exit::Mwait | Exit::Monitor | Exit::Getsec | Exit::VirtInstruction => h == ud && after
            == before,
        Exit::Invd | Exit::Wbinvd | Exit::Pause => h is Done && completes(before, after, len),
        _ => h is Vmm && after == before,
    }
}

/// The calls that a run made of its host, which were `made`, once hv handled exit `e` of a VP with
/// guest state `g` itself: with an IBPB more if the exit is a WRMSR of 1 to IA32_PRED_CMD that hv takes
/// (`effect`), and with none for any other exit.
pub open spec fn calls(made: Seq<Call>, g: Guest, e: Exit) -> Seq<Call> {
    if e == (Exit::Msr { msr: IA32_PRED_CMD, write: true }) && has_ibpb() && edx_eax(g) == 1 {
        made.push(Call::Ibpb)
    } else {
        made
    }
}

} // verus!
