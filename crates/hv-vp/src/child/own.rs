// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exits of a child's VP that hv handles itself beside the ones that the run handles on its
//! own (`child::spec::host_handles`): XSETBV, the accesses to IA32_XSS and IA32_PRED_CMD, RDPMC,
//! MWAIT, MONITOR, GETSEC, the virtualization instructions, INVD, WBINVD, and PAUSE. hv answers
//! them in hv-vp's verified code (`handle`, `spec::effect`), and asks the host only to load what
//! the VP set into the CPU: XCR0, IA32_XSS, and an IBPB (`Host::xsetbv`, `Host::clear_xss`, and
//! `Host::ibpb`).

use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::Reg;
use hv_virt::held::Held;

use super::calls::Calls;
use super::{Handled, Host};
use crate::exits::{self, IA32_PRED_CMD, PredCmd};
use crate::record::Record;
use crate::root::{complete, edx_eax};
use crate::switch::IA32_XSS;
#[cfg(verus_keep_ghost)]
use crate::switch::held::Switched;
use crate::vps::Blocks;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// Handles exit `info` of the VP of record `rec`, as hv does itself (`spec::effect`), on the CPU
/// that `host` runs it on, or leaves it to the VMM. It changes only the VP's general registers, and
/// its XCR0 and IA32_XSS in its record, XCR0 only to one that XSETBV loads for the VP's XSAVE
/// components, and completes the instruction where it returns `Handled::Done`
/// (`super::spec::handled`). It leaves none of the exits that it handles to the VMM
/// (`super::spec::host_handles`). The run's log, `calls`, has an IBPB more exactly where the exit asks
/// for one (`spec::calls`). Of what the CPU holds in the registers that hv switches itself, `regs`, it
/// changes only XCR0 and IA32_XSS, and each together with the record's (`Switched::reloads`).
pub fn handle<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    info: ExitInfo,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
    ensures
        final(rec).wf(),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        super::spec::handled(*old(rec), *final(rec), h is Done, info.insn_len),
        super::spec::host_handles(info.exit) ==> !(h is Vmm),
        spec::effect(*old(rec), *final(rec), info, h),
        final(calls)@.made() == spec::calls(old(calls)@.made(), old(rec).block.guest(), info.exit),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    proof {
        reveal(spec::effect);
        reveal(super::spec::handled);
    }
    let len = info.insn_len;
    match info.exit {
        Exit::Xsetbv => xsetbv(rec, host, info, regs),
        Exit::Msr { msr, write } => msr_exit(rec, host, info, msr, write, calls, regs),
        Exit::Rdpmc => Handled::Raise { vector: 13, error_code: Some(0) },
        Exit::Mwait | Exit::Monitor | Exit::Getsec | Exit::VirtInstruction => Handled::Raise {
            vector: 6,
            error_code: None,
        },
        // The VP's memory is write-back and coherent, so the caches hold nothing to write back or
        // drop for it: INVD and WBINVD complete as no-ops, as PAUSE does.
        Exit::Invd | Exit::Wbinvd | Exit::Pause => {
            complete(&mut rec.block, len);
            Handled::Done
        },
        _ => Handled::Vmm,
    }
}

/// Handles the VP's XSETBV, exit `info` (`spec::effect`).
fn xsetbv<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    info: ExitInfo,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
        info.exit == Exit::Xsetbv,
    ensures
        final(rec).wf(),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        super::spec::handled(*old(rec), *final(rec), h is Done, info.insn_len),
        spec::effect(*old(rec), *final(rec), info, h),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    proof {
        reveal(spec::effect);
        reveal(super::spec::handled);
    }
    let len = info.insn_len;
    let host_xcr0 = H::Memory::cpuid(0xd, 0)[0] as u64 | 3;
    let ecx = rec.block.reg(Reg::Gpr(1)) as u32;
    let f = rec.limits.features;
    match exits::xsetbv(ecx, edx_eax(&rec.block), f, host_xcr0) {
        Some(xcr0) => {
            proof {
                let c = crate::switch::CHILD_XSTATE;
                assert(xcr0 & !(f & host_xcr0 & c) == 0 ==> xcr0 & !(host_xcr0 & c) == 0 && xcr0
                    & !f == 0) by (bit_vector);
            }
            host.xsetbv(xcr0, regs);
            rec.xcr0 = xcr0;
            complete(&mut rec.block, len);
            Handled::Done
        },
        None => Handled::Raise { vector: 13, error_code: Some(0) },
    }
}

/// Handles the VP's access to MSR `msr`, a write if `write`, exit `info` (`spec::effect`): hv
/// answers IA32_XSS and IA32_PRED_CMD, and leaves every other MSR to the VMM. An IBPB goes into the
/// run's log, `calls` (`spec::calls`).
fn msr_exit<B: ControlBlock, H: Host<B>>(
    rec: &mut Record<B>,
    host: &mut H,
    info: ExitInfo,
    msr: u32,
    write: bool,
    calls: &mut Tracked<Calls>,
    regs: &mut Tracked<Held>,
) -> (h: Handled)
    requires
        old(rec).wf(),
        info.exit == (Exit::Msr { msr, write }),
    ensures
        final(rec).wf(),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        super::spec::handled(*old(rec), *final(rec), h is Done, info.insn_len),
        spec::effect(*old(rec), *final(rec), info, h),
        final(calls)@.made() == spec::calls(old(calls)@.made(), old(rec).block.guest(), info.exit),
        Switched::of(old(regs)@, *old(rec)).reloads::<B>(Switched::of(final(regs)@, *final(rec))),
{
    proof {
        reveal(spec::effect);
        reveal(super::spec::handled);
    }
    let len = info.insn_len;
    let gp = Handled::Raise { vector: 13, error_code: Some(0) };
    let value = edx_eax(&rec.block);
    if msr == IA32_XSS && !write {
        let ghost before = rec.block;
        let xss = rec.msrs[6];
        rec.block.set_reg(Reg::Gpr(0), xss & 0xffff_ffff);
        rec.block.set_reg(Reg::Gpr(2), xss >> 32);
        let ghost mid = rec.block;
        complete(&mut rec.block, len);
        proof {
            assert(super::spec::msr_answered(before, mid, rec.block, xss, len));
        }
    } else if msr == IA32_XSS {
        if !exits::write_xss(value) {
            return gp;
        }
        let ghost msrs = rec.msrs@;
        rec.msrs[6] = 0;
        proof {
            assert(rec.msrs@.subrange(0, 6) =~= msrs.subrange(0, 6));
        }
        host.clear_xss(regs);
        complete(&mut rec.block, len);
    } else if msr == IA32_PRED_CMD {
        // hv takes the VP's IBPB where the children's CPUID announces it and the CPU has it.
        let ibpb = host.has_ibpb() && exits::ibpb_announced::<B, H::Memory>();
        match exits::pred_cmd(write, value, ibpb) {
            PredCmd::Gp => return gp,
            PredCmd::Ibpb => host.ibpb(calls),
            PredCmd::Nothing => {},
        }
        complete(&mut rec.block, len);
    } else {
        return Handled::Vmm;
    }
    Handled::Done
}

} // verus!
