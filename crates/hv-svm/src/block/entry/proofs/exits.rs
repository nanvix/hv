// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest exits by under the VMCB with which VMRUN enters its block (`spec::at_vmrun`), by
//! hv-hwspec's model of what a VMCB's intercepts catch (`svm::intercepts`): its accesses to MSRs
//! and ports exactly where the block's filter says, or where the MSRPM intercepts them whatever a
//! policy says (`lemma_filter_exits`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{VMEXIT_IOIO, VMEXIT_MSR, intercepted};
use hv_hwspec::svm::intercepts::{io_exits, msr_exits};
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
use vstd::prelude::*;

use crate::block::Block;
use crate::block::entry::spec::at_vmrun;
use crate::block::events::spec::window_intercepts;
use crate::filter::proofs::lookup::lemma_filter;
use crate::filter::spec::keeps;
use crate::intercepts::spec::flag;
use crate::intercepts::{HLT, INTR, NMI, PAUSE, RDPMC, SMI};
use crate::view::spec::cr_intercepts;

verus! {

/// Every VMCB with which VMRUN enters a block intercepts port I/O and MSR accesses through the
/// permission maps (IOIO_PROT and MSR_PROT, bits 27 and 28 of vector 3), whatever the block, and
/// whatever a step adds (`step`).
proof fn lemma_maps_on(caps: SvmCaps, b: Block, invlpgb: bool, step: (u32, u32), asid: u32, tlb: u8)
    ensures
        intercepted(at_vmrun(caps, b, invlpgb, step, asid, tlb).control, VMEXIT_IOIO),
        intercepted(at_vmrun(caps, b, invlpgb, step, asid, tlb).control, VMEXIT_MSR),
{
    let g = b.guest();
    let x = g.intercepts;
    let w = at_vmrun(caps, b, invlpgb, step, asid, tlb).control.intercept_misc1;
    let (events, instructions, owned, windows, smi, stepped) = (
        flag(x.external_interrupt, INTR) | flag(x.nmi, NMI),
        flag(x.rdpmc, RDPMC) | flag(x.pause, PAUSE) | flag(x.hlt, HLT),
        cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4)).1,
        window_intercepts(g, b.spec_iret_step()).0,
        flag(b.placement().child, SMI),
        step.1,
    );
    assert((w as u64) & (1u64 << 27u64) != 0 && (w as u64) & (1u64 << 28u64) != 0) by (bit_vector)
        requires
            w == ((((0x9c44_0008 | events | instructions) | owned) | windows) | smi) | stepped,
    ;
}

/// The guest of block `b` exits at an RDMSR, WRMSR, IN, INS, OUT, or OUTS exactly where the block's
/// filter says, or where the MSRPM intercepts the access whatever a policy says (`keeps`), which
/// the backend completes if the filter doesn't have it exit (`exits::msr::complete`), by
/// hv-hwspec's model: under the VMCB with which VMRUN enters the block, which names the filter's
/// maps, in physical memory `pm` that holds them there.
pub proof fn lemma_filter_exits(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
    pm: PhysMem,
)
    requires
        b.canonical(),
        b.filter_in_memory(pm),
    ensures
        ({
            let c = at_vmrun(caps, b, invlpgb, step, asid, tlb).control;
            &&& forall|m: u32, write: bool| #[trigger]
                msr_exits(pm, c, m, write) == ((b.guest().filter.msr)(m, write) || keeps(m, write))
            &&& forall|port: u16, size: u8|
                size == 1 || size == 2 || size == 4 ==> #[trigger] io_exits(
                    pm,
                    c,
                    port,
                    size as u64,
                ) == b.guest().filter.port_io_exits(port, size)
        }),
{
    lemma_maps_on(caps, b, invlpgb, step, asid, tlb);
    lemma_filter(pm, at_vmrun(caps, b, invlpgb, step, asid, tlb).control, b.controls.filter);
}

} // verus!
