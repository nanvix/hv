// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest exits by under the controls with which its block enters (`Cpu::entry_controls`), by
//! hv-hwspec's model of what makes a guest exit (`vmx::exits`, SDM Vol. 3C §28.1): its accesses to
//! MSRs and ports exactly where the block's filter says (`lemma_filter_exits`), and instructions
//! exactly where hv-virt's intercepts say (`lemma_intercepts_exit`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::{
    Instruction, instruction_exits, io_access_exits, mov_from_cr8_exits, mov_to_cr8_exits,
    msr_access_exits,
};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use vstd::prelude::*;

use crate::block::Block;
use crate::cpu::Cpu;
use crate::filter::proofs::lookup::lemma_filter;
use crate::view::spec as view;

verus! {

/// Every entry of hv's turns the I/O bitmaps, the MSR bitmap, and the secondary controls on ("use
/// I/O bitmaps", "use MSR bitmaps", and "activate secondary controls", primary bits 25, 28, and
/// 31), whatever the block and the processor.
proof fn lemma_bitmaps_on(cpu: Cpu, b: Block)
    ensures
        cpu.entry_controls(&b).io_bitmaps() && cpu.entry_controls(&b).msr_bitmaps(),
        cpu.entry_controls(&b).secondary(),
{
    let (f1, proc1) = (cpu.caps@.procbased, b.vmcs.checked.controls.proc1);
    let e1 = cpu.entry_controls(&b).proc1;
    assert((e1 as u64) & (1u64 << 25u64) != 0 && (e1 as u64) & (1u64 << 28u64) != 0 && (e1 as u64)
        & (1u64 << 31u64) != 0) by (bit_vector)
        requires
            e1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (proc1 as u64 & 0x6040_0c84) | (if proc1
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
    ;
}

/// The guest of block `b` exits at an RDMSR, WRMSR, IN, INS, OUT, or OUTS exactly where the block's
/// filter says, by hv-hwspec's model, on whichever processor `cpu` the block enters: its controls
/// name the filter's bitmaps, and every entry turns them on, in physical memory `pm` that holds
/// them there.
pub proof fn lemma_filter_exits(cpu: Cpu, b: Block, pm: PhysMem)
    requires
        b.canonical(),
        b.filter_in_memory(pm),
    ensures
        forall|m: u32, write: bool| #[trigger]
            msr_access_exits(pm, cpu.entry_controls(&b), m, write) == (b.guest().filter.msr)(
                m,
                write,
            ),
        forall|port: u16, size: u8|
            size == 1 || size == 2 || size == 4 ==> #[trigger] io_access_exits(
                pm,
                cpu.entry_controls(&b),
                port,
                size as u64,
            ) == b.guest().filter.port_io_exits(port, size),
{
    lemma_bitmaps_on(cpu, b);
    lemma_filter(pm, cpu.entry_controls(&b), b.filter);
}

/// Of hv-virt's intercepts, a guest with controls `c` exits by exactly those of `x`, by hv-hwspec's
/// model, which leaves out the control of external interrupts and the exception bitmap.
pub open spec fn exits_by(c: VmcsControls, x: Intercepts) -> bool {
    &&& c.nmi_exiting() == x.nmi
    &&& forall|xss: u64, encls: u64|
        #![trigger instruction_exits(c, xss, encls, Instruction::Hlt)]
        {
            &&& instruction_exits(c, xss, encls, Instruction::Hlt) == x.hlt
            &&& instruction_exits(c, xss, encls, Instruction::Mwait) == x.mwait
            &&& instruction_exits(c, xss, encls, Instruction::Monitor) == x.monitor
            &&& instruction_exits(c, xss, encls, Instruction::Pause) == x.pause
            &&& instruction_exits(c, xss, encls, Instruction::Wbinvd) == x.wbinvd
            &&& instruction_exits(c, xss, encls, Instruction::Rdpmc) == x.rdpmc
        }
    &&& mov_to_cr8_exits(c) == x.cr8 && mov_from_cr8_exits(c) == x.cr8
}

/// The guest of block `b` exits by exactly hv-virt's intercepts that the block has (`exits_by`), on
/// whichever processor `cpu` the block enters whose capabilities allow them.
pub proof fn lemma_intercepts_exit(cpu: Cpu, b: Block)
    requires
        cpu.inv(),
        cpu.spec_shared().allows(b.guest().intercepts),
    ensures
        exits_by(cpu.entry_controls(&b), b.guest().intercepts),
{
    lemma_bitmaps_on(cpu, b);
    let (c, g, u) = (b.vmcs.checked.controls, b.vmcs.checked.guest, b.vmcs.unchecked);
    let e = cpu.entry_controls(&b);
    assert(crate::offer::spec::offer(
        cpu.caps@,
        cpu.caps.spec_keyid_bits(),
        cpu.caps.spec_hypervisor(),
    ).allows(b.guest().intercepts));
    crate::vmcs::proofs::lemma_adopted_view(
        cpu.caps@,
        c,
        b.nested_root,
        b.vp_tag,
        !b.child,
        g.efer,
        u.exception_bitmap,
    );
    let (f1, chosen, pin, proc1, proc2) = (cpu.caps@.procbased, c.proc1, e.pin, e.proc1, e.proc2);
    // No processor of hv's forces CR8-load or CR8-store exiting on, so the two go together.
    assert(((proc1 as u64) & (1u64 << 19u64) != 0) == (chosen & 0x18_0000 == 0x18_0000) && ((
    proc1 as u64) & (1u64 << 20u64) != 0) == (chosen & 0x18_0000 == 0x18_0000)) by (bit_vector)
        requires
            proc1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (chosen as u64 & 0x6040_0c84) | (if chosen
                & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            f1 & 0xffff_ffff & !0xf600_65f2u64 == 0,
    ;
    assert({
        let (pin64, p1, p2) = (pin as u64, proc1 as u64, proc2 as u64);
        &&& (pin64 & (1u64 << 3u64) != 0) == (pin & 8 != 0)
        &&& (p1 & (1u64 << 7u64) != 0) == (proc1 & 0x80 != 0)
        &&& (p1 & (1u64 << 10u64) != 0) == (proc1 & 0x400 != 0)
        &&& (p1 & (1u64 << 11u64) != 0) == (proc1 & 0x800 != 0)
        &&& (p1 & (1u64 << 29u64) != 0) == (proc1 & 0x2000_0000 != 0)
        &&& (p1 & (1u64 << 30u64) != 0) == (proc1 & 0x4000_0000 != 0)
        &&& (p2 & (1u64 << 6u64) != 0) == (proc2 & 0x40 != 0)
    }) by (bit_vector);
    assert(view::intercepts(pin, proc1, proc2, u.exception_bitmap) == b.guest().intercepts);
}

} // verus!
