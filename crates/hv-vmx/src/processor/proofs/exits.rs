// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest exits by under the controls with which its block enters (`Cpu::entry_controls`), by
//! hv-hwspec's model of what makes a guest exit (`vmx::exits`, SDM Vol. 3C §28.1): its accesses to
//! MSRs and ports exactly where the block's filter says (`lemma_filter_exits`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::vmx::exits::{io_access_exits, msr_access_exits};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use crate::block::Block;
use crate::cpu::Cpu;
use crate::filter::proofs::lookup::lemma_filter;

verus! {

/// Every entry of hv's turns the I/O bitmaps and the MSR bitmap on ("use I/O bitmaps" and "use MSR
/// bitmaps", primary bits 25 and 28), whatever the block and the processor.
proof fn lemma_bitmaps_on(cpu: Cpu, b: Block)
    ensures
        cpu.entry_controls(&b).io_bitmaps() && cpu.entry_controls(&b).msr_bitmaps(),
{
    let (f1, proc1) = (cpu.caps@.procbased, b.vmcs.checked.controls.proc1);
    let e1 = cpu.entry_controls(&b).proc1;
    assert((e1 as u64) & (1u64 << 25u64) != 0 && (e1 as u64) & (1u64 << 28u64) != 0) by (bit_vector)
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

} // verus!
