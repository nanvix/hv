// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest exits by under the controls with which its block enters (`Cpu::entry_controls`), by
//! hv-hwspec's model of what makes a guest exit (`vmx::exits`, SDM Vol. 3C §28.1, §28.2): its
//! accesses to MSRs and ports exactly where the block's filter says (`lemma_filter_exits`); physical
//! interrupts, NMIs, exceptions, and instructions exactly where hv-virt's intercepts say, and the
//! opening of its interrupt or NMI window exactly where the block asks for it
//! (`lemma_intercepts_exit`); and the other instructions that a control could make exit never
//! (`lemma_no_other_exits`).

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::bit;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::proofs::lemma_page_fault_fields;
use hv_hwspec::vmx::exits::{
    ExceptionControls, Instruction, exception_exits, instruction_exits, io_access_exits,
    mov_from_cr8_exits, mov_to_cr8_exits, msr_access_exits,
};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use vstd::prelude::*;

use crate::block::Block;
use crate::cpu::Cpu;
use crate::filter::Filter;
use crate::filter::proofs::lookup::{lemma_filter, lemma_msr_filter};
use crate::run::soft_spec::writes_exit;
use crate::run::spec::interrupts_exit;
use crate::view::spec as view;

verus! {

/// Every entry of hv's turns the I/O bitmaps, the MSR bitmap, and the secondary controls on ("use
/// I/O bitmaps", "use MSR bitmaps", and "activate secondary controls", primary bits 25, 28, and
/// 31), whatever the block and the processor.
pub(crate) proof fn lemma_bitmaps_on(cpu: Cpu, b: Block)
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

/// A guest exits at each of its writes of MSR `msr` where filter `f` says so (`writes_exit`), under
/// controls `c` that turn the MSR bitmap on and name `f`'s.
pub(crate) proof fn lemma_writes_exit(c: VmcsControls, f: Filter, msr: u32)
    requires
        c.msr_bitmaps(),
        f.named_by(c),
        (f@.msr)(msr, true),
    ensures
        writes_exit(c, f, msr),
{
    assert forall|pm: PhysMem| #[trigger] f.msr_in_memory(pm) implies msr_access_exits(
        pm,
        c,
        msr,
        true,
    ) by {
        lemma_msr_filter(pm, c, f);
    }
}

/// Instruction `i` exits in a guest with controls `c` if `on`, and never if not, by hv-hwspec's
/// model, whatever the XSS-exiting and ENCLS-exiting bitmaps hold.
pub open spec fn exits_if(c: VmcsControls, i: Instruction, on: bool) -> bool {
    forall|xss: u64, encls: u64| #[trigger] instruction_exits(c, xss, encls, i) == on
}

/// Of hv-virt's intercepts, a guest with controls `c` and exception fields `e` exits by exactly
/// those of `x`, by hv-hwspec's model. External-interrupt exiting makes every physical interrupt
/// exit only where "process posted interrupts" is off, which would keep the one with the
/// notification vector in the guest (SDM Vol. 3C §32.6). No entry of hv's turns that on
/// (`Processor::lemma_apic_unvirtualized`).
pub open spec fn exits_by(c: VmcsControls, e: ExceptionControls, x: Intercepts) -> bool {
    &&& c.external_interrupt_exiting() == x.external_interrupt
    &&& c.nmi_exiting() == x.nmi
    &&& forall|v: u64, code: u32|
        v < 32 ==> #[trigger] exception_exits(e, v, code) == bit(x.exceptions as u64, v)
    &&& exits_if(c, Instruction::Hlt, x.hlt)
    &&& exits_if(c, Instruction::Mwait, x.mwait)
    &&& exits_if(c, Instruction::Monitor, x.monitor)
    &&& exits_if(c, Instruction::Pause, x.pause)
    &&& exits_if(c, Instruction::Wbinvd, x.wbinvd)
    &&& exits_if(c, Instruction::Rdpmc, x.rdpmc)
    &&& mov_to_cr8_exits(c) == x.cr8 && mov_from_cr8_exits(c) == x.cr8
}

/// The guest of block `b` exits by exactly hv-virt's intercepts that the block has (`exits_by`), and
/// once it can take an interrupt, or an NMI, exactly if the block asks for that window, on whichever
/// processor `cpu` the block enters whose capabilities allow the intercepts. A page fault exits so
/// whatever its error code, since a canonical block's page-fault mask and match are 0. A physical
/// interrupt that makes the guest exit stays pending at the CPU, as hv-virt's
/// `Exit::ExternalInterrupt` says, so the root can take it: "acknowledge interrupt on exit", with
/// which the exit would take it from the interrupt controller (SDM Vol. 3C §30.1), is off.
pub proof fn lemma_intercepts_exit(cpu: Cpu, b: Block)
    requires
        cpu.inv(),
        b.canonical(),
        cpu.spec_shared().allows(b.guest().intercepts),
    ensures
        exits_by(cpu.entry_controls(&b), b.exception_controls(), b.guest().intercepts),
        cpu.entry_controls(&b).interrupt_window_exiting() == b.guest().interrupt_window,
        cpu.entry_controls(&b).nmi_window_exiting() == b.guest().nmi_window,
        !cpu.entry_controls(&b).acknowledge_interrupt_on_exit(),
{
    lemma_bitmaps_on(cpu, b);
    assert forall|v: u64, code: u32| v < 32 implies #[trigger] exception_exits(
        b.exception_controls(),
        v,
        code,
    ) == bit(b.guest().intercepts.exceptions as u64, v) by {
        lemma_page_fault_fields(b.exception_controls().bitmap, v, code);
    }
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
        &&& (pin64 & (1u64 << 0u64) != 0) == (pin & 1 != 0)
        &&& (pin64 & (1u64 << 3u64) != 0) == (pin & 8 != 0)
        &&& (p1 & (1u64 << 2u64) != 0) == (proc1 & 4 != 0)
        &&& (p1 & (1u64 << 7u64) != 0) == (proc1 & 0x80 != 0)
        &&& (p1 & (1u64 << 10u64) != 0) == (proc1 & 0x400 != 0)
        &&& (p1 & (1u64 << 11u64) != 0) == (proc1 & 0x800 != 0)
        &&& (p1 & (1u64 << 22u64) != 0) == (proc1 & 0x40_0000 != 0)
        &&& (p1 & (1u64 << 29u64) != 0) == (proc1 & 0x2000_0000 != 0)
        &&& (p1 & (1u64 << 30u64) != 0) == (proc1 & 0x4000_0000 != 0)
        &&& (p2 & (1u64 << 6u64) != 0) == (proc2 & 0x40 != 0)
    }) by (bit_vector);
    assert(view::intercepts(pin, proc1, proc2, u.exception_bitmap) == b.guest().intercepts);
    let (fx, exit) = (cpu.caps@.exit, e.exit);
    assert((exit as u64) & (1u64 << 15u64) == 0) by (bit_vector)
        requires
            exit == ((fx & 0xffff_ffff) | 0x3c_0204) as u32,
            fx & 0xffff_ffff & !0x3f_6fffu64 == 0,
    ;
}

/// Every entry of hv's makes the guest's NMIs exit where hv-virt's intercepts say, and its physical
/// interrupts too (`lemma_intercepts_exit`): so a block that has the intercepts that every entry
/// needs, and those that every child's needs if it's a child's (`Intercepts::child_safe`), enters
/// as T5 needs (`run::spec::interrupts_exit`).
pub(crate) proof fn lemma_interrupts_exit(cpu: Cpu, b: Block)
    requires
        cpu.inv(),
        b.canonical(),
        cpu.spec_shared().allows(b.guest().intercepts),
        b.guest().intercepts.nmi,
        b.child ==> b.guest().intercepts.external_interrupt,
    ensures
        interrupts_exit(cpu.entry_controls(&b), b.child),
{
    reveal(interrupts_exit);
    lemma_intercepts_exit(cpu, b);
}

/// A guest with controls `c` runs the other instructions that have an exiting control of their own
/// in hv-hwspec's model natively: INVLPG and INVPCID, RDTSC and RDTSCP, RDRAND, RDSEED, the accesses
/// to debug registers and to descriptor tables, and MOV to and from CR3. Nor does a loop of PAUSEs
/// exit. XSAVES, XRSTORS, and ENCLS exit by bitmaps of their own.
pub open spec fn no_other_exits(c: VmcsControls) -> bool {
    &&& exits_if(c, Instruction::Invlpg, false) && exits_if(c, Instruction::Invpcid, false)
    &&& exits_if(c, Instruction::Rdtsc, false) && exits_if(c, Instruction::Rdtscp, false)
    &&& exits_if(c, Instruction::Rdrand, false) && exits_if(c, Instruction::Rdseed, false)
    &&& exits_if(c, Instruction::MovDr, false) && exits_if(c, Instruction::DescriptorTable, false)
    &&& !c.cr3_load_exiting() && !c.cr3_store_exiting() && !c.pause_loop_exiting()
}

/// No entry of hv's turns on a control that would make one of the other instructions exit
/// (`no_other_exits`), whatever the block, and no processor of hv's forces one on.
pub proof fn lemma_no_other_exits(cpu: Cpu, b: Block)
    requires
        cpu.inv(),
    ensures
        no_other_exits(cpu.entry_controls(&b)),
{
    let (f1, f2) = (cpu.caps@.procbased, cpu.caps@.procbased2);
    let (chosen1, chosen2) = (b.vmcs.checked.controls.proc1, b.vmcs.checked.controls.proc2);
    let (proc1, proc2) = (cpu.entry_controls(&b).proc1, cpu.entry_controls(&b).proc2);
    let n = crate::vmcs::spec::optional(!b.child);
    assert({
        let p1 = proc1 as u64;
        &&& p1 & (1u64 << 9u64) == 0 && p1 & (1u64 << 12u64) == 0 && p1 & (1u64 << 15u64) == 0
        &&& p1 & (1u64 << 16u64) == 0 && p1 & (1u64 << 23u64) == 0
    }) by (bit_vector)
        requires
            proc1 == ((f1 & 0xffff_ffff) | 0x9200_0008 | (chosen1 as u64 & 0x6040_0c84) | (
            if chosen1 & 0x18_0000 == 0x18_0000 {
                0x18_0000u64
            } else {
                0
            })) as u32,
            f1 & 0xffff_ffff & !0xf600_65f2u64 == 0,
    ;
    assert({
        let p2 = proc2 as u64;
        &&& p2 & (1u64 << 2u64) == 0 && p2 & (1u64 << 10u64) == 0 && p2 & (1u64 << 11u64) == 0
        &&& p2 & (1u64 << 16u64) == 0
    }) by (bit_vector)
        requires
            proc2 == ((f2 & 0xffff_ffff) | 0xa2 | (n & (f2 >> 32)) | (chosen2 as u64
                & 0x40)) as u32,
            n == 0x8000u64 | 0x0410_1008u64 || n == 0x8000u64 | (0x0410_1008u64 & !0x0400_0000u64),
            f2 & 0xffff_ffff & !0xa2u64 == 0,
    ;
    assert(0u64 & (1u64 << 2u64) == 0 && 0u64 & (1u64 << 10u64) == 0 && 0u64 & (1u64 << 11u64) == 0
        && 0u64 & (1u64 << 16u64) == 0) by (bit_vector);
}

} // verus!
