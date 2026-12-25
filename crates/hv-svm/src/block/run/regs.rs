// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a guest's registers hold under SVM (T6): in a processor, or in the guest's block, as the
//! VMCB's format and the registers beside the VMCB give it (`held`); and what the guest must find
//! in each at its next entry, by hv-virt's view of its block (`due`). The view gives what the block
//! holds (`proofs::lemma_view`). So the guest of each VMRUN runs on its own registers
//! (`ran_on_own`), from what hv-hwspec's model says that the VMRUN does with the block (`found`,
//! `left`): it finds what the block holds for it, and the block then holds what it left. Of a
//! general register, that's the part that the guest's mode has at that point, as the rest is
//! undefined there (hv-hwspec's `regs::gpr_held`). And what hv keeps of the state that a run left
//! is due to the guest as the run left it (`settles`). From there to the next VMRUN, or to the exit
//! that hv sees, hv-svm changes only registers that it takes for itself (`adjusts`), and does at
//! most one thing for the guest: an instruction that it completes, or a page fault that it hands on
//! (`followed`). That this holds for every VMRUN of an entry is still open (#3026).
//!
//! Four registers are left out, which hv-svm itself changes around a guest's runs (`adjusted`), and
//! IA32_SPEC_CTRL (#3025). So is the interrupt shadow, which VMRUN loads and #VMEXIT saves too, but
//! which is no register: hv-virt's view has it apart.

use hv_hwspec::insn::Insn;
use hv_hwspec::regs::{
    IA32_DEBUGCTL, IA32_EFER, IA32_FS_BASE, IA32_GS_BASE, IA32_PAT, IA32_SYSENTER_CS,
    IA32_SYSENTER_EIP, IA32_SYSENTER_ESP, Reg as HwReg, SegmentReg, gpr_held,
};
use hv_hwspec::svm::caps::{SvmCaps, canonical};
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_INVALID, save_defined};
use hv_hwspec::svm::regs::{CSTAR, KERNEL_GS_BASE, LSTAR, SFMASK, STAR};
use hv_hwspec::svm::state::{
    base_held, compared, cr0_held, dr6_held, dr7_held, rflags_held, vmexit_written, vmload_loaded,
    vmrun_loaded, vmsave_agree,
};
use hv_hwspec::svm::vmcb as model;
use hv_hwspec::svm::vmrun::{long_mode, mode};
use hv_virt::block::ControlBlock;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment as Name};
use hv_virt::processor::Run;
use vstd::prelude::*;

use super::spec::unsaved;
use crate::block::{Block, SVME};
use crate::cpu::{State, Vmrun};
use crate::exits::cr::spec::done as cr_done;
use crate::exits::msr::spec as msr;
use crate::view::spec::vmcb_attributes;

pub mod proofs;

verus! {

/// CR0.NW and CR0.CD, which hv-hwspec's register file names apart (`Reg::Cr0CacheControl`).
pub spec const NW_CD: u64 = 0x6000_0000;

/// The registers that hv-svm itself changes around a guest's runs:
/// - RIP, which an entry that injects a software event moves past the event's instruction
///   (`Block::advance_for_injection`), and which an exit that cut the delivery short puts back
///   (`Block::note_exit`);
/// - RFLAGS and DR6, whose TF and BS its single step takes (`step`), and DR6 also for a #DB that it
///   delivers itself (`Block::take_debug`);
/// - IA32_DEBUGCTL, whose BTF a step runs without (`run_msrs`).
///
/// hv-svm writes other registers only for the guest: where it completes one of its instructions, RIP,
/// RFLAGS.RF, and what the instruction writes (`exits::insn::complete`: general registers, CR0, CR4,
/// IA32_EFER, or IA32_DEBUGCTL); and CR2, for a page fault that its step caught (`step::finish`).
pub open spec fn adjusted(r: HwReg) -> bool {
    r is Rip || r is Rflags || r == HwReg::Dr(6) || r == HwReg::Msr(IA32_DEBUGCTL)
}

/// Register `r` is one that this module speaks of: hv-svm switches it (`ControlBlock::switches`),
/// and doesn't change it itself around a run (`adjusted`). IA32_SPEC_CTRL isn't (#3025).
pub open spec fn covered(r: HwReg) -> bool {
    Block::switches(r, false) && !adjusted(r)
}

/// A segment register's parts as one number: its selector, its attribute bits `attributes`, its
/// limit, its base, and, for SS, the CPL (0 for the others).
pub open spec fn number(selector: u16, attributes: u16, limit: u32, base: u64, cpl: u8) -> int {
    selector + 0x1_0000 * attributes + 0x1_0000_0000 * limit + 0x1_0000_0000_0000_0000 * base
        + 0x1_0000_0000_0000_0000_0000_0000_0000_0000 * cpl
}

/// Segment register `s` as `number`, where the VMCB's format gives it as `d`, on the bits that the
/// processor gives back (hv-hwspec's `state::compared`, `base_held`), and with the CPL `cpl` for SS.
pub open spec fn segment_held(s: SegmentReg, d: model::Segment, cpl: u8) -> int {
    number(
        d.selector,
        d.attributes & compared(s, d.attributes),
        d.limit,
        base_held(s, d.base),
        if s is Ss {
            cpl
        } else {
            0
        },
    )
}

/// GDTR or IDTR as `number`, where the VMCB's format gives it as `d`: its base, and its limit's bits
/// 15:0 (Table B-2).
pub open spec fn table_held(base: u64, limit: u64) -> int {
    number(0, 0, (limit & 0xffff) as u32, base, 0)
}

/// Segment register `s` of state-save area `v`.
pub open spec fn segment_in(v: model::Save, s: SegmentReg) -> model::Segment {
    match s {
        SegmentReg::Es => v.es,
        SegmentReg::Cs => v.cs,
        SegmentReg::Ss => v.ss,
        SegmentReg::Ds => v.ds,
        SegmentReg::Fs => v.fs,
        SegmentReg::Gs => v.gs,
        SegmentReg::Ldtr => v.ldtr,
        SegmentReg::Tr => v.tr,
    }
}

/// The CPL of a guest whose state is `v`: 3 in virtual-8086 mode, as hv-hwspec's `vmrun_cpl` has it,
/// and otherwise the CPL field's two bits.
pub open spec fn cpl_in(v: model::Save) -> u8 {
    if hv_hwspec::bits::bit(v.cr0, 0) && hv_hwspec::bits::bit(v.rflags, 17) && !long_mode(v) {
        3
    } else {
        v.cpl & 3
    }
}

/// All 64 bits of general register `n` in guest state `s`, whatever the guest's mode has of them.
pub open spec fn whole(s: State, n: u8) -> u64 {
    if n == 0 {
        s.vmcb.save.rax
    } else if n == 4 {
        s.vmcb.save.rsp
    } else {
        s.gprs[n as int]
    }
}

/// What a processor that holds guest state `s` holds in register `r`, one of `covered`'s, as a
/// number, on the bits that the register has (hv-hwspec's `svm::state`, `rflags_held` and the
/// like), and, for a general register, that the guest's mode has (`regs::gpr_held`). IA32_EFER's is
/// without SVME, which VMRUN needs set, and which isn't the guest's.
pub open spec fn held(s: State, r: HwReg) -> int {
    let v = s.vmcb.save;
    match r {
        HwReg::Gpr(n) => gpr_held(mode(v), n, whole(s, n)) as int,
        HwReg::Cr0 => (cr0_held(v.cr0) & !NW_CD) as int,
        HwReg::Cr0CacheControl => (cr0_held(v.cr0) & NW_CD) as int,
        HwReg::Cr2 => v.cr2 as int,
        HwReg::Cr3 => v.cr3 as int,
        HwReg::Cr4 => v.cr4 as int,
        HwReg::Dr(n) => s.debug[n as int] as int,
        HwReg::Dr7 => dr7_held(v.dr7) as int,
        HwReg::Segment(n) => segment_held(n, segment_in(v, n), cpl_in(v)),
        HwReg::Gdtr => table_held(v.gdtr.base, v.gdtr.limit as u64),
        HwReg::Idtr => table_held(v.idtr.base, v.idtr.limit as u64),
        HwReg::Msr(index) => if index == IA32_EFER {
            (v.efer & !SVME) as int
        } else if index == IA32_PAT {
            v.g_pat as int
        } else if index == IA32_FS_BASE {
            v.fs.base as int
        } else if index == IA32_GS_BASE {
            v.gs.base as int
        } else if index == KERNEL_GS_BASE {
            v.kernel_gs_base as int
        } else if index == STAR {
            v.star as int
        } else if index == LSTAR {
            v.lstar as int
        } else if index == CSTAR {
            v.cstar as int
        } else if index == SFMASK {
            (v.sfmask & 0xffff_ffff) as int
        } else if index == IA32_SYSENTER_CS {
            (v.sysenter_cs & 0xffff) as int
        } else if index == IA32_SYSENTER_ESP {
            (v.sysenter_esp & 0xffff_ffff) as int
        } else {
            (v.sysenter_eip & 0xffff_ffff) as int
        },
        _ => 0,
    }
}

/// hv-virt's name for hv-hwspec's segment register `s`.
pub open spec fn name_of(s: SegmentReg) -> Name {
    match s {
        SegmentReg::Es => Name::Es,
        SegmentReg::Cs => Name::Cs,
        SegmentReg::Ss => Name::Ss,
        SegmentReg::Ds => Name::Ds,
        SegmentReg::Fs => Name::Fs,
        SegmentReg::Gs => Name::Gs,
        SegmentReg::Ldtr => Name::Ldtr,
        SegmentReg::Tr => Name::Tr,
    }
}

/// What a guest whose block hv-virt sees as `g` must find in register `r`, one of `covered`'s, at
/// its next entry, unless hv sets the register before then (T6), as `held` gives it: its own value,
/// which the block holds, on the bits that the register has, and, for a general register, that the
/// guest's mode has. SS has the guest's CPL, its DPL.
pub open spec fn due(g: Guest, r: HwReg) -> int {
    match r {
        HwReg::Gpr(n) => gpr_held(g.mode(), n, g.reg(Reg::Gpr(n))) as int,
        HwReg::Cr0 => (cr0_held(g.reg(Reg::Cr0)) & !NW_CD) as int,
        HwReg::Cr0CacheControl => (cr0_held(g.reg(Reg::Cr0)) & NW_CD) as int,
        HwReg::Cr2 => g.reg(Reg::Cr2) as int,
        HwReg::Cr3 => g.reg(Reg::Cr3) as int,
        HwReg::Cr4 => g.reg(Reg::Cr4) as int,
        HwReg::Dr(n) => g.reg(Reg::Dr(n)) as int,
        HwReg::Dr7 => dr7_held(g.reg(Reg::Dr7)) as int,
        HwReg::Segment(s) => {
            let n = name_of(s);
            segment_held(
                s,
                model::Segment {
                    selector: g.reg(Reg::Selector(n)) as u16,
                    attributes: vmcb_attributes(g.reg(Reg::Attributes(n))) as u16,
                    limit: g.reg(Reg::Limit(n)) as u32,
                    base: g.reg(Reg::Base(n)),
                },
                ((g.reg(Reg::Attributes(n)) >> 5) & 3) as u8,
            )
        },
        HwReg::Gdtr => table_held(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit)),
        HwReg::Idtr => table_held(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit)),
        HwReg::Msr(index) => if index == IA32_EFER {
            (g.reg(Reg::Efer) & !SVME) as int
        } else if index == IA32_PAT {
            g.reg(Reg::Pat) as int
        } else if index == IA32_FS_BASE {
            g.reg(Reg::Base(Name::Fs)) as int
        } else if index == IA32_GS_BASE {
            g.reg(Reg::Base(Name::Gs)) as int
        } else if index == KERNEL_GS_BASE {
            g.syscall->0.kernel_gs_base as int
        } else if index == STAR {
            g.syscall->0.star as int
        } else if index == LSTAR {
            g.syscall->0.lstar as int
        } else if index == CSTAR {
            g.syscall->0.cstar as int
        } else if index == SFMASK {
            g.syscall->0.fmask as int
        } else if index == IA32_SYSENTER_CS {
            (g.reg(Reg::SysenterCs) & 0xffff) as int
        } else if index == IA32_SYSENTER_ESP {
            (g.reg(Reg::SysenterEsp) & 0xffff_ffff) as int
        } else {
            (g.reg(Reg::SysenterEip) & 0xffff_ffff) as int
        },
        _ => 0,
    }
}

/// What a VMRUN's guest `g` finds in register `r` is known to be what it's due (`ran_on_own`), on a
/// processor with capabilities `caps`: in every register but LSTAR, CSTAR, and KernelGsBase, and in
/// these where the block holds a canonical address, since the APM says of those alone that VMLOAD
/// loads them (hv-hwspec's `state::vmload_loaded`). The block doesn't rule out another one. But no
/// guest leaves one there, since WRMSR refuses it, and hv-vp's dispatch checks the ones that it sets
/// (`exits::msrs_loadable`).
pub open spec fn loadable(caps: SvmCaps, g: Guest, r: HwReg) -> bool {
    r == HwReg::Msr(LSTAR) || r == HwReg::Msr(CSTAR) || r == HwReg::Msr(KERNEL_GS_BASE)
        ==> canonical(caps, due(g, r) as u64)
}

/// The guest whose VMCB was `v` at the VMRUN found state `g` as it entered, before the VMRUN
/// delivered the event that it injects, if any (§15.20), on a processor with capabilities `caps`,
/// where hv handed the trampoline the general registers `gprs`, and the processor held `debug` in
/// DR0 to DR3:
/// - what VMRUN loads from the VMCB (§15.5.1), and what the trampoline's VMLOAD does (§15.5.2);
/// - the general registers but RAX and RSP, which are the VMCB's, as the trampoline loads them, on
///   the bits that the guest's mode has as it enters (`regs::gpr_held`);
/// - DR0 to DR3, which none of these loads, as they were.
#[verifier::opaque]
pub open spec fn found(
    caps: SvmCaps,
    v: model::Vmcb,
    gprs: Seq<u64>,
    debug: Seq<u64>,
    g: State,
) -> bool {
    &&& vmrun_loaded(caps, v, g.vmcb)
    &&& vmload_loaded(caps, v.save, g.vmcb.save)
    &&& forall|n: int|
        0 <= n < 16 && n != 0 && n != 4 ==> gpr_held(mode(v.save), n as u8, #[trigger] g.gprs[n])
            == gpr_held(mode(v.save), n as u8, gprs[n])
    &&& g.debug == debug
}

/// The guest whose VMCB was `before` at the VMRUN left state `g` as it exited, where the VMCB then
/// holds `after`, the trampoline gave hv the general registers `gprs`, and the processor holds
/// `debug` in DR0 to DR3:
/// - what #VMEXIT saves in the VMCB (§15.6), and what the trampoline's VMSAVE does (§15.5.2);
/// - the general registers but RAX and RSP, which are the VMCB's, as the trampoline saves them, on
///   the bits that the guest's mode has as it exits, which may be another than at its entry;
/// - DR0 to DR3, which none of these changes.
#[verifier::opaque]
pub open spec fn left(
    before: model::Vmcb,
    after: model::Vmcb,
    gprs: Seq<u64>,
    debug: Seq<u64>,
    g: State,
) -> bool {
    &&& vmexit_written(before, g.vmcb, unsaved(before, after))
    &&& vmsave_agree(after.save, g.vmcb.save)
    &&& forall|n: int|
        0 <= n < 16 && n != 0 && n != 4 ==> gpr_held(mode(g.vmcb.save), n as u8, gprs[n])
            == gpr_held(mode(g.vmcb.save), n as u8, #[trigger] g.gprs[n])
    &&& debug == g.debug
}

/// The guest of block `b`, as hv composed it for VMRUN `v`, ran on its own registers, on a processor
/// with capabilities `caps`, and block `a` holds what it left (`Block::run`), in the registers that
/// this module speaks of (`covered`): if the guest ran, it found in each what it's due by the block's
/// view, where that's known (`loadable`); and if the exit defines what it left, which a shutdown
/// doesn't (`save_defined`), `a` holds that in each.
///
/// Of a general register, that's only about the bits that the guest's mode has. So this also says
/// what hv did with all of them: it handed over what `b` holds, and `a` holds what it got back. No
/// guest gets anything but its own from hv, even where its mode doesn't let it see that yet.
#[verifier::opaque]
pub open spec fn ran_on_own(caps: SvmCaps, b: Block, a: Block, v: Vmrun) -> bool {
    &&& v.given() == b.state()
    &&& v.taken() == a.state()
    &&& v.code() != VMEXIT_INVALID ==> forall|r: HwReg|
        covered(r) && loadable(caps, b.guest(), r) ==> #[trigger] held(v.found(), r) == due(
            b.guest(),
            r,
        )
    &&& save_defined(v.code()) ==> forall|r: HwReg|
        covered(r) ==> #[trigger] held(v.left(), r) == held(a.state(), r)
}

/// Guest `g`, as hv keeps it, is due in each register what a block's state `s` holds, as a run left
/// it (`Block::settle`), and it has all 64 bits of each general register that `s` does.
#[verifier::opaque]
pub open spec fn settles(s: State, g: Guest) -> bool {
    &&& forall|r: HwReg| covered(r) ==> #[trigger] due(g, r) == held(s, r)
    &&& forall|n: u8| n < 16 ==> g.reg(Reg::Gpr(n)) == #[trigger] whole(s, n)
}

/// From guest `g` to `h`, hv-svm changed no register but the four that it takes for itself
/// (`adjusted`), and the pending debug exceptions, which only the block holds.
#[verifier::opaque]
pub open spec fn adjusts(g: Guest, h: Guest) -> bool {
    &&& h.syscall == g.syscall
    &&& h.cr0_owned == g.cr0_owned && h.cr4_owned == g.cr4_owned
    &&& forall|r: Reg|
        !(r is Rip || r is Rflags || r is Dr6 || r is DebugCtl || r is PendingDebug)
            ==> #[trigger] h.reg(r) == g.reg(r)
}

/// hv-svm completed an instruction of guest `g`'s, which left `h`, as hv-hwspec's models of the
/// instructions say, from `g`'s own registers (`exits::insn::complete`): a MOV from or to CR0 or CR4,
/// CLTS, LMSW, or SMSW (`exits::cr::spec::done`), or, where it doesn't fault, an RDMSR or a WRMSR of
/// IA32_EFER or a WRMSR of IA32_DEBUGCTL (`exits::msr::spec::done`). That it's the instruction at
/// the guest's RIP, and on this processor, is in that function's contract, and not said here.
pub open spec fn completes(g: Guest, h: Guest) -> bool {
    ||| exists|caps: SvmCaps, insn: Insn, len: u8, size: u8| #[trigger]
        cr_done(caps, g, insn, len, size) == Some(h)
    ||| exists|b: Block, index: u32, write: bool, len: u8|
        b.guest() == g && #[trigger] msr::done(b, index, write, len) == Some(h)
}

/// From guest `g`, as a run left it, to `h`, hv-svm did at most one thing for the guest, beside
/// changing the registers that it takes for itself (`adjusts`), and lets the guest run on
/// (`exit::Route::Again`, `Route::Step`):
/// - it completed one of the guest's instructions (`completes`);
/// - or it put into CR2 the address of the page fault that ended the run (`fault`), which its step
///   caught, and which goes to the guest (`step::finish`).
#[verifier::opaque]
pub open spec fn followed(fault: Option<u64>, g: Guest, h: Guest) -> bool {
    ||| adjusts(g, h)
    ||| exists|x: Guest, y: Guest| adjusts(g, x) && #[trigger] completes(x, y) && adjusts(y, h)
    ||| fault matches Some(a) && adjusts(g.with_reg(Reg::Cr2, a), h)
}

/// The address of the page fault that an exit with code `code` and EXITINFO2 `info2` reports, if it's
/// a page fault's (§15.12.15).
pub open spec fn fault(code: u64, info2: u64) -> Option<u64> {
    if code == VMEXIT_EXCP0 + 14 {
        Some(info2)
    } else {
        None
    }
}

/// The run that VMRUN `v` made.
pub open spec fn run_of(v: Vmrun) -> Run {
    Run {
        guest: v.guest(),
        found: |r: HwReg| held(v.found(), r),
        left: |r: HwReg| held(v.left(), r),
        fault: fault(v.code(), v.info2()),
    }
}

} // verus!
