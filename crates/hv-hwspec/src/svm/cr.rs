// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A guest's writes to CR0, CR4, and XCR0 under SVM (APM Vol. 2 §3.1.1, §3.1.3, §5.5.3, §11.5.2,
//! §14.6, §14.7, §15.9, and §15.16; Vol. 3's MOV CRn and CLTS pages; Vol. 4's XSETBV page): which
//! MOV-to-CR0, MOV-to-CR4, and XSETBV executions fault (#GP), what CLTS leaves in CR0, and which
//! writes flush the TLB, for a VMM that completes a guest's write in its stead.
//!
//! A MOV to CR0 that doesn't fault leaves in CR0 and EFER what `cr` says from the SDM: the source
//! in CR0's defined bits with ET forced to 1 (`cr::cr0_after_mov`, §3.1.1), and EFER.LMA set to
//! LME ANDed with the new PG (`cr::efer_after_mov_to_cr0`, §14.6.1, §14.7). A MOV to CR4 that
//! doesn't fault writes its source to CR4, and LMSW leaves `insn::lmsw_cr0`.
//!
//! The predicates describe executions at CPL 0, the only ones that the CR0 and CR4 write
//! intercepts catch (`intercepts::privilege_may_exit`). Table 15-7 checks the other exceptions
//! first too: the "non-memory exceptions (CPL, illegal bit combinations, etc.)" of MOV to CR0,
//! LMSW, and CLTS before the CR0 write intercepts, and "All normal exception checks" before the
//! other CR intercepts. So a write that exits passed the processor's own checks, and a VMM needs
//! the fault predicates for the CR4 features that it hides from a guest and for the outcomes that
//! the APM leaves open, where they give `None` (strict), so that it refuses those writes rather
//! than guess. LMSW reads a memory operand after the intercept, and its exceptions are left out.
//! In guest mode, the processor reads and checks legacy PAE paging's PDPT entries only as it
//! translates, raising #PF, so these writes raise no #GP for the entries' reserved bits (§5.5.3).
//!
//! XSETBV's intercept comes before its #GP checks (Table 15-7: "Checks intercept before exceptions
//! (#GP)"), so it can also exit at CPL > 0 (`intercepts::privilege_may_exit`). *Reading:* it comes
//! before its #UD checks too, so that it can also exit with a LOCK prefix
//! (`intercepts::lock_may_exit`) or with CR4.OSXSAVE clear; that's the safe side, since a VMM that
//! completes it raises those exceptions itself, and `xsetbv_faults` gives the rest.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::cr::{CR0_DEFINED, CrState};
#[cfg(verus_only)]
use crate::svm::caps::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Whether a guest's MOV to CR0 with source `value` faults (#GP), or `None` where the APM leaves
/// it open (Vol. 3, MOV CRn; Vol. 2 §3.1.1 and §14.6.2, Table 14-5). Outside 64-bit mode the
/// instruction writes a 32-bit operand, which `value` zero-extends. It faults when it would:
/// - set a bit in 63:32, which must be zero;
/// - set PG (bit 31) without PE (bit 0), or NW (bit 29) without CD (bit 30);
/// - set PG while it's 0 and EFER.LME (bit 8) is 1, with CR4.PAE (bit 5) 0 or CS.L 1;
/// - clear PG while CR4.PCIDE (bit 17) is 1;
/// - clear WP (bit 16) while CR4.CET (bit 23) is 1.
///
/// Where none of these holds, it's open when it would:
/// - set a bit in 28:19, 17, or 15:6: Vol. 3 makes writing 1 to any reserved bit of CR0 fault,
///   but Figure 3-1 marks these bits "do not change" rather than MBZ, as it marks 63:32, and of
///   CR0's reserved bits, RSM's checks name only 63:32 (§10.4);
/// - set PG while it's 0 and EFER.LME is 1, while TR holds a 16-bit TSS, which the SDM makes
///   fault and the APM doesn't mention;
/// - clear PG in 64-bit mode, which software must leave first (§14.7), but which no list makes
///   fault.
pub open spec fn mov_to_cr0_faults(s: CrState, value: u64) -> Option<bool> {
    let activates = bit(s.efer, 8) && !bit(s.cr0, 31) && bit(value, 31);
    let faults = {
        ||| value >> 32 != 0
        ||| bit(value, 31) && !bit(value, 0)
        ||| bit(value, 29) && !bit(value, 30)
        ||| activates && (!bit(s.cr4, 5) || s.cs_l)
        ||| !bit(value, 31) && bit(s.cr4, 17)
        ||| !bit(value, 16) && bit(s.cr4, 23)
    };
    let open = {
        ||| value & !CR0_DEFINED != 0
        ||| activates && s.tr_16bit
        ||| !bit(value, 31) && s.mode64()
    };
    if faults {
        Some(true)
    } else if open {
        None
    } else {
        Some(false)
    }
}

/// Whether a guest's MOV to CR4 with source `value` faults (#GP) on a processor whose supported
/// CR4 bits are `caps.cr4_supported`, or `None` where the APM leaves it open (Vol. 3, MOV CRn;
/// Vol. 2 §3.1.3 and Table 14-5). Outside 64-bit mode the instruction writes a 32-bit operand,
/// which `value` zero-extends. It faults when it would:
/// - set a bit outside `caps.cr4_supported`: a reserved bit, or the bit of a feature that the
///   processor doesn't support, which the model reads as reserved on it, as the APM says of UMIP's
///   bit (Chapter 6) and of EFER's enable bits (§3.1.7) (*reading*);
/// - clear PAE (bit 5) while EFER.LMA (bit 10) is 1;
/// - set PCIDE (bit 17) while EFER.LMA is 0 or CR3 bits 11:0 aren't 0 (Vol. 3; §5.5.1), where
///   "set" is a change from 0 to 1, as Linux's writes of CR4 with PCIDE set and a nonzero PCID in
///   CR3 need (*reading*);
/// - set CET (bit 23) while CR0.WP (bit 16) is 0.
///
/// Where none of these holds, it's open when it would change LA57 (bit 12) while EFER.LMA is 1:
/// the SDM makes that fault, and the APM says only that LA57 selects 5-level paging while EFER.LMA
/// is 1 and is ignored otherwise (§3.1.3, §5.3).
pub open spec fn mov_to_cr4_faults(caps: SvmCaps, s: CrState, value: u64) -> Option<bool> {
    let faults = {
        ||| value & !caps.cr4_supported != 0
        ||| s.ia32e() && !bit(value, 5)
        ||| bit(value, 17) && !bit(s.cr4, 17) && (!s.ia32e() || s.cr3 & 0xfff != 0)
        ||| bit(value, 23) && !bit(s.cr0, 16)
    };
    if faults {
        Some(true)
    } else if s.ia32e() && bit(value, 12) != bit(s.cr4, 12) {
        None
    } else {
        Some(false)
    }
}

/// CR0 after a guest's CLTS with CR0 `cr0`: TS (bit 3) cleared (Vol. 3, CLTS). At CPL 0, CLTS
/// raises no exception.
pub open spec fn clts_cr0(cr0: u64) -> u64 {
    cr0 & !0x8u64
}

/// Whether a MOV to CR0 or CR4 that changes CR0 from `cr0` to `new_cr0` and CR4 from `cr4` to
/// `new_cr4` invalidates the whole TLB, global pages included (§5.5.3): it changes CR0.PG (bit
/// 31), or CR4.PSE (bit 4), PAE (bit 5), or PGE (bit 7), changes CR4.PKE (bit 22) from 0 to 1,
/// or changes CR4.PCIDE (bit 17) from 1 to 0. In a guest, it invalidates the entries of the
/// guest's ASID (§15.16.1). *Readings:* the same writes invalidate the cached upper-level
/// paging-structure entries, which §5.5.3 keeps coherent "via the same mechanisms as the TLBs",
/// among them "modification of paging control bits in CR0 and CR4"; and §15.16.1's "MOV CR4
/// instruction flushes global and non-global mappings" gives these writes' extent, not more
/// writes.
pub open spec fn flushes_all(cr0: u64, new_cr0: u64, cr4: u64, new_cr4: u64) -> bool {
    ||| bit(cr0, 31) != bit(new_cr0, 31)
    ||| (cr4 ^ new_cr4) & 0xb0 != 0
    ||| !bit(cr4, 22) && bit(new_cr4, 22)
    ||| bit(cr4, 17) && !bit(new_cr4, 17)
}

/// Whether a VMM that changes a guest's CR0 from `cr0` to `new_cr0` and CR4 from `cr4` to
/// `new_cr4` in its VMCB, as one that completes a guest's write does, must flush the guest's TLB
/// entries (§15.16's software rule): it changes CR0.PG, CD, NW, or WP (bits 31 to 29, and 16), or
/// CR4.PGE, PAE, or PSE. VMRUN loads CR0 and CR4 without flushing (§15.16). The rule also names
/// CR3 and EFER.NXE, LMA, and LME, of which a MOV to CR0 or CR4 changes only LMA, with PG.
pub open spec fn vmm_must_flush(cr0: u64, new_cr0: u64, cr4: u64, new_cr4: u64) -> bool {
    ||| (cr0 ^ new_cr0) & 0xe001_0000 != 0
    ||| (cr4 ^ new_cr4) & 0xb0 != 0
}

/// XCR0's defined bits (Vol. 2 §11.5.2, Figure 11-8): x87, SSE, and YMM (bits 2:0); K, ZMM_Hi256,
/// and Hi16_ZMM, AVX-512's state (bits 7:5); MPK (bit 9); and LWP (bit 62). The others are MBZ.
pub spec const XCR0_DEFINED: u64 = 0x4000_0000_0000_02e7;

/// Whether a guest's XSETBV with ECX = `ecx` and EDX:EAX = `value` faults (#GP) on a processor
/// whose XCR0 state components are `supported`, CPUID Fn0000_000D_EDX:EAX (Vol. 4, XSETBV; Vol. 2
/// §11.5.2). It faults when ECX isn't 0, since XCR0 is the only XCR, or when the new XCR0 would:
/// - set an MBZ bit, or the bit of a state component that the processor doesn't support, which
///   the model reads as MBZ on it, as for CR4's bits (*reading*);
/// - make bits 7:5 and 2:0 other than "000_001b, 000_011b, 000_111b, or 111_111b", which covers
///   Vol. 4's "Setting XCR0[2:1] to 10b" and "Writing 0 to XCR[0]".
///
/// Where `supported` is within `XCR0_DEFINED`, these are `cr::xsetbv_faults`'s conditions from
/// the SDM (`lemma_xsetbv_as_sdm`): MPX's and AMX's bits are MBZ here.
pub open spec fn xsetbv_faults(ecx: u32, value: u64, supported: u64) -> bool {
    let states = value & 0xe7;
    ||| ecx != 0
    ||| value & !(supported & XCR0_DEFINED) != 0
    ||| states != 0x1 && states != 0x3 && states != 0x7 && states != 0xe7
}

} // verus!
