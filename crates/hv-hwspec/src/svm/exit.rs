// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What #VMEXIT reports in the VMCB (APM Vol. 2 §15.6, §15.7, Appendix C): the exit code, which
//! names the cause; EXITINFO1 and EXITINFO2 for the exits that hv decodes; and which instruction
//! the saved RIP addresses.
//!
//! An intercept's exit code is the position of its bit in the VMCB's intercept vectors (Appendix
//! C), so a guest exits with a code below C0h only through an intercept that its VMCB sets
//! (`code_allowed`). An instruction intercept triggers before the instruction commits any result:
//! the saved RIP addresses the intercepted instruction, which hasn't executed, so software that
//! emulates it resumes the guest after it (§15.7, Table 15-7). EXITINFO1 and EXITINFO2 are
//! undefined for the exits whose descriptions don't define them (§15.6). The decoders name only
//! the bits that the APM defines, without decode assists or the next-RIP save, which hv's SVM
//! backend does without, and for VMCBs within `svm::vmrun::vmcb_modeled`. They leave out an IOIO
//! exit's SEG, which processors without decode assists are reported to leave invalid (`IoioInfo`).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::vmcb::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

// The exit codes of the intercepts that hv's VMCBs may set (Table C-1).
/// A read of CR0. Reads of CR0 to CR15 exit with 0h to Fh, and writes with 10h to 1Fh.
pub const VMEXIT_CR0_READ: u64 = 0x00;

pub const VMEXIT_CR4_READ: u64 = 0x04;

pub const VMEXIT_CR8_READ: u64 = 0x08;

/// A write of CR0, by MOV to CR0, LMSW, or CLTS.
pub const VMEXIT_CR0_WRITE: u64 = 0x10;

pub const VMEXIT_CR4_WRITE: u64 = 0x14;

/// A write of CR8, by MOV to CR8 or by LOCK MOV to CR0, its alternate encoding.
pub const VMEXIT_CR8_WRITE: u64 = 0x18;

/// Exception vector 0: vectors 0 to 31 exit with 40h to 5Fh (`exception_exit`).
pub const VMEXIT_EXCP0: u64 = 0x40;

/// A physical maskable interrupt, which stays pending for the host to take (§15.7, §15.13).
pub const VMEXIT_INTR: u64 = 0x60;

/// A physical NMI, which stays pending for the host to take (§15.7, §15.21.9).
pub const VMEXIT_NMI: u64 = 0x61;

/// A physical SMI.
pub const VMEXIT_SMI: u64 = 0x62;

/// A physical INIT, which stays pending until the host sets GIF (§15.13.4).
pub const VMEXIT_INIT: u64 = 0x63;

/// A virtual interrupt that the guest was about to take, which stays pending in V_IRQ (§15.13.5).
pub const VMEXIT_VINTR: u64 = 0x64;

/// A write of CR0 that changes a bit other than TS and MP, or any LMSW, through the selective CR0
/// write intercept (Table 15-7).
pub const VMEXIT_CR0_SEL_WRITE: u64 = 0x65;

pub const VMEXIT_RDPMC: u64 = 0x6f;

pub const VMEXIT_CPUID: u64 = 0x72;

pub const VMEXIT_IRET: u64 = 0x74;

pub const VMEXIT_SWINT: u64 = 0x75;

pub const VMEXIT_INVD: u64 = 0x76;

pub const VMEXIT_PAUSE: u64 = 0x77;

pub const VMEXIT_HLT: u64 = 0x78;

pub const VMEXIT_INVLPGA: u64 = 0x7a;

/// IN, OUT, INS, or OUTS through the I/O permissions map: see `ioio_info`.
pub const VMEXIT_IOIO: u64 = 0x7b;

/// RDMSR or WRMSR through the MSR permissions map: see `msr_write`.
pub const VMEXIT_MSR: u64 = 0x7c;

/// A condition that would shut the processor down, such as a triple fault: the state-save area is
/// undefined (`save_defined`).
pub const VMEXIT_SHUTDOWN: u64 = 0x7f;

pub const VMEXIT_VMRUN: u64 = 0x80;

pub const VMEXIT_VMMCALL: u64 = 0x81;

pub const VMEXIT_VMLOAD: u64 = 0x82;

pub const VMEXIT_VMSAVE: u64 = 0x83;

pub const VMEXIT_STGI: u64 = 0x84;

pub const VMEXIT_CLGI: u64 = 0x85;

pub const VMEXIT_SKINIT: u64 = 0x86;

/// ICEBP, INT1 (opcode F1h), whose #DB doesn't check the #DB intercept (§15.12.2).
pub const VMEXIT_ICEBP: u64 = 0x88;

/// WBINVD or WBNOINVD.
pub const VMEXIT_WBINVD: u64 = 0x89;

/// MONITOR or MONITORX.
pub const VMEXIT_MONITOR: u64 = 0x8a;

/// MWAIT or MWAITX.
pub const VMEXIT_MWAIT: u64 = 0x8b;

/// MWAIT or MWAITX while the monitor hardware is armed, through its own intercept.
pub const VMEXIT_MWAIT_CONDITIONAL: u64 = 0x8c;

pub const VMEXIT_XSETBV: u64 = 0x8d;

pub const VMEXIT_RDPRU: u64 = 0x8e;

/// INVLPGB, through intercept vector 5's bit 0, which takes priority over every exception but #GP
/// at CPL > 0 (Table 15-7).
pub const VMEXIT_INVLPGB: u64 = 0xa0;

/// A nested page fault (§15.25.7): EXITINFO1 as `svm::npt::npf_exit_info1` describes it, and
/// EXITINFO2 the guest-physical address that faulted.
pub const VMEXIT_NPF: u64 = 0x400;

/// VMRUN found illegal state in the VMCB (§15.5.1), -1: the guest didn't run.
pub const VMEXIT_INVALID: u64 = 0xffff_ffff_ffff_ffff;

/// Intercept vector `v` of controls `c`: vectors 0 to 5 are at 000h to 014h (Table B-1).
pub open spec fn intercept_vector(c: Control, v: u64) -> u32 {
    if v == 0 {
        c.intercept_cr
    } else if v == 1 {
        c.intercept_dr
    } else if v == 2 {
        c.intercept_exceptions
    } else if v == 3 {
        c.intercept_misc1
    } else if v == 4 {
        c.intercept_misc2
    } else {
        c.intercept_misc3
    }
}

/// Whether controls `c` set the intercept whose exit code is `code`, below C0h: bit `code % 32` of
/// intercept vector `code / 32` (Appendix C).
pub open spec fn intercepted(c: Control, code: u64) -> bool
    recommends
        code < 0xc0,
{
    bit(intercept_vector(c, code / 32) as u64, code % 32)
}

/// Whether a guest whose VMCB has controls `c` may exit with code `code`: through an intercept
/// that `c` sets, with a nested page fault, or, before the guest runs, from VMRUN's checks. The
/// other codes belong to features that `vmcb_modeled` keeps off (Table C-1): the AVIC (401h and
/// 402h), SEV-ES's VMGEXIT (403h), page-modification logging (407h), PMC virtualization (-4,
/// VMEXIT_INVALID_PMC), and SEV-SNP (-2, -3, -5, and -6); F000_0000h is reserved for the host.
pub open spec fn code_allowed(c: Control, code: u64) -> bool {
    ||| code < 0xc0 && intercepted(c, code)
    ||| code == VMEXIT_NPF
    ||| code == VMEXIT_INVALID
}

/// Whether `code` is an exception's exit code, 40h to 5Fh, for vector `code - 40h` (§15.12). The
/// saved RIP is the one that the exception would push, except that INT3's and INTO's exits save
/// the instruction's own RIP (§15.12 also names BOUND, whose #BR is a fault, which pushes that RIP
/// anyway); #DF's is undefined. A #DB that is a trap, such as a data breakpoint,
/// exits after its instruction, and DR6 and DR7 hold what its handler would see (§15.7.1,
/// §15.12.2).
pub open spec fn exception_exit(code: u64) -> bool {
    VMEXIT_EXCP0 <= code < VMEXIT_EXCP0 + 32
}

/// Whether the exit of exception `vector` reports, in EXITINFO1, the error code that the exception
/// would push (§15.12): #NP (11), #SS (12), #GP (13), #PF (14), #AC (17), #CP (21), and #SX (30).
/// #DF and #TS push error codes too, but their exits leave EXITINFO1 undefined. #PF's exit also
/// reports the faulting address in EXITINFO2, before CR2 is written, and its error code in the
/// protected-mode format, in paged real mode too (§15.12.15).
pub open spec fn exception_reports_error_code(vector: u64) -> bool {
    ||| 11 <= vector <= 14
    ||| vector == 17 || vector == 21 || vector == 30
}

/// Whether `code` is the exit code of an instruction intercept, which triggers before the
/// instruction commits any result, so that the saved RIP addresses the intercepted instruction,
/// which hasn't executed (§15.7, Table 15-7, §15.10.2, §15.11): the CR and DR accesses (0h to
/// 3Fh); 65h to 7Ch, which are the selective CR0 write, the descriptor-table accesses, RDTSC,
/// RDPMC, PUSHF, POPF, CPUID, RSM, IRET, INTn, INVD, PAUSE, HLT, INVLPG, INVLPGA, IN and OUT, and
/// RDMSR and WRMSR; VMRUN to RDPRU (80h to 8Eh); and INVLPGB (A0h). Table 15-7 also lists
/// INVLPGB_ILLEGAL (A1h), INVPCID (A2h), TLBSYNC (A4h), and IDLE_HLT (A6h), whose exits the model
/// leaves out, saying nothing of their saved RIP; hv's VMCBs don't set their intercepts.
pub open spec fn instruction_exit(code: u64) -> bool {
    ||| code < 0x40
    ||| VMEXIT_CR0_SEL_WRITE <= code <= VMEXIT_MSR
    ||| VMEXIT_VMRUN <= code <= VMEXIT_RDPRU
    ||| code == VMEXIT_INVLPGB
}

/// Whether the guest state that #VMEXIT saved with code `code` is defined: not after a shutdown,
/// which leaves the state-save area undefined, and the control area's bytes 60h, 61h, and 68h
/// (§15.14.3): V_TPR; V_IRQ, VGIF, V_NMI, and V_NMI_MASK; and the interrupt shadow and
/// GUEST_INTERRUPT_MASK. `vmrun::vmcb_modeled` needs VGIF, V_NMI, and V_NMI_MASK clear, so software
/// that runs the VMCB again after a shutdown rewrites the 060h word whole. Nor after
/// VMEXIT_INVALID, after which the model says nothing of the state-save area. A defined area can
/// still hold an undefined register: the saved RIP of an intercepted #DF (`rip_defined`).
pub open spec fn save_defined(code: u64) -> bool {
    code != VMEXIT_SHUTDOWN && code != VMEXIT_INVALID
}

/// Whether the RIP that #VMEXIT saved with code `code` is defined: where the rest of the guest
/// state is (`save_defined`), except after an intercepted #DF, whose saved RIP is undefined, as the
/// RIP that a #DF pushes is (§15.12.9).
pub open spec fn rip_defined(code: u64) -> bool {
    save_defined(code) && code != VMEXIT_EXCP0 + 8
}

/// What EXITINFO1 says of an intercepted IN, OUT, INS, or OUTS (§15.10.2, Figure 15-2). EXITINFO2
/// holds the RIP of the instruction after it. *Strict:* SEG (bits 12:10), the effective segment of
/// a string instruction (§15.10.3), is left out: the APM defines it without a condition, but
/// processors without decode assists, which hv's SVM backend doesn't require, are reported to
/// leave it invalid, so software takes OUTS's segment from the instruction's prefixes (INS always
/// writes through ES).
pub struct IoioInfo {
    /// TYPE, bit 0: IN or INS, rather than OUT or OUTS.
    pub input: bool,
    /// STR, bit 2: INS or OUTS.
    pub string: bool,
    /// REP, bit 3: with a REP prefix.
    pub rep: bool,
    /// The operand size in bytes, 1, 2, or 4, as SZ8, SZ16, or SZ32 (bits 4 to 6) alone is set.
    pub size: Option<u64>,
    /// The address size in bits, 16, 32, or 64, as A16, A32, or A64 (bits 7 to 9) alone is set.
    pub address_size: Option<u64>,
    /// PORT, bits 31:16.
    pub port: u16,
}

/// The size that one-hot bits `lo` to `lo + 2` of `v` select from `sizes`, if one of them alone is
/// set.
pub open spec fn one_of(v: u64, lo: u64, sizes: (u64, u64, u64)) -> Option<u64> {
    let (a, b, c) = (bit(v, lo), bit(v, (lo + 1) as u64), bit(v, (lo + 2) as u64));
    if a && !b && !c {
        Some(sizes.0)
    } else if !a && b && !c {
        Some(sizes.1)
    } else if !a && !b && c {
        Some(sizes.2)
    } else {
        None
    }
}

/// Decodes EXITINFO1 of an IOIO exit.
pub open spec fn ioio_info(info1: u64) -> IoioInfo {
    IoioInfo {
        input: bit(info1, 0),
        string: bit(info1, 2),
        rep: bit(info1, 3),
        size: one_of(info1, 4, (1, 2, 4)),
        address_size: one_of(info1, 7, (16, 32, 64)),
        port: bits(info1, 31, 16) as u16,
    }
}

/// Whether EXITINFO1 of an MSR exit reports WRMSR (1) rather than RDMSR (0) (§15.11); it holds no
/// other value.
pub open spec fn msr_write(info1: u64) -> Option<bool> {
    if info1 == 0 {
        Some(false)
    } else if info1 == 1 {
        Some(true)
    } else {
        None
    }
}

} // verus!
