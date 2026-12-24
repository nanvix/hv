// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VMCB's intercepts catch (APM Vol. 2 §15.7, §15.9 to §15.13, Table 15-7): which IN, OUT,
//! RDMSR, and WRMSR executions the I/O and MSR permission maps make exit, which instructions the
//! instruction intercepts catch, and which exceptions make a guest exit. With `svm::exit`, whose
//! codes these are, it says what makes a guest exit and what runs in it. The interrupt intercepts
//! are each one bit: a physical INTR, NMI, or INIT, or a virtual interrupt about to be taken,
//! exits with its intercept (`exit::intercepted`), and so does an SMI, unless HWCR.SMMLOCK is set,
//! which makes the processor ignore the SMI intercept (§15.13).
//!
//! The predicates describe executions that pass the checks that the APM orders before an
//! intercept, such as the CPL checks of RDMSR and WRMSR and the I/O permission checks of IN and
//! OUT; the other executions fault instead (Table 15-7, §15.10.2, §15.11). `lock_may_exit` and
//! `privilege_may_exit` say which exits can come from executions that an invalid LOCK prefix, or
//! the instruction's checks at CPL > 0 or in virtual-8086 mode, would stop without SVM, since the
//! APM orders those checks after the intercept, or doesn't order them; they leave out the #UD that
//! INVLPGB and the SVM instructions raise in real mode, which their intercepts may preempt too.
//! An instruction that `Instruction` lists and that no intercept catches runs as it would without
//! SVM, on the guest's state, except that VMMCALL raises #UD (§15.18), that RDTSC and RDTSCP read
//! the guest's TSC, which TSC_OFFSET offsets and the TSC ratio scales (§15.30.5), and that with
//! V_INTR_MASKING, CR8's accesses are V_TPR's (§15.21.1, §15.21.2). The SVM instructions then don't
//! raise #UD for SVM being off, since VMRUN requires the guest's EFER.SVME (§15.5.1). INVLPGB and
//! TLBSYNC, which the VMCB's enable bit for them can turn into #UD, have a predicate of their own
//! (`tlbi_outcome`). The model covers VMCBs whose intercept vector 5 sets at most INVLPGB's
//! intercept, and that only on processors with INVLPGB, and whose exception intercepts leave the
//! bits of vectors 2 and 9 clear (`intercepts_modeled`), so that HLT has no idle intercept, INVPCID,
//! MCOMMIT, TLBSYNC, and bus locks don't exit, and no intercept's effect is undefined.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::exit::*;
#[cfg(verus_only)]
use crate::svm::vmcb::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Whether controls `c` are within the model, on a processor that has INVLPGB and TLBSYNC if
/// `invlpgb` (Fn8000_0008_EBX[3]): intercept vector 5 (014h) sets at most bit 0, INVLPGB's
/// intercept, and that only with INVLPGB; and the exception intercepts of vectors 2 and 9, which
/// aren't implemented and whose effect is undefined (§15.12.3, §15.12.10), are clear.
pub open spec fn intercepts_modeled(c: Control, invlpgb: bool) -> bool {
    &&& c.intercept_misc3 & !1u32 == 0
    &&& bit(c.intercept_misc3 as u64, 0) ==> invlpgb
    &&& !bit(c.intercept_exceptions as u64, 2)
    &&& !bit(c.intercept_exceptions as u64, 9)
}

// The codes of the instruction intercepts that hv's VMCBs don't set (Table C-1).
/// A read of DR0. Reads of DR0 to DR15 exit with 20h to 2Fh, and writes with 30h to 3Fh.
pub const VMEXIT_DR0_READ: u64 = 0x20;

pub const VMEXIT_DR0_WRITE: u64 = 0x30;

/// SIDT. SGDT, SLDT, and STR exit with 67h to 69h, and LIDT, LGDT, LLDT, and LTR with 6Ah to 6Dh.
pub const VMEXIT_IDTR_READ: u64 = 0x66;

pub const VMEXIT_IDTR_WRITE: u64 = 0x6a;

pub const VMEXIT_RDTSC: u64 = 0x6e;

pub const VMEXIT_PUSHF: u64 = 0x70;

pub const VMEXIT_POPF: u64 = 0x71;

pub const VMEXIT_RSM: u64 = 0x73;

/// INTn, whatever its vector.
pub const VMEXIT_SWINT: u64 = 0x75;

pub const VMEXIT_INVLPG: u64 = 0x79;

pub const VMEXIT_RDTSCP: u64 = 0x87;

/// Bit `n` of the bit array at `base`: bit `n % 8` of byte `n / 8`, read from memory as one
/// little-endian 64-bit word per 8-byte-aligned address.
pub open spec fn map_bit(mem: PhysMem, base: PhysAddr, n: u64) -> bool {
    bit(mem((base + n / 64 * 8) as u64), n % 64)
}

/// The physical address of a permission map whose VMCB field holds `field`: VMRUN ignores its low
/// 12 bits (§15.10.1, §15.11).
pub open spec fn map_base(field: u64) -> PhysAddr {
    field & !0xfffu64
}

/// Whether an IN, INS, OUT, or OUTS that accesses the `size` ports from `port`, 1, 2, or 4, exits
/// for controls `c` and memory `mem` (§15.10): with IOIO_PROT (vector 3, bit 27), when the IOPM's
/// bit of one of the byte ports that it accesses is set, bit `p` for port `p`, so that an access
/// that reaches past port FFFFh reads bits up to 10002h, the last of the IOPM's 64K + 3; without
/// it, never.
pub open spec fn io_exits(mem: PhysMem, c: Control, port: u16, size: u64) -> bool {
    &&& intercepted(c, VMEXIT_IOIO)
    &&& exists|i: u64|
        i < size && #[trigger] map_bit(mem, map_base(c.iopm_base_pa), (port as u64 + i) as u64)
}

/// The MSRPM's range for MSR `msr`, if it covers it: 0 for 0 to 1FFFh, 1 for C000_0000h to
/// C000_1FFFh, and 2 for C001_0000h to C001_1FFFh (Table 15-8).
pub open spec fn msrpm_range(msr: u32) -> Option<u64> {
    if msr <= 0x1fff {
        Some(0)
    } else if 0xc000_0000 <= msr <= 0xc000_1fff {
        Some(1)
    } else if 0xc001_0000 <= msr <= 0xc001_1fff {
        Some(2)
    } else {
        None
    }
}

/// The MSRPM bit that decides RDMSR (`write` false) or WRMSR (`write` true) of MSR `msr` in range
/// `range`: each range takes 2 KBytes, two bits per MSR, the read bit and then the write bit
/// (§15.11).
pub open spec fn msrpm_bit(range: u64, msr: u32, write: bool) -> u64 {
    let pair = 0x4000 * range + 2 * (msr as u64 % 0x2000);
    if write {
        (pair + 1) as u64
    } else {
        pair as u64
    }
}

/// Whether RDMSR (`write` false) or WRMSR (`write` true) with ECX = `msr` exits for controls `c`
/// and memory `mem` (§15.11): with MSR_PROT (vector 3, bit 28), when the MSRPM doesn't cover
/// `msr`, or its bit for the access is set; without it, never.
pub open spec fn msr_exits(mem: PhysMem, c: Control, msr: u32, write: bool) -> bool {
    &&& intercepted(c, VMEXIT_MSR)
    &&& match msrpm_range(msr) {
        None => true,
        Some(r) => map_bit(mem, map_base(c.msrpm_base_pa), msrpm_bit(r, msr, write)),
    }
}

/// A guest instruction that an instruction intercept can catch (Table 15-7), but for those of
/// intercept vector 5: INVLPGB and TLBSYNC have `tlbi_outcome`.
pub enum Instruction {
    /// MOV from CR`n`, or for CR0 SMSW. AMD's LOCK MOV from CR0 is MOV from CR8.
    CrRead { n: u64 },
    /// MOV to CR`n`, or for CR0 CLTS (`clts`) or LMSW (`lmsw`), where `other` says whether it
    /// changes a CR0 bit other than TS and MP. AMD's LOCK MOV CR0 is MOV to CR8.
    CrWrite { n: u64, clts: bool, lmsw: bool, other: bool },
    /// MOV from DR`n`.
    DrRead { n: u64 },
    /// MOV to DR`n`.
    DrWrite { n: u64 },
    /// SIDT, SGDT, SLDT, or STR, for `n` 0 to 3.
    TableRead { n: u64 },
    /// LIDT, LGDT, LLDT, or LTR, for `n` 0 to 3.
    TableWrite { n: u64 },
    Rdtsc,
    Rdpmc,
    Pushf,
    Popf,
    Cpuid,
    Rsm,
    Iret,
    /// INTn (opcode CDh), whatever its vector; INT3 (CCh), INTO, and INT1 aren't INTn.
    Intn,
    Invd,
    Hlt,
    Invlpg,
    Invlpga,
    Vmrun,
    Vmmcall,
    Vmload,
    Vmsave,
    Stgi,
    Clgi,
    Skinit,
    Rdtscp,
    /// ICEBP, INT1 (opcode F1h).
    Icebp,
    /// WBINVD or WBNOINVD.
    Wbinvd,
    /// MONITOR or MONITORX.
    Monitor,
    /// MWAIT or MWAITX, which would enter a low-power state if `armed`.
    Mwait { armed: bool },
    Xsetbv,
    Rdpru,
}

/// Whether instruction `i` is one that exists: CR and DR numbers below 16, descriptor-table
/// numbers below 4, and CLTS or LMSW only as a write of CR0, CLTS changing only TS.
pub open spec fn instruction_wf(i: Instruction) -> bool {
    match i {
        Instruction::CrRead { n } | Instruction::DrRead { n } => n < 16,
        Instruction::DrWrite { n } => n < 16,
        Instruction::CrWrite { n, clts, lmsw, other } => {
            &&& n < 16
            &&& clts || lmsw ==> n == 0
            &&& !(clts && lmsw)
            &&& clts ==> !other
        },
        Instruction::TableRead { n } | Instruction::TableWrite { n } => n < 4,
        _ => true,
    }
}

/// The exit code of the intercept that catches instruction `i`, but for the CR0 writes'
/// selective intercept and MWAIT's conditional one (Table 15-7, Table C-1).
pub open spec fn instruction_code(i: Instruction) -> u64
    recommends
        instruction_wf(i),
{
    match i {
        Instruction::CrRead { n } => (VMEXIT_CR0_READ + n) as u64,
        Instruction::CrWrite { n, .. } => (VMEXIT_CR0_WRITE + n) as u64,
        Instruction::DrRead { n } => (VMEXIT_DR0_READ + n) as u64,
        Instruction::DrWrite { n } => (VMEXIT_DR0_WRITE + n) as u64,
        Instruction::TableRead { n } => (VMEXIT_IDTR_READ + n) as u64,
        Instruction::TableWrite { n } => (VMEXIT_IDTR_WRITE + n) as u64,
        Instruction::Rdtsc => VMEXIT_RDTSC,
        Instruction::Rdpmc => VMEXIT_RDPMC,
        Instruction::Pushf => VMEXIT_PUSHF,
        Instruction::Popf => VMEXIT_POPF,
        Instruction::Cpuid => VMEXIT_CPUID,
        Instruction::Rsm => VMEXIT_RSM,
        Instruction::Iret => VMEXIT_IRET,
        Instruction::Intn => VMEXIT_SWINT,
        Instruction::Invd => VMEXIT_INVD,
        Instruction::Hlt => VMEXIT_HLT,
        Instruction::Invlpg => VMEXIT_INVLPG,
        Instruction::Invlpga => VMEXIT_INVLPGA,
        Instruction::Vmrun => VMEXIT_VMRUN,
        Instruction::Vmmcall => VMEXIT_VMMCALL,
        Instruction::Vmload => VMEXIT_VMLOAD,
        Instruction::Vmsave => VMEXIT_VMSAVE,
        Instruction::Stgi => VMEXIT_STGI,
        Instruction::Clgi => VMEXIT_CLGI,
        Instruction::Skinit => VMEXIT_SKINIT,
        Instruction::Rdtscp => VMEXIT_RDTSCP,
        Instruction::Icebp => VMEXIT_ICEBP,
        Instruction::Wbinvd => VMEXIT_WBINVD,
        Instruction::Monitor => VMEXIT_MONITOR,
        Instruction::Mwait { .. } => VMEXIT_MWAIT,
        Instruction::Xsetbv => VMEXIT_XSETBV,
        Instruction::Rdpru => VMEXIT_RDPRU,
    }
}

/// What a guest instruction does under SVM.
pub enum Outcome {
    /// The guest exits with this code before the instruction commits any result.
    Exits(u64),
    /// It runs as it would without SVM, on the guest's state, with the module doc's exceptions.
    Native,
    /// It raises #UD: VMMCALL without its intercept (§15.18), and INVLPGB and TLBSYNC where they
    /// are disabled or missing (`tlbi_outcome`).
    Ud,
}

/// What instruction `i` does in a guest with controls `c` (Table 15-7):
/// - MWAIT that would enter a low-power state exits with the conditional code if that intercept is
///   set, which is checked first, and otherwise MWAIT exits with its own code if that intercept is
///   set;
/// - a CR0 write exits with CR0's write code if that intercept is set, which takes priority;
///   otherwise the selective CR0 write intercept catches LMSW and the writes that change a bit
///   other than TS and MP, which CLTS never does;
/// - any other instruction exits with its code if its intercept is set;
/// - an instruction that no intercept catches runs natively (`Outcome::Native`), but VMMCALL
///   raises #UD.
pub open spec fn instruction_outcome(c: Control, i: Instruction) -> Outcome {
    let code = instruction_code(i);
    if (i matches Instruction::Mwait { armed } && armed) && intercepted(
        c,
        VMEXIT_MWAIT_CONDITIONAL,
    ) {
        Outcome::Exits(VMEXIT_MWAIT_CONDITIONAL)
    } else if intercepted(c, code) {
        Outcome::Exits(code)
    } else if (i matches Instruction::CrWrite { n, clts, lmsw, other } && n == 0 && !clts && (lmsw
        || other)) && intercepted(c, VMEXIT_CR0_SEL_WRITE) {
        Outcome::Exits(VMEXIT_CR0_SEL_WRITE)
    } else if i is Vmmcall {
        Outcome::Ud
    } else {
        Outcome::Native
    }
}

/// What INVLPGB (`sync` false) or TLBSYNC (`sync` true) does at CPL 0 in a guest with controls
/// `c`, on a processor that has them if `invlpgb` (Fn8000_0008_EBX[3]), and whose VMCB has the
/// enable bit for them (090h bit 7) if `tlbi_ctl` (Fn8000_000A_EDX[24]):
/// - without INVLPGB, both are undefined opcodes and raise #UD;
/// - INVLPGB exits with its code if its intercept is set, which takes priority over every
///   exception but #GP at CPL > 0 (Table 15-7), so over the #UD of a clear enable bit;
/// - otherwise, both raise #UD while the enable bit is clear (Table B-1, 090h);
/// - without the enable bit, they're enabled in every guest (Table B-1) and run, INVLPGB's
///   invalidation taking the current ASID in place of the one that it names (Vol. 3, INVLPGB).
pub open spec fn tlbi_outcome(c: Control, sync: bool, invlpgb: bool, tlbi_ctl: bool) -> Outcome
    recommends
        intercepts_modeled(c, invlpgb),
{
    if !invlpgb {
        Outcome::Ud
    } else if !sync && bit(c.intercept_misc3 as u64, 0) {
        Outcome::Exits(VMEXIT_INVLPGB)
    } else if tlbi_ctl && !bit(c.nested_control, 7) {
        Outcome::Ud
    } else {
        Outcome::Native
    }
}

/// Whether PAUSE may exit in a guest with controls `c`: only with the PAUSE intercept (vector 3,
/// bit 23), and then, on a processor with the PAUSE filter (Fn8000_000A_EDX[10]), once the count
/// that VMRUN loads from the VMCB runs out (Table 15-7, §15.14.4).
pub open spec fn pause_may_exit(c: Control) -> bool {
    intercepted(c, VMEXIT_PAUSE)
}

/// Whether every PAUSE exits in a guest with controls `c`: with the PAUSE intercept and a filter
/// count of 0 (§15.14.4).
pub open spec fn pause_must_exit(c: Control) -> bool {
    intercepted(c, VMEXIT_PAUSE) && c.pause_filter_count == 0
}

/// Whether exception `vector` that the guest raises exits in a guest with controls `c` (§15.12):
/// when its bit in the exception vector (008h) is set, but for vectors 2 and 9, whose bits
/// `intercepts_modeled` keeps clear, and INT1's #DB, which only the ICEBP intercept catches
/// (`icebp`). Software interrupts (INTn) and external interrupts aren't exceptions, whatever their
/// vectors. An exception that arises while another is delivered checks its intercept before they
/// combine.
pub open spec fn exception_exits(c: Control, vector: u64, icebp: bool) -> bool
    recommends
        vector < 32,
{
    vector != 2 && vector != 9 && !icebp && bit(c.intercept_exceptions as u64, vector)
}

/// Whether an instruction that exits with code `code`, an instruction intercept's, can carry a
/// LOCK prefix that it doesn't take, which raises #UD without SVM (Vol. 3 §1.2.5). It can where
/// Table 15-7 checks the intercept first or orders no exception before it:
/// - PUSHF, POPF, CPUID, RSM, IRET, INTn, VMMCALL, and XSETBV, whose intercept comes before their
///   exceptions;
/// - ICEBP, whose row gives no order, and PAUSE, which has "No exceptions to check";
/// - INVD, WBINVD and WBNOINVD, VMRUN, VMLOAD, VMSAVE, STGI, CLGI, and SKINIT, which check only
///   "exceptions (#GP)" first;
/// - INVLPGB, whose intercept "takes priority over all exceptions except #GP for CPL<>0";
/// - IN and OUT, which check only the exceptions "related to virtual x86 mode, IOPL, or the
///   TSS-bitmap" first (§15.10.2).
///
/// The others check it first: "non-memory exceptions" or "All normal exception checks" before the
/// CR and DR intercepts, "#UD and #GP" before the descriptor tables', and "all exceptions" before
/// those of RDTSC, RDPMC, HLT, INVLPG, INVLPGA, RDTSCP, MONITOR, MWAIT, and RDPRU. LOCK MOV to or
/// from CR0, which is MOV to or from CR8 where Fn8000_0001_ECX[AltMovCr8] is set, takes LOCK there
/// (Vol. 3, MOV CRn). *Reading:* RDMSR and WRMSR check it first, as one of the "Exceptions common
/// to all MSRs" (§15.11).
pub open spec fn lock_may_exit(code: u64) -> bool {
    ||| VMEXIT_PUSHF <= code <= VMEXIT_PAUSE
    ||| code == VMEXIT_IOIO
    ||| VMEXIT_VMRUN <= code <= VMEXIT_SKINIT
    ||| code == VMEXIT_ICEBP || code == VMEXIT_WBINVD || code == VMEXIT_XSETBV
    ||| code == VMEXIT_INVLPGB
}

/// Whether an instruction that exits with code `code`, an instruction intercept's, can exit at
/// CPL > 0 or in virtual-8086 mode, whose CPL is 3, where the instruction's own checks would stop
/// it without SVM (Vol. 3's reference pages). It can for PUSHF, POPF, CPUID, RSM, IRET, INTn,
/// VMMCALL, XSETBV, and ICEBP, whose intercept Table 15-7 checks first or whose row orders
/// nothing, but not for PAUSE, which makes no such checks. It can also for VMRUN, VMLOAD, VMSAVE,
/// STGI, CLGI, SKINIT, and INVLPGB: the table checks their #GP at CPL > 0 first, but not their #UD
/// outside protected mode. That #UD also lets them exit in real mode, at CPL 0, where they would
/// raise it without SVM; this predicate, about CPL > 0 and virtual-8086 mode, leaves that out.
///
/// Every other instruction exits there only where it would run without SVM, since the table checks
/// these exceptions first: "non-memory exceptions", "all exceptions", or #GP, the one that stops
/// INVD, WBINVD, and WBNOINVD at CPL > 0. IN and OUT check "virtual x86 mode, IOPL, or the
/// TSS-bitmap" first (§15.10.2), and RDMSR and WRMSR "#GP if not at CPL 0" (§15.11).
pub open spec fn privilege_may_exit(code: u64) -> bool {
    ||| VMEXIT_PUSHF <= code <= VMEXIT_SWINT
    ||| VMEXIT_VMRUN <= code <= VMEXIT_SKINIT
    ||| code == VMEXIT_ICEBP || code == VMEXIT_XSETBV || code == VMEXIT_INVLPGB
}

} // verus!
