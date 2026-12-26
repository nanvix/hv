// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which instructions cause VM exits in VMX non-root operation (SDM Vol. 3C §28.1): RDMSR,
//! WRMSR, and the I/O instructions, whose exits the MSR and I/O bitmaps select (§28.1.3,
//! §27.6.4, §27.6.9); the control-register accesses, whose exits the CR0 and CR4 guest/host
//! masks and read shadows and the CR3 and CR8 controls select (§28.1.3, §27.6.6, §27.6.7); and
//! the other instructions that exit unconditionally or through their controls (§28.1.2,
//! §28.1.3). It also models how the masks and shadows change the accesses that don't exit, and
//! which instructions raise #UD because the controls that enable them are 0 (§28.3), and says which
//! exceptions cause VM exits, by the exception bitmap and the page-fault fields (§27.6.3, §28.2).
//!
//! The predicates describe executions that pass the checks with priority over VM exits
//! (§28.1.1), such as the CPL 0 requirement of RDMSR, WRMSR, and MOV CR and the I/O-permission
//! checks of the I/O instructions; other executions fault instead.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::caps::*;
#[cfg(verus_only)]
use crate::vmx::controls::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Bit `n` of the bit array at `base`: bit `n % 8` of byte `n / 8` (§27.6.4, §27.6.9), read from
/// memory as one little-endian 64-bit word per 8-byte-aligned address.
pub open spec fn bitmap_bit(mem: PhysMem, base: PhysAddr, n: u64) -> bool {
    bit(mem((base + n / 64 * 8) as u64), n % 64)
}

/// Whether the MSR bitmaps cover MSR `msr`: 00000000H to 00001FFFH and C0000000H to C0001FFFH
/// (§28.1.3).
pub open spec fn msr_in_bitmaps(msr: u32) -> bool {
    msr <= 0x1fff || (0xc000_0000 <= msr && msr <= 0xc000_1fff)
}

/// The offset in the MSR-bitmap page of the bitmap for MSR `msr`: 0 for reads and 800H for
/// writes of the low MSRs, and 400H and C00H for the high MSRs (§27.6.9).
pub open spec fn msr_bitmap_offset(msr: u32, write: bool) -> u64 {
    let access: u64 = if write {
        0x800
    } else {
        0
    };
    let range: u64 = if msr >= 0xc000_0000 {
        0x400
    } else {
        0
    };
    (access + range) as u64
}

/// Whether RDMSR (`write` false) or WRMSR (`write` true) with ECX = `msr` causes a VM exit in
/// VMX non-root operation with controls `c` (§28.1.3): always without "use MSR bitmaps" and for
/// an MSR that the bitmaps don't cover, and otherwise when the MSR's bit in its bitmap is 1.
pub open spec fn msr_access_exits(mem: PhysMem, c: VmcsControls, msr: u32, write: bool) -> bool {
    ||| !c.msr_bitmaps()
    ||| !msr_in_bitmaps(msr)
    ||| bitmap_bit(
        mem,
        (c.msr_bitmap + msr_bitmap_offset(msr, write)) as u64,
        (msr & 0x1fff) as u64,
    )
}

/// The I/O-bitmap bit for port `port`: bit `port` of I/O bitmap A for ports 0000H to 7FFFH, and
/// bit `port - 8000H` of I/O bitmap B for ports 8000H to FFFFH (§27.6.4).
pub open spec fn io_bitmap_bit(mem: PhysMem, c: VmcsControls, port: u64) -> bool {
    if port < 0x8000 {
        bitmap_bit(mem, c.io_bitmap_a, port)
    } else {
        bitmap_bit(mem, c.io_bitmap_b, (port - 0x8000) as u64)
    }
}

/// Whether an IN, INS, OUT, or OUTS instruction that accesses the `size` ports from `port` (1,
/// 2, or 4) causes a VM exit in VMX non-root operation with controls `c` (§28.1.3): with "use
/// I/O bitmaps", when the bit of a port that it accesses is 1, or when the access wraps around
/// from FFFFH to 0000H; without it, when "unconditional I/O exiting" is 1.
pub open spec fn io_access_exits(mem: PhysMem, c: VmcsControls, port: u16, size: u64) -> bool
    recommends
        size == 1 || size == 2 || size == 4,
{
    if c.io_bitmaps() {
        ||| port + size > 0x1_0000
        ||| exists|p: u64| port <= p < port + size && #[trigger] io_bitmap_bit(mem, c, p)
    } else {
        c.unconditional_io_exiting()
    }
}

/// The CR0 and CR4 guest/host masks and read shadows (§27.6.6). The host owns the bits that a
/// mask sets: guest reads of them return the read shadow's bits, and guest writes that would
/// give them values other than the read shadow's cause VM exits.
pub struct CrShadows {
    pub cr0_mask: u64,
    pub cr0_shadow: u64,
    pub cr4_mask: u64,
    pub cr4_shadow: u64,
}

/// Whether MOV to CR0 or CR4 with source `value` causes a VM exit, for that register's
/// guest/host mask `mask` and read shadow `shadow` (§28.1.3): when `value` differs from the
/// shadow in a bit that the mask sets.
pub open spec fn mov_to_cr_exits(mask: u64, shadow: u64, value: u64) -> bool {
    (value ^ shadow) & mask != 0
}

/// Whether CLTS causes a VM exit (§28.1.3): when the CR0 guest/host mask and read shadow both
/// set TS (bit 3).
pub open spec fn clts_exits(s: CrShadows) -> bool {
    bit(s.cr0_mask, 3) && bit(s.cr0_shadow, 3)
}

/// Whether LMSW with source operand `src` causes a VM exit (§28.1.3). LMSW writes CR0 bits 3:0
/// but never clears PE (bit 0), so it exits when the CR0 guest/host mask and `src` set PE and
/// the read shadow clears it, or when the mask sets one of bits 3:1 in which `src` and the
/// read shadow differ.
pub open spec fn lmsw_exits(s: CrShadows, src: u16) -> bool {
    let v = src as u64;
    ||| bit(s.cr0_mask, 0) && bit(v, 0) && !bit(s.cr0_shadow, 0)
    ||| (v ^ s.cr0_shadow) & s.cr0_mask & 0xe != 0
}

/// Whether MOV to CR3 with source `value` causes a VM exit (§28.1.3, §27.6.7): with "CR3-load
/// exiting", unless `value` is one of the first `cr3_target_count` CR3-target values, `targets`.
pub open spec fn mov_to_cr3_exits(c: VmcsControls, targets: Seq<u64>, value: u64) -> bool {
    c.cr3_load_exiting() && !(exists|i: int|
        0 <= i < c.cr3_target_count && i < targets.len() && #[trigger] targets[i] == value)
}

/// Whether MOV from CR3 causes a VM exit: with "CR3-store exiting" (§28.1.3).
pub open spec fn mov_from_cr3_exits(c: VmcsControls) -> bool {
    c.cr3_store_exiting()
}

/// Whether MOV to CR8 causes a VM exit: with "CR8-load exiting" (§28.1.3). "Use TPR shadow",
/// which the model leaves out, would change MOV to and from CR8.
pub open spec fn mov_to_cr8_exits(c: VmcsControls) -> bool {
    c.cr8_load_exiting()
}

/// Whether MOV from CR8 causes a VM exit: with "CR8-store exiting" (§28.1.3).
pub open spec fn mov_from_cr8_exits(c: VmcsControls) -> bool {
    c.cr8_store_exiting()
}

/// What a guest read of CR0 or CR4 returns, for the register's guest/host mask `mask`, read
/// shadow `shadow`, and value `cr` (§28.3): the shadow's bits where the mask is set and the
/// register's elsewhere. In 64-bit mode, MOV from CR0 and from CR4 read all 64 bits, and SMSW
/// reads bits 15:0 into memory or a 16-bit register, whose other bits it leaves alone, bits 31:0
/// into a 32-bit register, whose bits 63:32 it clears, and all 64 bits into a 64-bit register.
/// Outside 64-bit mode, MOV from CR0 and from CR4 read bits 31:0, and SMSW into a 32-bit register
/// leaves bits 31:16 of the register undefined (SMSW and MOV CR references).
pub open spec fn guest_cr_read(mask: u64, shadow: u64, cr: u64) -> u64 {
    (shadow & mask) | (cr & !mask)
}

/// CR0 or CR4 after a MOV to it that neither causes a VM exit nor faults, where `value` is what
/// the instruction writes to the register, for the register's guest/host mask `mask` and value
/// `cr` (§28.3): the bits that the mask sets keep their values, and the others take `value`'s.
/// For CR4, `value` is the source operand. For CR0, it's the source as MOV to CR0 writes it,
/// which ignores CR0's reserved bits and keeps ET set (SDM Vol. 3A §2.5; `cr::cr0_after_mov`).
pub open spec fn guest_cr_write(mask: u64, cr: u64, value: u64) -> u64 {
    (cr & mask) | (value & !mask)
}

/// Whether a MOV to CR0 with source `value` that doesn't cause a VM exit faults (#GP) because of
/// VMX operation (§28.3): it would give a bit that the CR0 guest/host mask clears a value that
/// IA32_VMX_CR0_FIXED0 and IA32_VMX_CR0_FIXED1 don't allow, PE and PG aside with "unrestricted
/// guest". MOV to CR0's architectural checks, such as the one on PG without PE, apply too.
pub open spec fn mov_to_cr0_vmx_faults(
    caps: VmxCaps,
    c: VmcsControls,
    s: CrShadows,
    value: u64,
) -> bool {
    let exempt: u64 = if c.unrestricted_guest() {
        0x8000_0001
    } else {
        0
    };
    !cr0_fixed_ok(caps, value, s.cr0_mask | exempt)
}

/// Whether a MOV to CR4 with source `value` that doesn't cause a VM exit faults (#GP) because of
/// VMX operation (§28.3): it would give a bit that the CR4 guest/host mask clears a value that
/// IA32_VMX_CR4_FIXED0 and IA32_VMX_CR4_FIXED1 don't allow. MOV to CR4's architectural checks
/// apply too.
pub open spec fn mov_to_cr4_vmx_faults(caps: VmxCaps, s: CrShadows, value: u64) -> bool {
    ((caps.cr4_fixed0 & !value) | (value & !caps.cr4_fixed1)) & !s.cr4_mask != 0
}

/// CR0 after a CLTS that neither causes a VM exit nor faults (§28.3): CLTS clears TS (bit 3)
/// unless the CR0 guest/host mask sets it, in which case CR0 keeps its value.
pub open spec fn clts_cr0(s: CrShadows, cr0: u64) -> u64 {
    if bit(s.cr0_mask, 3) {
        cr0
    } else {
        cr0 & !0x8u64
    }
}

/// CR0 after an LMSW with source operand `src` that neither causes a VM exit nor faults
/// (§28.3): each of bits 3:0 that the CR0 guest/host mask clears takes `src`'s value, except
/// that PE can be set but not cleared, and the other bits keep their values.
pub open spec fn lmsw_cr0(s: CrShadows, cr0: u64, src: u16) -> u64 {
    let writable = 0xfu64 & !s.cr0_mask;
    (cr0 & !writable) | (src as u64 & writable) | (cr0 & 1)
}

/// An instruction whose VM exits and VMX-specific invalid-opcode exceptions in VMX non-root
/// operation depend only on the VM-execution controls and the operands named (§28.1.2,
/// §28.1.3, §28.3).
pub enum Instruction {
    Cpuid,
    Getsec,
    Invd,
    Xsetbv,
    Invept,
    Invvpid,
    Vmcall,
    Vmclear,
    Vmlaunch,
    Vmptrld,
    Vmptrst,
    Vmread,
    Vmresume,
    Vmwrite,
    Vmxoff,
    Vmxon,
    Hlt,
    Invlpg,
    Invpcid,
    Mwait,
    Monitor,
    Pause,
    Rdpmc,
    Rdtsc,
    Rdtscp,
    Rdpid,
    Rdrand,
    Rdseed,
    /// WBINVD or WBNOINVD.
    Wbinvd,
    /// MOV to or from a debug register.
    MovDr,
    /// LGDT, LIDT, LLDT, LTR, SGDT, SIDT, SLDT, or STR.
    DescriptorTable,
    Umonitor,
    Umwait,
    Tpause,
    /// XSAVES or XRSTORS, with EDX:EAX = `edx_eax` while IA32_XSS holds `xss`.
    Xsaves { edx_eax: u64, xss: u64 },
    /// RDMSRLIST or WRMSRLIST.
    MsrList,
    Pconfig,
    Vmfunc,
    /// ENCLS with leaf number EAX = `eax`.
    Encls { eax: u32 },
}

/// Whether instruction `i` raises #UD in VMX non-root operation with controls `c` within
/// `controls_modeled` because the control that enables it is 0 (§28.3): "enable RDTSCP" for
/// RDTSCP and RDPID, "enable INVPCID", "enable XSAVES/XRSTORS", "enable user wait and pause" for
/// UMONITOR, UMWAIT, and TPAUSE, "enable PCONFIG", "enable VM functions" for VMFUNC, and "enable
/// MSR-list instructions", a tertiary control that `controls_modeled` keeps 0, for RDMSRLIST and
/// WRMSRLIST. Such an instruction never causes its own VM exit; the #UD is an ordinary exception,
/// which causes a VM exit only if bit 6 of the exception bitmap is set (§28.2).
pub open spec fn instruction_ud(c: VmcsControls, i: Instruction) -> bool {
    match i {
        Instruction::Rdtscp | Instruction::Rdpid => !c.enable_rdtscp(),
        Instruction::Invpcid => !c.enable_invpcid(),
        Instruction::Xsaves { .. } => !c.enable_xsaves(),
        Instruction::Umonitor | Instruction::Umwait | Instruction::Tpause => {
            !c.enable_user_wait_pause()
        },
        Instruction::MsrList => true,
        Instruction::Pconfig => !c.enable_pconfig(),
        Instruction::Vmfunc => !c.enable_vmfunc(),
        _ => false,
    }
}

/// Whether instruction `i` causes a VM exit in VMX non-root operation with controls `c` within
/// `controls_modeled`, where `xss_exiting` and `encls_exiting` are the XSS-exiting and
/// ENCLS-exiting bitmaps, when `i` doesn't raise #UD by `instruction_ud` and passes the checks
/// with priority over VM exits (§28.1.1 to §28.1.3), such as GETSEC's #UD while CR4.SMXE is 0:
/// - CPUID, GETSEC, INVD, XSETBV, and the VMX instructions exit unconditionally; INVEPT,
///   INVVPID, VMCALL, VMCLEAR, VMLAUNCH, VMPTRLD, VMPTRST, VMRESUME, VMXOFF, and VMXON exit at
///   any CPL. VMREAD and VMWRITE exit too, since the model leaves VMCS shadowing out.
/// - HLT, INVLPG and INVPCID, MWAIT, MONITOR, PAUSE, RDPMC, RDTSC with RDTSCP, UMWAIT, and
///   TPAUSE, RDRAND, RDSEED, WBINVD, MOV DR, and the descriptor-table instructions exit when
///   their control is 1. MOV-DR exits come even before the CPL check and the #UD of DR4 and DR5
///   with CR4.DE.
/// - XSAVES and XRSTORS exit when EDX:EAX, IA32_XSS, and the XSS-exiting bitmap share a set bit.
/// - ENCLS exits with "enable ENCLS exiting" when the ENCLS-exiting bitmap has the bit of its
///   leaf, EAX, or bit 63 for a leaf of 63 or more (§27.6.16). Its #UD outside protected mode,
///   in virtual-8086 mode, without SGX1, or above CPL 0 has priority; its #GP while
///   IA32_FEATURE_CONTROL doesn't enable SGX comes only after the exit check (the ENCLS
///   reference, Vol. 3D §41.2).
/// - RDPID, UMONITOR, PCONFIG, and VMFUNC don't exit.
///
/// PAUSE-loop exiting can also make PAUSE exit at CPL 0 (`pause_may_exit`). Triple faults, which
/// aren't instructions, always cause VM exits, and INIT signals do except in the wait-for-SIPI
/// activity state, which blocks them (§28.2; `apic::ipi_effect`).
pub open spec fn instruction_exits(
    c: VmcsControls,
    xss_exiting: u64,
    encls_exiting: u64,
    i: Instruction,
) -> bool {
    match i {
        Instruction::Cpuid | Instruction::Getsec | Instruction::Invd | Instruction::Xsetbv => true,
        Instruction::Invept
        | Instruction::Invvpid
        | Instruction::Vmcall
        | Instruction::Vmclear
        | Instruction::Vmlaunch
        | Instruction::Vmptrld
        | Instruction::Vmptrst
        | Instruction::Vmread
        | Instruction::Vmresume
        | Instruction::Vmwrite
        | Instruction::Vmxoff
        | Instruction::Vmxon => true,
        Instruction::Hlt => c.hlt_exiting(),
        Instruction::Invlpg | Instruction::Invpcid => c.invlpg_exiting(),
        Instruction::Mwait => c.mwait_exiting(),
        Instruction::Monitor => c.monitor_exiting(),
        Instruction::Pause => c.pause_exiting(),
        Instruction::Rdpmc => c.rdpmc_exiting(),
        Instruction::Rdtsc | Instruction::Rdtscp | Instruction::Umwait | Instruction::Tpause => {
            c.rdtsc_exiting()
        },
        Instruction::Rdrand => c.rdrand_exiting(),
        Instruction::Rdseed => c.rdseed_exiting(),
        Instruction::Wbinvd => c.wbinvd_exiting(),
        Instruction::MovDr => c.mov_dr_exiting(),
        Instruction::DescriptorTable => c.descriptor_table_exiting(),
        Instruction::Xsaves { edx_eax, xss } => edx_eax & xss & xss_exiting != 0,
        Instruction::Encls { eax } => {
            c.encls_exiting() && bit(
                encls_exiting,
                if eax < 63 {
                    eax as u64
                } else {
                    63
                },
            )
        },
        Instruction::Rdpid
        | Instruction::Umonitor
        | Instruction::MsrList
        | Instruction::Pconfig
        | Instruction::Vmfunc => false,
    }
}

/// Whether PAUSE at CPL `cpl` may cause a VM exit (§28.1.3): always with "PAUSE exiting", and,
/// at CPL 0, also with "PAUSE-loop exiting" once the PAUSE executions of a loop span more than
/// the PLE window, which depends on their timing.
pub open spec fn pause_may_exit(c: VmcsControls, cpl: u64) -> bool {
    c.pause_exiting() || (cpl == 0 && c.pause_loop_exiting())
}

/// The fields that decide which exceptions cause VM exits (§27.6.3): the exception bitmap, and the
/// page-fault error-code mask and match.
pub struct ExceptionControls {
    pub bitmap: u32,
    pub pf_error_code_mask: u32,
    pub pf_error_code_match: u32,
}

/// Whether exception `vector` that occurs in VMX non-root operation causes a VM exit, for fields `e`
/// (§28.2): when its bit in the exception bitmap is 1. A page fault (vector 14), whose error code is
/// `error_code`, is special: if `error_code`, masked, isn't the match, it exits when its bit is 0.
///
/// The exceptions of INT1, INT3, INTO, BOUND, and the UD instructions count. An INT n, an external
/// interrupt, and an NMI aren't exceptions, whatever their vectors. An exception that VM entry
/// injects doesn't exit by these fields, but one that occurs while an event is delivered does,
/// before the two can combine into a double fault (§29.6.1, §30.2.4).
pub open spec fn exception_exits(e: ExceptionControls, vector: u64, error_code: u32) -> bool
    recommends
        vector < 32,
{
    if vector == 14 && error_code & e.pf_error_code_mask != e.pf_error_code_match {
        !bit(e.bitmap as u64, vector)
    } else {
        bit(e.bitmap as u64, vector)
    }
}

} // verus!
