// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The processor state after INIT and after a start-up IPI (SIPI): which registers INIT sets and
//! to what, which it keeps, and where a SIPI starts an application processor (SDM Vol. 3A §12.1,
//! Table 12-1, and §11.4).
//!
//! INIT resets a processor much like RESET, but keeps its caches, its MTRRs, most of its MSRs,
//! and its x87 FPU and SIMD state, and invalidates its TLBs (§12.1). Afterwards the bootstrap
//! processor (BSP) resumes at the reset vector, F000:FFF0 with CS base FFFF_0000H, while an
//! application processor (AP) waits for a SIPI, which starts it in real mode at the page that
//! the SIPI's vector names. INIT also resets the local APIC as power-up does, except its ID
//! (§13.4.7.3), and keeps IA32_APIC_BASE, so a processor in x2APIC mode stays in it (§13.12.5.1);
//! the APIC's registers aren't modeled here.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::regs::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A register's value: 64 bits for most registers, the parts of a segment or a descriptor-table
/// register, or whether a state component is in its initial configuration.
pub enum Value {
    Bits(u64),
    /// A segment register: its selector and its descriptor cache's base, limit, and attributes,
    /// in the layout of VMX's access rights (type in bits 3:0, S bit 4, DPL bits 6:5, P bit 7).
    Segment { selector: u16, base: u64, limit: u32, attributes: u32 },
    /// GDTR or IDTR.
    Table { base: u64, limit: u32 },
    /// An XSAVE-managed state component, of which the model tells only whether it's in its
    /// initial configuration (SDM Vol. 1 §13.6).
    Component { initial: bool },
}

/// What INIT or a SIPI does to a register.
pub enum Effect {
    /// The register keeps its value.
    Kept,
    /// A 64-bit register keeps its bits in `keep` and gets `set`: `(v & keep) | set`.
    Bits { keep: u64, set: u64 },
    /// A segment register gets these parts. `attributes` is `None` where the SDM leaves the type
    /// to the processor: the segment is then only known to be present (P, bit 7).
    Segment { selector: u16, base: u64, limit: u32, attributes: Option<u32> },
    /// A descriptor-table register gets this base and limit.
    Table { base: u64, limit: u32 },
    /// An XSAVE-managed state component returns to its initial configuration.
    Initial,
    /// The SDM doesn't say.
    Unspecified,
}

/// The attributes that INIT gives CS, SS, DS, ES, FS, and GS: "present, R/W, accessed", that is
/// a read/write, accessed data segment (type 3) with S = 1 and DPL 0.
pub spec const SEGMENT_ATTRIBUTES: u32 = 0x93;

/// The XSAVE state components of MPX: BNDREGS, which holds BND0 to BND3, and BNDCSR, which holds
/// BNDCFGU and BNDSTATUS (SDM Vol. 1 §13.1).
pub spec const BNDREGS: u8 = 3;

pub spec const BNDCSR: u8 = 4;

/// The CET MSRs: IA32_U_CET (6A0H), IA32_S_CET (6A2H), IA32_PL0_SSP to IA32_PL3_SSP (6A4H to
/// 6A7H), and IA32_INTERRUPT_SSP_TABLE_ADDR (6A8H).
pub open spec fn cet_msr(index: u32) -> bool {
    index == 0x6a0 || 0x6a2 <= index <= 0x6a8
}

/// The x2APIC's MSRs, 800H to 8FFH: the local APIC's registers in x2APIC mode (SDM Vol. 3A
/// §13.12.1.2).
pub open spec fn x2apic_msr(index: u32) -> bool {
    0x800 <= index <= 0x8ff
}

/// What INIT does to register `r` of a processor whose signature (its family, model, and
/// stepping, which CPUID.01H:EAX also reports) is `signature` (Table 12-1):
/// - EDX gets the signature; EAX gets 0, since INIT never runs the built-in self-test; every
///   other general-purpose register gets 0.
/// - RIP gets FFF0H, and RFLAGS 2.
/// - CR0 gets ET (bit 4) alone, but keeps CD and NW; CR2, CR3, and CR4 get 0, and so does CR8,
///   the APIC's TPR.
/// - DR0 to DR3 get 0, DR6 FFFF_0FF0H, and DR7 400H.
/// - CS gets selector F000H and base FFFF_0000H, and SS, DS, ES, FS, and GS selector 0 and
///   base 0, each with limit FFFFH and `SEGMENT_ATTRIBUTES`. LDTR and TR get selector 0, base
///   0, and limit FFFFH; the SDM says "present, R/W" of their attributes, which names no system
///   segment type, so only their present bit is given. GDTR and IDTR get base 0 and limit FFFFH.
/// - XCR0 and the XSAVE-managed state (x87, SSE, AVX, PKRU, and the others) are kept, except
///   MPX's: BND0 to BND3 get 0, which is BNDREGS's initial configuration, and BNDCFGU gets 0. The
///   table doesn't list BNDSTATUS, BNDCSR's other register, so BNDCSR is left open.
/// - The MSRs are kept, as §12.1 says of INIT, except IA32_EFER, IA32_BNDCFGS, and the FS and GS
///   bases, which are the segments' bases: they get 0. The table lists no CET state, so the
///   shadow-stack pointer and the CET MSRs are left open. The x2APIC's MSRs are left open too:
///   they're the local APIC's registers, which INIT resets as power-up does except the APIC's ID
///   (§13.4.7.3), and the model gives only the TPR's reset, through CR8.
pub open spec fn after_init(r: Reg, signature: u32) -> Effect {
    match r {
        Reg::Gpr(2) => Effect::Bits { keep: 0, set: signature as u64 },
        Reg::Gpr(_) => Effect::Bits { keep: 0, set: 0 },
        Reg::Rip => Effect::Bits { keep: 0, set: 0xfff0 },
        Reg::Rflags => Effect::Bits { keep: 0, set: 2 },
        Reg::Cr0 => Effect::Bits { keep: 0, set: 0x10 },
        Reg::Cr0CacheControl => Effect::Kept,
        Reg::Cr2 | Reg::Cr3 | Reg::Cr4 | Reg::Cr8 => Effect::Bits { keep: 0, set: 0 },
        Reg::Dr(6) => Effect::Bits { keep: 0, set: 0xffff_0ff0 },
        Reg::Dr(_) => Effect::Bits { keep: 0, set: 0 },
        Reg::Dr7 => Effect::Bits { keep: 0, set: 0x400 },
        Reg::Segment(s) => match s {
            SegmentReg::Cs => Effect::Segment {
                selector: 0xf000,
                base: 0xffff_0000,
                limit: 0xffff,
                attributes: Some(SEGMENT_ATTRIBUTES),
            },
            SegmentReg::Ldtr | SegmentReg::Tr => Effect::Segment {
                selector: 0,
                base: 0,
                limit: 0xffff,
                attributes: None,
            },
            _ => Effect::Segment {
                selector: 0,
                base: 0,
                limit: 0xffff,
                attributes: Some(SEGMENT_ATTRIBUTES),
            },
        },
        Reg::Gdtr | Reg::Idtr => Effect::Table { base: 0, limit: 0xffff },
        Reg::Xcr0 => Effect::Kept,
        Reg::Xstate(c) => if c == BNDREGS {
            Effect::Initial
        } else if c == BNDCSR {
            Effect::Unspecified
        } else {
            Effect::Kept
        },
        Reg::Ssp => Effect::Unspecified,
        Reg::Msr(index) => if index == IA32_EFER || index == IA32_BNDCFGS || index == IA32_FS_BASE
            || index == IA32_GS_BASE {
            Effect::Bits { keep: 0, set: 0 }
        } else if cet_msr(index) || x2apic_msr(index) {
            Effect::Unspecified
        } else {
            Effect::Kept
        },
    }
}

/// Whether a processor waits for a SIPI after INIT: an AP does, and the BSP, whose
/// IA32_APIC_BASE.BSP INIT keeps, resumes at the reset vector instead.
pub open spec fn waits_for_sipi(bsp: bool) -> bool {
    !bsp
}

/// What a SIPI with `vector` does to register `r` of an AP that waits for one: the AP starts in
/// real mode at physical address `vector << 12`, with CS selector `vector << 8`, CS base
/// `vector << 12`, and IP 0, and CS keeps the limit and attributes that INIT gave it (§11.4).
/// A SIPI that reaches a processor that doesn't wait for one is ignored (`apic::ipi_effect`).
pub open spec fn after_sipi(r: Reg, vector: u8) -> Effect {
    match r {
        Reg::Rip => Effect::Bits { keep: 0, set: 0 },
        Reg::Segment(SegmentReg::Cs) => Effect::Segment {
            selector: ((vector as u16) << 8u16) as u16,
            base: (vector as u64) << 12u64,
            limit: 0xffff,
            attributes: Some(SEGMENT_ATTRIBUTES),
        },
        _ => Effect::Kept,
    }
}

/// Whether a register that held `pre` can hold `post` after effect `e`.
pub open spec fn allows(e: Effect, pre: Value, post: Value) -> bool {
    match e {
        Effect::Kept => post == pre,
        Effect::Bits { keep, set } => match pre {
            Value::Bits(v) => post == Value::Bits((v & keep) | set),
            _ => false,
        },
        Effect::Segment { selector, base, limit, attributes } => match post {
            Value::Segment { selector: s, base: b, limit: l, attributes: a } => {
                &&& s == selector
                &&& b == base
                &&& l == limit
                &&& match attributes {
                    Some(x) => a == x,
                    None => a & 0x80 != 0,
                }
            },
            _ => false,
        },
        Effect::Table { base, limit } => post == Value::Table { base, limit },
        Effect::Initial => pre is Component && post == Value::Component { initial: true },
        Effect::Unspecified => true,
    }
}

} // verus!
