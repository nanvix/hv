// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The values that each of a VP's registers may hold on its own, for the VP's CPUID table
//! (`abi::register_value_valid`): the value fits the register's format, sets no reserved bit, and
//! uses only features that the table reports. The set calls check each value this way; the checks
//! that tie registers together, as VM entry's do (CS and EFER.LMA, CR0.PG and CR4.PAE, RIP's width,
//! an exception's error code and CR0.PE), wait for DispatchVp (`hypercall::vp::state_valid`), so a
//! VMM can restore a VP's registers in any order.
//!
//! The rules are those of the instructions that write each register (Intel SDM Vol. 2 and 4) and
//! VM entry's checks on one register (Vol. 3C, 27.2.1.3 and 27.3.1), as KVM applies them to its
//! VMM's writes, but for STAR's bits 31:0, which only Intel's processors reserve
//! (`abi::star_low_reserved`). A feature counts when the table's result for its leaf and subleaf
//! sets its bit (`xsave::table_result`; an entry without a subleaf answers subleaf 0). A new VP's
//! empty table reports none, so a VMM sets CPUID before the registers that need a feature. The
//! table's address widths, CPUID.80000008H:EAX, bound addresses; SetVpCpuid keeps them at most the
//! CPU's (`hypercall::vp::cpuid_allowed`), so an address that the VP's CPUID allows is one that the
//! CPU takes.
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_abi_verus::policy::{hypercall_msr, reference_tsc_msr};
use hv_abi_verus::register::pending_interruption as pending;
use hv_abi_verus::register::register_name as name;

use super::decode::vp::in_names;
use super::xsave::{self, table_result};
use super::{U64_RANGE, field, held, reg};
use crate::prim::*;
use crate::state::CpuidKey;

pub mod proofs;

verus! {

/// A VP's CPUID table.
pub type Table = Map<CpuidKey, (nat, nat, nat, nat)>;

/// The values of a 32-bit field: below 2^32.
pub spec const U32_RANGE: nat = 0x1_0000_0000;

/// The values of a 128-bit register: below 2^128.
pub spec const U128_RANGE: nat = U64_RANGE * U64_RANGE;

/// EAX, as `reports` names a CPUID result's registers.
pub spec const EAX: nat = 0;

/// EBX, as `reports` names a CPUID result's registers.
pub spec const EBX: nat = 1;

/// ECX, as `reports` names a CPUID result's registers.
pub spec const ECX: nat = 2;

/// EDX, as `reports` names a CPUID result's registers.
pub spec const EDX: nat = 3;

/// Register `r` (`EAX` to `EDX`) of table `t`'s result for `leaf` and `subleaf`.
pub open spec fn word(t: Table, leaf: nat, subleaf: nat, r: nat) -> nat {
    let result = table_result(t, leaf, subleaf);
    if r == EAX {
        result.0
    } else if r == EBX {
        result.1
    } else if r == ECX {
        result.2
    } else {
        result.3
    }
}

/// Table `t` reports the feature in bit `bit` of register `r` of its result for `leaf` and
/// `subleaf`.
pub open spec fn reports(t: Table, leaf: nat, subleaf: nat, r: nat, bit: nat) -> bool {
    field(word(t, leaf, subleaf, r), bit, 2) == 1
}

/// `bits` if `on`, and none otherwise.
pub open spec fn gate(on: bool, bits: u64) -> u64 {
    if on {
        bits
    } else {
        0
    }
}

/// The VP's linear-address width: CPUID.80000008H:EAX[15:8], or 48 if its table gives none.
pub open spec fn linear_width(t: Table) -> nat {
    let width = field(word(t, 0x8000_0008, 0, EAX), 8, 0x100);
    if width == 0 {
        48
    } else {
        width
    }
}

/// The VP's physical-address width, MAXPHYADDR: CPUID.80000008H:EAX[7:0], or 36 if its table
/// gives none.
pub open spec fn physical_width(t: Table) -> nat {
    let width = field(word(t, 0x8000_0008, 0, EAX), 0, 0x100);
    if width == 0 {
        36
    } else {
        width
    }
}

/// `value` fits in 64 bits.
pub open spec fn fits64(value: int) -> bool {
    0 <= value < U64_RANGE
}

/// `value` fits in 64 bits and clears the bits of `mask`.
pub open spec fn clear(value: int, mask: u64) -> bool {
    fits64(value) && value as u64 & mask == 0
}

/// `value` is a 64-bit address that is canonical for linear-address width `width`: its bits 63
/// down to `width - 1` are all equal. It fits in 64 bits whatever width a VMM's table claims.
pub open spec fn canonical(value: int, width: nat) -> bool {
    let half = pow2((width - 1) as nat);
    fits64(value) && (value < half || U64_RANGE - half <= value)
}

/// RFLAGS: bit 1 set, and the reserved bits 63:22, 15, 5, and 3 clear.
pub open spec fn rflags_valid(value: int) -> bool {
    clear(value, 0xffff_ffff_ffc0_8028) && value as u64 & 2 != 0
}

/// CR0: only PE, MP, EM, TS, ET, NE, WP, AM, NW, CD, and PG, with PE if PG and CD if NW, as MOV
/// to CR0 requires. NE may be clear: VMX operation fixes it, so hv holds it in the CR0 that the VP
/// runs with, and the VP sees its own value.
pub open spec fn cr0_valid(value: int) -> bool {
    let v = value as u64;
    &&& clear(value, !0xe005_003fu64)
    &&& v & 0x8000_0000 != 0 ==> v & 1 != 0
    &&& v & 0x2000_0000 != 0 ==> v & 0x4000_0000 != 0
}

/// CR3: below 2^MAXPHYADDR, but for bits 62:61, LAM's for user pointers, which it may set if the
/// table reports LAM (CPUID.(07H,1):EAX[26]).
pub open spec fn cr3_valid(t: Table, value: int) -> bool {
    let lam = gate(reports(t, 7, 1, EAX, 26), 0x6000_0000_0000_0000);
    fits64(value) && ((value as u64 & !lam) as int) < pow2(physical_width(t))
}

/// The CR4 bits that a VP with CPUID table `t` may set: VME to OSXMMEXCPT (bits 10:0), which every
/// 64-bit CPU has, and each of the others here if the table reports its feature: UMIP
/// (CPUID.(07H,0):ECX[2]), LA57 (ECX[16]), FSGSBASE (EBX[0]), PCIDE with PCID (CPUID.01H:ECX[17]),
/// OSXSAVE with XSAVE (ECX[26]), SMEP (CPUID.(07H,0):EBX[7]), SMAP (EBX[20]), PKE with PKU (ECX[3]),
/// LASS (CPUID.(07H,1):EAX[6]), and LAM_SUP with LAM (EAX[26]). VMXE, SMXE, KL, CET, PKS, UINTR,
/// FRED, and the reserved bits stay clear: v0 offers a child none of those features.
pub open spec fn cr4_allowed(t: Table) -> u64 {
    let umip = gate(reports(t, 7, 0, ECX, 2), 0x800);
    let la57 = gate(reports(t, 7, 0, ECX, 16), 0x1000);
    let fsgsbase = gate(reports(t, 7, 0, EBX, 0), 0x1_0000);
    let pcide = gate(reports(t, 1, 0, ECX, 17), 0x2_0000);
    let osxsave = gate(reports(t, 1, 0, ECX, 26), 0x4_0000);
    let smep = gate(reports(t, 7, 0, EBX, 7), 0x10_0000);
    let smap = gate(reports(t, 7, 0, EBX, 20), 0x20_0000);
    let pke = gate(reports(t, 7, 0, ECX, 3), 0x40_0000);
    let lass = gate(reports(t, 7, 1, EAX, 6), 0x800_0000);
    let lam_sup = gate(reports(t, 7, 1, EAX, 26), 0x1000_0000);
    0x7ff | umip | la57 | fsgsbase | pcide | osxsave | smep | smap | pke | lass | lam_sup
}

/// XCR0: x87, and only components that the table enables (`xsave::features`), with SSE under AVX,
/// and AVX-512's three components together and over AVX, as XSETBV requires. XSETBV's other pair
/// rules, MPX's two components and AMX's, don't arise: `xsave::CHILD_XSTATE` holds none of them.
pub open spec fn xcr0_valid(t: Table, value: int) -> bool {
    let v = value as u64;
    &&& clear(value, !xsave::features(t))
    &&& v & 1 != 0
    &&& v & 4 != 0 ==> v & 2 != 0
    &&& v & 0xe0 == 0 || v & 0xe0 == 0xe0 && v & 4 != 0
}

/// Segment register value `value` (hv-abi's `SegmentRegister`) is one that hv can load: not
/// present, which makes the segment unusable whatever its other fields (docs/abi.md), or present
/// with its reserved attribute bits (11:8) clear, a limit that its granularity can express (G set
/// if any of the limit's bits 31:20 is, and clear if any of its bits 11:0 isn't), and a base that
/// VM entry takes: canonical for the linear-address width if `wide` (FS, GS, LDTR, and TR), and
/// below 2^32 otherwise (ES, CS, SS, and DS). VM entry's other segment checks, such as a present CS
/// and the type and DPL rules, wait for `hypercall::vp::state_valid`.
pub open spec fn segment_valid(t: Table, value: int, wide: bool) -> bool {
    let base = value % U64_RANGE as int;
    let limit = (value / U64_RANGE as int) % U32_RANGE as int;
    let attributes = value / 0x1_0000_0000_0000_0000_0000_0000_0000;
    let granular = attributes / 0x8000 == 1;
    &&& 0 <= value < U128_RANGE
    &&& (attributes / 0x80) % 2 == 1 ==> {
        &&& (attributes / 0x100) % 0x10 == 0
        &&& limit % 0x1000 != 0xfff ==> !granular
        &&& limit / 0x10_0000 != 0 ==> granular
        &&& if wide {
            canonical(base, linear_width(t))
        } else {
            base < U32_RANGE
        }
    }
}

/// GDTR or IDTR value `value` (hv-abi's `TableRegister`): its padding (bits 47:0) zero, and its
/// base canonical.
pub open spec fn table_valid(t: Table, value: int) -> bool {
    &&& 0 <= value < U128_RANGE
    &&& value % 0x1_0000_0000_0000 == 0
    &&& canonical(value / U64_RANGE as int, linear_width(t))
}

/// The EFER bits that a VP with CPUID table `t` may set: SCE with SYSCALL
/// (CPUID.80000001H:EDX[11]), LME and LMA with Intel 64 (EDX[29]), and NXE with NX (EDX[20]).
pub open spec fn efer_allowed(t: Table) -> u64 {
    let sce = gate(reports(t, 0x8000_0001, 0, EDX, 11), 0x1);
    let lme_lma = gate(reports(t, 0x8000_0001, 0, EDX, 29), 0x500);
    let nxe = gate(reports(t, 0x8000_0001, 0, EDX, 20), 0x800);
    sce | lme_lma | nxe
}

/// The `n` low bytes of `value` are memory types: UC (0), WC (1), WT (4), WP (5), or WB (6), or,
/// if `pat`, UC- (7), which only the PAT encodes.
pub open spec fn memory_types(value: int, n: nat, pat: bool) -> bool
    decreases n,
{
    if n == 0 {
        true
    } else {
        let byte = value % 0x100;
        &&& byte == 0 || byte == 1 || 4 <= byte <= 6 || pat && byte == 7
        &&& memory_types(value / 0x100, (n - 1) as nat, pat)
    }
}

/// MTRR register `id`'s value: zero, unless the table reports MTRRs (CPUID.01H:EDX[12]); then the
/// default type's has only a type (bits 7:0) and the FE and E flags (bits 11:10), a variable
/// range's base has a type and its bits 11:8 clear, its mask has its bits 10:0 clear, both are
/// below 2^MAXPHYADDR, and each fixed range's holds eight types.
pub open spec fn mtrr_valid(t: Table, id: RegId, value: int) -> bool {
    if !reports(t, 1, 0, EDX, 12) {
        value == 0
    } else if id == reg(name::MTRR_DEF_TYPE) {
        clear(value, !0xcffu64) && memory_types(value, 1, false)
    } else if in_names(id, name::MTRR_PHYS_BASE0, 7) {
        clear(value, 0xf00) && memory_types(value, 1, false) && value < pow2(physical_width(t))
    } else if in_names(id, name::MTRR_PHYS_MASK0, 7) {
        clear(value, 0x7ff) && value < pow2(physical_width(t))
    } else {
        fits64(value) && memory_types(value, 8, false)
    }
}

/// IA32_TSC_AUX: 32 bits, which only RDTSCP (CPUID.80000001H:EDX[27]) and RDPID
/// (CPUID.(07H,0):ECX[22]) read, so it's zero unless the table reports one of them.
pub open spec fn tsc_aux_valid(t: Table, value: int) -> bool {
    &&& 0 <= value < U32_RANGE
    &&& value != 0 ==> reports(t, 0x8000_0001, 0, EDX, 27) || reports(t, 7, 0, ECX, 22)
}

/// Exception `vector` pushes an error code: #DF, #TS, #NP, #SS, #GP, #PF, or #AC.
pub open spec fn error_code_vector(vector: int) -> bool {
    vector == 8 || 10 <= vector <= 14 || vector == 17
}

/// Pending-interruption value `value` (hv-abi's `PendingInterruption`) is one that VM entry can
/// inject: zero if nothing is pending; otherwise with bits 15:9 clear (no nested event, which hv
/// never reports), a TLFS type but 1 and 7, an 8-bit vector that fits its type (16 or above for an
/// external interrupt, as `AssertInterrupt` and the run page's injection take, 2 for an NMI, below
/// 32 but not 2 for an exception, 1 for a privileged software exception, and 3 or 4 for a software
/// exception), an error code only for an exception that pushes one, below 2^16 as VM entry
/// requires, and an instruction length from 1 to 15 for the software types and 0 for the others.
pub open spec fn interruption_valid(value: int) -> bool {
    let kind = (value / 2) % 8;
    let deliver = (value / 0x10) % 2 == 1;
    let length = (value / 0x20) % 0x10;
    let vector = (value / 0x1_0000) % 0x1_0000;
    let error = value / U32_RANGE as int;
    &&& fits64(value)
    &&& if value % 2 == 0 {
        value == 0
    } else {
        &&& (value / 0x200) % 0x80 == 0
        &&& kind != 1 && kind != 7
        &&& vector < 0x100
        &&& kind == pending::EXTERNAL_INTERRUPT as int ==> vector >= 16
        &&& kind == pending::NMI as int ==> vector == 2
        &&& kind == pending::EXCEPTION as int ==> vector < 32 && vector != 2
        &&& kind == pending::PRIVILEGED_SOFTWARE_EXCEPTION as int ==> vector == 1
        &&& kind == pending::SOFTWARE_EXCEPTION as int ==> vector == 3 || vector == 4
        &&& deliver ==> kind == pending::EXCEPTION as int && error_code_vector(vector)
        &&& error < 0x1_0000
        &&& !deliver ==> error == 0
        &&& if kind >= pending::SOFTWARE_INTERRUPT as int {
            1 <= length
        } else {
            length == 0
        }
    }
}

/// Pending-interruption value `value` is an external interrupt, pending, from vector 16: what a
/// stage B VP's PIC origin (hv-abi's `PENDING_INTERRUPTION_ORIGIN`) can mark as the PIC's, as the
/// VP's run takes the PIC's vector (docs/architecture/vlapic.md, "Running a stage B VP"). It's
/// opaque, so that the views that read it don't bring its arithmetic into every proof that unfolds
/// them.
#[verifier::opaque]
pub open spec fn pending_external(value: int) -> bool {
    &&& value % 2 == 1
    &&& (value / 2) % 8 == pending::EXTERNAL_INTERRUPT as int
    &&& (value / 0x1_0000) % 0x1_0000 >= 16
}

/// Pending-event value `value` (hv-abi's `PendingException`) is an exception that hv can deliver:
/// zero if nothing is pending; otherwise with event type 0 (an exception) and the reserved bits
/// 7:4 and 15:9 clear, a vector below 32 but not 2, an error code only for an exception that
/// pushes one, below 2^16 as VM entry requires, and a parameter only for #DB (its DR6 bits) and
/// #PF (its CR2).
pub open spec fn exception_valid(value: int) -> bool {
    let deliver = (value / 0x100) % 2 == 1;
    let vector = (value / 0x1_0000) % 0x1_0000;
    let error = (value / U32_RANGE as int) % U32_RANGE as int;
    let parameter = value / U64_RANGE as int;
    &&& 0 <= value < U128_RANGE
    &&& if value % 2 == 0 {
        value == 0
    } else {
        &&& (value / 2) % 0x80 == 0
        &&& (value / 0x200) % 0x80 == 0
        &&& vector < 32 && vector != 2
        &&& deliver ==> error_code_vector(vector)
        &&& error < 0x1_0000
        &&& !deliver ==> error == 0
        &&& vector != 1 && vector != 14 ==> parameter == 0
    }
}

/// Whether register `id` may hold `value` on its own, for a VP with CPUID table `t`
/// (`abi::register_value_valid`). Each of v0's registers (`decode::vp::known_register`) has its
/// rule, and so do the partition's synthetic MSRs' (`hypercall::vp::page_registers`): any 64-bit
/// value, but the hypercall MSR's and the reference TSC MSR's reserved bits; the pending
/// interruption's PIC origin, hv's own register, 0 or 1; the events that hv holds, hv's own two
/// registers, any 128 bits but the reserved ones (`held::valid`); `xsave::XSAVE_REST`, whose area
/// SET_VP_STATE checks (`xsave::area_valid`), any value; and other names none.
pub open spec fn valid(t: Table, id: RegId, value: int) -> bool {
    if in_names(id, name::RAX, 0x10) || id == reg(name::CR2) || in_names(id, name::DR0, 3) || id
        == reg(name::TSC) {
        fits64(value)
    } else if id == reg(name::STAR) {
        if super::star_low_reserved() {
            clear(value, 0xffff_ffff)
        } else {
            fits64(value)
        }
    } else if id == reg(name::RFLAGS) {
        rflags_valid(value)
    } else if in_names(id, name::XMM0, 15) {
        0 <= value < U128_RANGE
    } else if id == reg(name::CR0) {
        cr0_valid(value)
    } else if id == reg(name::CR3) {
        cr3_valid(t, value)
    } else if id == reg(name::CR4) {
        clear(value, !cr4_allowed(t))
    } else if id == reg(name::CR8) {
        0 <= value < 0x10
    } else if id == reg(name::XFEM) {
        xcr0_valid(t, value)
    } else if id == reg(name::DR6) || id == reg(name::DR7) || id == reg(name::SYSENTER_CS) || id
        == reg(name::SFMASK) {
        0 <= value < U32_RANGE
    } else if in_names(id, name::ES, 3) {
        segment_valid(t, value, false)
    } else if in_names(id, name::FS, 3) {
        segment_valid(t, value, true)
    } else if id == reg(name::IDTR) || id == reg(name::GDTR) {
        table_valid(t, value)
    } else if id == reg(name::EFER) {
        clear(value, !efer_allowed(t))
    } else if id == reg(name::PAT) {
        fits64(value) && memory_types(value, 8, true)
    } else if id == reg(name::KERNEL_GS_BASE) || id == reg(name::SYSENTER_EIP) || id == reg(
        name::SYSENTER_ESP,
    ) || id == reg(name::LSTAR) || id == reg(name::CSTAR) {
        canonical(value, linear_width(t))
    } else if id == reg(name::MTRR_DEF_TYPE) || in_names(id, name::MTRR_PHYS_BASE0, 7) || in_names(
        id,
        name::MTRR_PHYS_MASK0,
        7,
    ) || in_names(id, name::MTRR_FIX64K_00000, 10) {
        mtrr_valid(t, id, value)
    } else if id == reg(name::TSC_AUX) {
        tsc_aux_valid(t, value)
    } else if id == reg(name::INTERRUPT_STATE) {
        0 <= value < 4
    } else if id == reg(name::PENDING_INTERRUPTION) {
        interruption_valid(value)
    } else if id == reg(name::PENDING_EVENT0) {
        exception_valid(value)
    } else if id == reg(name::PENDING_DEBUG_EXCEPTION) {
        0 <= value < 0x20
    } else if id == reg(name::INTERNAL_ACTIVITY_STATE) || id == reg(name::PENDING_EVENT1) || id
        == reg(name::XSS) || id == reg(name::S_CET) || id == reg(name::SSP) || id == reg(
        name::INTERRUPT_SSP_TABLE_ADDR,
    ) || id == reg(name::TSC_DEADLINE) {
        value == 0
    } else if id == reg(name::HYPERCALL) {
        clear(value, hypercall_msr::RESERVED)
    } else if id == reg(name::GUEST_OS_ID) {
        fits64(value)
    } else if id == reg(name::REFERENCE_TSC) {
        clear(value, reference_tsc_msr::RESERVED)
    } else if id == reg(name::PENDING_INTERRUPTION_ORIGIN) {
        0 <= value < 2
    } else if id == reg(name::HELD_EVENTS0) || id == reg(name::HELD_EVENTS1) {
        held::valid(id, value)
    } else {
        id == xsave::XSAVE_REST && 0 <= value
    }
}

} // verus!
