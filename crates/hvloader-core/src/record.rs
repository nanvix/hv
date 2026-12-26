// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hvloader's record of the boot (`bootinfo.bin`, docs/bare-metal.md) reads, where the reading
//! itself depends on the processor, and how hvloader tells whether the memory map changed as it
//! wrote the record. hvloader runs on the firmware's exception handlers, which don't survive a
//! fault, so it reads an MSR only where the processor has it. [`vmx_msrs`], [`lock_msrs`], and
//! [`mtrr_msrs`] decide which, for hvloader, which reads through RDMSR, and for xtask, which checks
//! that a record holds exactly those readings. [`vtd_bases`] decides which registers of the
//! processor's own VT-d units it reads.

use hv_bm_format::bootinfo::Reading;
use hv_boot::locks::table::{self, MSR_BIOS_DONE};
use hv_boot::locks::units::{
    ABSENT, ELEVENTH, ENABLE, GFXVTBAR, GRAPHICS, IMAGING, IPUVTDBAR, MCHBAR, PORTS, TBTBAR,
    THUNDERBOLT, VTDPVC0BAR,
};
use hv_boot::locks::{IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK};

#[cfg(test)]
mod tests;

/// What CPUID reports of the processor, where it decides which MSRs the record reads: leaf 1's
/// EAX, ECX, and EDX, and leaf 7's ECX and EDX, subleaf 0. A leaf past leaf 0's maximum reads as
/// zeros, since a processor answers it with the maximum's values, which would read as features.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cpu {
    pub version: u32,
    pub ecx: u32,
    pub edx: u32,
    pub ecx7: u32,
    pub edx7: u32,
}

/// CPUID.01H:ECX's VMX and hypervisor-present bits, and EDX's MTRR bit; CPUID.(EAX=07H,ECX=0):ECX's
/// TME bit and EDX's IA32_ARCH_CAPABILITIES bit.
const CPUID_VMX: u32 = 1 << 5;
const CPUID_HYPERVISOR: u32 = 1 << 31;
const CPUID_MTRR: u32 = 1 << 12;
const CPUID7_TME: u32 = 1 << 13;
const CPUID7_ARCH_CAPABILITIES: u32 = 1 << 29;

/// The MSRs that hv-vmx's capability discovery reads besides the VMX capability MSRs.
const IA32_ARCH_CAPABILITIES: u32 = 0x10a;
const IA32_TME_ACTIVATE: u32 = 0x982;

/// IA32_VMX_BASIC's bit for the TRUE MSRs, IA32_VMX_PROCBASED_CTLS's for IA32_VMX_PROCBASED_CTLS2,
/// and IA32_VMX_PROCBASED_CTLS2's for EPT and VPID, either of which enumerates
/// IA32_VMX_EPT_VPID_CAP.
const BASIC_TRUE: u64 = 1 << 55;
const PROCBASED_CTLS2: u64 = 1 << 63;
const EPT_OR_VPID: u64 = (1 << 33) | (1 << 37);

/// IA32_MTRRCAP, as hv-partition's `root::mtrr` reads it: its count of variable ranges, and its
/// bits for the fixed ranges and SMRR.
pub const IA32_MTRRCAP: u32 = 0xfe;
pub const MTRRCAP_SMRR: u64 = 1 << 11;
const MTRRCAP_VCNT: u64 = 0xff;
const MTRRCAP_FIX: u64 = 1 << 8;

/// The most variable ranges that hv takes, as many as the root has (hv-partition's
/// `root::mtrr::MAX_VARIABLE`).
const MAX_VARIABLE: u64 = 16;

/// IA32_MTRR_DEF_TYPE; IA32_MTRR_PHYSBASE0, where the variable ranges' pairs start; and the fixed
/// ranges.
const IA32_MTRR_DEF_TYPE: u32 = 0x2ff;
const IA32_MTRR_PHYSBASE0: u32 = 0x200;
const FIXED: [u32; 11] = [
    0x250, 0x258, 0x259, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f,
];

/// The MTRRs besides IA32_MTRRCAP of a processor whose IA32_MTRRCAP reads `cap`, which hv reads:
/// IA32_MTRR_DEF_TYPE, the fixed ranges if `cap` reports them, and the pair of each variable range
/// that it counts. None where it counts more variable ranges than the 16 that hv takes: hv then
/// refuses to start, which IA32_MTRRCAP alone tells, and the pairs would run into the fixed ranges'
/// MSRs.
pub fn mtrrs(cap: u64) -> impl Iterator<Item = u32> {
    let vcnt = cap & MTRRCAP_VCNT;
    let taken = vcnt <= MAX_VARIABLE;
    let fixed: &[u32] = if taken && cap & MTRRCAP_FIX != 0 {
        &FIXED
    } else {
        &[]
    };
    let pairs = if taken { 2 * vcnt as u32 } else { 0 };
    (taken.then_some(IA32_MTRR_DEF_TYPE).into_iter())
        .chain(fixed.iter().copied())
        .chain(IA32_MTRR_PHYSBASE0..IA32_MTRR_PHYSBASE0 + pairs)
}

/// Whether the processor that CPUID.01H's EAX `version` describes has no SMRR at
/// IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK (1F2H and 1F3H), although IA32_MTRRCAP may report
/// SMRR: family 6's models 0FH and 17H (Core 2) have it at other addresses, and models 1CH, 26H,
/// 27H, 35H, and 36H (Atom) have none, as EDK II's SMM support lists them.
pub fn smrr_elsewhere(version: u32) -> bool {
    let family = (version >> 8) & 0xf;
    let model = ((version >> 12) & 0xf0) | ((version >> 4) & 0xf);
    family == 6 && [0x0f, 0x17, 0x1c, 0x26, 0x27, 0x35, 0x36].contains(&model)
}

/// Reads, through `read`, each MSR of the record's VMX section that the processor `cpu` has, in
/// hvloader's order, as hv-vmx's capability discovery reads them (`hv_vmx::cpu::read_raw`): where
/// CPUID or another capability MSR enumerates it. IA32_TME_ACTIVATE needs
/// CPUID.(EAX=07H,ECX=0):ECX[13], IA32_ARCH_CAPABILITIES its EDX[29], and MSRs 480H to 489H
/// CPUID.01H:ECX[5]; then the TRUE MSRs, 48DH to 490H, need IA32_VMX_BASIC[55],
/// IA32_VMX_PROCBASED_CTLS2 (48BH) needs IA32_VMX_PROCBASED_CTLS[63], and IA32_VMX_EPT_VPID_CAP
/// (48CH) bit 33 or 37 of that. hvloader reads through RDMSR; xtask, through a record's readings.
pub fn vmx_msrs<E>(cpu: &Cpu, mut read: impl FnMut(u32) -> Result<u64, E>) -> Result<(), E> {
    if cpu.ecx7 & CPUID7_TME != 0 {
        read(IA32_TME_ACTIVATE)?;
    }
    if cpu.edx7 & CPUID7_ARCH_CAPABILITIES != 0 {
        read(IA32_ARCH_CAPABILITIES)?;
    }
    if cpu.ecx & CPUID_VMX == 0 {
        return Ok(());
    }
    let mut basic = 0;
    let mut procbased = 0;
    for index in 0x480..=0x489 {
        let value = read(index)?;
        match index {
            0x480 => basic = value,
            0x482 => procbased = value,
            _ => {}
        }
    }
    if basic & BASIC_TRUE != 0 {
        for index in 0x48d..=0x490 {
            read(index)?;
        }
    }
    if procbased & PROCBASED_CTLS2 != 0 && read(0x48b)? & EPT_OR_VPID != 0 {
        read(0x48c)?;
    }
    Ok(())
}

/// Reads, through `read`, each MSR of the record's locks section that hv's lock check reads (hv's
/// `locks::check`) and that hvloader may read without a fault, in hvloader's order, on the
/// processor `cpu` with the host bridge whose IDs, its configuration doubleword at offset 0, are
/// `ids`. IA32_MTRRCAP needs CPUID.01H:EDX[12]; SMRR's MSRs need IA32_MTRRCAP[11], on the
/// processors that have them at 1F2H and 1F3H ([`smrr_elsewhere`]); and MSR_BIOS_DONE needs a host
/// bridge that hv-boot's table knows, whose families have it, outside a hypervisor
/// (CPUID.01H:ECX[31]), which may report a known host bridge without it.
pub fn lock_msrs<E>(
    cpu: &Cpu,
    ids: u32,
    mut read: impl FnMut(u32) -> Result<u64, E>,
) -> Result<(), E> {
    if cpu.edx & CPUID_MTRR != 0 {
        let cap = read(IA32_MTRRCAP)?;
        if cap & MTRRCAP_SMRR != 0 && !smrr_elsewhere(cpu.version) {
            read(IA32_SMRR_PHYSBASE)?;
            read(IA32_SMRR_PHYSMASK)?;
        }
    }
    if table::known(ids as u16, (ids >> 16) as u16) && cpu.ecx & CPUID_HYPERVISOR == 0 {
        read(MSR_BIOS_DONE)?;
    }
    Ok(())
}

/// Reads, through `read`, the MTRRs of the record's MTRRs section, in hvloader's order, where
/// CPUID.01H:EDX[12] reports them on the processor `cpu`: IA32_MTRRCAP, then the MTRRs that it
/// reports ([`mtrrs`]).
pub fn mtrr_msrs<E>(cpu: &Cpu, mut read: impl FnMut(u32) -> Result<u64, E>) -> Result<(), E> {
    if cpu.edx & CPUID_MTRR != 0 {
        let cap = read(IA32_MTRRCAP)?;
        for index in mtrrs(cap) {
            read(index)?;
        }
    }
    Ok(())
}

/// The graphics' own copy of the base of its unit's registers, "Graphics VTD Base Address", in its
/// configuration space, its upper half in the next doubleword (631122, pages 353 and 354; 655259,
/// 451 and 452; 710723, 408 and 409; 743846, 468 and 469).
const GRAPHICS_BASE: u8 = 0xc8;

/// Where Intel's own firmware code has the base of the imaging unit's, in MCHBAR's window: "HW UNIT2
/// for IPU" (Slim Bootloader's `VtdRegs.h`, which `hv_boot::locks::units` cites).
const IMAGING_BASE: u32 = 0x7880;

/// Reads, through `read`, by its space and index, each register of the record's section on the
/// processor's own VT-d units, in hvloader's order: none unless hv-boot's table knows the host
/// bridge, whose configuration doublewords `bridge` gives by their offsets, and its MCHBAR's window
/// is on. These are all that hv may read of them, whatever the DMAR lists
/// (`hv_boot::locks::units::check`), and two more that should agree with them: [`GRAPHICS_BASE`]
/// with GFXVTBAR, and [`IMAGING_BASE`] with IPUVTDBAR.
pub fn vtd_bases<E>(
    bridge: impl Fn(u8) -> u32,
    mut read: impl FnMut(u32, u32) -> Result<u64, E>,
) -> Result<(), E> {
    let ids = bridge(0);
    let on = u64::from(bridge(MCHBAR)) & ENABLE != 0;
    if !table::known(ids as u16, (ids >> 16) as u16) || !on {
        return Ok(());
    }
    let window = |offset: u64| offset as u32;
    read(Reading::MCHBAR, window(VTDPVC0BAR))?;
    read(Reading::MCHBAR, window(GFXVTBAR))?;
    if read(Reading::CONFIG, Reading::config(GRAPHICS, 0))? as u16 != ABSENT {
        read(Reading::CONFIG, Reading::config(GRAPHICS, GRAPHICS_BASE))?;
        read(
            Reading::CONFIG,
            Reading::config(GRAPHICS, GRAPHICS_BASE + 4),
        )?;
    }
    if read(Reading::CONFIG, Reading::config(IMAGING, 0))? as u16 != ABSENT {
        read(Reading::CONFIG, Reading::config(IMAGING, IPUVTDBAR))?;
        read(Reading::CONFIG, Reading::config(IMAGING, IPUVTDBAR + 4))?;
        read(Reading::MCHBAR, IMAGING_BASE)?;
    }
    if ids >> 24 == ELEVENTH {
        for port in 0..PORTS {
            read(Reading::CONFIG, Reading::config(THUNDERBOLT + port, 0))?;
            read(Reading::MCHBAR, window(TBTBAR) + 8 * u32::from(port))?;
        }
    }
    Ok(())
}

/// A digest of `bytes`, 64-bit FNV-1a, by which hvloader tells whether the memory map changed as it
/// wrote the record, whatever the map's key did.
pub fn digest(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}
