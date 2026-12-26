// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_bm_format::bootinfo::Reading;
use hv_boot::locks::table;

use super::{Cpu, digest, lock_msrs, mtrr_msrs, mtrrs, smrr_elsewhere, vmx_msrs, vtd_bases};

#[test]
fn lists_the_mtrrs_that_ia32_mtrrcap_reports() {
    // QEMU's 508H: the fixed ranges, write-combining, and 8 variable ranges.
    let all: Vec<u32> = mtrrs(0x508).collect();
    assert_eq!(all.len(), 1 + 11 + 16);
    assert_eq!(all[..2], [0x2ff, 0x250]);
    assert_eq!(all[11..13], [0x26f, 0x200]);
    assert_eq!(all.last(), Some(&0x20f));
    // Without the fixed ranges' bit, the pairs follow IA32_MTRR_DEF_TYPE.
    assert!(mtrrs(0x2).eq([0x2ff, 0x200, 0x201, 0x202, 0x203]));
    // hv takes 16 variable ranges; past them, it refuses to start, and 41's pairs would reach 250H.
    assert_eq!(mtrrs(0x510).count(), 1 + 11 + 32);
    assert_eq!(mtrrs(0x529).count(), 0);
}

#[test]
fn finds_the_processors_whose_smrr_isnt_at_the_ia32_msrs() {
    // Core 2: Merom (06_0FH) and Penryn (06_17H, its model's high nibble in extended model).
    assert!(smrr_elsewhere(0x0000_06f2));
    assert!(smrr_elsewhere(0x0001_0676));
    // Atom: Diamondville (06_1CH) and Lincroft (06_26H).
    assert!(smrr_elsewhere(0x0001_06c2));
    assert!(smrr_elsewhere(0x0002_0661));
    // Alder Lake (06_9AH) and Nehalem (06_1AH), whose SMRR is IA32's.
    assert!(!smrr_elsewhere(0x0009_06a4));
    assert!(!smrr_elsewhere(0x0001_06a5));
    // Zen 2, family 17H: its base family is 0FH, not 6, whatever its model.
    assert!(!smrr_elsewhere(0x0083_0f10));
}

#[test]
fn digests_bytes_as_fnv_1a() {
    // FNV-1a's 64-bit test vectors.
    assert_eq!(digest(b""), 0xcbf2_9ce4_8422_2325);
    assert_eq!(digest(b"a"), 0xaf63_dc4c_8601_ec8c);
    assert_eq!(digest(b"foobar"), 0x8594_4171_f739_67e8);
}

/// The MSRs that `plan` reads, in its order, where each reads as `values` says, or 0.
fn reads(
    plan: impl FnOnce(&mut dyn FnMut(u32) -> Result<u64, ()>) -> Result<(), ()>,
    values: &[(u32, u64)],
) -> Vec<u32> {
    let mut read = Vec::new();
    plan(&mut |index| {
        read.push(index);
        Ok((values.iter().find(|&&(i, _)| i == index)).map_or(0, |&(_, value)| value))
    })
    .unwrap();
    read
}

#[test]
fn reads_the_vmx_msrs_that_the_processor_enumerates() {
    let vmx = |cpu: Cpu, values: &[(u32, u64)]| reads(|read| vmx_msrs(&cpu, read), values);
    assert!(vmx(Cpu::default(), &[]).is_empty());
    // CPUID.(EAX=07H,ECX=0)'s TME and IA32_ARCH_CAPABILITIES bits, without VMX.
    let cpu = Cpu {
        ecx7: 1 << 13,
        edx7: 1 << 29,
        ..Cpu::default()
    };
    assert_eq!(vmx(cpu, &[]), [0x982, 0x10a]);
    // VMX, without the TRUE MSRs or the secondary controls.
    let cpu = Cpu {
        ecx: 1 << 5,
        ..Cpu::default()
    };
    assert_eq!(vmx(cpu, &[]), (0x480..=0x489).collect::<Vec<u32>>());
    // IA32_VMX_BASIC[55], IA32_VMX_PROCBASED_CTLS[63], and IA32_VMX_PROCBASED_CTLS2's EPT.
    let all = vmx(cpu, &[(0x480, 1 << 55), (0x482, 1 << 63), (0x48b, 1 << 33)]);
    assert_eq!(all[10..], [0x48d, 0x48e, 0x48f, 0x490, 0x48b, 0x48c]);
    // Without EPT or VPID, no IA32_VMX_EPT_VPID_CAP.
    assert_eq!(vmx(cpu, &[(0x482, 1 << 63)]).last(), Some(&0x48b));
}

#[test]
fn reads_the_lock_msrs_that_hvloader_may() {
    let locks = |cpu: Cpu, ids: u32, values: &[(u32, u64)]| {
        reads(|read| lock_msrs(&cpu, ids, read), values)
    };
    let known = (u32::from(table::HOST_BRIDGES[0]) << 16) | u32::from(table::INTEL);
    assert!(locks(Cpu::default(), 0, &[]).is_empty());
    // MTRRs and SMRR: IA32_MTRRCAP, then SMRR's pair, but not on Penryn, whose SMRR is elsewhere.
    let mtrr = Cpu {
        edx: 1 << 12,
        ..Cpu::default()
    };
    assert_eq!(locks(mtrr, 0, &[(0xfe, 1 << 11)]), [0xfe, 0x1f2, 0x1f3]);
    let penryn = Cpu {
        version: 0x0001_0676,
        ..mtrr
    };
    assert_eq!(locks(penryn, 0, &[(0xfe, 1 << 11)]), [0xfe]);
    // MSR_BIOS_DONE on a host bridge that hv-boot's table knows, but not under a hypervisor.
    assert_eq!(locks(Cpu::default(), known, &[]), [0x151]);
    let guest = Cpu {
        ecx: 1 << 31,
        ..Cpu::default()
    };
    assert!(locks(guest, known, &[]).is_empty());
}

#[test]
fn reads_the_registers_that_place_the_processors_own_vtd_units() {
    const CONFIG: u32 = Reading::CONFIG;
    const MCHBAR: u32 = Reading::MCHBAR;
    // The registers read on the host bridge `ids`, where only the functions `there` are.
    let bases = |ids: u32, mchbar: u32, there: &[u32]| {
        let mut read = Vec::new();
        let bridge = |offset| match offset {
            0 => ids,
            0x48 => mchbar,
            _ => panic!("read {offset:#x}"),
        };
        vtd_bases(bridge, |space, index| {
            read.push((space, index));
            let absent = space == CONFIG && !there.contains(&(index >> 8));
            Ok::<_, ()>(if absent { 0xffff_ffff } else { 0 })
        })
        .unwrap();
        read
    };
    let units = [(MCHBAR, 0x5410), (MCHBAR, 0x5400)];
    let (graphics, imaging) = ((CONFIG, 0x1000), (CONFIG, 0x2800));
    // The 12th generation's H line, with neither device, and with both.
    let bare = [&units[..], &[graphics, imaging]].concat();
    assert_eq!(bases(0x4641_8086, 0xfedc_0001, &[]), bare);
    let both = [
        &units[..],
        &[graphics, (CONFIG, 0x10c8), (CONFIG, 0x10cc)],
        &[imaging, (CONFIG, 0x28f0), (CONFIG, 0x28f4)],
        &[(MCHBAR, 0x7880)],
    ];
    assert_eq!(
        bases(0x4641_8086, 0xfedc_0001, &[0x10, 0x28]),
        both.concat()
    );
    // The 11th's Thunderbolt ports, whichever are there.
    let ports = [
        [(CONFIG, 0x3800), (MCHBAR, 0x7888)],
        [(CONFIG, 0x3900), (MCHBAR, 0x7890)],
        [(CONFIG, 0x3a00), (MCHBAR, 0x7898)],
        [(CONFIG, 0x3b00), (MCHBAR, 0x78a0)],
    ];
    let eleventh = [bare, ports.concat()].concat();
    assert_eq!(bases(0x9a14_8086, 0xfedc_0001, &[]), eleventh);
    // None on another host bridge, or where MCHBAR's window is off.
    assert!(bases(0x29c0_8086, 0xfedc_0001, &[]).is_empty());
    assert!(bases(0x9a14_8086, 0xfedc_0000, &[]).is_empty());
}

#[test]
fn reads_the_mtrrs_that_cpuid_and_ia32_mtrrcap_report() {
    assert!(reads(|read| mtrr_msrs(&Cpu::default(), read), &[]).is_empty());
    let mtrr = Cpu {
        edx: 1 << 12,
        ..Cpu::default()
    };
    let read = reads(|read| mtrr_msrs(&mtrr, read), &[(0xfe, 0x2)]);
    assert_eq!(read, [0xfe, 0x2ff, 0x200, 0x201, 0x202, 0x203]);
}
