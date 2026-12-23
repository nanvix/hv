// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::arch::x86_64::CpuidResult;

use hvloader_core::config;

use super::super::Accel;
use super::{AMD_IBPB, IBRS_IBPB, allow, hidden_by};

/// The CPUID of a host whose vendor is `vendor`, with leaf 7's EDX `leaf7` and leaf 80000008H's EBX
/// `extended`.
fn host(vendor: &[u8; 12], leaf7: u32, extended: u32) -> impl Fn(u32) -> CpuidResult {
    let word = |at: usize| u32::from_le_bytes(vendor[at..at + 4].try_into().unwrap());
    let (ebx, edx, ecx) = (word(0), word(4), word(8));
    move |leaf| {
        let (eax, ebx, ecx, edx) = match leaf {
            0 => (0x20, ebx, ecx, edx),
            7 => (0, 0, 0, leaf7),
            0x8000_0000 => (0x8000_0021, 0, 0, 0),
            0x8000_0008 => (0, extended, 0, 0),
            _ => (0, 0, 0, 0),
        };
        CpuidResult { eax, ebx, ecx, edx }
    }
}

#[test]
fn only_a_cpu_that_hides_the_fixes_needs_the_setting() {
    let intel = |leaf7| host(b"GenuineIntel", leaf7, 0);
    let amd = |leaf7, extended| host(b"AuthenticAMD", leaf7, extended);
    assert!(hidden_by(Accel::Kvm, intel(IBRS_IBPB)).is_none());
    assert!(hidden_by(Accel::Kvm, intel(0)).is_some());
    assert!(hidden_by(Accel::Kvm, amd(0, AMD_IBPB)).is_none());
    assert!(
        hidden_by(Accel::Kvm, amd(IBRS_IBPB, 0)).is_some(),
        "hv takes no IBPB from Intel's leaf on AMD's processors"
    );
    assert!(hidden_by(Accel::Whpx, intel(IBRS_IBPB)).is_none());
    assert!(
        hidden_by(Accel::Whpx, amd(0, AMD_IBPB)).is_some(),
        "the host has them, but not WHPX's guests"
    );
    assert!(hidden_by(Accel::Tcg, amd(0, 0)).is_none());
}

#[test]
fn the_setting_goes_in_each_hv_toml_without_it() {
    let toml = "# hv's\n[hv]\nimage = '\\hv.elf'\n[root]\nkernel = '\\vmlinuz'\n";
    let set = toml.replace("[root]", "unsafe_missing_microcode = true\n[root]");
    let file = |path: &str, text: &str| (path.to_owned(), text.as_bytes().to_vec());
    let mut files = [
        file("EFI/hv/hv.toml", toml),
        file("EFI/hv/v/crash/hv.toml", &set),
        file("EFI/hv/vmlinuz", toml),
    ];
    assert!(allow(&mut files).unwrap());
    let changed = config::parse(str::from_utf8(&files[0].1).unwrap()).unwrap();
    assert!(changed.hv.unsafe_missing_microcode);
    assert_eq!(files[1].1, set.as_bytes());
    assert_eq!(files[2].1, toml.as_bytes());
    assert!(!allow(&mut files).unwrap(), "each sets it already");
}

#[test]
fn the_setting_fits_every_hv_toml_that_hvloader_takes() {
    let default = "[hv]\nimage = '\\hv.elf'\nunsafe_missing_microcode = false # the default\n";
    let header = "\u{feff}[ hv ] # hv's\nimage = '\\hv.elf'\n";
    for hv in [default, header] {
        let toml = format!("{hv}[root]\nkernel = '\\vmlinuz'\n");
        let mut set = config::parse(&toml).unwrap();
        assert!(!set.hv.unsafe_missing_microcode);
        set.hv.unsafe_missing_microcode = true;
        let mut files = [("EFI/hv/hv.toml".to_owned(), toml.into_bytes())];
        assert!(allow(&mut files).unwrap());
        assert_eq!(config::parse(str::from_utf8(&files[0].1).unwrap()), Ok(set));
    }
}
