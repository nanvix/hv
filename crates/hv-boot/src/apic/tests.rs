// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::string::ToString;

use super::{CPUID_X2APIC, NoX2apic, check_x2apic};

/// hv stops only where CPUID.01H:ECX[21] is clear, with the line that its log has always had.
#[test]
fn stops_without_an_x2apic_with_hvs_line() {
    assert_eq!(check_x2apic(CPUID_X2APIC | 1), Ok(()));
    assert_eq!(check_x2apic(!CPUID_X2APIC), Err(NoX2apic));
    assert_eq!(NoX2apic.to_string(), "the processor has no x2APIC");
}
