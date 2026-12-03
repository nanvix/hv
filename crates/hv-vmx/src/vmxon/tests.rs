// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::{Raw, discover};
use crate::fixtures::NESTED;

#[test]
fn feature_control_is_locked_with_vmx_outside_smx() {
    assert_eq!(feature_control(0x5), Ok(FeatureControl::Ready));
    assert_eq!(feature_control(0x7), Ok(FeatureControl::Ready));
    assert_eq!(feature_control(0x0), Ok(FeatureControl::Lock(0x5)));
    assert_eq!(
        feature_control(0x4_0000),
        Ok(FeatureControl::Lock(0x4_0005))
    );
    assert_eq!(feature_control(0x1), Err(Blocked::FeatureControl));
    assert_eq!(feature_control(0xff03), Err(Blocked::FeatureControl));
}

#[test]
fn vmx_operation_sets_ne_and_vmxe() {
    let caps = discover(&NESTED).unwrap();
    assert_eq!(
        control_registers(&caps, 0x8005_0013, 0x0030_06b0),
        Ok((0x8005_0033, 0x0030_26b0))
    );
    assert_eq!(
        control_registers(&caps, 0x8005_0033, 0x0030_26b0),
        Ok((0x8005_0033, 0x0030_26b0))
    );
}

#[test]
fn vmx_operation_refuses_other_fixed_bits() {
    let caps = discover(&NESTED).unwrap();
    let refused = Err(Blocked::ControlRegisters);
    assert_eq!(control_registers(&caps, 0x0005_0033, 0x0030_06b0), refused);
    assert_eq!(control_registers(&caps, 0x8005_0033, 0x0030_16b0), refused);
    assert_eq!(control_registers(&caps, 0x8005_0033, 0x0040_06b0), refused);
    // Unlike the VM-entry checks, VMXON's don't ignore CR0.CD (bit 30): where IA32_VMX_CR0_FIXED1
    // forbids it, a CR0 that sets it is refused.
    assert!(control_registers(&caps, 0xc005_0033, 0x0030_06b0).is_ok());
    let no_cd = discover(&Raw {
        cr0_fixed1: 0xbfff_ffff,
        ..NESTED
    })
    .unwrap();
    assert_eq!(control_registers(&no_cd, 0xc005_0033, 0x0030_06b0), refused);
}
