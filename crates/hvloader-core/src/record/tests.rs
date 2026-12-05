// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::smrr_elsewhere;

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
