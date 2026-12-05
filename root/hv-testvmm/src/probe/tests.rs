// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{READ, WRITE, is_probe};

#[test]
fn takes_a_probe_from_memory_whatever_bytes_hv_reports() {
    let at_rip = Some(&READ[..]);
    // hv's DispatchVp reports no bytes today.
    assert!(is_probe(&READ, at_rip, &[]));
    // Some of them, as after a fetch that failed partway.
    assert!(is_probe(&READ, at_rip, &READ[..2]));
    // All of them, with the bytes of the next instruction.
    assert!(is_probe(&READ, at_rip, &[0x48, 0x8b, 0x07, 0x90, 0xf4]));
}

#[test]
fn refuses_another_instruction_in_memory_or_in_hvs_bytes() {
    // The write probe where the read should be.
    assert!(!is_probe(&READ, Some(&WRITE[..]), &[]));
    // An address outside the payload's memory.
    assert!(!is_probe(&READ, None, &READ));
    // hv's bytes disagree with the memory's.
    assert!(!is_probe(&READ, Some(&READ[..]), &WRITE[..2]));
}
