// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn the_vmmcall_page_makes_the_hypercall_from_each_entry_that_the_tlfs_names() {
    let code = hypercall_code(VMMCALL);
    // The hypercall, then the 32-bit and 64-bit VTL calls and returns, at the VSM code page
    // offsets that OpenVMM's emulator reports. Each entry ends where the next begins, with the
    // instruction and RET.
    let entries = [0x0, 0x4, 0xf, 0x1b, 0x26, HYPERCALL_CODE_SIZE];
    for pair in entries.windows(2) {
        let end = pair[1];
        assert_eq!(
            code[end - 4..end],
            [0x0f, 0x01, 0xd9, 0xc3],
            "entry {:#x}",
            pair[0]
        );
    }
    // The VTL calls put call code 11h where the control word was, and the returns 12h.
    assert_eq!(
        [code[0x7], code[0x13], code[0x1e], code[0x2a]],
        [0x11, 0x11, 0x12, 0x12]
    );
}
