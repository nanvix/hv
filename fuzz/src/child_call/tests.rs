// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Input, run};

/// A call with every register's high half set, from `rcx` and `rax`'s control words.
fn call(long_mode: bool, rcx: u64, rax: u64, rdx: u64, words: u16) -> Input {
    Input {
        long_mode,
        rax,
        rbx: 0xb0b0_b0b0_0000_2000,
        rcx,
        rdx,
        rsi: 0x5151_5151_0000_0007,
        rdi: 0xd1d1_d1d1_0000_0008,
        r8: 0x8888_8888_8888_8888,
        xmm: core::array::from_fn(|k| ((k as u128 + 1) << 64) | (0x100 + k as u128)),
        words,
        page: (0..=255).collect(),
        status: 0x12,
        reps: 0xffff,
    }
}

#[test]
fn hv_vp_agrees_with_the_convention_on_fixed_inputs() {
    const FAST: u64 = 1 << 16;
    for words in [0, 2, 3, 14, 15, 512] {
        // 64-bit mode: memory input at an aligned address, near a page's end, and misaligned; and
        // fast input.
        for rdx in [0x5000, 0x5ff0, 0x5004] {
            run(call(true, 0xc0c0_c0c0_0000_0005, 0, rdx, words));
        }
        run(call(true, FAST | 5, 0, 0x5000, words));
        // The 32-bit form: memory input at EBX:ECX, and fast input.
        for (rcx, rax) in [(0x0000_3000, 1), (0x0000_3004, FAST | 1)] {
            run(call(
                false,
                0xc0c0_c0c0_0000_0000 | rcx,
                rax,
                0xdead_0000_0000_0000,
                words,
            ));
        }
    }
}
