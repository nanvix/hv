// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{WORDS, run};

#[test]
fn hv_guest_agrees_with_the_reference_model_on_fixed_inputs() {
    let pattern: Vec<u8> = (0..1024u32).map(|i| (i * 37 + 11) as u8).collect();
    let inputs: [&[u8]; 6] = [
        &[],
        &pattern[..5],
        &pattern[..8 * WORDS],
        &pattern[..8 * WORDS + 13],
        &pattern,
        &[0xff; 1024],
    ];
    for input in inputs {
        run(input);
    }
}
