// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::vp::WakeSet;

use super::Outcome;

#[test]
fn wake_output_keeps_the_order_of_all_eight_dwords() {
    let bytes = core::array::from_fn(|i| 0x81 ^ (i as u8).wrapping_mul(37));
    let out = Outcome {
        wake: WakeSet(bytes),
        empty_destination: false,
    };
    let mut page = [0x5a; PAGE_SIZE];
    let len = out.write_wake(&mut page);
    assert_eq!(len, bytes.len());
    assert_eq!(&page[..len], &bytes);
    assert!(page[len..].iter().all(|b| *b == 0x5a));
}
