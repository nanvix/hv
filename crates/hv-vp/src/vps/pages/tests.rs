// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hypercall page that the port builds, against hv-abi's.

use hv_abi_verus::tlfs::{VMCALL, VMMCALL};

use super::*;

#[test]
fn the_hypercall_page_is_hv_abis_code_then_int3s() {
    for instruction in [VMCALL, VMMCALL] {
        let page = hypercall_page(instruction);
        let code = hv_abi_verus::tlfs::hypercall_code(instruction);
        assert_eq!(page[..HYPERCALL_CODE_SIZE], code);
        assert!(page[HYPERCALL_CODE_SIZE..].iter().all(|&b| b == INT3));
    }
}
