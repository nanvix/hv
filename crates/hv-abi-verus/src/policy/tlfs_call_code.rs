// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`TlfsCallCode`]'s associated constants, as the codes' values.
use vstd::prelude::*;

use super::TlfsCallCode;

verus! {

pub const FLUSH_VIRTUAL_ADDRESS_SPACE: u16 = 0x0002;

pub const FLUSH_VIRTUAL_ADDRESS_LIST: u16 = 0x0003;

pub const SEND_SYNTHETIC_CLUSTER_IPI: u16 = 0x000b;

pub const FLUSH_VIRTUAL_ADDRESS_SPACE_EX: u16 = 0x0013;

pub const FLUSH_VIRTUAL_ADDRESS_LIST_EX: u16 = 0x0014;

pub const SEND_SYNTHETIC_CLUSTER_IPI_EX: u16 = 0x0015;

} // verus!

const _: () = {
    assert!(FLUSH_VIRTUAL_ADDRESS_SPACE == TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_SPACE.0);
    assert!(FLUSH_VIRTUAL_ADDRESS_LIST == TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_LIST.0);
    assert!(SEND_SYNTHETIC_CLUSTER_IPI == TlfsCallCode::SEND_SYNTHETIC_CLUSTER_IPI.0);
    assert!(FLUSH_VIRTUAL_ADDRESS_SPACE_EX == TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_SPACE_EX.0);
    assert!(FLUSH_VIRTUAL_ADDRESS_LIST_EX == TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_LIST_EX.0);
    assert!(SEND_SYNTHETIC_CLUSTER_IPI_EX == TlfsCallCode::SEND_SYNTHETIC_CLUSTER_IPI_EX.0);
};
