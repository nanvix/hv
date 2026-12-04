// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The structs that hvdrv copies as bytes, between user space or hv's pages and its own memory.
//! Each is `repr(C)`, with only integer fields and no padding (the uapi and hv-abi crates check
//! their sizes), so every byte of a value is initialized, and any bytes make a valid value.

use kernel::transmute::{AsBytes, FromBytes};

use crate::{
    hv_abi::{
        memory::{DepositHeader, GpaPagesHeader, WithdrawHeader},
        partition::{CreatePartitionInput, CreatePartitionOutput},
        vp::{CreateVpInput, VpStateHeader, VpStateOutput},
    },
    uapi,
};

macro_rules! plain {
    ($($plain:ty),* $(,)?) => {
        $(
            // SAFETY: As the module says, for this struct.
            unsafe impl AsBytes for $plain {}
            // SAFETY: As the module says, for this struct.
            unsafe impl FromBytes for $plain {}
        )*
    };
}

plain!(
    uapi::Info,
    uapi::InfoEx,
    uapi::CreatePartition,
    uapi::Partition,
    uapi::MapGpa,
    uapi::UnmapGpa,
    uapi::CreateVp,
    uapi::Vp,
    uapi::VpState,
    uapi::Hvcall,
    CreatePartitionInput,
    CreatePartitionOutput,
    CreateVpInput,
    VpStateHeader,
    VpStateOutput,
    DepositHeader,
    GpaPagesHeader,
    WithdrawHeader,
);
