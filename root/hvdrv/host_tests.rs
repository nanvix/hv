// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Host unit tests of hvdrv's modules that don't use the kernel crate. The hvdrv-kmod build runs
//! them with the kernel's rustc and edition, as `rustc --edition 2021 --test host_tests.rs`.

#[allow(dead_code, unreachable_pub, unused_attributes)]
#[path = "../../crates/hv-abi/src/lib.rs"]
mod hv_abi;

mod beat;
mod cores;
#[allow(dead_code)]
mod cpu;
#[allow(dead_code)]
mod discovery;
mod retry;
