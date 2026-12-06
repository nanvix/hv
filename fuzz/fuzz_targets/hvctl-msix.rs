// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's MSI-X table and PBA, on the root's accesses at every width and offset and on hv's
//! raises and flushes, against the contract (`hv_fuzz::hvctl_msix`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: hv_fuzz::hvctl_msix::Input| hv_fuzz::hvctl_msix::run(input));
