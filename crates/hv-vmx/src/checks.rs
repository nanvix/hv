// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable counterparts of hv-hwspec's VM-entry checks (`hv_hwspec::vmx`), each verified to
//! compute its spec function, so that hv can check a VMCS before it enters a guest with it (T8).

pub mod caps;
pub mod controls;
