// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::boot`]'s types: transparent, so Verus sees their fields.
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExBootInfo(hv_abi::boot::BootInfo);

#[verifier::external_type_specification]
pub struct ExPhysRange(hv_abi::boot::PhysRange);

#[verifier::external_type_specification]
pub struct ExConsole(hv_abi::boot::Console);

#[verifier::external_type_specification]
pub struct ExLogLevel(hv_abi::boot::LogLevel);

#[verifier::external_type_specification]
pub struct ExMemoryMap(hv_abi::boot::MemoryMap);

#[verifier::external_type_specification]
pub struct ExMemoryDescriptor(hv_abi::boot::MemoryDescriptor);

#[verifier::external_type_specification]
pub struct ExMemoryType(hv_abi::boot::MemoryType);

#[verifier::external_type_specification]
pub struct ExFirmwareTables(hv_abi::boot::FirmwareTables);

#[verifier::external_type_specification]
pub struct ExFramebuffer(hv_abi::boot::Framebuffer);

#[verifier::external_type_specification]
pub struct ExPixelFormat(hv_abi::boot::PixelFormat);

#[verifier::external_type_specification]
pub struct ExHvMemory(hv_abi::boot::HvMemory);

#[verifier::external_type_specification]
pub struct ExEntryState(hv_abi::boot::EntryState);

#[verifier::external_type_specification]
pub struct ExRootPayloads(hv_abi::boot::RootPayloads);

#[verifier::external_type_specification]
pub struct ExUnsafeSettings(hv_abi::boot::UnsafeSettings);

#[verifier::external_type_specification]
pub struct ExSettings(hv_abi::boot::Settings);

} // verus!
