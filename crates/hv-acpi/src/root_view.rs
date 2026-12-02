// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition's ACPI view: root-owned copies of the firmware tables that hv changes before
//! the root reads them, in memory that hv reserves for the root.
pub mod madt;
