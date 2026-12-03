// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's entry point, in the state that `hv_abi::boot` describes.
//!
//! hvloader's stack is identity-mapped, and hv's own page tables don't keep the identity map, so
//! the entry stub moves to a stack in hv's image before it calls into Rust.

use core::arch::global_asm;

/// Room for unoptimized builds, which the QEMU scenarios run and whose frames are large: once the
/// bootstrap processor runs the root's first vCPU on this stack, it has needed 52 KiB of it under
/// hvdrv's run-loop stress.
const BOOT_STACK_SIZE: usize = 128 << 10;

/// The bootstrap processor's stack, which it keeps. The linker script puts it above a page that
/// hv's page tables leave unmapped, so that an overflow faults instead of running into `.bss`.
#[repr(C, align(4096))]
struct BootStack([u8; BOOT_STACK_SIZE]);

#[unsafe(link_section = ".boot_stack")]
static mut BOOT_STACK: BootStack = BootStack([0; BOOT_STACK_SIZE]);

global_asm!(
    ".global _start",
    "_start:",
    // RDI still holds the BootInfo address: `main`'s argument.
    "lea rsp, [rip + {stack} + {size}]",
    "xor ebp, ebp",
    "call {main}",
    "ud2",
    stack = sym BOOT_STACK,
    size = const BOOT_STACK_SIZE,
    main = sym crate::main,
);
