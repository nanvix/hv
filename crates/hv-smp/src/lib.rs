// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's multiprocessor primitives (docs/PLAN.md §4.3, §6.1).
//!
//! The concurrency protocols are VerusSync tokenized state machines, and the code follows them
//! through ghost atomics: each atomic carries the ghost token of the protocol field that it holds,
//! so every atomic operation is checked against a protocol transition.

#![no_std]

pub mod lock;
pub mod mailbox;
pub mod topology;
pub mod tsc;
pub mod x2apic;
