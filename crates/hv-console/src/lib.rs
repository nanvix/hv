// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's consoles (docs/architecture/consoles-and-logging.md).
//!
//! The consoles are output-only: hv writes to them and never reads input from them. The serial
//! driver and the framebuffer's pixels (`gop/pixels.rs`) are trusted, and listed in
//! `docs/TRUSTED.md`. The text console on the framebuffer, the log ring, and the persistent log
//! region's format are verified.

#![no_std]

pub mod gop;
pub mod persist;
pub mod ring;
pub mod serial;
