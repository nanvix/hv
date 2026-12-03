// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's consoles (docs/architecture/consoles-and-logging.md).
//!
//! The drivers are output-only: hv writes to its consoles and never reads input from them. They're
//! listed in `docs/TRUSTED.md` as trusted console drivers. The log ring and the persistent log
//! region's format are verified.

#![no_std]

pub mod gop;
pub mod persist;
pub mod ring;
pub mod serial;
