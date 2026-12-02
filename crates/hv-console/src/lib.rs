// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's consoles (docs/architecture/consoles-and-logging.md).
//!
//! The drivers are output-only: hv writes to its consoles and never reads input from them. Their
//! routines are `external_body` and listed in `docs/TRUSTED.md` as trusted console drivers. The log
//! ring is verified.

#![no_std]

pub mod ring;
pub mod serial;
