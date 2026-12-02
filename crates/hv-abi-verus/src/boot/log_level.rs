// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`LogLevel`]'s associated constants.
use vstd::prelude::*;

use super::LogLevel;

verus! {

pub const ERROR: LogLevel = LogLevel(1);

pub const WARN: LogLevel = LogLevel(2);

pub const INFO: LogLevel = LogLevel(3);

pub const DEBUG: LogLevel = LogLevel(4);

pub const TRACE: LogLevel = LogLevel(5);

} // verus!

const _: () = {
    assert!(ERROR.0 == LogLevel::ERROR.0);
    assert!(WARN.0 == LogLevel::WARN.0);
    assert!(INFO.0 == LogLevel::INFO.0);
    assert!(DEBUG.0 == LogLevel::DEBUG.0);
    assert!(TRACE.0 == LogLevel::TRACE.0);
};
