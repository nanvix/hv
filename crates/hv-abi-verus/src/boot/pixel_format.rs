// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`PixelFormat`]'s associated constants.
use vstd::prelude::*;

use super::PixelFormat;

verus! {

pub const RGB: PixelFormat = PixelFormat(0);

pub const BGR: PixelFormat = PixelFormat(1);

pub const BITMASK: PixelFormat = PixelFormat(2);

} // verus!

const _: () = {
    assert!(RGB.0 == PixelFormat::RGB.0);
    assert!(BGR.0 == PixelFormat::BGR.0);
    assert!(BITMASK.0 == PixelFormat::BITMASK.0);
};
