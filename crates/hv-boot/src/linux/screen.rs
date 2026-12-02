// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's boot console on the firmware's framebuffer: the boot parameters' `screen_info`,
//! which hv fills in from BootInfo's GOP mode as the EFI stub fills it in from the GOP
//! (`drivers/firmware/efi/libstub/gop.c` in the kernel tree), so that efifb or simpledrm drives
//! the framebuffer.

use hv_abi_verus::boot::{Framebuffer, pixel_format};
use vstd::prelude::*;

use crate::bytes::{write_u8, write_u16, write_u32};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use crate::bytes::spec::unchanged;

verus! {

/// The size of `screen_info`, which starts the boot parameters.
pub const SIZE: usize = 0x40;

// The offsets of the fields that hv fills in, named as in `struct screen_info`.
pub const ORIG_VIDEO_IS_VGA: usize = 0x0f;

pub const LFB_WIDTH: usize = 0x12;

pub const LFB_HEIGHT: usize = 0x14;

pub const LFB_DEPTH: usize = 0x16;

pub const LFB_BASE: usize = 0x18;

pub const LFB_SIZE: usize = 0x1c;

pub const LFB_LINELENGTH: usize = 0x24;

/// The colors' sizes and positions, a byte each: `red_size`, `red_pos`, and the same for green,
/// blue, and the reserved bits.
pub const COLORS: usize = 0x26;

pub const PAGES: usize = 0x32;

pub const CAPABILITIES: usize = 0x36;

pub const EXT_LFB_BASE: usize = 0x3a;

/// `orig_video_isVGA`: a linear framebuffer that UEFI set up.
pub const VIDEO_TYPE_EFI: u8 = 0x70;

/// `capabilities`: the firmware's mode needs none of efifb's quirks.
pub const VIDEO_CAPABILITY_SKIP_QUIRKS: u32 = 1;

/// `capabilities`: `ext_lfb_base` holds the framebuffer's high address bits.
pub const VIDEO_CAPABILITY_64BIT_BASE: u32 = 2;

/// Where a color lies in a pixel: its lowest bit, and its number of bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bits {
    pub pos: u8,
    pub size: u8,
}

/// Where each color lies in a pixel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Colors {
    pub red: Bits,
    pub green: Bits,
    pub blue: Bits,
    /// The reserved part.
    pub rsvd: Bits,
}

/// The mode that `screen_info` describes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mode {
    /// The visible width and height, in pixels.
    pub width: u16,
    pub height: u16,
    /// The bits per pixel.
    pub depth: u16,
    /// The framebuffer's address.
    pub base: u64,
    /// The bytes that the visible lines span.
    pub size: u32,
    /// The bytes per scan line.
    pub linelength: u16,
    pub colors: Colors,
}

/// The bits of `mask` from its lowest set bit to its highest, as the EFI stub's `find_bits`
/// counts them.
fn bits(mask: u32) -> (r: Bits)
    ensures
        r == spec::bits(mask),
{
    if mask == 0 {
        return Bits { pos: 0, size: 0 };
    }
    proof {
        proofs::lemma_bits(mask);
    }
    let low = mask.trailing_zeros();
    let high = 31 - mask.leading_zeros();
    Bits { pos: low as u8, size: (high - low + 1) as u8 }
}

/// Where the colors lie in a pixel of `fb`'s format, as the EFI stub sets them.
fn colors(fb: &Framebuffer) -> (r: Option<Colors>)
    ensures
        r == spec::colors(*fb),
{
    if fb.format.0 == pixel_format::BITMASK.0 {
        Some(
            Colors {
                red: bits(fb.red_mask),
                green: bits(fb.green_mask),
                blue: bits(fb.blue_mask),
                rsvd: bits(fb.reserved_mask),
            },
        )
    } else if fb.format.0 == pixel_format::RGB.0 {
        Some(
            Colors {
                red: Bits { pos: 0, size: 8 },
                green: Bits { pos: 8, size: 8 },
                blue: Bits { pos: 16, size: 8 },
                rsvd: Bits { pos: 24, size: 8 },
            },
        )
    } else if fb.format.0 == pixel_format::BGR.0 {
        Some(
            Colors {
                red: Bits { pos: 16, size: 8 },
                green: Bits { pos: 8, size: 8 },
                blue: Bits { pos: 0, size: 8 },
                rsvd: Bits { pos: 24, size: 8 },
            },
        )
    } else {
        None
    }
}

/// The mode that `screen_info` gives for `fb`, as the EFI stub derives it from the GOP mode.
fn mode(fb: &Framebuffer) -> (r: Option<Mode>)
    ensures
        r == spec::mode(*fb),
{
    let colors = colors(fb)?;
    let depth = colors.red.size as u16 + colors.green.size as u16 + colors.blue.size as u16
        + colors.rsvd.size as u16;
    proof {
        proofs::lemma_line(fb.stride, depth);
    }
    let linelength = fb.stride as u64 * depth as u64 / 8;
    if fb.memory.size == 0 || fb.width > 0xffff || fb.height > 0xffff || linelength > 0xffff {
        return None;
    }
    proof {
        proofs::lemma_frame(linelength, fb.height);
    }
    Some(
        Mode {
            width: fb.width as u16,
            height: fb.height as u16,
            depth,
            base: fb.memory.base,
            size: (linelength * fb.height as u64) as u32,
            linelength: linelength as u16,
            colors,
        },
    )
}

/// Fills in `screen_info` at the start of the boot parameters `bp`, whose first [`SIZE`] bytes
/// are zeros, for the framebuffer `fb`. They stay zeros, so that the root has no screen, if
/// there's no framebuffer, or if its format is unknown or its size doesn't fit `screen_info`'s
/// 16-bit fields.
pub fn write(bp: &mut [u8], fb: &Framebuffer)
    requires
        old(bp)@.len() >= SIZE,
        forall|i: int| 0 <= i < SIZE ==> #[trigger] old(bp)@[i] == 0,
    ensures
        spec::valid(final(bp)@, *fb),
        unchanged(old(bp)@, final(bp)@, 0, SIZE as int),
{
    let m = match mode(fb) {
        Some(m) => m,
        None => return,
    };
    let high = (m.base >> 32) as u32;
    write_u8(bp, ORIG_VIDEO_IS_VGA, VIDEO_TYPE_EFI);
    write_u16(bp, LFB_WIDTH, m.width);
    write_u16(bp, LFB_HEIGHT, m.height);
    write_u16(bp, LFB_DEPTH, m.depth);
    write_u32(bp, LFB_BASE, m.base as u32);
    write_u32(bp, LFB_SIZE, m.size);
    write_u16(bp, LFB_LINELENGTH, m.linelength);
    write_u8(bp, COLORS, m.colors.red.size);
    write_u8(bp, COLORS + 1, m.colors.red.pos);
    write_u8(bp, COLORS + 2, m.colors.green.size);
    write_u8(bp, COLORS + 3, m.colors.green.pos);
    write_u8(bp, COLORS + 4, m.colors.blue.size);
    write_u8(bp, COLORS + 5, m.colors.blue.pos);
    write_u8(bp, COLORS + 6, m.colors.rsvd.size);
    write_u8(bp, COLORS + 7, m.colors.rsvd.pos);
    write_u16(bp, PAGES, 1);
    write_u32(
        bp,
        CAPABILITIES,
        if high == 0 {
            VIDEO_CAPABILITY_SKIP_QUIRKS
        } else {
            VIDEO_CAPABILITY_SKIP_QUIRKS | VIDEO_CAPABILITY_64BIT_BASE
        },
    );
    write_u32(bp, EXT_LFB_BASE, high);
}

} // verus!
