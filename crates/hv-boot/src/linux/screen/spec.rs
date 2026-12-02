// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `screen_info` holds for a framebuffer.

use hv_abi_verus::boot::{Framebuffer, pixel_format};
use vstd::prelude::*;

use super::{
    Bits, CAPABILITIES, COLORS, Colors, EXT_LFB_BASE, LFB_BASE, LFB_DEPTH, LFB_HEIGHT,
    LFB_LINELENGTH, LFB_SIZE, LFB_WIDTH, Mode, ORIG_VIDEO_IS_VGA, PAGES, SIZE,
    VIDEO_CAPABILITY_64BIT_BASE, VIDEO_CAPABILITY_SKIP_QUIRKS, VIDEO_TYPE_EFI,
};
use crate::bytes::spec::{le_u16, le_u32};

verus! {

/// The bits of `mask` from its lowest set bit to its highest, as the EFI stub's `find_bits`
/// counts them: none for an empty mask.
pub open spec fn bits(mask: u32) -> Bits {
    if mask == 0 {
        Bits { pos: 0, size: 0 }
    } else {
        Bits {
            pos: mask.trailing_zeros() as u8,
            size: (32 - mask.leading_zeros() - mask.trailing_zeros()) as u8,
        }
    }
}

/// Where the colors lie in a pixel of `fb`'s format, as the EFI stub sets them: from the masks of
/// a bit-mask format, and one byte each, red first or blue first, otherwise; none for an unknown
/// format.
pub open spec fn colors(fb: Framebuffer) -> Option<Colors> {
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

/// The bits per pixel: those of the four colors.
pub open spec fn depth(c: Colors) -> int {
    c.red.size + c.green.size + c.blue.size + c.rsvd.size
}

/// The mode that `screen_info` gives for `fb`, as the EFI stub derives it from the GOP mode: none
/// if there's no framebuffer, or if its format is unknown or its width, height, or bytes per line
/// don't fit `screen_info`'s 16-bit fields.
pub open spec fn mode(fb: Framebuffer) -> Option<Mode> {
    match colors(fb) {
        Some(c) => {
            let linelength = fb.stride * depth(c) / 8;
            if fb.memory.size == 0 || fb.width > 0xffff || fb.height > 0xffff || linelength
                > 0xffff {
                None
            } else {
                Some(
                    Mode {
                        width: fb.width as u16,
                        height: fb.height as u16,
                        depth: depth(c) as u16,
                        base: fb.memory.base,
                        size: (linelength * fb.height) as u32,
                        linelength: linelength as u16,
                        colors: c,
                    },
                )
            }
        },
        None => None,
    }
}

/// `capabilities` for a framebuffer at `base`.
pub open spec fn capabilities(base: u64) -> u32 {
    if (base >> 32) as u32 == 0 {
        VIDEO_CAPABILITY_SKIP_QUIRKS
    } else {
        VIDEO_CAPABILITY_SKIP_QUIRKS | VIDEO_CAPABILITY_64BIT_BASE
    }
}

/// The bytes of `screen_info` that describe a mode.
pub open spec fn field(i: int) -> bool {
    ||| i == ORIG_VIDEO_IS_VGA
    ||| LFB_WIDTH <= i < LFB_SIZE + 4
    ||| LFB_LINELENGTH <= i < COLORS + 8
    ||| PAGES <= i < PAGES + 2
    ||| CAPABILITIES <= i < EXT_LFB_BASE + 4
}

/// `bp`'s `screen_info` describes the mode `m`: an EFI framebuffer of one page, at `m.base`
/// split into its low and high halves.
pub open spec fn shows(bp: Seq<u8>, m: Mode) -> bool {
    &&& bp[ORIG_VIDEO_IS_VGA as int] == VIDEO_TYPE_EFI
    &&& le_u16(bp, LFB_WIDTH as int) == m.width
    &&& le_u16(bp, LFB_HEIGHT as int) == m.height
    &&& le_u16(bp, LFB_DEPTH as int) == m.depth
    &&& le_u32(bp, LFB_BASE as int) == m.base as u32
    &&& le_u32(bp, LFB_SIZE as int) == m.size
    &&& le_u16(bp, LFB_LINELENGTH as int) == m.linelength
    &&& bp[COLORS as int] == m.colors.red.size && bp[COLORS + 1] == m.colors.red.pos
    &&& bp[COLORS + 2] == m.colors.green.size && bp[COLORS + 3] == m.colors.green.pos
    &&& bp[COLORS + 4] == m.colors.blue.size && bp[COLORS + 5] == m.colors.blue.pos
    &&& bp[COLORS + 6] == m.colors.rsvd.size && bp[COLORS + 7] == m.colors.rsvd.pos
    &&& le_u16(bp, PAGES as int) == 1
    &&& le_u32(bp, CAPABILITIES as int) == capabilities(m.base)
    &&& le_u32(bp, EXT_LFB_BASE as int) == (m.base >> 32) as u32
}

/// `bp` starts with the `screen_info` of `fb`: its mode, if it has one, and zeros elsewhere.
pub open spec fn valid(bp: Seq<u8>, fb: Framebuffer) -> bool {
    &&& bp.len() >= SIZE
    &&& mode(fb) matches Some(m) ==> shows(bp, m)
    &&& forall|i: int| 0 <= i < SIZE && !(mode(fb) is Some && field(i)) ==> #[trigger] bp[i] == 0
}

} // verus!
