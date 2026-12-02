// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use hv_abi_verus::boot::{Framebuffer, PhysRange, PixelFormat};

use super::{
    CAPABILITIES, COLORS, EXT_LFB_BASE, LFB_BASE, LFB_DEPTH, LFB_HEIGHT, LFB_LINELENGTH, LFB_SIZE,
    LFB_WIDTH, ORIG_VIDEO_IS_VGA, PAGES, SIZE, write,
};
use crate::bytes::{read_u16, read_u32};

/// A 1920x1080 mode with lines of 2048 pixels at `base`.
fn fb(base: u64, format: PixelFormat) -> Framebuffer {
    Framebuffer {
        memory: PhysRange {
            base,
            size: 2048 * 1080 * 4,
        },
        width: 1920,
        height: 1080,
        stride: 2048,
        format,
        ..Framebuffer::default()
    }
}

/// The boot parameters with `fb`'s `screen_info`.
fn screen(fb: &Framebuffer) -> Vec<u8> {
    let mut bp = vec![0; 0x1000];
    write(&mut bp, fb);
    assert!(bp[SIZE..].iter().all(|&x| x == 0));
    bp
}

/// The sizes and positions of red, green, blue, and the reserved bits.
fn colors(bp: &[u8]) -> &[u8] {
    &bp[COLORS..COLORS + 8]
}

#[test]
fn describes_a_mode_as_the_efi_stub_does() {
    let bp = screen(&fb(0x8000_0000, PixelFormat::BGR));
    assert_eq!(bp[ORIG_VIDEO_IS_VGA], 0x70);
    assert_eq!(read_u16(&bp, LFB_WIDTH), 1920);
    assert_eq!(read_u16(&bp, LFB_HEIGHT), 1080);
    assert_eq!(read_u16(&bp, LFB_DEPTH), 32);
    assert_eq!(read_u32(&bp, LFB_BASE), 0x8000_0000);
    assert_eq!(read_u32(&bp, LFB_SIZE), 8192 * 1080);
    assert_eq!(read_u16(&bp, LFB_LINELENGTH), 8192);
    assert_eq!(colors(&bp), [8, 16, 8, 8, 8, 0, 8, 24]);
    assert_eq!(read_u16(&bp, PAGES), 1);
    assert_eq!(read_u32(&bp, CAPABILITIES), 1);
    assert_eq!(read_u32(&bp, EXT_LFB_BASE), 0);
}

#[test]
fn places_the_colors_of_each_format() {
    assert_eq!(
        colors(&screen(&fb(0x8000_0000, PixelFormat::RGB))),
        [8, 0, 8, 8, 8, 16, 8, 24]
    );
    let mut fb = fb(0x8000_0000, PixelFormat::BITMASK);
    fb.red_mask = 0x3ff0_0000;
    fb.green_mask = 0x000f_fc00;
    fb.blue_mask = 0x0000_03ff;
    fb.reserved_mask = 0xc000_0000;
    let bp = screen(&fb);
    assert_eq!(colors(&bp), [10, 20, 10, 10, 10, 0, 2, 30]);
    assert_eq!(read_u16(&bp, LFB_DEPTH), 32);
    // Without reserved bits, the stub counts 24 bits per pixel; like its `find_bits`, hv counts
    // a mask's bits from its lowest set bit to its highest.
    fb.red_mask = 0x00ff_0000;
    fb.green_mask = 0x0000_ff00;
    fb.blue_mask = 0x0000_0081;
    fb.reserved_mask = 0;
    let bp = screen(&fb);
    assert_eq!(colors(&bp), [8, 16, 8, 8, 8, 0, 0, 0]);
    assert_eq!(read_u16(&bp, LFB_DEPTH), 24);
    assert_eq!(read_u16(&bp, LFB_LINELENGTH), 2048 * 3);
}

#[test]
fn splits_a_framebuffer_above_4_gib() {
    let bp = screen(&fb(0x40_8000_0000, PixelFormat::BGR));
    assert_eq!(read_u32(&bp, LFB_BASE), 0x8000_0000);
    assert_eq!(read_u32(&bp, EXT_LFB_BASE), 0x40);
    assert_eq!(read_u32(&bp, CAPABILITIES), 3);
}

#[test]
fn gives_no_screen_for_modes_it_cannot_describe() {
    let unknown = fb(0x8000_0000, PixelFormat(3));
    let mut wide = fb(0x8000_0000, PixelFormat::BGR);
    wide.width = 0x1_0000;
    wide.stride = 0x1_0000;
    let mut tall = fb(0x8000_0000, PixelFormat::BGR);
    tall.height = 0x1_0000;
    let mut long_lines = fb(0x8000_0000, PixelFormat::BGR);
    long_lines.stride = 0x4000;
    for fb in [Framebuffer::default(), unknown, wide, tall, long_lines] {
        assert!(screen(&fb).iter().all(|&x| x == 0), "{fb:?}");
    }
}
