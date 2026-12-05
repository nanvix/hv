// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::{CELL, Gop, SCALE, font};

const COLOR: u32 = 0x00ab_cdef;
/// The value of the pixels past the framebuffer, which the console must never touch.
const GUARD: u32 = 0xdead_beef;
const GUARD_PIXELS: usize = 64;

/// A framebuffer of `columns` by `rows` cells, whose scan lines end in 3 pixels of padding, and a
/// console on it.
struct Screen {
    pixels: Vec<u32>,
    stride: usize,
    gop: Gop,
}

impl Screen {
    fn new(columns: usize, rows: usize) -> Self {
        let (width, height) = (columns * CELL, rows * CELL);
        let stride = width + 3;
        let mut pixels = vec![GUARD; stride * height + GUARD_PIXELS];
        let size = stride * height * 4;
        // SAFETY: the pixels outlive the console, and the test reads them only between writes.
        let gop = unsafe { Gop::new(pixels.as_mut_ptr(), size, width, height, stride, COLOR) };
        Self {
            pixels,
            stride,
            gop: gop.expect("the framebuffer has room for the cells"),
        }
    }

    /// Whether the cell at `column` and `row` shows the glyph of `byte` at twice its size.
    fn shows(&self, column: usize, row: usize, byte: u8) -> bool {
        self.shows_on(column, row, byte, 0)
    }

    /// Whether the cell at `column` and `row` shows the glyph of `byte` at twice its size, on
    /// `background`.
    fn shows_on(&self, column: usize, row: usize, byte: u8, background: u32) -> bool {
        let glyph = font::glyph(byte);
        (0..CELL).all(|y| {
            (0..CELL).all(|x| {
                let lit = (glyph[y / SCALE] >> (x / SCALE)) & 1 != 0;
                let pixel = self.pixels[(row * CELL + y) * self.stride + column * CELL + x];
                pixel == if lit { COLOR } else { background }
            })
        })
    }

    fn guard_intact(&self) -> bool {
        let end = self.pixels.len() - GUARD_PIXELS;
        self.pixels[end..].iter().all(|&pixel| pixel == GUARD)
    }
}

#[test]
fn draws_each_glyph_at_twice_its_size_in_its_cell() {
    let mut screen = Screen::new(2, 1);
    screen.gop.write(b"A");
    assert!(screen.shows(0, 0, b'A'));
    assert!(screen.shows(1, 0, b' '));
    assert!(screen.guard_intact());
}

#[test]
fn restarts_at_the_top_left_on_a_background_that_scrolling_keeps() {
    const BACKGROUND: u32 = 0x00a0_0000;
    let mut screen = Screen::new(2, 2);
    screen.gop.write(b"AB\nCD");
    screen.gop.restart(BACKGROUND);
    let end = screen.pixels.len() - GUARD_PIXELS;
    assert!(
        screen.pixels[..end]
            .iter()
            .all(|&pixel| pixel == BACKGROUND)
    );
    screen.gop.write(b"E\nF\nG");
    assert!(screen.shows_on(0, 0, b'F', BACKGROUND));
    assert!(screen.shows_on(1, 0, b' ', BACKGROUND));
    assert!(screen.shows_on(0, 1, b'G', BACKGROUND));
    assert!(screen.shows_on(1, 1, b' ', BACKGROUND));
    assert!(screen.guard_intact());
}

#[test]
fn wraps_at_the_right_edge_and_scrolls_at_the_bottom() {
    let mut screen = Screen::new(2, 2);
    screen.gop.write(b"ABC\nD");
    assert!(screen.shows(0, 0, b'C'));
    assert!(screen.shows(1, 0, b' '));
    assert!(screen.shows(0, 1, b'D'));
    assert!(screen.shows(1, 1, b' '));
    assert!(screen.guard_intact());
}

#[test]
fn ends_a_full_line_at_a_line_feed_without_a_blank_line() {
    let mut screen = Screen::new(2, 2);
    screen.gop.write(b"AB\nC");
    assert!(screen.shows(0, 0, b'A'));
    assert!(screen.shows(1, 0, b'B'));
    assert!(screen.shows(0, 1, b'C'));
}

#[test]
fn says_that_a_line_ends_only_at_a_line_feed_or_a_restart() {
    let mut screen = Screen::new(2, 2);
    assert!(screen.gop.ends_line());
    // A full row's line goes on on the next row.
    screen.gop.write(b"AB");
    assert!(!screen.gop.ends_line());
    screen.gop.write(b"\n");
    assert!(screen.gop.ends_line());
    // A clipped line feed ends the text, not the line.
    screen.gop.write_clipped(b"C\n");
    assert!(!screen.gop.ends_line());
    screen.gop.restart(0);
    assert!(screen.gop.ends_line());
}

#[test]
fn clips_text_at_the_right_edge_without_wrapping_or_scrolling() {
    let mut screen = Screen::new(2, 1);
    screen.gop.write_clipped(b"ABC");
    assert!(screen.shows(0, 0, b'A'));
    assert!(screen.shows(1, 0, b'B'));
    // A line feed ends the clipped text, and a full row takes nothing more.
    screen.gop.write_clipped(b"\nD");
    screen.gop.write_clipped(b"E");
    assert!(screen.shows(0, 0, b'A'));
    assert!(screen.shows(1, 0, b'B'));
    assert!(screen.guard_intact());
}

#[test]
fn shows_bytes_that_arent_printable_ascii_as_question_marks() {
    let mut screen = Screen::new(2, 1);
    screen.gop.write(&[0x80, b'\t']);
    assert!(screen.shows(0, 0, b'?'));
    assert!(screen.shows(1, 0, b'?'));
}

#[test]
fn refuses_a_framebuffer_without_room_for_its_scan_lines_or_a_cell() {
    let mut pixels = vec![0; 32 * 16];
    let base = pixels.as_mut_ptr();
    let size = pixels.len() * 4;
    // SAFETY: each console gets the whole vector, and none is used.
    unsafe {
        assert!(Gop::new(base, size - 4, 32, 16, 32, COLOR).is_none());
        assert!(Gop::new(base, size, 15, 16, 32, COLOR).is_none());
        assert!(Gop::new(base, size, 32, 15, 32, COLOR).is_none());
        assert!(Gop::new(base, size, 32, 16, 31, COLOR).is_none());
        assert!(Gop::new(base, size, 32, 16, 32, COLOR).is_some());
    }
}
