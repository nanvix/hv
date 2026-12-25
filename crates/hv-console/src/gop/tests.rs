// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::vec;
use std::vec::Vec;

use super::{CELL, CELLS, Gop, Pixels, SCALE, font};

const COLOR: u32 = 0x00ab_cdef;
/// The first value of [`Screen::scramble`]'s noise.
const NOISE: u32 = 0x7000_0000;
/// The value of the pixels past the framebuffer, which the console must never touch.
const GUARD: u32 = 0xdead_beef;
const GUARD_PIXELS: usize = 64;

/// A framebuffer of `columns` by `rows` cells, whose scan lines end in 3 pixels of padding, and a
/// console on it.
struct Screen {
    pixels: Vec<u32>,
    stride: usize,
    gop: Box<Gop>,
}

impl Screen {
    fn new(columns: usize, rows: usize) -> Self {
        let (width, height) = (columns * CELL, rows * CELL);
        let stride = width + 3;
        let mut pixels = vec![GUARD; stride * height + GUARD_PIXELS];
        let size = stride * height * 4;
        let mut gop = Box::new(Gop::off());
        // SAFETY: the pixels outlive the console, and the test uses them only between writes.
        let on = unsafe { gop.start(pixels.as_mut_ptr(), size, width, height, stride, COLOR) };
        assert!(on, "the framebuffer has room for the cells");
        Self {
            pixels,
            stride,
            gop,
        }
    }

    /// Fills the framebuffer with noise, a different value for each pixel, none of which the console
    /// draws. A cell that the console leaves alone keeps its own noise, and noise that shows up
    /// elsewhere was loaded from the framebuffer.
    fn scramble(&mut self) {
        let end = self.pixels.len() - GUARD_PIXELS;
        for (at, pixel) in self.pixels[..end].iter_mut().enumerate() {
            *pixel = NOISE + at as u32;
        }
    }

    /// Whether the cell at `column` and `row` still has the noise of [`Self::scramble`].
    fn untouched(&self, column: usize, row: usize) -> bool {
        (0..CELL).all(|y| {
            (0..CELL).all(|x| {
                let at = (row * CELL + y) * self.stride + column * CELL + x;
                self.pixels[at] == NOISE + at as u32
            })
        })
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
    let mut gop = Box::new(Gop::off());
    // SAFETY: the console gets the whole vector, which outlives it.
    unsafe {
        assert!(!gop.start(base, size - 4, 32, 16, 32, COLOR));
        assert!(!gop.start(base, size, 15, 16, 32, COLOR));
        assert!(!gop.start(base, size, 32, 15, 32, COLOR));
        assert!(!gop.start(base, size, 32, 16, 31, COLOR));
        assert!(!gop.start(base, size, usize::MAX, usize::MAX, usize::MAX, COLOR));
        assert!(!gop.is_on());
        assert!(gop.start(base, size, 32, 16, 32, COLOR));
    }
    assert!(gop.is_on());
}

#[test]
fn draws_nothing_without_a_screen() {
    let mut gop = Box::new(Gop::off());
    gop.write(b"A\nB");
    gop.write_clipped(b"C");
    assert!(gop.ends_line());
    gop.restart(1);
    assert!(!gop.is_on() && gop.ends_line());
}

/// Scrolling draws the cells whose character changes, and leaves the others alone. It takes nothing
/// from the framebuffer, whatever that holds.
#[test]
fn scrolls_without_a_load_and_draws_only_what_changes() {
    let mut screen = Screen::new(4, 3);
    screen.gop.write(b"ab\nac d\nxc");
    screen.scramble();
    screen.gop.write(b"\n");
    let rows: [&[u8; 4]; 3] = [b"ac d", b"xc  ", b"    "];
    let before: [&[u8; 4]; 3] = [b"ab  ", b"ac d", b"xc  "];
    let mut drawn = 0;
    for (row, (now, old)) in rows.iter().zip(before).enumerate() {
        for column in 0..4 {
            if now[column] == old[column] {
                assert!(screen.untouched(column, row), "{column}, {row}");
            } else {
                assert!(screen.shows(column, row, now[column]), "{column}, {row}");
                drawn += 1;
            }
        }
    }
    assert_eq!(drawn, 6);
    // The padding, past the 4 cells of each scan line, isn't touched either.
    let end = screen.pixels.len() - GUARD_PIXELS;
    let mut padding = (0..end).filter(|at| at % screen.stride >= 4 * CELL);
    assert!(padding.all(|at| screen.pixels[at] == NOISE + at as u32));
    // The next character needs its own cell only.
    screen.scramble();
    screen.gop.write(b"q");
    assert!(screen.shows(0, 2, b'q'));
    let others = (0..12).filter(|cell| screen.untouched(cell % 4, cell / 4));
    assert_eq!(others.count(), 11);
    assert!(screen.guard_intact());
}

/// A store past the last pixel does nothing.
#[test]
fn stores_nothing_past_the_last_pixel() {
    let mut pixels = vec![GUARD; 3];
    // SAFETY: the first two pixels outlive the type, and the test reads them only after the stores.
    let mut two = unsafe { Pixels::new(pixels.as_mut_ptr(), 2) };
    two.store(1, COLOR);
    two.store(2, COLOR);
    assert_eq!(pixels, [GUARD, COLOR, GUARD]);
}

/// The panic screen's restart repaints every pixel, padding included, whatever another user drew.
#[test]
fn restarts_over_what_another_user_drew() {
    let mut screen = Screen::new(2, 2);
    screen.gop.write(b"AB\nCD");
    screen.scramble();
    screen.gop.restart(7);
    let end = screen.pixels.len() - GUARD_PIXELS;
    assert!(screen.pixels[..end].iter().all(|&pixel| pixel == 7));
    screen.gop.write(b"AB");
    assert!(screen.shows_on(0, 0, b'A', 7) && screen.shows_on(1, 0, b'B', 7));
    assert!(screen.shows_on(0, 1, b' ', 7) && screen.shows_on(1, 1, b' ', 7));
}

/// A long text shows as on a screen that a simple model of it describes: a list of rows.
#[test]
fn shows_the_last_rows_of_a_long_text() {
    const COLUMNS: usize = 5;
    const ROWS: usize = 3;
    let mut screen = Screen::new(COLUMNS, ROWS);
    let mut rows: Vec<Vec<u8>> = vec![vec![]];
    let mut state = 1_u32;
    for _ in 0..400 {
        // A linear congruential generator, for a text of short lines.
        state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
        let byte = match state >> 16 & 7 {
            0 => b'\n',
            1 => b' ',
            n => b'a' + n as u8,
        };
        screen.gop.write(&[byte]);
        if byte == b'\n' {
            rows.push(vec![]);
        } else {
            if rows[rows.len() - 1].len() == COLUMNS {
                rows.push(vec![]);
            }
            let last = rows.len() - 1;
            rows[last].push(byte);
        }
        let top = rows.len().saturating_sub(ROWS);
        for (row, text) in rows[top..].iter().enumerate() {
            for column in 0..COLUMNS {
                let byte = text.get(column).copied().unwrap_or(b' ');
                assert!(screen.shows(column, row, byte), "{column}, {row}");
            }
        }
    }
    assert!(rows.len() > 10 * ROWS && screen.guard_intact());
}

/// On a screen with more cells than hv keeps the text of, the console uses the upper rows.
#[test]
fn uses_the_upper_rows_of_a_screen_that_is_too_big() {
    const COLUMNS: usize = 1100;
    let rows = CELLS / COLUMNS;
    let mut screen = Screen::new(COLUMNS, rows + 1);
    for _ in 0..rows {
        screen.gop.write(b"x\n");
    }
    screen.gop.write(b"y");
    assert!(screen.shows(0, rows - 2, b'x') && screen.shows(0, rows - 1, b'y'));
    assert!(screen.shows(0, rows, b' ') && screen.guard_intact());
}
