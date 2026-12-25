// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the console: where the cells are in the text, and their pixels on the screen.

use vstd::prelude::*;

use super::spec::offset;
use super::{CELL, CELLS, Gop};

verus! {

/// A grid of `columns` by `rows` cells lies on a screen of `width` by `height` pixels.
pub(super) proof fn lemma_grid(width: int, height: int, stride: int, columns: int, rows: int)
    requires
        CELL <= width <= stride,
        CELL <= height,
        columns == width / CELL as int,
        0 < rows <= height / CELL as int,
        rows <= CELLS as int / columns,
    ensures
        0 < columns,
        columns * CELL <= stride,
        rows * columns <= CELLS,
        rows * CELL * stride <= stride * height,
{
    assert(rows * columns <= (CELLS as int / columns) * columns <= CELLS) by (nonlinear_arith)
        requires
            0 < columns,
            0 < rows <= CELLS as int / columns,
    ;
    assert(rows * CELL * stride <= stride * height) by (nonlinear_arith)
        requires
            rows * CELL <= height,
            0 <= stride,
    ;
}

/// Where the cells of `row`, one of `rows`, are in the text.
pub(super) proof fn lemma_row(row: int, rows: int, columns: int)
    requires
        0 <= row < rows,
        0 <= columns,
    ensures
        0 <= row * columns,
        (row + 1) * columns == row * columns + columns,
        (row + 2) * columns == row * columns + 2 * columns,
        (row + 1) * columns <= rows * columns,
        row + 1 < rows ==> (row + 2) * columns <= rows * columns,
{
    assert((row + 1) * columns == row * columns + columns) by (nonlinear_arith);
    assert((row + 2) * columns == row * columns + 2 * columns) by (nonlinear_arith);
    assert(0 <= row * columns) by (nonlinear_arith)
        requires
            0 <= row,
            0 <= columns,
    ;
    assert((row + 1) * columns <= rows * columns) by (nonlinear_arith)
        requires
            row + 1 <= rows,
            0 <= columns,
    ;
    if row + 1 < rows {
        assert((row + 2) * columns <= rows * columns) by (nonlinear_arith)
            requires
                row + 2 <= rows,
                0 <= columns,
        ;
    }
}

/// The pixels of scan line `y` of the cell at `row` and `column` lie on the screen, and no step of
/// their offset's computation overflows.
pub(super) proof fn lemma_offset(gop: Gop, row: int, column: int, y: int)
    requires
        gop.wf(),
        0 <= row < gop.rows,
        0 <= column < gop.columns,
        0 <= y < CELL,
    ensures
        0 <= row * CELL + y < gop.rows * CELL <= gop.size,
        0 <= (row * CELL + y) * gop.stride <= gop.size,
        0 <= offset(gop.stride as int, row, column, y, 0),
        offset(gop.stride as int, row, column, y, 0) + CELL <= gop.size,
{
    let (line, stride) = (row * CELL + y, gop.stride as int);
    assert((line + 1) * stride <= gop.rows * CELL * stride) by (nonlinear_arith)
        requires
            line + 1 <= gop.rows * CELL,
            0 <= stride,
    ;
    assert((line + 1) * stride == line * stride + stride) by (nonlinear_arith);
    assert(0 <= line * stride) by (nonlinear_arith)
        requires
            0 <= line,
            0 <= stride,
    ;
    assert(gop.rows * CELL <= gop.rows * CELL * stride) by (nonlinear_arith)
        requires
            0 <= gop.rows,
            1 <= stride,
    ;
}

} // verus!
