// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::FrameBitmap;

#[test]
fn new_bitmap_has_every_frame_free() {
    for frames in [0, 1, 63, 64, 65, 200] {
        let bitmap = FrameBitmap::new(frames);
        assert_eq!(bitmap.frames(), frames);
        assert_eq!(bitmap.free_count(), frames);
        assert!((0..frames).all(|frame| !bitmap.is_allocated(frame)));
    }
}

#[test]
fn alloc_hands_out_each_frame_once() {
    let mut bitmap = FrameBitmap::new(70);
    for frame in 0..70 {
        assert_eq!(bitmap.alloc(), Some(frame));
        assert!(bitmap.is_allocated(frame));
    }
    assert_eq!(bitmap.alloc(), None);
    assert_eq!(bitmap.free_count(), 0);
}

#[test]
fn free_returns_the_frame_to_the_pool() {
    let mut bitmap = FrameBitmap::new(128);
    while bitmap.alloc().is_some() {}
    bitmap.free(77);
    assert!(!bitmap.is_allocated(77));
    assert_eq!(bitmap.free_count(), 1);
    assert_eq!(bitmap.alloc(), Some(77));
    assert_eq!(bitmap.alloc(), None);
}
