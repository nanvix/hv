// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::FrameBitmap;

#[test]
fn new_bitmap_has_every_frame_free() {
    for frames in [0, 1, 63, 64, 65, 200] {
        let bitmap = FrameBitmap::new(frames);
        assert_eq!(bitmap.frames(), frames);
        assert!((0..frames).all(|frame| !bitmap.is_allocated(frame)));
    }
}
