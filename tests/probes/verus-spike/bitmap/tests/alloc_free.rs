// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Drives the allocator through a pseudo-random sequence of allocations and frees, and checks it
//! against a model.
use verus_spike_bitmap::bitmap::FrameBitmap;

const FRAMES: usize = 200;

#[test]
fn matches_a_model_under_random_alloc_and_free() {
    let mut bitmap = FrameBitmap::new(FRAMES);
    let mut model = [false; FRAMES];
    let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
    for _ in 0..10_000 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let frame = (seed % FRAMES as u64) as usize;
        if model[frame] {
            bitmap.free(frame);
            model[frame] = false;
        } else if let Some(allocated) = bitmap.alloc() {
            assert!(!model[allocated], "frame {allocated} was handed out twice");
            model[allocated] = true;
        }
        let free = model.iter().filter(|&&allocated| !allocated).count();
        assert_eq!(bitmap.free_count(), free);
        assert_eq!(bitmap.is_allocated(frame), model[frame]);
    }
}
