// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bytes that libFuzzer passes for a target's input: the inverse of the decoding that
//! `arbitrary` 1.5 derives, where an integer is its little-endian bytes, a `bool` its low bit, an
//! `Option` a `bool` and then its value if it has one, an enum's variant the `u32` that scales to
//! the variant's index, and a `Vec` its elements, each after a `true`, then a `false`. The seed
//! corpora are written with it, and the targets' tests check that each seed decodes back into its
//! input.

/// The bytes that `arbitrary`'s derived decoding reads back as what was written.
#[derive(Default)]
pub(crate) struct Encoder(pub(crate) Vec<u8>);

impl Encoder {
    pub(crate) fn u8(&mut self, value: u8) {
        self.0.push(value);
    }

    pub(crate) fn u16(&mut self, value: u16) {
        self.0.extend(value.to_le_bytes());
    }

    pub(crate) fn u32(&mut self, value: u32) {
        self.0.extend(value.to_le_bytes());
    }

    pub(crate) fn u64(&mut self, value: u64) {
        self.0.extend(value.to_le_bytes());
    }

    pub(crate) fn bool(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    /// Variant `index` of an enum of `count` variants: the least `u32` that the derived decoding
    /// scales to it, `(u32 * count) >> 32`.
    pub(crate) fn variant(&mut self, index: u64, count: u64) {
        let value = (index << 32).div_ceil(count);
        self.u32(u32::try_from(value).expect("a variant's index is below the count"));
    }

    /// `items`, each after a `true`, then a `false`.
    pub(crate) fn items<T>(&mut self, items: &[T], encode: impl Fn(&T, &mut Self)) {
        for item in items {
            self.bool(true);
            encode(item, self);
        }
        self.bool(false);
    }

    /// `value`: a `true` and the value, or a `false`.
    pub(crate) fn option<T>(&mut self, value: &Option<T>, encode: impl Fn(&T, &mut Self)) {
        self.bool(value.is_some());
        if let Some(value) = value {
            encode(value, self);
        }
    }
}
