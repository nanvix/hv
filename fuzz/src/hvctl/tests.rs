// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use arbitrary::{Arbitrary, Unstructured};

use super::seeds::access;
use super::{Input, run, seeds};

#[test]
fn every_seed_decodes_into_its_input() {
    for (name, input) in seeds() {
        let bytes = input.to_bytes();
        let decoded = Input::arbitrary_take_rest(Unstructured::new(&bytes)).unwrap();
        assert_eq!(decoded, input, "{name}");
    }
}

#[test]
fn the_seed_corpus_is_up_to_date() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/hvctl-config");
    for (name, input) in seeds() {
        let file = fs::read(dir.join(name)).ok();
        assert_eq!(
            file,
            Some(input.to_bytes()),
            "corpus/hvctl-config/{name} is stale: `cargo run --manifest-path fuzz/Cargo.toml \
             --no-default-features --example seeds` writes it"
        );
    }
}

#[test]
fn every_seed_runs() {
    for (_, input) in seeds() {
        run(input);
    }
}

/// The table holds on reset, on Linux's enumeration and MSI-X setup, on all ones at every width
/// and offset, and with the largest window and table.
#[test]
fn the_contract_holds_on_fixed_inputs() {
    let linux = vec![
        access(0x00, 4, None),
        access(0x04, 2, Some(0x6)),
        access(0x0d, 1, Some(0x40)),
        access(0x10, 4, Some(u32::MAX)),
        access(0x10, 4, Some(0x7ffe_c000)),
        access(0x34, 1, None),
        access(0x42, 2, Some(0xc000)),
        access(0x04, 2, Some(0x406)),
        access(0x42, 2, Some(0x8000)),
        access(0x3c, 1, Some(0x0b)),
    ];
    // A run takes 256 accesses at most: all ones at 64 offsets and every width, per input.
    let ones = (0..0x1000u16).step_by(64).map(|start| {
        let offsets = start..start + 64;
        let accesses = offsets.flat_map(|offset| [1, 2, 4].map(|size| (offset, size)));
        (
            u64::MAX,
            255,
            accesses
                .map(|(o, s)| access(o, s, Some(u32::MAX)))
                .collect(),
        )
    });
    let inputs = [
        (0x7ffe_c000, 4, Vec::new()),
        (0x7ffe_c000, 4, linux),
        (
            0,
            0,
            vec![access(0x13, 1, Some(0xff)), access(0xfff, 4, None)],
        ),
    ];
    for (window, entries, accesses) in inputs.into_iter().chain(ones) {
        run(Input {
            window,
            entries,
            accesses,
        });
    }
}
