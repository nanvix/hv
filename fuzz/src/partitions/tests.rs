// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use arbitrary::{Arbitrary, Unstructured};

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
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/hypercalls");
    for (name, input) in seeds() {
        let file = fs::read(dir.join(name)).ok();
        assert_eq!(
            file,
            Some(input.to_bytes()),
            "corpus/hypercalls/{name} is stale: `cargo run --manifest-path fuzz/Cargo.toml \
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
