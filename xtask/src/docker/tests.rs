// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use super::{BUILD_ARGS, tag};

#[test]
fn the_tag_digests_the_dockerfile_and_the_build_arguments() {
    // printf 'FROM scratch\nA=1\nB=x@y\n' | sha256sum
    let args = ["A=1".to_owned(), "B=x@y".to_owned()];
    assert_eq!(tag(b"FROM scratch\n", &args), "hv-build:605f7fdf0fdc");
}

#[test]
fn every_dockerfile_argument_has_a_pin() {
    let dockerfile = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docker/Dockerfile");
    let dockerfile = fs::read_to_string(dockerfile).unwrap();
    let declared: BTreeSet<_> = (dockerfile.lines())
        .filter_map(|line| line.trim().strip_prefix("ARG "))
        .map(|arg| arg.split(['=', ' ']).next().unwrap())
        .collect();
    let passed: BTreeSet<_> = BUILD_ARGS.iter().map(|(name, _)| *name).collect();
    assert_eq!(declared, passed);
}
