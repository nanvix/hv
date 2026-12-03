// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::local_actions;

#[test]
fn local_actions_turn_into_relative_paths_in_place() {
    let workflow = "\
steps:
  - uses: $/.github/actions/changes
    id: changes
  - name: Set up
    uses: \"$/.github/actions/setup-rust\"\r
  - uses: actions/checkout@3d3c42e5 # v7.0.1
  - run: echo uses: $/elsewhere
jobs:
  call:
    uses: $/.github/workflows/reusable.yml";
    let local = local_actions(workflow);
    assert_eq!(
        local,
        "\
steps:
  - uses: ./.github/actions/changes
    id: changes
  - name: Set up
    uses: \"./.github/actions/setup-rust\"\r
  - uses: actions/checkout@3d3c42e5 # v7.0.1
  - run: echo uses: $/elsewhere
jobs:
  call:
    uses: ./.github/workflows/reusable.yml"
    );
    assert_eq!(local.len(), workflow.len());
}
