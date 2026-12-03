#!/usr/bin/env bash
# Builds OpenVMM from the third_party/openvmm submodule, with hv's backend once the
# pinned fork has it, and copies the binary and its debug info to /out: openvmm-hv's
# build-openvmm.sh, as `cargo xtask rpms` runs it. docker/README.md has the contract.
set -euo pipefail
source /src/docker/scripts/lib.sh

bash /src/packaging/rpm/openvmm-hv/build-openvmm.sh "$(pin openvmm rust-toolchain)" /out
