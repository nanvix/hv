#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds OpenVMM from the third_party/openvmm submodule with hv's backend (the virt_hv feature,
# which OpenVMM's default features don't include), and installs the stripped binary and its debug
# info in <output-dir>.
# openvmm-hv's build.sh packages them, and docker/scripts/openvmm.sh (cargo xtask openvmm)
# publishes them to /out. Living here, the build's steps are among the inputs that rpms.sh hashes.
#
# Usage: build-openvmm.sh <rust-toolchain> <output-dir>    (runs in the build container)
set -euo pipefail

toolchain=$1
out=$2
source_dir=/src/third_party/openvmm
manifest="$source_dir/openvmm/openvmm/Cargo.toml"
if [[ ! -f "$manifest" ]]; then
    echo "error: $source_dir is empty; run 'git submodule update --init'" >&2
    exit 1
fi

# /src is read-only, so Cargo's downloads and build directory live in the cache volume.
export CARGO_HOME=/cache/openvmm/cargo CARGO_TARGET_DIR=/cache/openvmm/target
# OpenVMM's build script asks git for the checkout's revision, and on a CI runner another
# user owns the mounted tree.
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$source_dir"

cd "$source_dir"
cargo "+$toolchain" build --locked --release -j "${HV_JOBS:-8}" \
    --target x86_64-unknown-linux-gnu -p openvmm --features virt_hv

# Split the debug info out, as upstream's build does: the images get the stripped binary,
# and debuggers find openvmm.dbg through its debuglink.
release="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release"
objcopy --only-keep-debug "$release/openvmm" "$release/openvmm.dbg"
objcopy --strip-all --keep-section=.build_info --add-gnu-debuglink="$release/openvmm.dbg" \
    "$release/openvmm" "$release/openvmm.stripped"
install -D -m 0755 "$release/openvmm.stripped" "$out/openvmm"
install -D -m 0644 "$release/openvmm.dbg" "$out/openvmm.dbg"
