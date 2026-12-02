#!/usr/bin/env bash
# Builds OpenVMM from the third_party/openvmm submodule, with hv's backend once the
# pinned fork has it, and copies the binary and its debug info to /out.
# docker/README.md has the contract.
set -euo pipefail

source_dir=/src/third_party/openvmm
manifest="$source_dir/openvmm/openvmm/Cargo.toml"
if [[ ! -f "$manifest" ]]; then
    echo "error: $source_dir is empty; run 'git submodule update --init'" >&2
    exit 1
fi

toolchain=$(python3 -c '
import tomllib
with open("/src/tools/versions.toml", "rb") as f:
    print(tomllib.load(f)["openvmm"]["rust-toolchain"])')

features=()
if python3 -c '
import sys, tomllib
with open(sys.argv[1], "rb") as f:
    sys.exit(0 if "virt_hv" in tomllib.load(f).get("features", {}) else 1)' "$manifest"; then
    features=(--features virt_hv)
else
    echo "note: the pinned OpenVMM has no virt_hv feature yet; building without it" >&2
fi

# /src is read-only, so Cargo's downloads and build directory live in the cache volume.
export CARGO_HOME=/cache/openvmm/cargo CARGO_TARGET_DIR=/cache/openvmm/target
# OpenVMM's build script asks git for the checkout's revision, and on a CI runner another
# user owns the mounted tree.
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$source_dir"

cd "$source_dir"
cargo "+$toolchain" build --locked --release -j "${HV_JOBS:-8}" \
    --target x86_64-unknown-linux-gnu -p openvmm "${features[@]}"

# Split the debug info out, as upstream's build does: the images get the stripped binary,
# and debuggers find openvmm.dbg through its debuglink.
release="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release"
objcopy --only-keep-debug "$release/openvmm" "$release/openvmm.dbg"
objcopy --strip-all --keep-section=.build_info --add-gnu-debuglink="$release/openvmm.dbg" \
    "$release/openvmm" "$release/openvmm.stripped"
install -D -m 0755 "$release/openvmm.stripped" /out/openvmm
install -D -m 0644 "$release/openvmm.dbg" /out/openvmm.dbg
