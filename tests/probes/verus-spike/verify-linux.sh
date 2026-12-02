#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Verifies the sample crate with the Verus Linux release in the pinned Azure Linux 4 image, and times
# three runs: the first (cold, with an empty target directory: vstd and the crate), one that
# re-verifies only the crate, and one with nothing to do. Runs as root in a throwaway container, with
# the repository at /src; docs/verification.md has the docker command. Every download is pinned, with
# its SHA-256, in tools/versions.toml.
set -euo pipefail

# Prints the value of key $2 in table [$1] of tools/versions.toml.
pin() {
    sed -n "/^\[$1\]\$/,/^\[/s/^$2 = \"\(.*\)\"\$/\1/p" /src/tools/versions.toml
}

export PATH="/root/.cargo/bin:$PATH"
dnf5 -y -q install --setopt=install_weak_deps=False gcc unzip >/dev/null
if ! command -v rustup >/dev/null; then
    curl -fsSLo /tmp/rustup-init \
        "https://static.rust-lang.org/rustup/archive/$(pin azurelinux rustup)/x86_64-unknown-linux-gnu/rustup-init"
    echo "$(pin azurelinux rustup-init-sha256)  /tmp/rustup-init" | sha256sum -c -
    chmod +x /tmp/rustup-init
    /tmp/rustup-init -y -q --no-modify-path --profile minimal --default-toolchain none
fi

curl -fsSLo /tmp/verus.zip \
    "https://github.com/verus-lang/verus/releases/download/$(pin verus release-tag)/$(pin verus linux-asset)"
echo "$(pin verus linux-sha256)  /tmp/verus.zip" | sha256sum -c -
rm -rf /opt/verus && mkdir -p /opt/verus && unzip -qq /tmp/verus.zip -d /opt/verus
export PATH="/opt/verus/verus-x86-linux:$PATH" VERUS_Z3_PATH=/opt/verus/verus-x86-linux/z3
export CARGO_TARGET_DIR=/target
mkdir -p "$CARGO_TARGET_DIR" && find "$CARGO_TARGET_DIR" -mindepth 1 -delete
cd /src
rustup toolchain install --no-self-update
verus --version

run() {
    local start=$SECONDS
    cargo verus verify -p verus-spike-bitmap --locked --check-toolchain --fwd-verus-args-to roots \
        --target x86_64-unknown-none -j "${HV_JOBS:-8}" -- --rlimit 10 "$@"
    echo "elapsed: $((SECONDS - start)) s"
}
run
run --time
run --time
