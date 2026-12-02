#!/usr/bin/env bash
# Verifies the sample crate with the Verus Linux release in the pinned Azure Linux 4 image, and times
# three runs: the first (cold with a new target volume: vstd and the crate), one that re-verifies only
# the crate, and one with nothing to do. Runs as root in a throwaway container; docs/verification.md
# has the docker command.
set -euo pipefail

verus_zip=$1
rustup_version=$2
rustup_sha256=$3

export PATH="/root/.cargo/bin:$PATH"
dnf5 -y -q install --setopt=install_weak_deps=False gcc unzip >/dev/null
if ! command -v rustup >/dev/null; then
    curl -fsSLo /tmp/rustup-init \
        "https://static.rust-lang.org/rustup/archive/${rustup_version}/x86_64-unknown-linux-gnu/rustup-init"
    echo "${rustup_sha256}  /tmp/rustup-init" | sha256sum -c -
    chmod +x /tmp/rustup-init
    /tmp/rustup-init -y -q --no-modify-path --profile minimal --default-toolchain none
fi

rm -rf /opt/verus && mkdir -p /opt/verus && unzip -qq "$verus_zip" -d /opt/verus
export PATH="/opt/verus/verus-x86-linux:$PATH" VERUS_Z3_PATH=/opt/verus/verus-x86-linux/z3
export CARGO_TARGET_DIR=/target
cd /src
rustup toolchain install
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