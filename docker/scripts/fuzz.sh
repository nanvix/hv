#!/usr/bin/env bash
# Builds a fuzz target from fuzz/ with cargo-fuzz and runs it, or minimizes an input that it
# failed on (`cargo xtask fuzz`). docker/README.md has the contract.
#
#   fuzz.sh run <target> <seconds> [flag...]    fuzz for <seconds>, with libFuzzer's <flag>s; failing
#                                               inputs go to /out/fuzz/<target>/
#   fuzz.sh tmin <target> <artifact> <seconds> [flag...]
#                                               minimize <artifact>, a file under /out/fuzz/<target>/,
#                                               for <seconds>, with the same <flag>s
set -euo pipefail
source /src/docker/scripts/lib.sh

mode=$1
target=$2
toolchain=$(pin fuzz nightly)
cargo_fuzz=$(pin fuzz cargo-fuzz)

# /src is read-only, so the nightly, cargo-fuzz, Cargo's downloads, and the build live in the cache
# volume. The tools install when the pinned ones aren't there: cargo-fuzz has one path whatever its
# version, so the check asks the installed one for its version.
export RUSTUP_HOME=/cache/fuzz/rustup CARGO_HOME=/cache/fuzz/cargo
export CARGO_TARGET_DIR=/cache/fuzz/target CARGO_BUILD_JOBS="${HV_JOBS:-8}"
export PATH="$CARGO_HOME/bin:$PATH"
if ! rustup run "$toolchain" cargo --version >/dev/null 2>&1; then
    rustup toolchain install "$toolchain" --profile minimal --no-self-update
fi
if ! cargo "+$toolchain" fuzz --version 2>/dev/null | grep -qxF "cargo-fuzz $cargo_fuzz"; then
    cargo "+$toolchain" install cargo-fuzz --version "$cargo_fuzz" --locked --force
fi

# Debug assertions, as in hv's dev builds, so that an arithmetic overflow fails too.
cd /src
cargo "+$toolchain" fuzz build "$target" --fuzz-dir /src/fuzz --debug-assertions
binary="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release/$target"
out="/out/fuzz/$target"
mkdir -p "$out"

case $mode in
run)
    seconds=$3
    # The flags that fuzz/Cargo.toml's [package.metadata.flags] gives the target.
    flags=("${@:4}")
    # The corpus grows in the cache volume. libFuzzer also reads the seeds in fuzz/corpus/<target>/
    # in place, and writes what it adds to the first directory only.
    corpus="/cache/fuzz/corpus/$target"
    mkdir -p "$corpus"
    seeds=()
    if [[ -d /src/fuzz/corpus/$target ]]; then
        seeds=("/src/fuzz/corpus/$target")
    fi
    "$binary" -artifact_prefix="$out/" -max_total_time="$seconds" -timeout=10 \
        -print_final_stats=1 "${flags[@]}" "$corpus" "${seeds[@]}"
    ;;
tmin)
    artifact=$3
    seconds=$4
    # The same flags as the runs', so that the input fails the same way.
    flags=("${@:5}")
    minimized="$out/minimized-$(basename "$artifact")"
    "$binary" -minimize_crash=1 -max_total_time="$seconds" -exact_artifact_path="$minimized" \
        "${flags[@]}" "$artifact"
    echo "the minimized input is $minimized"
    ;;
*)
    echo "error: unknown mode $mode: run or tmin" >&2
    exit 1
    ;;
esac
