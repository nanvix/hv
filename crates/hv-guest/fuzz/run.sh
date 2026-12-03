#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Runs the hv-guest fuzz target in an Azure Linux 4 container; README.md has the docker command.
# Usage: run.sh <seconds> [jobs]. The jobs (4 by default) run in parallel and share one corpus.
# Exits non-zero if a job fails or finds a crash, a timeout, an OOM, or a leak. libFuzzer's slow-unit
# reports (inputs that took more than 10 s, usually because the machine stalled) are counted
# separately.
set -euo pipefail
shopt -s nullglob

seconds=${1:?usage: run.sh <seconds> [jobs]}
jobs=${2:-4}
# libFuzzer runs without a time limit for 0 seconds, and no job would run for 0 jobs.
for count in "$seconds" "$jobs"; do
    if ! [[ $count =~ ^[1-9][0-9]*$ ]]; then
        echo "run.sh: the seconds and the jobs must be positive integers, not '$count'" >&2
        exit 2
    fi
done

# Prints the value of key $2 in section [$1] of tools/versions.toml.
pin() {
    local section="" line
    while IFS= read -r line; do
        case $line in
        "["*"]") section=$line ;;
        "$2 = "*) if [ "$section" = "[$1]" ]; then
            line=${line#*\"}
            echo "${line%%\"*}"
            return
        fi ;;
        esac
    done </src/tools/versions.toml
    echo "no $2 in [$1] of tools/versions.toml" >&2
    return 1
}

export RUSTUP_HOME=/cache/rustup CARGO_HOME=/cache/cargo CARGO_TARGET_DIR=/work/target
export PATH=$CARGO_HOME/bin:$PATH
nightly=$(pin fuzz nightly)
cargo_fuzz=$(pin fuzz cargo-fuzz)

dnf5 -y -q install --setopt=install_weak_deps=False gcc gcc-c++ tar
if [ ! -x "$CARGO_HOME/bin/rustup" ]; then
    curl -fsSLo /tmp/rustup-init \
        "https://static.rust-lang.org/rustup/archive/$(pin azurelinux rustup)/x86_64-unknown-linux-gnu/rustup-init"
    echo "$(pin azurelinux rustup-init-sha256)  /tmp/rustup-init" | sha256sum -c -
    chmod +x /tmp/rustup-init
    /tmp/rustup-init -y -q --no-modify-path --profile minimal --default-toolchain none
fi
rustup toolchain install "$nightly" --profile minimal --no-self-update
cargo "+$nightly" fuzz --version | grep -qF "cargo-fuzz $cargo_fuzz" ||
    cargo "+$nightly" install cargo-fuzz --version "$cargo_fuzz" --locked

# A writable copy of the sources, without the host's build outputs.
rm -rf /work/src && mkdir -p /work/src
tar -C /src --exclude=./target --exclude=./.git -cf - . | tar -C /work/src -xf -
cd /work/src/crates/hv-guest/fuzz
cargo "+$nightly" fuzz build

# An input is 64 words of memory and about 50 values for the scenario: at most 1 KiB, from the start.
rm -rf /out/differential /out/differential-*.log
mkdir -p /work/corpus/differential /out/differential
pids=()
for job in $(seq "$jobs"); do
    cargo "+$nightly" fuzz run differential /work/corpus/differential -- \
        -max_total_time="$seconds" -max_len=1024 -len_control=0 \
        -artifact_prefix=/out/differential/ -print_final_stats=1 \
        >"/out/differential-$job.log" 2>&1 &
    pids+=($!)
done

status=0
for i in "${!pids[@]}"; do
    log=/out/differential-$((i + 1)).log
    wait "${pids[$i]}" || status=1
    runs=$(grep -m1 -oP 'stat::number_of_executed_units: *\K[0-9]+' "$log" || echo "?")
    echo "job $((i + 1)): $runs runs"
done
findings=$(find /out/differential -type f ! -name 'slow-unit-*' | wc -l)
slow=$(find /out/differential -type f -name 'slow-unit-*' | wc -l)
[ "$findings" -eq 0 ] || status=1
echo "differential: $findings findings, $slow slow units, corpus $(ls /work/corpus/differential | wc -l)"
exit $status
