#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Runs the hv-acpi fuzz targets in an Azure Linux 4 container; README.md has the docker command.
# Usage: run.sh <seconds per target> [target...]. Every target runs in parallel, seeded with the
# matching QEMU fixtures. Exits non-zero if a target fails or finds a crash, a timeout, an OOM, or a
# leak. libFuzzer's slow-unit reports (inputs that took more than 10 s, usually because the machine
# stalled) are counted separately.
set -euo pipefail
shopt -s nullglob

seconds=${1:?usage: run.sh <seconds per target> [target...]}
shift
targets=("$@")
[ ${#targets[@]} -gt 0 ] || targets=(rsdp rsdt xsdt dmar madt fadt mcfg hpet srat)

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
cd /work/src/crates/hv-acpi/fuzz
cargo "+$nightly" fuzz build

declare -A fixture=([rsdp]=RSDP [rsdt]=RSDT [xsdt]=XSDT [dmar]=DMAR [madt]=APIC [fadt]=FACP
    [mcfg]=MCFG [hpet]=HPET [srat]=SRAT)
mkdir -p /out
pids=()
for target in "${targets[@]}"; do
    rm -rf "/out/$target"
    mkdir -p "/work/corpus/$target" "/out/$target"
    for seed in ../tests/fixtures/*/"${fixture[$target]}.dat"; do
        cp "$seed" "/work/corpus/$target/$(basename "$(dirname "$seed")").dat"
    done
    cargo "+$nightly" fuzz run "$target" "/work/corpus/$target" -- \
        -max_total_time="$seconds" -artifact_prefix="/out/$target/" -print_final_stats=1 \
        >"/out/$target.log" 2>&1 &
    pids+=($!)
done

status=0
for i in "${!targets[@]}"; do
    target=${targets[$i]}
    wait "${pids[$i]}" || status=1
    runs=$(grep -m1 -oP 'stat::number_of_executed_units: *\K[0-9]+' "/out/$target.log" || echo "?")
    findings=$(find "/out/$target" -type f ! -name 'slow-unit-*' | wc -l)
    slow=$(find "/out/$target" -type f -name 'slow-unit-*' | wc -l)
    [ "$findings" -eq 0 ] || status=1
    echo "$target: $runs runs, $findings findings, $slow slow units, corpus $(ls "/work/corpus/$target" | wc -l)"
done
exit $status
