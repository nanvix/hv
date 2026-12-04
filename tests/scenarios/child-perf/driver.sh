#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-perf scenario's driver (tests/scenarios/child-perf.toml; docs/perf.md). The root's
# command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its own. Once
# the root has booted and hvdrv has found hv, it runs the exit-latency microbenchmarks, perf-payload
# under `hv-testvmm --bench`, then the guest-memory benchmark, `hv-testvmm --bench-map`, and writes
# their `perf:` lines to the root's kernel log, with the exits' medians in nanoseconds. It ends the
# run through isa-debug-exit: 0x30 once both have run, and 0x31 after a line that says what failed.
# The numbers are results to record, not checks.
#
# Usage: driver.sh child-perf
set -uo pipefail

scenario=child-perf
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
fail_code=1
# shellcheck source=tests/scenarios/lib/hv-test.sh
source "$esp/lib/hv-test.sh"
# The last benchmark's output.
out=

# bench <what> <command>...: runs a benchmark, writes its `perf:` lines to the kernel log, and
# fails the run unless the benchmark succeeds.
bench() {
    local what=$1 status line
    shift
    out=$("$@" 2>&1)
    status=$?
    while IFS= read -r line; do
        if [[ $line == perf:* ]]; then
            say "$line"
        fi
    done <<<"$out"
    if ((status != 0)); then
        fail "$what exited with status $status: $(tail -n 3 <<<"$out" | paste -s -d '|')"
    fi
}

# nanoseconds <metric>...: writes each metric's median in the last benchmark's output in
# nanoseconds, from the TSC's frequency that hv-testvmm printed.
nanoseconds() {
    local metric hz line
    if [[ ! $out =~ perf:\ tsc-frequency\ hz=([0-9]+) ]]; then
        fail "no TSC frequency in hv-testvmm's output"
    fi
    hz=${BASH_REMATCH[1]}
    for metric in "$@"; do
        line=$(grep -E "^perf: $metric n=" <<<"$out")
        if [[ ! $line =~ median=([0-9]+) ]]; then
            fail "no median for $metric"
        fi
        say "median of $metric: $((BASH_REMATCH[1] * 1000000000 / hz)) ns"
    done
}

root_booted
need_hv
if [[ ! -r $esp/perf-payload.bin ]]; then
    fail "no perf-payload.bin on hv's ESP"
fi
bench "hv-testvmm --bench" hv-testvmm --memory-mib 16 --bench "$esp/perf-payload.bin"
# An exit that hv completes, then two that it forwards to the VMM, as the child and the root see
# them.
nanoseconds cpuid pio mmio run-vp-pio run-vp-mmio
bench "hv-testvmm --bench-map" hv-testvmm --bench-map 256
say passed
finish 0
