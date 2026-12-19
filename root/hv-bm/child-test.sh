#!/bin/sh
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The bare-metal stick's child tests (docs/bare-metal.md, "Tests"): hv-tools-tests installs this
# program as /usr/libexec/hv/bm/<test> for each of them, and the runner starts it as
# `<test> --out <dir>` on a boot of hv. It runs the driver of the scenario of the same name
# (tests/scenarios/<test>.toml), with the files that the scenario puts on hv's ESP, which
# hv-tools-tests keeps in the same layout, in the tree below: /run/hv-esp points at the tree, where
# the driver and the partitions' manifests find them. The driver's helpers (lib/hv-test.sh) see
# HV_BM_STAGE, which the runner sets: they print the driver's lines, end the test with its status,
# never write port 0xf4, and leave no partition behind, saving each one's output in <dir>.
set -u

test=${0##*/}
# The tree; the child-tests-stick scenario puts one on hv's ESP, which it mounts at /run/hv-esp.
tree=${HV_TEST_TREE:-/usr/lib/hv/tests/esp}

fail() {
    echo "$test: $*"
    exit 1
}

if [ "${1-}" != --out ] || [ -z "${2-}" ]; then
    fail "usage: $test --out <dir>"
fi
[ "${HV_BM_STAGE-}" = hv ] || fail "a child test needs hv, and this is a ${HV_BM_STAGE:-plain} boot"
for file in "$test.sh" lib/hv-test.sh; do
    [ -r "$tree/hv-test/$file" ] || fail "no $file in $tree/hv-test"
done
if [ "$tree" != /run/hv-esp ]; then
    [ ! -e /run/hv-esp ] || [ -L /run/hv-esp ] || fail "/run/hv-esp is there, and not a link"
    ln -sfn "$tree" /run/hv-esp || fail "can't point /run/hv-esp at $tree"
fi
HV_TEST_OUT=$2
export HV_TEST_OUT
exec bash "/run/hv-esp/hv-test/$test.sh" "$test"
