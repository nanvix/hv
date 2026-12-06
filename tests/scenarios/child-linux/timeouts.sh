# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child scenarios' driver (driver.sh) sources this from hv's ESP as hv-test/timeouts.sh, and
# multiplies how long each child may take to be up by `timeout_scale`. A run under KVM gets
# timeouts-kvm.sh there instead ([esp.kvm-files]).
# shellcheck disable=SC2034 # The driver reads it.
timeout_scale=1
