# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# timeouts.sh for runs under KVM ([esp.kvm-files]). Under the KVM lane's nesting, each of a child's
# exits that goes to the root costs milliseconds, and the minimal child took 6 to 7.5 minutes to be
# up, against 300 s (run 47624504950; docs/ci.md, "The KVM lane").
# shellcheck disable=SC2034 # The driver reads it.
timeout_scale=4
