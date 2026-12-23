# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# timeouts.sh for runs under KVM ([esp.kvm-files]) of child-linux, child-linux-smp,
# child-linux-smp-stagea, child-linux-concurrent, children-smt-on, svm-children-smt-on, and
# child-linux-snapshot and its SVM twin, whose drivers' children run the minimal child's kernel at
# 100 Hz and are given their TSC's rate. On the KVM lane's Intel jobs, those
# of child-linux, child-linux-smp, and child-linux-concurrent pass in 50 to 171 s (docs/ci.md, "The
# KVM lane"). The other child scenarios keep timeouts-kvm.sh's longer wait.
# child-snapshots and its SVM twin, whose children are bare-metal payloads, take this file too.
# shellcheck disable=SC2034 # The driver reads it.
timeout_scale=2
