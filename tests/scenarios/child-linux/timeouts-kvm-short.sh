# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# timeouts.sh for runs under KVM ([esp.kvm-files]) of child-linux, child-linux-smp,
# child-linux-smp-stagea, child-linux-concurrent, children-4x, children-smt-on, svm-children-smt-on,
# child-linux-apic-timer and its SVM twin, and svm-child-linux-snapshot, whose drivers' children run
# the minimal child's kernel at 100 Hz and are given their TSC's rate, and of child-snapshots and
# svm-child-snapshots, whose children are the root test payloads. On the KVM lane's Intel jobs, those
# of child-linux, child-linux-smp, and child-linux-concurrent pass in 50 to 171 s (docs/ci.md, "The
# KVM lane"), and children-4x's in 190 s at most. The other child scenarios keep timeouts-kvm.sh's
# longer wait.
# shellcheck disable=SC2034 # The driver reads it.
timeout_scale=2
