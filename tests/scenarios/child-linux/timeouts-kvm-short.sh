# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# timeouts.sh for runs under KVM ([esp.kvm-files]) of child-linux, child-linux-smp, and
# child-linux-concurrent, whose minimal children, at 100 Hz and given their TSC's rate, pass in
# 50 to 171 s on the KVM lane's Intel jobs (docs/ci.md, "The KVM lane"). The other child
# scenarios keep timeouts-kvm.sh's longer wait.
# shellcheck disable=SC2034 # The driver reads it.
timeout_scale=2
