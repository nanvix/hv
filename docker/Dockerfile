# syntax=docker/dockerfile:1
# check=skip=InvalidDefaultArgInFrom
# hv's Linux-side build image: kernel-hv and the other RPMs, OpenVMM, and the
# Linux image tooling. Every build argument comes from tools/versions.toml;
# docker/README.md has the mapping and the container contract.
ARG BUILD_IMAGE
FROM ${BUILD_IMAGE}

ARG KERNEL_RUST
ARG KERNEL_LLVM
ARG BINDGEN_CLI
ARG RUSTUP
ARG RUSTUP_INIT_SHA256
ARG RUST_TOOLCHAIN

# The kernel's Rust toolchain (version-locked: kernel-hv and out-of-tree Rust
# modules must use the identical rustc and bindgen), the kernel-hv
# BuildRequires, the image tooling, and OpenVMM's build dependencies.
RUN dnf5 -y install --setopt=install_weak_deps=False \
        "rust-${KERNEL_RUST}" "rust-src-${KERNEL_RUST}" "cargo-${KERNEL_RUST}" \
        "rustfmt-${KERNEL_RUST}" "clippy-${KERNEL_RUST}" "bindgen-cli-${BINDGEN_CLI}" \
        "clang-${KERNEL_LLVM}" "llvm-${KERNEL_LLVM}" "lld-${KERNEL_LLVM}" \
        autoconf automake bc binutils bison bzip2 diffutils dwarves elfutils \
        elfutils-devel findutils flex gawk gcc gcc-c++ git-core glibc-static \
        hmaccalc hostname kernel-rpm-macros kmod libtool m4 make net-tools \
        nss-tools openssl openssl-devel perl-Carp perl-devel perl-generators \
        perl-interpreter pesign python3 python3-devel python3-pyyaml \
        redhat-rpm-config rpm-build tar which xz zstd \
        busybox cpio createrepo_c dosfstools e2fsprogs jq mtools util-linux \
        pkgconf-pkg-config protobuf-compiler protobuf-devel \
    && dnf5 versionlock add rust rust-std-static rust-src cargo rustfmt clippy \
        bindgen-cli clang clang-libs llvm llvm-libs lld \
    && dnf5 clean all

# rustup for the user-space toolchains that rust-toolchain.toml files pin.
# Its default toolchain is the system one above, so builds outside such a
# tree (the kernel, out-of-tree modules) get the kernel's rustc.
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH=/opt/cargo/bin:$PATH
RUN curl -fsSLo /tmp/rustup-init \
        "https://static.rust-lang.org/rustup/archive/${RUSTUP}/x86_64-unknown-linux-gnu/rustup-init" \
    && echo "${RUSTUP_INIT_SHA256}  /tmp/rustup-init" | sha256sum -c - \
    && chmod +x /tmp/rustup-init \
    && /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain none \
    && rm /tmp/rustup-init \
    && rustup toolchain link system /usr \
    && rustup default system \
    && rustup toolchain install "${RUST_TOOLCHAIN}" --profile minimal --no-self-update \
        --component rustfmt,clippy,llvm-tools \
        --target x86_64-unknown-none,x86_64-unknown-uefi \
    && rustc --version | grep -F "rustc ${KERNEL_RUST} " \
    && bindgen --version | grep -F "bindgen ${BINDGEN_CLI}" \
    && rustup run "${RUST_TOOLCHAIN}" rustc --version | grep -F "rustc ${RUST_TOOLCHAIN} "

# OpenVMM pins its own toolchain ([openvmm] in tools/versions.toml), and it builds
# with the distribution's protoc and OpenSSL, as upstream's distribution build does.
ENV PROTOC=/usr/bin/protoc OPENSSL_NO_VENDOR=1
# Declared here, so that bumping it doesn't invalidate the layers above.
ARG OPENVMM_RUST_TOOLCHAIN
RUN rustup toolchain install "${OPENVMM_RUST_TOOLCHAIN}" --profile minimal --no-self-update \
    && rustup run "${OPENVMM_RUST_TOOLCHAIN}" rustc --version \
        | grep -F "rustc ${OPENVMM_RUST_TOOLCHAIN} "
