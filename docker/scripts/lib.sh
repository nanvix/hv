# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Helpers for the build-container scripts (docker/README.md); source this file.

# pin <section> <key>: prints a pinned value from tools/versions.toml.
pin() {
    python3 -c 'import sys, tomllib
with open("/src/tools/versions.toml", "rb") as f:
    print(tomllib.load(f)[sys.argv[1]][sys.argv[2]])' "$1" "$2"
}
