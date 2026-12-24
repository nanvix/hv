#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Helpers for the drivers that have OpenVMM save children and restore them, child-linux-snapshot's and
# child-snapshots'. A driver sources this after hv-test.sh, whose helpers these use.

# run_child <manifest> <partition> <option> <path> [<sed options>]: creates and starts the partition
# from the scenario's manifest, <manifest>.toml, with the partition's name, and OpenVMM's option and
# its path, in place of @NAME@, @OPTION@ and @PATH@, and with sed's changes.
run_child() {
    local source=$1.toml name=$2 option=$3 path=$4
    shift 4
    # shellcheck disable=SC2154 # The driver sets esp.
    sed -e "s/@NAME@/$name/" -e "s/@OPTION@/$option/" -e "s|@PATH@|$path|" "$@" \
        "$esp/$source" >"/run/hv-test/$name.toml" || fail "can't write /run/hv-test/$name.toml"
    hvctl create "/run/hv-test/$name.toml" || fail "hvctl create $name failed"
    hvctl start "$name" || fail "hvctl start $name failed"
}

# save <partition> <directory>: has the partition's OpenVMM save its child there. OpenVMM refuses
# that while hv has an event for the child's very next entry, so this tries it up to 5 times.
save() {
    local try answers deadline
    for try in {1..5}; do
        type_at "$1" "save-snapshot $2" || fail "can't type at $1's console"
        deadline=$((SECONDS + 60))
        while
            # OpenVMM's answers so far, one for each try.
            mapfile -t answers < <(output "$1" | grep -o -e 'snapshot saved' -e 'save-snapshot failed.*')
            ((${#answers[@]} < try))
        do
            ((SECONDS < deadline)) || fail "$1's OpenVMM saved nothing in 60 s: $(last "$1")"
            sleep 0.1
        done
        [[ ${answers[-1]} != "snapshot saved" ]] || return 0
        say "$1's OpenVMM refused try $try: ${answers[-1]}"
        type_at "$1" resume
        sleep 1
    done
    fail "$1's OpenVMM refused every try"
}
