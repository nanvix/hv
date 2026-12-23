# hvctl

`hvctl` manages hv's child partitions from the root partition (PLAN.md §4.9). Each partition has a
manifest, a TOML file in `/etc/hv/partitions`, and a systemd service, `hv-partition@<name>.service`, which
runs its VMM: OpenVMM with its hv backend, or `hv-testvmm` for flat test payloads. The VMM creates the
partition through hvdrv's `/dev/hv`, and the partition lives as long as the VMM's process: when it exits,
hvdrv tears the partition down. `hvctl`, `hv-testvmm`, and the service ship in the `hv-tools` RPM, and
`hv-tools-tests` adds the `child-payload` scenario's payload, partition, and driver
(`tests/scenarios/child-payload.toml`).

`hv-tools` also sets the root's `transparent_hugepage/shmem_enabled` to `advise`, through a tmpfiles.d file. OpenVMM's
guest RAM is a memfd that it advises for huge pages (`MADV_HUGEPAGE`), and the kernel gives a memfd 2 MiB folios only
from `advise` on. hvdrv sends hv each of those folios as one large page, rather than 512 pages of 4 KiB.

## Commands

All of them need root.

| Command | Effect |
|---|---|
| `hvctl list` | Lists the partitions whose manifests are installed: their names, VMMs, and states (`running`, `paused`, `starting`, `restarting`, `stopping`, `stopped`, or `failed`), with the VMM's process, for a failed one the VMM's exit status or the signal that killed it, and whether it reached its restart limit, and how many times systemd restarted the partition since it was last started ([restarts](#restarts)) |
| `hvctl create <file> [--start]` | Checks the manifest, installs it as `/etc/hv/partitions/<name>.toml` unless that partition exists, writes or removes hvctl's drop-in for its service as `on_reset` says ([restarts](#restarts)), enables the service if the manifest says `autostart`, and starts it with `--start`, as `hvctl start` does |
| `hvctl start <name>` | Checks the manifest, writes or removes hvctl's drop-in for the service as `on_reset` says, and starts the service, clearing a stopped or failed one's state first (`systemctl reset-failed`), its start limit and restart count included, so that a partition that reached its restart limit, or that was stopped while it waited to restart, starts again, and counts its restarts from zero. Unless the service runs already, its VMM will create a partition, so hvctl first refuses when hv holds as many children as it can (`partitions_max` in `hvctl stats`), which needs `/dev/hv`. The check is a courtesy, not a reservation: two starts can both pass it, and then hv refuses the later VMM's partition, and that service fails, as `hvctl list` shows |
| `hvctl stop <name>` | Stops the service: systemd sends the VMM `SIGTERM`, and the partition goes with it |
| `hvctl pause <name>`, `hvctl resume <name>` | Freezes and thaws the service's processes (`systemctl freeze`, `thaw`): hvdrv returns from a frozen VP thread's run, and the VP stays out of the CPU until the thread thaws |
| `hvctl destroy <name>` | Stops and disables the service, and removes the manifest and hvctl's drop-in for the service |
| `hvctl console <name>` | Follows the partition's console output, from the journal: its runs since `hvctl start` last started it, its restarts on the guest's resets included, or since the boot, for a partition that hvctl didn't start |
| `hvctl log [--follow]` | Prints hv's log, from the oldest byte that hv keeps, and marks where hv overwrote what it couldn't keep; `--follow` keeps printing what hv logs next |
| `hvctl stats` | Prints hv's counters: its children, and the most it can hold (`partitions_max`, one fewer than hv's partition limit, which counts the root; when hv reports the limit), the frames that the root deposited and how many hold no metadata, and the bytes that hv has logged. A partition's and a VP's counters go only to the VMM that created them, which owns its `/dev/hv` file |
| `hvctl stats --exits` | Prints the VM exits that hv has taken since it started, by VMX basic exit reason (SDM Vol. 3D, Appendix C): a line for each reason that the root's or the children's VPs exited for, with its number, its name (Linux's, where Linux names it), and the root's and the children's counts. Under SVM, hv counts each exit at the reason that VMX gives the same kind of exit, and a last line, `128 other`, counts the exits of a kind that VMX has no reason for, such as the SVM instructions; an hv from before that count reports none. While VPs run, the counts aren't a snapshot |
| `hvctl stats --frames` | Prints the census of the frames that hv's frame table covers, by owner, as `name value` lines: all of them (`frames`), then hv's (`hv`), the root's own RAM (`root`), the root RAM that a child also maps (`shared`, zero once no child maps any), the deposited pool frames that hold no metadata and those that do (`pool_free`, `pool_used`), and firmware memory and MMIO (`reserved`). The classes add up to `frames` |
| `hvctl exec <name>` | What the service runs: checks the manifest, pins itself to `vp_cpus`, gives itself a core-scheduling cookie of its own where the root's CPUs may have SMT siblings ([below](#core-scheduling)), and replaces itself with the VMM |

## Manifests

A manifest is a TOML file. Unknown keys are errors, and paths are absolute. OpenVMM reads disk and firmware
paths inside its option strings, so they can't hold `,`, `;`, `[`, or `]`.

| Key | Default | Meaning |
|---|---|---|
| `name` | The file's name | The partition's name: 1 to 64 ASCII letters, digits, `-`, and `_`, starting with a letter or a digit. An installed manifest's file is `<name>.toml` |
| `vmm` | `"openvmm"` | `"openvmm"` or `"testvmm"` |
| `vcpus` | 1 | The partition's VPs. `hv-testvmm` runs one |
| `memory_mib` | Required | The partition's RAM, in MiB |
| `vp_cpus` | All | The CPUs that the VMM's threads run on, such as `"4-5"` or `"2,6-7"`; pair them with `isolcpus` for dedicated cores |
| `autostart` | `false` | Whether the partition starts at boot |
| `on_reset` | `"stop"` | What the service does when the guest resets: `"stop"`, it fails with the VMM's status, or `"restart"`, systemd starts the partition again ([restarts](#restarts)) |
| `max_restarts` | 5 | The restart limit, from 1 to 100: within any hour, systemd starts the service at most `max_restarts + 1` times, the start that was asked for included, then fails it; only with `on_reset = "restart"` |
| `args` | None | More arguments for the VMM |
| `[boot] mode` | Required | `"direct"` or `"uefi"` with OpenVMM, `"flat"` with `hv-testvmm` |
| `[boot] kernel`, `initrd`, `cmdline` | | `direct`: the Linux kernel (required), its initramfs, and its command line |
| `[boot] firmware` | Required | `uefi`: the UEFI firmware, such as OpenVMM's `mu_msvm` build, which `openvmm-hv` installs as `/usr/share/openvmm/MSVM.fd` |
| `[boot] image` | Required | `flat`: the payload |
| `[[disk]] path`, `read_only` | | OpenVMM: a disk image, read-write unless `read_only` |
| `[[nic]] backend` | | OpenVMM: a NIC's backend, such as `"consomme"` (user-mode NAT) |

A Linux child:

```toml
# /etc/hv/partitions/linux1.toml
vcpus = 2
memory_mib = 2048
vp_cpus = "4-5"
[boot]
mode = "direct"
kernel = "/var/lib/hv/images/child/vmlinuz"
initrd = "/var/lib/hv/images/child/initramfs.img"
cmdline = "console=ttyS0"
[[disk]]
path = "/var/lib/hv/images/child/disk.raw"
[[nic]]
backend = "consomme"
```

A flat test payload:

```toml
# /etc/hv/partitions/hello.toml
vmm = "testvmm"
memory_mib = 16
[boot]
mode = "flat"
image = "/usr/lib/hv/payloads/hello.bin"
```

## The VMMs' command lines

`hvctl exec` runs `/usr/bin/hv-testvmm --memory-mib <memory_mib> <args> <image>` for a flat payload. With
`--bench` in `args`, `hv-testvmm` also completes the exit-latency benchmarks' port and MMIO writes, and reports
the round trips of the `RUN_VP` calls that end in them ([performance](perf.md)). For
OpenVMM, it runs `/usr/bin/openvmm --hypervisor hv --processors <vcpus> --memory <memory_mib>MB
--guest-shutdown-action exit --guest-reset-action exit:3 --guest-crash-action exit:4 --com1 stderr`,
then `--kernel`, `--initrd`, and `--cmdline`, or `--uefi firmware=<firmware> --x2apic on`, then `--disk
file:<path>[,ro]` for each disk, `--net <backend>` for each NIC, and `args`. Disks and NICs are VMBus devices, which
need OpenVMM's HV#1 interface: UEFI boots enable it, and `hvctl` adds `--hv` to a direct boot that has any, unless
`args` does.

A UEFI boot's APIC starts in x2APIC mode, unless `args` sets `--x2apic`. The firmware's APIC accesses are then MSR
exits, which carry their values, rather than accesses to the APIC's page, which the VMM must decode and emulate. That
matters under nested virtualization, where every exit to the VMM is slow: mu_msvm acknowledges each timer tick first
and turns interrupts back on before it returns from the tick, so a tick whose exits take longer than the timer's
period lets the next tick nest, until the firmware's stack overflows. Linux switches its APIC to x2APIC mode itself
when it runs with the HV#1 interface.

`args` can name the backend too, to give it options, as `--hypervisor hv:<key>=<value>,...`; `hvctl` then leaves
out its own `--hypervisor hv`. The backend's `stimer_floor_ms=<n>` sets the shortest period of the guest's periodic
synthetic timers, which mu_msvm's tick uses; there is none by default. On a host whose exits are slow enough to let
the ticks nest, a floor only makes the nesting less likely. On a nested Intel host, the firmware's stack still
overflowed with a 50 ms floor, and with 1000 ms the child still failed later in DXE, its exception unlogged, so no
value is known to be enough. The cause is the firmware's timer path (#2108, #2372;
[OpenVMM on hv](architecture/openvmm.md)).

The backend's `stage=` picks who keeps the guest's local APICs: hv in stage B, `stage=b`, the default, and OpenVMM in
stage A, `stage=a`. **If a guest hangs, try `args = ["--hypervisor", "hv:stage=a"]`.** In stage B, a guest that uses its
APIC timer in one-shot or periodic mode gets no timer interrupts, until hv's APIC has those modes
([#2803](https://github.com/nanvix/hv/issues/2803)). Its timer has only TSC-deadline mode, which the guest's CPUID
reports, and which Linux uses. [OpenVMM on hv](architecture/openvmm.md#what-stage-b-lacks) lists what else stage B
lacks. A snapshot restores only in the stage that saved it: in the other one, OpenVMM refuses it, with an error that
names the option to pass.

Where hv doesn't offer stage B, the guest runs stage A all the same. The line "the partition runs in <stage>", which
OpenVMM writes to the partition's journal once it has created the partition, says which stage it runs in, and why it's
stage A where it is. `hvctl console` shows it.

The root runs no other backend, so a manifest that names another is invalid.

The partition's service ends with the guest. OpenVMM exits with status 0 when the guest powers off, so the service
stops. It exits with status 3 when the guest resets, as Linux does on a reboot, and with 4 when it triple-faults.
The service then fails, and `hvctl list` shows `failed (status 3)` or `failed (status 4)`; `hvctl start` boots the
guest again, unless the manifest asks for restarts ([below](#restarts)). `args` can't repeat these flags.
`hv-testvmm` exits with its payload's status, and with 3 too when the payload resets its machine, by writing a byte
with RST_CPU (bit 2) to port CF9h, so no payload ends with 3 as its own status; with 1 for its own errors, a triple
fault among them.

OpenVMM stops its VM once its standard input ends, as a service's `/dev/null` does at once. So `hvctl exec` gives
it a pipe that never ends: the VMM also inherits the pipe's write end. OpenVMM reads its console's commands from its
standard input, one a line, so root can type one into the pipe, through the process that `hvctl list` shows. For
example, `echo nmi >/proc/<pid>/fd/0` sends the guest's first VP an NMI, on which a hung guest can write a crash dump,
if it's set up to. The `child-events` scenario sends its NMIs this way. `hvctl` has no command for it yet
([#2827](https://github.com/nanvix/hv/issues/2827)).

Both VMMs write the guest's console, port 0xE9 for `hv-testvmm` and COM1 for OpenVMM, to the service's output,
so the journal keeps it, and `hvctl console` shows it. The service binds to `dev-hv.device`, which hvdrv's
udev rule creates: without hv there's no `/dev/hv`, so a partition doesn't start, and it stops if hvdrv unloads.

## Core scheduling

With SMT on in hv (`smt` in `hv.toml`), every hardware thread of a core runs a root vCPU, so the root may run two
partitions' VPs on one core's threads at once, which share the core's caches, buffers, and branch predictors. Linux's
core scheduling separates them by cookie: when one of a core's threads picks its next task, Linux picks for the core's
other threads too, tasks with the same cookie, or idle, and they switch once they take the reschedule interrupt that
the pick sends them. So `hvctl exec` gives itself a cookie of its own before it becomes the VMM
(`PR_SCHED_CORE_CREATE`, for its thread group), and the VMM inherits it, with every thread and process that it
starts, its VP threads among them: a core's threads then run one partition's VMM, or the root's other tasks, at a
time, apart from the gaps that the [threat model](threat-model.md#residual-risks-and-known-limitations) lists, such as
the time until the other threads take that interrupt and the root's kernel contexts. That isolation rests on the
root's kernel, which has `CONFIG_SCHED_CORE` (kernel-hv pins it), and on [hvdrv](hvdrv.md#the-devhv-interface), which
runs a partition's VPs only under a cookie that no other partition has, and none where Linux doesn't pair a core's
threads. hvctl's VMMs have such a cookie, since only a VMM's own threads, and the processes that it starts, inherit it.

A VMM that starts any other way, such as `hv-testvmm` run by hand in [perf](perf.md)'s benchmarks, keeps its
launcher's cookie, which is none unless the launcher took one. While any core has two threads online, hvdrv then
creates no partition for it (`EPERM`): with SMT on, start VMMs through `hvctl`, or give them a cookie of their own, as
util-linux's `coresched new -- hv-testvmm ...` does.

Where the root's kernel says that its CPUs can't have SMT siblings, in `/sys/devices/system/cpu/smt/control`
(`notsupported`, as with hv's SMT off, which shows the root one thread per core, or `forceoff`), `hvctl exec` needs
no cookie. Anywhere else it must create one, or it refuses to start the VMM: on a root whose siblings are all
offline but may come back (`off`), it can't, since Linux creates cookies only while siblings are online. The skip
trusts the root's kernel to count a core's threads from the topology that hv shows it. The root's MADT lists only the
CPUs with the root role, from which Linux, since 6.9, counts a core's threads, and the root's CPUID topology leaves
(0BH and 1FH) keep the processor's shifts but count only those CPUs, from which older kernels count them: either way,
the root sees one thread per core with hv's SMT off. (A kernel before 6.9 on an AMD processor without leaf 0BH counts
them from leaf 8000_001EH instead, which hv passes through, so it reads `on`, and hvctl refuses every VMM there.) And
hv turns SMT on only where CPUID gives the processor's SMT level, alike in every topology leaf that isn't empty (0BH,
1FH, and AMD's 8000_0026H), so that with SMT on, the root finds each core's threads by whichever leaf its kernel reads,
and reads `notsupported` only where no core has two.

## Restarts

A partition whose manifest says `on_reset = "restart"` starts again when its guest resets, as Windows does after
updates and some configuration changes. `hvctl create` and `hvctl start` write a drop-in for its service,
`/etc/systemd/system/hv-partition@<name>.service.d/hvctl.conf`, and reload systemd's units when the drop-in
changes, or when systemd's copy of the service is stale (`NeedDaemonReload`), as after a reload that failed; they
remove it again for `on_reset = "stop"`, and `hvctl destroy` removes it too:
- `RestartForceExitStatus=3` restarts the service when its VMM exits with the status of a guest's reset, whatever
  else stops it; `RestartSec=1s` waits a second first. A triple fault (status 4), a power-off (0), and `hvctl stop`
  still end the service. A stop while the service waits to restart, `restarting` in `hvctl list`, cancels the
  restart, and the partition ends stopped, with its restart count and its start limit as they were, which
  `hvctl start` clears.
- `StartLimitIntervalSec=1h` and `StartLimitBurst=<max_restarts + 1>`: systemd counts every start of the service
  within an hour, the one that was asked for and each restart, and past the burst it refuses the restart, and the
  service fails. systemd tests the limit before a start resets the service's result, and a failure replaces only a
  success, so the service keeps its last run's result, `exit-code` after a guest's reset; `hvctl list` shows it as
  `failed (status 3, restart limit)`. A reset loop that begins right after `hvctl start` thus gets `max_restarts`
  restarts, 5 by default, and one that begins more than an hour later gets one more. systemd counts a restart once it
  schedules it, so the count in its journal's `Scheduled restart job` lines includes the restart that the limit
  refused, which `hvctl list` leaves out. The limit is for a boot loop, such as a Windows child whose bugchecks
  reboot it: Windows resets after a bugcheck unless its crash dump settings say otherwise, while a triple fault ends
  the service at once. `hvctl start` clears the limit.
- The other partitions keep systemd's default start limits, which their quick starts and stops never reach.

Each restart is a new run of `hvctl exec`: it reads the manifest again, and the VMM creates a new partition, so
nothing of the guest's state survives but its disks. Without a VMGS file of OpenVMM's (`--vmgs` in `args`), the
firmware's variables start over too, and mu_msvm boots the disk's default loader, `\EFI\Boot\bootx64.efi`, which
Windows' Setup installs. `hvctl list` shows how many times systemd restarted the partition since it last started it
on request, as `running (pid 1234) (restarted 2 times)`, and the journal has systemd's `Scheduled restart job` line
for each restart, which `hvctl console` follows with the console's output across the restarts. The
`child-restart` scenario covers it under hv, with a payload of `hv-testvmm`'s that resets its machine.
