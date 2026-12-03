# Consoles and logging

Plan: §4.7, with details from the `hv-early` and `crash-diagnostics` entries in §9.4.

hv's consoles are output-only, and hv keeps its own log in memory. hv and the root never drive the same console
device at the same time.

## Console ownership

| Device | Owner | What the root sees |
|---|---|---|
| COM1 (0x3F8), in QEMU | hv | No UART: the root's I/O bitmap blocks 0x3F8–0x3FF, so reads return 0xFF and writes are dropped. The root's console is on COM2 |
| GOP framebuffer | hv until it starts the root, then the root | The framebuffer, described in the Linux boot parameters for efifb or simpledrm |
| Log ring | hv, in its own memory | A read interface: the `LogRead` hypercall, which `hvctl log` uses |
| Persistent log region | hv | Nothing: the region is hv's memory. hv logs the previous boot's last lines after a warm reboot ([crash diagnostics](crash-diagnostics.md)) |

QEMU gets two serial ports, each written to its own log file: hv's (COM1) and the root's (COM2).

## Framebuffer hand-over

```mermaid
stateDiagram-v2
    direction LR
    [*] --> HvConsole: hv draws a text console
    HvConsole --> RootOwned: hv starts the root
    RootOwned --> PanicScreen: hv panics
    PanicScreen --> [*]: platform reset
```

After the hand-over, hv draws only on panic. Right before the root's first entry, hv calls `log::hand_over_screen`:
a last record, "the screen is the root's now", appears on every console, and from then on records go to the
serial console, the log ring, and the persistent log region, but not to the screen. The hand-over takes the log's
record lock and its busy flag, so no record is drawing when the root's kernel takes the framebuffer, and a second
call does nothing. A fatal error's panic screen then takes the screen back: it repaints every pixel, over
whatever the root drew, in the mode that GOP reported, which the root's generic framebuffer driver keeps. The
fatal path has stopped the other CPUs by then ([crash diagnostics](crash-diagnostics.md#stopping-the-other-cpus)),
so the root's vCPUs draw no more, unless one of them didn't stop; the serial console and the persistent log region
have the report regardless. After a
panic, hv stops the platform explicitly: when CPUID reports a
hypervisor, as in test runs, it first writes QEMU's `isa-debug-exit` device, which ends the run; then it resets
through the chipset's reset control register (port 0xCF9), which also covers a VM without that device. Under
QEMU/WHPX, a triple fault of hv itself would hang the VM instead of resetting it.

## The GOP text console

From the moment BootInfo is valid until it starts the root, hv draws every record on the GOP framebuffer, in the
mode that the firmware left active: the 8x8 glyphs of the public-domain font8x8, at twice their size, white on
black. Text wraps at the right edge, the screen scrolls up at the bottom, and bytes that aren't printable ASCII
show as `?`. The console checks that the framebuffer's scan lines fit in the memory that GOP reported before it
draws anything; if they don't, or if the mode has no linear framebuffer, hv runs without it. It starts only once
BootInfo validation has checked that the framebuffer holds no memory that may become RAM, because it clears the
screen when it starts; the records before that, including a failed validation's, go to the serial console and the
log ring only.

## Log flow

```mermaid
flowchart LR
    HV["hv log records"]
    SER["COM1 in QEMU"]
    RING["Log ring"]
    GOP["GOP text console"]
    PERS["Persistent log region"]
    PANIC["GOP panic screen"]
    CTL["hvctl log, in the root"]
    NEXT["The next boot"]
    HV --> SER
    HV --> RING
    HV -- "before the root starts" --> GOP
    HV --> PERS
    HV -- "on panic" --> PANIC
    RING -- "LogRead" --> CTL
    PERS -- "survives a warm reboot" --> NEXT
```

On machines without a serial port, diagnostics come from the GOP console, the log ring, and the persistent log
region.

## Records and the log ring

Each record is one line of text: `hv: <message>`, with the level after the prefix for every level but `info`.
The levels are error, warning, info, debug, and trace, and the log level in `hv.toml` drops the more verbose
records. Every record goes to every console and to the log ring.

The log ring holds a byte stream, not a table of records. It keeps the stream's last 64 KiB, overwriting the
oldest bytes, and counts every byte ever written, so a reader that asks for bytes the ring no longer holds learns
how many it missed. Writes to the ring are verified: afterwards, the ring holds exactly the stream's last bytes.

## Trust

The serial and GOP drivers are output-only and part of the trusted base ([verification](verification.md)). hv
writes to them but never parses input from them, so no device can feed data into hv through a console. The log
ring leaves hv only through `LogRead`, which goes through the verified hypercall dispatcher.

## Design rationale

- **hv owns COM1 in QEMU,** so its log doesn't depend on the root. hv blocks the port rather than emulating a
  UART, which keeps device emulation out of hv.
- **The framebuffer is handed over** through the Linux boot parameters, so the root drives it with a generic
  driver. hv takes it back only to show a panic.
- **The log ring and the persistent region** give diagnostics on machines without a serial port.

## Open points

- Serial consoles on the bare-metal test machine, and whether hv then owns a port there (bare-metal bring-up).

The persistent log region, the panic screen, the watchdog, and the machine-check policy are on the
[crash diagnostics](crash-diagnostics.md) page.

Related: [boot](boot.md), [root partition](root-partition.md), [hypercall interface](hypercall-interface.md).
