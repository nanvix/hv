# Consoles and logging

Plan: §4.7, with details from the `hv-early` and `crash-diagnostics` entries in §9.4.

hv's consoles are output-only, and hv keeps its own log in memory. hv and the root never drive the same console
device at the same time.

## Console ownership

| Device | Owner | What the root sees |
|---|---|---|
| The COM port of hv's serial console: COM1 (0x3F8) by default and in QEMU, or the one that `hv.toml`'s `serial` picks (COM2 to COM4) | hv | No UART: the root's I/O bitmap blocks the port's 8 registers, 0x3F8–0x3FF for COM1, so reads return 0xFF and writes are dropped. In QEMU, the root's console is on COM2 |
| GOP framebuffer | hv until it starts the root, then the root | The framebuffer, described in the Linux boot parameters for efifb or simpledrm |
| Log ring | hv, in its own memory | A read interface: the `LogRead` hypercall, which `hvctl log` uses |
| Persistent log region | hv | Nothing: the region is hv's memory. hv logs the previous boot's last lines after a warm reboot ([crash diagnostics](crash-diagnostics.md)) |

QEMU gets two serial ports, each written to its own log file: hv's (COM1) and the root's (COM2).

## Framebuffer hand-over

```mermaid
stateDiagram-v2
    direction LR
    [*] --> HvConsole: hv draws a text console
    HvConsole --> RootOwned: hv starts the Linux root
    HvConsole --> PanicScreen: hv hits a fatal error
    RootOwned --> PanicScreen: hv hits a fatal error
    PanicScreen --> [*]: the panic delay, then a platform reset, unless QEMU ends a test run first (another fatal error on the reporting CPU skips the delay)
    HvConsole --> [*]: the reporting CPU hits another fatal error before the screen is complete, so no full screen and no delay
    RootOwned --> [*]: the reporting CPU hits another fatal error before the screen is complete, so no full screen and no delay
```

When hv starts the Linux root, it hands the screen over right before the root's first entry: a last record,
that the screen is the root's now, appears on every console, and from then on hv's records go to the serial console,
the log ring, and the persistent log region, but not to the screen. The hand-over waits for any record that is being
drawn, so none is drawing when the root's kernel takes the framebuffer, and a second hand-over does nothing.

After the hand-over, hv draws only after a fatal error. Once the report of one is complete, hv draws the panic screen
if it has a GOP console: it takes the screen back without asking, and repaints every pixel, over whatever the root
drew, in the mode that GOP reported, which the root's generic framebuffer driver keeps. By then the fatal path has
stopped the other CPUs ([crash diagnostics](crash-diagnostics.md#stopping-the-other-cpus)), so the root's vCPUs draw
no more, unless one of them didn't stop; the serial console and the persistent log region have the report regardless.

The panic screen comes last, and the report's records draw nothing before it, so that a graphics device that is slow or
broken delays only the reset: by then, the report is in the log ring and, written back to memory, in the persistent log
region. hv clears the whole screen, not only the rows that it needs, since the root's picture would otherwise stay
around the report. That's one store per pixel: by estimate, 0.1 to 0.2 s for 1920×1080. The root may have changed the
mode, moved the framebuffer, or switched the device off by then. hv doesn't find out: it stores at the address that GOP
reported, in that mode. The panic screen is then garbled or missing, and the stores go to whatever device answers there
now, but never to hv's memory: BootInfo validation keeps the address out of RAM, and the IOMMU keeps the device out of
hv's memory.

Then hv stops the platform explicitly: it waits the panic delay when it has drawn a panic screen
([crash diagnostics](crash-diagnostics.md#the-panic-screen)), and then resets through the chipset's reset
control register (port 0xCF9). When CPUID reports a hypervisor, as in test runs, hv first writes QEMU's
`isa-debug-exit` port, which ends the run if the VM has that device, usually before hv gets to the reset. A VM
without the device goes on as bare metal does, to the delay if hv drew a panic screen, and then the reset, and so
does a test that exercises the reset, such as the warm-reboot test, which has hv skip that write. If the CPU that
reports the error hits another fatal error at any point before the reset, hv skips whatever is left of the report,
the screen, and the delay, and goes on to stop the platform: the screen may be missing or partial. A fatal error on
any other CPU meanwhile stops only that CPU, and the report goes on. Under QEMU/WHPX, a triple fault of hv itself
would hang the VM instead of resetting it.

## The GOP text console

From the moment BootInfo is valid until it starts the root, hv draws its records on the GOP framebuffer, in the
mode that the firmware left active: the 8x8 glyphs of the public-domain font8x8, at twice their size, white on
black. Text wraps at the right edge, the screen scrolls up at the bottom, and bytes that aren't printable ASCII
show as `?`. The console checks that the framebuffer's scan lines fit in the memory that GOP reported before it
draws anything; if they don't, or if the mode has no linear framebuffer, hv runs without it. It starts only once
BootInfo validation has checked that the framebuffer holds no memory that may become RAM, because it clears the
screen when it starts; the records before that, including a failed validation's, go to the serial console and the
log ring only.

**hv never loads from the framebuffer.** On a real machine, no cache serves such a load: it waits for the device's
answer, about a microsecond over PCIe, or for a timeout if the device doesn't answer. A store waits for neither. So
the console keeps the text in hv's own image, one byte per character. To scroll, it moves the text there, and draws
only the characters that changed. It has room for 32,768 characters, enough for the 240 by 135 of a 3840×2160 screen;
on a bigger screen, it uses the upper rows. Verus proves that each store goes to a pixel of the screen, and that the
stores draw the text, pixel by pixel.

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
records. Every record goes to every console and to the log ring, but the screen gets a fatal error's report only as
the panic screen. It gets every other record last, once the persistent log region has it, written back to memory: a
graphics device that's slow, or takes no more stores, can't cost the next boot that record.

The log ring holds a byte stream, not a table of records. It keeps the stream's last 64 KiB, overwriting the
oldest bytes, and counts every byte ever written, so a reader that asks for bytes the ring no longer holds learns
how many it missed. Writes to the ring are verified: afterwards, the ring holds exactly the stream's last bytes.

## Trust

The serial driver and the framebuffer's pixels are part of the trusted base ([verification](verification.md)).
Both are output-only: hv writes to these devices but never parses input from them, so no device can feed data into hv
through a console. The log ring leaves hv only through `LogRead`, which goes through the verified hypercall
dispatcher.

## Design rationale

- **hv owns its serial console's COM port,** COM1 in QEMU, so its log doesn't depend on the root, and the root
  can't write into it. hv blocks the port rather than emulating a UART, which keeps device emulation out of hv.
- **The framebuffer is handed over** through the Linux boot parameters, so the root drives it with a generic
  driver. hv takes it back only to show a panic.
- **The log ring and the persistent region** give diagnostics on machines without a serial port.

## Open points

- Serial consoles on the bare-metal test machine (bare-metal bring-up). hv owns whichever COM port its console
  uses, COM1 to COM4 (confirmed by the owner, 2026-12-04).

The persistent log region, the panic screen, the watchdog, and the machine-check policy are on the
[crash diagnostics](crash-diagnostics.md) page.

Related: [boot](boot.md), [root partition](root-partition.md), [hypercall interface](hypercall-interface.md).
