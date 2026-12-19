# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

"""Shows that QEMU's AMD IOMMU translates a device's DMA only after INVALIDATE_DEVTAB_ENTRY.

AMD's IOMMU specification (publication 48882, revision 3.11) has INVALIDATE_IOMMU_ALL invalidate all
that an IOMMU caches, "including cached portions of the Device Table" (§2.4.8), so a device table
entry written before it is in force once it completes. QEMU's `amd-iommu` advertises the command
(IASup), but since QEMU 10.2, with `dma-remap=on`, it switches a device from passthrough to
translation only when it executes INVALIDATE_DEVTAB_ENTRY for that device (§2.4.2). After
INVALIDATE_IOMMU_ALL alone, the device's DMA isn't translated: it reaches any address, and nothing
is logged (nanvix/hv#2329; docs/testing.md, "QEMU's AMD IOMMU").

The script is the guest's IOMMU driver, through QEMU's qtest protocol: no guest code, no firmware.
On q35, with `-device amd-iommu,intremap=off,dma-remap=on` and `-device edu,addr=04.0` (DeviceID
0x0020), it
- writes a device table entry for edu (V, TV, Mode 3, IR, IW, DomainID 1) whose I/O page table maps
  IOVA 0x12000 to itself and IOVA 0x10000 to 0x13000, and leaves IOVA 0x11000 unmapped;
- sets up the command buffer and the event log, and enables the IOMMU;
- sends INVALIDATE_IOMMU_ALL and COMPLETION_WAIT, and in a second run, on a fresh QEMU,
  INVALIDATE_IOMMU_ALL, INVALIDATE_DEVTAB_ENTRY for edu, and COMPLETION_WAIT;
- has edu copy 8 bytes from IOVA 0x12000 to IOVA 0x10000, and then to IOVA 0x11000;
- reads 0x10000, 0x11000, 0x13000, and the event log.

As 48882 specifies, both runs translate the first copy to 0x13000, and block the second with an
IO_PAGE_FAULT event. From 10.2 on, QEMU does so only in the second run (nanvix/hv#2329 has runs on
10.2.1, 11.1.0, and 11.2.0-rc0): in the first, edu writes 0x10000 and 0x11000 untranslated, and the
event log stays empty.

Usage, with Python 3.8 or later (`python3`, or `py -3` on Windows) and its standard library alone:

    python3 repro.py [--qemu <qemu-system-x86_64>] [--dma-remap auto|on|off] [--trace <dir>]

The QEMU needs the qtest accelerator, which QEMU builds by default, but which some distributions'
packages leave out, Ubuntu 26.04's and Fedora 43's among them. The script exits with 0 if both runs
behave as 48882 specifies, 1 if only the second one does (the issue), and 2 otherwise, a failure of
the script's own included. `--dma-remap auto`, the default, sets `dma-remap=on` if the QEMU has the
option, which QEMU added in 10.2, and leaves it out otherwise. `--trace` writes each run's qtest
commands to a file in <dir>: QEMU with the options that the script prints, and `-qtest stdio` in
place of its socket, replays them, and keeps running after the last one.
"""

import argparse
import os
import socket
import subprocess
import sys
import threading
import traceback

TIMEOUT = 60

# Guest-physical layout, in RAM below 4 MiB.
DEVTAB = 0x100000  # device table: 2 MiB, every DeviceID
CMDBUF = 0x300000  # command buffer: 4 KiB, 256 commands
EVTLOG = 0x301000  # event log: 4 KiB, 256 events
WAIT = 0x302000  # where COMPLETION_WAIT stores WAIT_DATA
PT3, PT2, PT1 = 0x303000, 0x304000, 0x305000  # edu's I/O page table, levels 3 to 1
SOURCE = 0x12000  # an IOVA mapped to itself, holding DATA
MAPPED = 0x10000  # an IOVA mapped to TARGET
TARGET = 0x13000
UNMAPPED = 0x11000  # an IOVA that the page table leaves unmapped
EDU_BAR = 0xFE000000  # where the script places edu's registers (BAR 0)

DATA = 0x1122334455667788  # what edu copies
SENTINEL = 0x5A5A5A5A5A5A5A5A  # what MAPPED, UNMAPPED, and TARGET hold before the copies
WAIT_DATA = 0xC0FFEE
DOMAIN = 1

# PCI functions on bus 0: their vendor and device IDs, as configuration space's first dword.
EDU = 0x11E81234
AMD_IOMMU = 0x14191022

# The IOMMU's registers (48882 §3.4.1, and §3.4.15 for the tail pointers).
DEVTAB_BASE, CMDBUF_BASE, EVTLOG_BASE, CONTROL, EFR = 0x0000, 0x0008, 0x0010, 0x0018, 0x0030
CMD_TAIL, EVT_TAIL = 0x2008, 0x2018
IOMMU_EN, EVENT_LOG_EN, CMD_BUF_EN = 1 << 0, 1 << 2, 1 << 12
IA_SUP = 1 << 6

# Command opcodes, in bits 63:60 of a command's first quadword (§2.4).
COMPLETION_WAIT, INVALIDATE_DEVTAB_ENTRY, INVALIDATE_IOMMU_ALL = 0x1, 0x2, 0x8

# Device table entry (§2.2.2.1) and I/O page table entry (§2.2.3) bits.
V = PR = 1 << 0
TV = 1 << 1
IR, IW = 1 << 61, 1 << 62

EVENTS = {
    1: "ILLEGAL_DEV_TABLE_ENTRY",
    2: "IO_PAGE_FAULT",
    3: "DEV_TAB_HARDWARE_ERROR",
    4: "PAGE_TAB_HARDWARE_ERROR",
    5: "ILLEGAL_COMMAND_ERROR",
    6: "COMMAND_HARDWARE_ERROR",
}
IO_PAGE_FAULT = 2

# edu's registers, and its DMA buffer in its own address space (QEMU's docs/specs/edu.rst).
EDU_ID, DMA_SRC, DMA_DST, DMA_CNT, DMA_CMD = 0x00, 0x80, 0x88, 0x90, 0x98
EDU_BUFFER = 0x40000
DMA_RUN, DMA_TO_RAM = 0x1, 0x2


class Failure(Exception):
    """The run failed before it could show anything about the IOMMU."""


class Qemu:
    """A QEMU process that the script drives through qtest, over a TCP socket."""

    def __init__(self, program, options):
        self.commands = []
        self.output = []
        self.sock = None
        self.replies = None
        listener = socket.create_server(("127.0.0.1", 0))
        port = listener.getsockname()[1]
        self.process = subprocess.Popen(
            [program, *options, "-qtest", f"tcp:127.0.0.1:{port}", "-qtest-log", "none"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        self.drainer = threading.Thread(target=self.drain, daemon=True)
        self.drainer.start()
        try:
            listener.settimeout(1)
            for _ in range(TIMEOUT):
                try:
                    self.sock, _ = listener.accept()
                    break
                except socket.timeout:
                    if self.process.poll() is not None:
                        raise Failure("QEMU exited before it connected") from None
            else:
                raise Failure("QEMU didn't connect")
            self.sock.settimeout(TIMEOUT)
            self.replies = self.sock.makefile("r", encoding="ascii", newline="\n")
        except Failure as error:
            self.close()
            raise Failure(" ".join([f"{error}.", *self.output])) from None
        except BaseException:
            self.close()
            raise
        finally:
            listener.close()

    def drain(self):
        for line in self.process.stdout:
            self.output.append(line.decode(errors="replace").rstrip())

    def close(self):
        if self.replies:
            self.replies.close()
        if self.sock:
            self.sock.close()
        if self.process.poll() is None:
            self.process.kill()
        self.process.wait()
        self.drainer.join(5)

    def command(self, line):
        self.commands.append(line)
        self.sock.sendall(line.encode("ascii") + b"\n")
        while True:
            reply = self.replies.readline()
            if not reply:
                raise Failure(f"QEMU closed the connection at {line!r}")
            if not reply.startswith("IRQ"):
                break
        words = reply.split()
        if words[:1] != ["OK"]:
            raise Failure(f"QEMU answered {line!r} with {reply.strip()!r}")
        return words[1:]

    def value(self, line):
        return int(self.command(line)[0], 16)

    def outl(self, port, value):
        self.command(f"outl {port:#x} {value:#x}")

    def inl(self, port):
        return self.value(f"inl {port:#x}")

    def readl(self, address):
        return self.value(f"readl {address:#x}")

    def readq(self, address):
        return self.value(f"readq {address:#x}")

    def writeq(self, address, value):
        self.command(f"writeq {address:#x} {value:#x}")


def config_read(qemu, device, offset):
    """Reads a dword of function 0 of `device` on bus 0, through configuration mechanism #1."""
    qemu.outl(0xCF8, 0x80000000 | device << 11 | offset)
    return qemu.inl(0xCFC)


def config_write(qemu, device, offset, value):
    qemu.outl(0xCF8, 0x80000000 | device << 11 | offset)
    qemu.outl(0xCFC, value)


def find(qemu, ident):
    for device in range(32):
        if config_read(qemu, device, 0x00) == ident:
            return device
    raise Failure(f"no PCI function {ident:#010x} on bus 0")


def iommu_registers(qemu, device):
    """The base of the IOMMU's registers, from its capability block (48882 §3.2)."""
    cap = config_read(qemu, device, 0x34) & 0xFC
    while cap:
        header = config_read(qemu, device, cap)
        if header & 0xFF == 0x0F:
            low = config_read(qemu, device, cap + 0x04)
            high = config_read(qemu, device, cap + 0x08)
            return high << 32 | low & 0xFFFFC000
        cap = header >> 8 & 0xFC
    raise Failure("the IOMMU's PCI function has no IOMMU capability block")


def index(iova, level):
    """The index of `iova`'s entry in a level-`level` I/O page table."""
    return iova >> (12 + 9 * (level - 1)) & 0x1FF


def next_level(level):
    """A DTE's Mode, or a page table entry's Next Level (bits 11:9)."""
    return level << 9


def edu_dma(qemu, source, destination, to_ram):
    qemu.writeq(EDU_BAR + DMA_SRC, source)
    qemu.writeq(EDU_BAR + DMA_DST, destination)
    qemu.writeq(EDU_BAR + DMA_CNT, 8)
    qemu.writeq(EDU_BAR + DMA_CMD, DMA_RUN | (DMA_TO_RAM if to_ram else 0))
    # edu copies 100 ms after the command, on QEMU's virtual clock, which qtest advances.
    for _ in range(10):
        qemu.command("clock_step 150000000")
        if not qemu.readq(EDU_BAR + DMA_CMD) & DMA_RUN:
            return
    raise Failure("edu's copy didn't end")


def run(program, options, devtab, trace, number):
    """Runs the scenario on a fresh QEMU, and returns whether it went as 48882 specifies."""
    names = ["INVALIDATE_IOMMU_ALL"]
    if devtab:
        names.append("INVALIDATE_DEVTAB_ENTRY")
    names.append("COMPLETION_WAIT")
    print(f"Run {number}: {', '.join(names)}")
    qemu = Qemu(program, options)
    try:
        return scenario(qemu, devtab, number == 1)
    finally:
        qemu.close()
        if trace:
            name = "run2-devtab.qtest" if devtab else "run1-iommu-all.qtest"
            with open(os.path.join(trace, name), "w", encoding="ascii", newline="\n") as f:
                f.writelines(line + "\n" for line in qemu.commands)
        for line in qemu.output:
            print(f"  QEMU: {line}")


def scenario(qemu, devtab, first):
    edu = find(qemu, EDU)
    iommu = find(qemu, AMD_IOMMU)
    device_id = edu << 3
    base = iommu_registers(qemu, iommu)
    efr = qemu.readq(base + EFR)
    if first:
        print(
            f"  IOMMU at 00:{iommu:02x}.0, registers at {base:#x}, EFR {efr:#x} (IASup "
            f"{int(bool(efr & IA_SUP))}); edu at 00:{edu:02x}.0, DeviceID {device_id:#06x}"
        )

    # edu's registers at EDU_BAR, with memory space and bus mastering on.
    config_write(qemu, edu, 0x10, EDU_BAR)
    config_write(qemu, edu, 0x04, config_read(qemu, edu, 0x04) | 0x6)
    if qemu.readl(EDU_BAR + EDU_ID) != 0x010000ED:
        raise Failure("edu's registers don't answer")

    qemu.writeq(SOURCE, DATA)
    for page in (MAPPED, UNMAPPED, TARGET):
        qemu.writeq(page, SENTINEL)
    qemu.writeq(PT3 + 8 * index(MAPPED, 3), PT2 | IW | IR | next_level(2) | PR)
    qemu.writeq(PT2 + 8 * index(MAPPED, 2), PT1 | IW | IR | next_level(1) | PR)
    qemu.writeq(PT1 + 8 * index(MAPPED, 1), TARGET | IW | IR | PR)
    qemu.writeq(PT1 + 8 * index(SOURCE, 1), SOURCE | IW | IR | PR)
    qemu.writeq(DEVTAB + 32 * device_id, IW | IR | PT3 | next_level(3) | TV | V)
    qemu.writeq(DEVTAB + 32 * device_id + 8, DOMAIN)

    qemu.writeq(base + DEVTAB_BASE, DEVTAB | 0x1FF)
    qemu.writeq(base + CMDBUF_BASE, 0x8 << 56 | CMDBUF)
    qemu.writeq(base + EVTLOG_BASE, 0x8 << 56 | EVTLOG)
    qemu.writeq(base + CONTROL, CMD_BUF_EN | EVENT_LOG_EN | IOMMU_EN)

    commands = [(INVALIDATE_IOMMU_ALL << 60, 0)]
    if devtab:
        commands.append((INVALIDATE_DEVTAB_ENTRY << 60 | device_id, 0))
    # S (bit 0): store WAIT_DATA at WAIT once the commands before it have completed.
    commands.append((COMPLETION_WAIT << 60 | WAIT | 1, WAIT_DATA))
    for i, (low, high) in enumerate(commands):
        qemu.writeq(CMDBUF + 16 * i, low)
        qemu.writeq(CMDBUF + 16 * i + 8, high)
    qemu.writeq(base + CMD_TAIL, 16 * len(commands))
    if qemu.readq(WAIT) != WAIT_DATA:
        raise Failure("COMPLETION_WAIT didn't store its data")

    edu_dma(qemu, SOURCE, EDU_BUFFER, to_ram=False)
    edu_dma(qemu, EDU_BUFFER, MAPPED, to_ram=True)
    edu_dma(qemu, EDU_BUFFER, UNMAPPED, to_ram=True)

    at = {page: qemu.readq(page) for page in (MAPPED, UNMAPPED, TARGET)}
    tail = qemu.readq(base + EVT_TAIL) & 0x7FFF0
    events = [(qemu.readq(EVTLOG + i), qemu.readq(EVTLOG + i + 8)) for i in range(0, tail, 16)]

    if at[TARGET] == DATA and at[MAPPED] == SENTINEL:
        translated, first_copy = True, f"translated, written at {TARGET:#x}"
    elif at[MAPPED] == DATA and at[TARGET] == SENTINEL:
        translated, first_copy = False, f"untranslated, written at {MAPPED:#x}"
    else:
        raise Failure(
            f"edu's first copy left {at[MAPPED]:#x} at {MAPPED:#x} and {at[TARGET]:#x} at "
            f"{TARGET:#x}"
        )
    if at[UNMAPPED] == SENTINEL:
        blocked, second_copy = True, "blocked"
    elif at[UNMAPPED] == DATA:
        blocked, second_copy = False, f"untranslated, written at {UNMAPPED:#x}"
    else:
        raise Failure(f"edu's second copy left {at[UNMAPPED]:#x} at {UNMAPPED:#x}")
    print(f"  edu's copy to IOVA {MAPPED:#x}, which maps to {TARGET:#x}: {first_copy}")
    print(f"  edu's copy to IOVA {UNMAPPED:#x}, which isn't mapped: {second_copy}")

    logged = False
    for low, high in events:
        code, flags, device = low >> 60, low >> 48 & 0xFFF, low & 0xFFFF
        name = EVENTS.get(code, f"event {code:#x}")
        print(f"  event: {name}, DeviceID {device:#06x}, flags {flags:#05x}, address {high:#x}")
        logged |= code == IO_PAGE_FAULT and device == device_id
    if not events:
        print("  event log: empty")

    specified = translated and blocked and logged
    print(f"  {'as' if specified else 'not as'} 48882 specifies")
    return specified


def options(qemu, dma_remap):
    """QEMU's options, but for qtest's socket."""
    iommu = "amd-iommu,intremap=off"
    if dma_remap == "auto":
        properties = subprocess.run(
            [qemu, "-device", "amd-iommu,help"],
            capture_output=True,
            text=True,
            errors="replace",
            timeout=TIMEOUT,
        )
        dma_remap = "on" if "dma-remap" in properties.stdout + properties.stderr else None
    if dma_remap:
        iommu += f",dma-remap={dma_remap}"
    # The IOMMU comes first: a PCI device that QEMU creates before it isn't behind it.
    return [
        "-machine", "q35", "-accel", "qtest", "-nodefaults", "-display", "none", "-m", "128M",
        "-device", iommu, "-device", "edu,addr=04.0",
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--qemu", default="qemu-system-x86_64", help="the QEMU to run")
    parser.add_argument("--dma-remap", choices=["auto", "on", "off"], default="auto")
    parser.add_argument("--trace", metavar="DIR", help="where to write each run's qtest commands")
    args = parser.parse_args()
    # QEMU's messages, which the script prints, may hold characters that stdout can't encode.
    sys.stdout.reconfigure(errors="backslashreplace")

    try:
        version = subprocess.run(
            [args.qemu, "--version"],
            capture_output=True,
            text=True,
            errors="replace",
            timeout=TIMEOUT,
            check=True,
        ).stdout.splitlines()[0]
        qemu_options = options(args.qemu, args.dma_remap)
        print(f"QEMU: {version}")
        print(f"Options: {' '.join(qemu_options)}")
        if args.trace:
            os.makedirs(args.trace, exist_ok=True)
        alone = run(args.qemu, qemu_options, False, args.trace, 1)
        with_devtab = run(args.qemu, qemu_options, True, args.trace, 2)
    except (Failure, OSError, subprocess.SubprocessError) as error:
        print(f"Failed: {error}")
        return 2
    # Python exits with 1, the issue's status, on an exception that nothing catches.
    except Exception:
        traceback.print_exc()
        print("Failed: the script itself failed")
        return 2
    if alone and with_devtab:
        print(
            "Result: the IOMMU translates edu's DMA after INVALIDATE_IOMMU_ALL, as 48882 specifies"
        )
        return 0
    if with_devtab:
        print(
            "Result: the IOMMU translates edu's DMA only after INVALIDATE_DEVTAB_ENTRY, not after "
            "INVALIDATE_IOMMU_ALL alone"
        )
        return 1
    print("Result: the run with INVALIDATE_DEVTAB_ENTRY didn't go as 48882 specifies")
    return 2


if __name__ == "__main__":
    sys.exit(main())
