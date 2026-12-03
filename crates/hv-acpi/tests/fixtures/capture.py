# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

"""Captures the ACPI tables of a QEMU machine through the UEFI shell of OVMF.

Boots OVMF to its built-in shell with the serial console on a local TCP socket, takes the RSDP address
from `dmem` (the EFI system table dump), and dumps the RSDP, the RSDT, the XSDT, and every table they
list with `dmem <address> <length>`. Each table goes to <out>/<SIGNATURE>.dat, and the physical
address of each to <out>/addresses.txt. A table file that an earlier capture left there is removed if
this machine has no such table. See README.md.
"""

import argparse
import os
import re
import shutil
import socket
import struct
import subprocess
import time

ANSI = re.compile(rb"\x1b\[[0-9;?]*[A-Za-z]|\x1b[()][A-Za-z0-9]|\x1b[=>]")
HEX_LINE = re.compile(r"^\s*[0-9A-Fa-f]{8,16}:\s+((?:[0-9A-Fa-f]{2}[ -]){1,16})")
PROMPT = b"Shell> "


class Console:
    def __init__(self, sock):
        self.sock = sock
        self.buf = b""

    def read_until(self, marker, timeout):
        deadline = time.monotonic() + timeout
        while True:
            text = ANSI.sub(b"", self.buf)
            if marker in text:
                head, _, self.buf = text.partition(marker)
                return head.decode(errors="replace")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                tail = text[-2000:].decode(errors="replace")
                raise TimeoutError(f"no {marker!r} on the console; its last output:\n{tail}")
            self.sock.settimeout(remaining)
            try:
                chunk = self.sock.recv(65536)
            except socket.timeout:
                continue
            if not chunk:
                raise ConnectionError("the serial console closed")
            self.buf += chunk

    def command(self, line, timeout=30):
        for byte in line.encode() + b"\r":
            self.sock.sendall(bytes([byte]))
            time.sleep(0.01)
        return self.read_until(PROMPT, timeout)


def dump(console, address, length):
    data = bytearray()
    for line in console.command(f"dmem {address:x} {length:x}").splitlines():
        m = HEX_LINE.match(line)
        if m:
            data += bytes.fromhex(m.group(1).replace("-", " "))
    if len(data) < length:
        raise ValueError(f"dumped {len(data)} of the {length} bytes at {address:#x}")
    return bytes(data[:length])


def capture(console):
    systab = console.command("dmem")
    m = re.search(r"ACPI 2\.0 Table\s+([0-9A-Fa-f]+)", systab)
    if not m:
        raise ValueError(f"no ACPI 2.0 table in the system table:\n{systab}")
    rsdp_address = int(m.group(1), 16)
    rsdp = dump(console, rsdp_address, 36)
    tables = {"RSDP": rsdp}
    addresses = {"RSDP": rsdp_address}
    roots = (("RSDT", struct.unpack_from("<I", rsdp, 16)[0], 4),
             ("XSDT", struct.unpack_from("<Q", rsdp, 24)[0], 8))
    for name, address, width in roots:
        if address == 0:
            continue
        root = dump(console, address, struct.unpack_from("<I", dump(console, address, 36), 4)[0])
        tables[name] = root
        addresses[name] = address
        for off in range(36, len(root) - width + 1, width):
            entry = int.from_bytes(root[off:off + width], "little")
            header = dump(console, entry, 36)
            table = dump(console, entry, struct.unpack_from("<I", header, 4)[0])
            signature = header[:4].decode("ascii")
            if tables.setdefault(signature, table) != table:
                raise ValueError(f"the RSDT and the XSDT list different {signature} tables")
            if addresses.setdefault(signature, entry) != entry:
                raise ValueError(f"the RSDT and the XSDT list {signature} at different addresses")
    return tables, addresses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu-dir", required=True, help="the QEMU installation directory")
    parser.add_argument("--out", required=True, help="the directory for the .dat files")
    parser.add_argument("--port", type=int, default=47311, help="the serial console's TCP port")
    parser.add_argument("--timeout", type=int, default=120, help="seconds to wait for the shell")
    parser.add_argument("qemu_args", nargs=argparse.REMAINDER, help="QEMU options, after --")
    args = parser.parse_args()
    qemu_args = args.qemu_args[1:] if args.qemu_args[:1] == ["--"] else args.qemu_args
    os.makedirs(args.out, exist_ok=True)
    share = os.path.join(args.qemu_dir, "share")
    variables = os.path.join(args.out, "ovmf-vars.fd")
    shutil.copyfile(os.path.join(share, "edk2-i386-vars.fd"), variables)
    code = os.path.join(share, "edk2-x86_64-code.fd")
    qemu = subprocess.Popen([
        os.path.join(args.qemu_dir, "qemu-system-x86_64"),
        "-drive", f"if=pflash,format=raw,readonly=on,file={code}",
        "-drive", f"if=pflash,format=raw,file={variables}",
        "-nic", "none", "-display", "none", "-monitor", "none",
        "-serial", f"tcp:127.0.0.1:{args.port},server=on,wait=on",
        *qemu_args,
    ])
    try:
        deadline = time.monotonic() + 30
        while True:
            try:
                sock = socket.create_connection(("127.0.0.1", args.port), timeout=5)
                break
            except OSError:
                if time.monotonic() > deadline or qemu.poll() is not None:
                    raise
                time.sleep(0.5)
        with sock:
            console = Console(sock)
            console.read_until(PROMPT, args.timeout)
            tables, addresses = capture(console)
    finally:
        qemu.kill()
        qemu.wait()
        os.remove(variables)
    for signature, table in sorted(tables.items()):
        with open(os.path.join(args.out, f"{signature}.dat"), "wb") as f:
            f.write(table)
        print(f"{signature}: {len(table)} bytes at {addresses[signature]:#x}")
    with open(os.path.join(args.out, "addresses.txt"), "w", newline="\n") as f:
        for signature, address in sorted(addresses.items()):
            f.write(f"{signature} {address:#x}\n")
    # The directory holds one machine's tables, so a table left by an earlier capture of another
    # machine goes. Only names this script writes (a 4-character signature) are touched.
    for name in sorted(os.listdir(args.out)):
        stem, ext = os.path.splitext(name)
        if ext == ".dat" and len(stem) == 4 and stem not in tables:
            os.remove(os.path.join(args.out, name))
            print(f"{stem}: removed, as this machine has no such table")


if __name__ == "__main__":
    main()
