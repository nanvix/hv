# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

"""Captures the UEFI memory map of a QEMU machine through the UEFI shell of OVMF.

Boots OVMF to its built-in shell with the serial console on a local TCP socket, runs `memmap -sfo`,
and writes the shell's output, without terminal escapes, to <out>. See README.md.
"""

import argparse
import os
import re
import shutil
import socket
import subprocess
import time

ANSI = re.compile(rb"\x1b\[[0-9;?]*[A-Za-z]|\x1b[()][A-Za-z0-9]|\x1b[=>]")
PROMPT = b"Shell> "
RECORDS = ("ShellCommand,", "MemoryMap,", "MemorySummary,")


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

    def send(self, line):
        for byte in line.encode() + b"\r":
            self.sock.sendall(bytes([byte]))
            time.sleep(0.01)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu-dir", required=True, help="the QEMU installation directory")
    parser.add_argument("--out", required=True, help="the file for the memory map")
    parser.add_argument("--port", type=int, default=47312, help="the serial console's TCP port")
    parser.add_argument("--timeout", type=int, default=120, help="seconds to wait for the shell")
    parser.add_argument("qemu_args", nargs=argparse.REMAINDER, help="QEMU options, after --")
    args = parser.parse_args()
    qemu_args = args.qemu_args[1:] if args.qemu_args[:1] == ["--"] else args.qemu_args
    share = os.path.join(args.qemu_dir, "share")
    variables = args.out + ".vars.fd"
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
            console.send("memmap -sfo")
            output = console.read_until(PROMPT, 30)
            console.send("reset -s")
            qemu.wait(timeout=30)
        records = [line.strip() for line in output.splitlines() if line.strip().startswith(RECORDS)]
        if not any(line.startswith("MemoryMap,") for line in records):
            raise ValueError(f"no memory map in the shell's output:\n{output}")
        with open(args.out, "w", newline="\n") as out:
            out.write("\n".join(records) + "\n")
    finally:
        if qemu.poll() is None:
            qemu.kill()
            qemu.wait()
        os.remove(variables)


if __name__ == "__main__":
    main()
