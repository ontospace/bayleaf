#!/usr/bin/env python3
"""Compiler wrapper: cap how many rustc compiles run at once, machine-wide.

Configured in .cargo/config.toml as build.rustc-wrapper. Environment:
  BAYLEAF_RUSTC_SLOTS     number of slots (default: half the CPU cores);
                          0 disables the cap
  BAYLEAF_RUSTC_SLOT_DIR  lock directory (default per-user runtime/temp dir)
"""

import errno
import os
import random
import sys
import tempfile
import time

try:
    import fcntl
except ImportError:
    fcntl = None


def is_probe(args):
    for arg in args:
        if arg in ("-vV", "-V", "--version") or arg.startswith("--print"):
            return True
    return False


def slot_count():
    raw = os.environ.get("BAYLEAF_RUSTC_SLOTS")
    if raw is None or raw == "":
        return max(1, (os.cpu_count() or 2) // 2)
    try:
        return max(0, int(raw))
    except ValueError:
        sys.stderr.write(f"rustc_slot: ignoring invalid BAYLEAF_RUSTC_SLOTS={raw!r}\n")
        return max(1, (os.cpu_count() or 2) // 2)


def default_slot_dir():
    base = os.environ.get("XDG_RUNTIME_DIR") or tempfile.gettempdir()
    uid = os.getuid() if hasattr(os, "getuid") else "user"
    return os.path.join(base, f"bayleaf-rustc-slots-{uid}")


def acquire(slots, directory):
    os.makedirs(directory, mode=0o700, exist_ok=True)
    order = list(range(slots))
    delay = 0.05
    while True:
        random.shuffle(order)
        for index in order:
            fd = os.open(
                os.path.join(directory, f"slot{index}"), os.O_CREAT | os.O_RDWR, 0o600
            )
            try:
                while True:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        return fd
                    except OSError as err:
                        if err.errno == errno.EINTR:
                            continue
                        if err.errno in (errno.EACCES, errno.EAGAIN, errno.EWOULDBLOCK):
                            os.close(fd)
                            break
                        os.close(fd)
                        raise
            except BaseException:
                try:
                    os.close(fd)
                except OSError:
                    pass
                raise
        time.sleep(delay + random.random() * delay)
        delay = min(delay * 2, 0.5)


def main():
    command = sys.argv[1:]
    if not command:
        sys.stderr.write("rustc_slot: expected the rustc command line\n")
        return 2
    slots = slot_count()
    if fcntl is not None and slots > 0 and not is_probe(command[1:]):
        fd = acquire(slots, os.environ.get("BAYLEAF_RUSTC_SLOT_DIR", default_slot_dir()))
        os.set_inheritable(fd, True)
    os.execvp(command[0], command)
    return 127


if __name__ == "__main__":
    sys.exit(main())
