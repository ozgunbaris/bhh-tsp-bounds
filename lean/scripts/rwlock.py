#!/usr/bin/env python3
"""Run a command under the project's compile lock (BLUEPRINT.md Section 6.1, item 5).

Usage, from the folder lean/:
  python3 -I scripts/rwlock.py shared -- CMD ARGS...     (scripts/check.sh, scripts/measure.sh)
  python3 -I scripts/rwlock.py exclusive -- CMD ARGS...  (scripts/build.sh)

`lake env lean FILE` only reads the built `.olean` files, so up to SLOTS such compiles may run at
the same time; `lake build` writes `.olean` files and runs alone. A build first takes the gate, so
compiles that arrive while it waits queue behind it and cannot keep it waiting forever. The locks
are `flock` locks on files in `.lake/locks/`; the kernel releases them when the command exits, also
after a crash. The command inherits the lock descriptors and replaces this process (`exec`).
"""
import fcntl
import os
import sys
import time

SLOTS = 3  # at most 0.9 GB of footprint per compile (BLUEPRINT.md Section 6.1, item 5); 32 GB Mac

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(ROOT, '.lake', 'locks')


def open_lock(name):
    fd = os.open(os.path.join(DIR, name), os.O_RDWR | os.O_CREAT, 0o644)
    os.set_inheritable(fd, True)
    return fd


def main():
    if len(sys.argv) < 4 or sys.argv[1] not in ('shared', 'exclusive') or sys.argv[2] != '--':
        sys.exit('usage: rwlock.py shared|exclusive -- CMD ARGS...')
    mode, cmd = sys.argv[1], sys.argv[3:]
    os.makedirs(DIR, exist_ok=True)
    gate, rw = open_lock('gate'), open_lock('rw')
    fcntl.flock(gate, fcntl.LOCK_EX)
    if mode == 'exclusive':
        fcntl.flock(rw, fcntl.LOCK_EX)  # waits for running compiles; the gate stays held
    else:
        fcntl.flock(rw, fcntl.LOCK_SH)
        fcntl.flock(gate, fcntl.LOCK_UN)
        os.close(gate)
        slots = [open_lock(f'slot{i}') for i in range(SLOTS)]
        held = None
        while held is None:
            for fd in slots:
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    held = fd
                    break
                except BlockingIOError:
                    continue
            if held is None:
                time.sleep(0.5)
        for fd in slots:
            if fd != held:
                os.close(fd)
    os.execvp(cmd[0], cmd)


if __name__ == '__main__':
    main()
