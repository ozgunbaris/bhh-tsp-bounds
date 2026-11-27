"""
delete_file.py  (independent check of the upper bound)

Deletes the given files (the saved table V of a job) and prints their sizes and the free disk space.

usage: python3 delete_file.py <file> [<file> ...]
"""
import os
import shutil
import sys


def main():
    for p in sys.argv[1:]:
        d = os.path.dirname(os.path.abspath(p))
        if os.path.exists(p):
            size = os.path.getsize(p)
            os.remove(p)
            print('deleted %s (%d bytes)' % (p, size), flush=True)
        else:
            print('not found: %s' % p, flush=True)
        du = shutil.disk_usage(d)
        print('free disk space in %s: %.1f GB of %.1f GB' % (d, du.free / 1e9, du.total / 1e9), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
