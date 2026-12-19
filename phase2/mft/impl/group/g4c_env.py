"""
Environment of the group-term code of mft/impl/group (task C2, 7 December 2026).  Import this module before numba.

- The unchanged phase-1 modules verified.py, verified_ext.py, verified_union.py, verified_g4.py and verified_g4j.py
  are imported from the folder cert/ of the phase-2 tree (../../../cert from this file).  The cluster archive of
  make_job_g4c.py keeps the same relative layout.
- Python writes no bytecode files (cert/ is read only for this task), and the compile cache of numba goes to
  numba_cache/ in this folder, not to cert/__pycache__.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
CACHE = os.path.join(HERE, "numba_cache")

sys.dont_write_bytecode = True
if "numba" in sys.modules and os.environ.get("NUMBA_CACHE_DIR") is None:
    raise RuntimeError("g4c_env must be imported before numba (or NUMBA_CACHE_DIR must be set)")
os.environ.setdefault("NUMBA_CACHE_DIR", CACHE)
if CERT not in sys.path:
    sys.path.insert(0, CERT)
if HERE not in sys.path:
    sys.path.insert(0, HERE)


def clear_cache():
    """delete the compiled numba files of numba_cache/ (as cert/run_g4j.py deletes those of cert/__pycache__)"""
    d = os.environ.get("NUMBA_CACHE_DIR", CACHE)
    n = 0
    for root, _, files in os.walk(d):
        for f in files:
            if f.endswith(".nbi") or f.endswith(".nbc"):
                try:
                    os.remove(os.path.join(root, f))
                    n += 1
                except OSError:
                    pass
    return n
