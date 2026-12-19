"""Import environment of the overlap-correction code (gap2/overlap/code).

Import this module before any vp_* module.  It
- puts gap2/verified_proto (the audited code, imported read-only, never edited) and this folder on sys.path, or, on a
  cluster node where all files sit in one directory, the directory of this file;
- keeps numba's on-disk cache in <this folder>/numba_cache (or $OVL_NUMBA_CACHE).  vp_tables.py forces
  numba.config.CACHE_DIR to verified_proto/numba_cache when it is imported; the class swap below makes numba's config
  module ignore any later assignment of CACHE_DIR that does not lie inside our cache folder, so that importing the
  audited modules writes nothing into gap2/verified_proto;
- sets sys.dont_write_bytecode, so no __pycache__ is written next to the audited sources.
"""
import os
import sys
import types

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
_VP = os.path.normpath(os.path.join(HERE, '..', '..', 'verified_proto'))
if not os.path.exists(os.path.join(_VP, 'vp_tables.py')):
    _VP = HERE                      # flat layout on a cluster node
CACHE = os.environ.get('OVL_NUMBA_CACHE', os.path.join(HERE, 'numba_cache'))
os.environ['NUMBA_CACHE_DIR'] = CACHE

import numba  # noqa: E402
import numba.core.config as _cfg  # noqa: E402


class _GuardedConfig(types.ModuleType):
    def __setattr__(self, k, v):
        if k == 'CACHE_DIR' and not str(v).startswith(CACHE):
            return
        super().__setattr__(k, v)


if not isinstance(_cfg, _GuardedConfig):
    _cfg.__class__ = _GuardedConfig
_cfg.CACHE_DIR = CACHE
for p in (HERE, _VP):
    if p not in sys.path:
        sys.path.insert(0, p)
VP_DIR = _VP
CERT_DIR = os.path.normpath(os.path.join(_VP, '..', '..', 'cert'))
if not os.path.exists(os.path.join(CERT_DIR, 'verified.py')):
    CERT_DIR = _VP
