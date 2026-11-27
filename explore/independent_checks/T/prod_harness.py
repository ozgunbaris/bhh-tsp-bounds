"""
Per-cell values of the production routine cert/verified_ext_u.py::T3_lower_u, for the audit only.

The production routine sums over rows ie, columns ix and level cells iz.  This harness takes its source text
(inspect.getsource), replaces exactly these four lines and nothing else:
    for ie in prange(n_eta):            ->  for cidx in prange(IE.shape[0]):  ie = IE[cidx]
    for ix in range(-n_xy, n_xy):       ->  for ix in range(IX[cidx], IX[cidx] + 1):
    for iz in range(nz):                ->  for iz in range(IZ[cidx], IZ[cidx] + 1):
    tot = dn(tot + dn(wz * val))        ->  out[cidx, 0] = val; out[cidx, 1] = wz
and compiles the result in the namespace of the production module.  The arithmetic of the routine runs unchanged.
For a cell (ie, ix, iz) that the routine skips, out stays NaN.

prod_cells(kappa, c, kxy, zeta_edges, dleg, nstrip, umode, IE, IX, IZ) -> array (n, 2) of (val, wz)
"""
import os, sys, inspect, textwrap
import numpy as np

CERT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "cert"))
sys.path.insert(0, CERT)
import numba
import verified_ext_u as P

_src = textwrap.dedent(inspect.getsource(P.T3_lower_u.py_func))
_rep = [
    ("    for ie in prange(n_eta):\n", "    for cidx in prange(IE.shape[0]):\n        ie = IE[cidx]\n"),
    ("        for ix in range(-n_xy, n_xy):\n", "        for ix in range(IX[cidx], IX[cidx] + 1):\n"),
    ("            for iz in range(nz):\n", "            for iz in range(IZ[cidx], IZ[cidx] + 1):\n"),
    ("                tot = dn(tot + dn(wz * val))\n", "                out[cidx, 0] = val\n                out[cidx, 1] = wz\n"),
    ("        acc[ie] = tot\n", "        pass\n"),
    ("def T3_lower_u(kappa, c, kxy, zeta_edges, dleg, nstrip, umode):",
     "def T3_cells_u(kappa, c, kxy, zeta_edges, dleg, nstrip, umode, IE, IX, IZ, out):"),
]
for old, new in _rep:
    assert _src.count(old) == 1, "unexpected production source: " + old
    _src = _src.replace(old, new)
_lines = [ln for ln in _src.splitlines() if not ln.startswith("@")]
_src = "\n".join(_lines) + "\n"
_ns = dict(P.__dict__)
exec(compile(_src, "<T3_cells_u>", "exec"), _ns)
_T3_cells = numba.njit(parallel=True)(_ns["T3_cells_u"])
SOURCE = _src


def prod_cells(kappa, c, kxy, zeta_edges, dleg, nstrip, umode, IE, IX, IZ):
    n = len(IE)
    out = np.full((n, 2), np.nan)
    _T3_cells(kappa, c, kxy, np.ascontiguousarray(zeta_edges, dtype=np.float64), dleg, nstrip, umode,
              np.ascontiguousarray(IE, dtype=np.int64), np.ascontiguousarray(IX, dtype=np.int64),
              np.ascontiguousarray(IZ, dtype=np.int64), out)
    return out


def prod_total(kappa, c, kxy, zeta_edges, dleg, nstrip, umode):
    return P.T3_lower_u(kappa, c, kxy, np.ascontiguousarray(zeta_edges, dtype=np.float64), dleg, nstrip, umode)
