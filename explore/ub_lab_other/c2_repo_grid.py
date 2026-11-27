"""
c2_repo_grid.py -- the grid of the Lean repository (bound 0.8549326): h = 11/5, w = 4,
4 gap classes of equal probability, 6 height classes of equal width.

Computed here, all by own code:
  forward one-step operator on the early machine (the operator of the repository) with
      cost tables 'okeefe' (repository style), 'quad' (exact conditional means), 'jensen'
  late-decision chain (causal rule with look-ahead w) with the same tables
usage: python3 c2_repo_grid.py what mode [m]
   what = fwd | late
"""
import sys
import numpy as np
import chain
import fwd
import multistep

if __name__ == '__main__':
    what = sys.argv[1]
    mode = sys.argv[2]
    m = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    w = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    h = 11.0 / 5.0
    g = chain.std_grid(h, 4, 6)
    print(f"grid: h = 11/5, gap boundaries {g.q}, 6 height classes; w = {w}; cost mode {mode}; m = {m}")
    V0 = None
    if m > 1:
        import os
        fn = f"c2_V_{what}_{mode}_w{w}_m1.npy"
        if os.path.exists(fn):
            V0 = np.load(fn)
            print("start from the saved one-step table", fn)
    if what == 'fwd':
        r = fwd.solve_fwd(g, w, mode, m=m, tol=1e-9, every=5, V0=V0, maxit=60 if m == 1 else 6)
    else:
        r = multistep.solve_backward(g, w, late=True, mode=mode, m=m, tol=1e-9, every=5, V0=V0,
                                     maxit=60 if m == 1 else 6)
    print(f"RESULT {what} w={w} mode={mode} m={m}: value in [{r['lo']:.10f}, {r['hi']:.10f}] after {r['it']} sweeps, "
          f"{r['nstates']} table entries")
    np.save(f"c2_V_{what}_{mode}_w{w}_m{m}.npy", r['V'])
