"""Production V4_core (cert/verified_g4j.py) through its interface on a list of small grids; one JSON line each.
usage: python3 -I -B prod_batch.py <out.jsonl> <spec> [<spec> ...]   spec = kappa,c,n,q,s[,rf,rl,ratio]"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from prod_iface import prod_core, prod_edges
import numba
out = open(sys.argv[1], "a")
for spec in sys.argv[2:]:
    f = spec.split(",")
    kappa, c, n, q, s = float(f[0]), float(f[1]), int(f[2]), int(f[3]), int(f[4])
    edges = prod_edges(float(f[5]), float(f[6]), float(f[7])) if len(f) > 5 else None
    p0 = time.process_time()
    v, info, sec = prod_core(kappa, c, n, q, s, edges)
    cpu = time.process_time() - p0
    rec = {"spec": spec, "kappa": kappa, "c": c, "n": n, "q": q, "s": s, "rmode": 0 if edges is None else 1,
           "intervals": 0 if edges is None else len(edges) - 1, "value": repr(v), "value_hex": v.hex(),
           "info": info, "seconds": round(sec, 3), "cpu_seconds": round(cpu, 2), "threads": numba.get_num_threads()}
    print(json.dumps(rec), flush=True)
    out.write(json.dumps(rec) + "\n"); out.flush()
