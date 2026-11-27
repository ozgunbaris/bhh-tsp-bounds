"""
check_ir_spur.py  (review code; adapted from rev/check_ir.py of the earlier engine review)

Fast-math flags and fused multiply-add instructions in the compiled kernels of the engine with spurs (LLVM IR and
assembly of this machine).  Run it on the reviewed files and on a copy in which the flag of wsum is removed: in
the copy no instruction may carry a flag and no fused instruction may occur.
usage: python3 check_ir_spur.py <folder>
"""
import os, re, sys, tempfile, shutil
tmp = tempfile.mkdtemp(prefix='nbcache_')
os.environ['NUMBA_CACHE_DIR'] = tmp          # fresh compilation, the IR is then available
sys.path.insert(0, os.path.abspath(sys.argv[1]))
import math
import numpy as np
import ub_classes as uc, ub_automaton as ua, ub_engine as ue

cls = uc.make_classes(math.sqrt(4.25), 3, 4, 'eq', 'eq', sub=2, tail=3)
sp = uc.make_spur(cls, 3, 2, 1, 2, '0.2', '0.08', 24)
A = ua.build('late', 3, spos=2)
pb = ue.Problem(A, cls, sp)
V = np.random.default_rng(1).uniform(0, 2, size=(pb.NC, pb.F))
for W in (V, V.astype(np.float32)):
    ue.verified_pass(pb, W)
    ue.float_pass(pb, W)
    pb.residual_ref(W, True)
    r1 = np.empty(pb.NL); r2 = np.empty(pb.NL); cnt = np.empty(pb.NL, dtype=np.int64)
    ue.masked_kernel(pb.w, pb.Ng, pb.Ny, pb.F, W.astype(np.float64), pb.ctab, pb.tab_base, *pb.auto_ref,
                     np.ones((pb.NC, pb.F), np.uint8), np.zeros((1, 1), np.uint8), False, True, r1, r2, cnt)
ue.value_iteration(pb, dtype=np.float32, maxsweeps=2)

flag = re.compile(r'=\s*(fadd|fsub|fmul|fdiv|frem|fneg|fcmp|call|select|phi)\s+((?:fast|nnan|ninf|nsz|arcp|contract|afn|reassoc)\b[ a-z]*)')
tot_flag = 0
tot_fused = 0
for name in ('_fill_span', 'sweep_kernel', 'sweep_kernel_ref', 'masked_kernel', 'wsum', 'spur_row', 'spur_ext'):
    fn = getattr(ue, name)
    for sig in fn.signatures:
        ir = fn.inspect_llvm(sig)
        asm = fn.inspect_asm(sig)
        nfl = {}
        for m in flag.finditer(ir):
            key = m.group(1) + ' ' + m.group(2).strip()
            nfl[key] = nfl.get(key, 0) + 1
        nplain = len(re.findall(r'=\s*(fadd|fsub|fmul|fdiv)\s+(double|float|<)', ir))
        nfmuladd = len(re.findall(r'llvm\.fmuladd|llvm\.fma\b|llvm\.fma\.', ir))
        fused = re.findall(r'\b(fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|vfmadd\w*|vfmsub\w*|vfnmadd\w*)\b', asm)
        nnext = len(re.findall(r'call[^\n]*nextafter', ir))
        vtypes = [str(a) for a in sig if 'array' in str(a)][:2]
        if name != 'wsum':
            tot_flag += sum(nfl.values())
            tot_fused += len(fused) + nfmuladd
        print('%-17s %-44s plain fadd/fsub/fmul/fdiv: %4d  flagged: %s  fmuladd/fma intrinsics: %d  fused instructions in '
              'assembly: %d %s  nextafter calls: %d' % (name, ' '.join(vtypes)[:44], nplain, nfl or 0, nfmuladd, len(fused),
                                                        sorted(set(fused)), nnext))
print('TOTAL outside wsum: flagged instructions %d, fused instructions or intrinsics %d' % (tot_flag, tot_fused))
shutil.rmtree(tmp, ignore_errors=True)
