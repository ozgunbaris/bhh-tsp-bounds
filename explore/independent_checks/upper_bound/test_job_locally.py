"""
test_job_locally.py  (independent check of the upper bound)

Unpacks the source archive of a job file written by make_job_check.py into a scratch folder and runs the
commands of the job that do not need the cluster (all commands up to the main engine run: environment checks
and the smoke test on the grid 2 x 4), with the environment of the bootstrap.  The main run is not started.

usage: python3 test_job_locally.py <job file> <scratch folder>
"""
import base64
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import time


def main():
    job, scratch = sys.argv[1], sys.argv[2]
    text = open(job).read()
    blocks = re.findall(r'destination = "local/([a-z0-9_.]+)"\n\s*data\s*= <<EOF\n(.*?)\nEOF', text, re.S)
    data = {name: body for name, body in blocks}
    raw = base64.b64decode(data['src.b64'])
    print('archive sha256', hashlib.sha256(raw).hexdigest())
    work = os.path.join(scratch, 'work')
    os.makedirs(os.path.join(work, 'results'), exist_ok=True)
    tar = tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz')
    tar.extractall(work, filter='data')
    for m in tar.getnames():
        print('file sha256', hashlib.sha256(open(os.path.join(work, m), 'rb').read()).hexdigest(), m)
    commands = json.loads(data['commands.json'])
    env = dict(os.environ)
    env['NUMBA_NUM_THREADS'] = env.get('NUMBA_NUM_THREADS', '2')
    env['OMP_NUM_THREADS'] = '1'
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    env['NUMBA_CACHE_DIR'] = os.path.join(scratch, 'numba_cache')
    failed = 0
    for cmd in commands:
        if cmd[0] == 'run_ub.py' and 'V_s5.npy' in cmd:
            print('stop before the main engine run:', ' '.join(cmd))
            break
        print('=== command:', ' '.join(cmd), flush=True)
        t0 = time.time()
        r = subprocess.run(['nice', '-n', '15', sys.executable, '-u'] + cmd, cwd=work, env=env)
        print('=== exit code %d after %.0f s' % (r.returncode, time.time() - t0), flush=True)
        failed += r.returncode != 0
    for log in ('results/ub_log.txt', 'results/check_log.txt'):
        p = os.path.join(work, log)
        if os.path.exists(p):
            print('===', log)
            print(open(p).read())
    print('failed commands:', failed)
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
