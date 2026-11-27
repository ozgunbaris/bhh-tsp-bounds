"""
Dry run of the job file bhh_indep_t3.nomad on the Mac: unpacks its source archive into <dir>/local/work exactly as the
bootstrap of cert/cluster/make_job.py does (tarfile.extractall), lists the members with their sha256 and compares the
files of the independent programs with the files on disk, then runs from <dir>/local/work the two self-test
commands of the job and reduced forms of the three final commands (squares of side 2^-5 instead of 2^-9, two chunks).
The reduced final commands must end with "ACCEPTANCE FAIL" (exit code 3), because a coarse grid gives a smaller sum
and combine_t3.py refuses grids other than the final one; this tests the failure path.

  python3 job_dryrun_t3.py <job file> <empty directory>
"""
import sys
import os
import io
import json
import base64
import hashlib
import tarfile
import subprocess

job, root = sys.argv[1], sys.argv[2]
if os.path.exists(root) and os.listdir(root):
    sys.exit("the directory must be empty")
text = open(job).read()
i = text.index('destination = "local/src.b64"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
raw = base64.b64decode("".join(text[j:k].split()))
print("archive sha256", hashlib.sha256(raw).hexdigest(), flush=True)
here = os.path.dirname(os.path.abspath(__file__))
cert = os.path.normpath(os.path.join(here, "..", "..", "..", "..", "..", "cert"))
with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
    for m in tar.getmembers():
        data = tar.extractfile(m).read()
        disk = open(os.path.normpath(os.path.join(cert, m.name)), "rb").read()
        print(f"  {m.name:62s} {len(data):7d} bytes sha256 {hashlib.sha256(data).hexdigest()[:16]} "
              f"{'equal to the file on disk' if disk == data else 'DIFFERENT FROM THE FILE ON DISK'}", flush=True)
work = os.path.join(root, "local", "work")
os.makedirs(os.path.join(work, "results"), exist_ok=True)
tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
i = text.index('destination = "local/commands.json"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
cmds = json.loads(text[j:k])
env = dict(os.environ)
env["NUMBA_CACHE_DIR"] = os.path.join(root, "numba_cache")
runs = [cmds[0], cmds[1]]
for c in cmds[2:4]:
    small = list(c)
    small[4] = "4"                                  # kxy 8 -> 4
    small[small.index("--chunks") + 1] = "2"
    runs.append(small)
runs.append(cmds[4])
for c in runs:
    print("=== command:", " ".join(c), flush=True)
    r = subprocess.run([sys.executable, "-I", "-B", "-u"] + c, cwd=work, env=env)
    print("=== exit code", r.returncode, flush=True)
