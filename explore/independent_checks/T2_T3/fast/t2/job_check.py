"""
Checks a job file written by cert/cluster/make_job.py for the independent T2 program, without contacting the cluster.

  1. prints the sha256 of the source archive, every member with its size and sha256, and whether the members under
     ../explore/independent_checks/ equal the files on disk;
  2. prints the commands and the resources of the job;
  3. with an empty directory as second argument: unpacks the archive into <dir>/local/work as the bootstrap does
     (tarfile.extractall), then runs from <dir>/local/work the first command (the regression) and the main command
     with --levels 600:602 --square-slice 0:321296:4096, so that the paths and imports of the job are tested.

usage: python3 job_check.py <job file> [<empty directory>]
"""
import base64
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "..", ".."))     # project root (parent of cert/)


def block(text, dest):
    i = text.index(f'destination = "{dest}"')
    j = text.index("<<EOF", i) + len("<<EOF")
    k = text.index("\nEOF", j)
    return text[j:k]


job = sys.argv[1]
text = open(job).read()
raw = base64.b64decode("".join(block(text, "local/src.b64").split()))
print("job file sha256", hashlib.sha256(open(job, "rb").read()).hexdigest())
print("archive sha256", hashlib.sha256(raw).hexdigest(), "(header:", text.splitlines()[0].split()[-1] + ")")
ok = True
with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
    for m in tar.getmembers():
        data = tar.extractfile(m).read()
        line = f"  {m.name:62s} {len(data):7d} bytes sha256 {hashlib.sha256(data).hexdigest()[:16]}"
        disk = os.path.normpath(os.path.join(ROOT, "cert", m.name))
        if os.path.exists(disk):
            same = open(disk, "rb").read() == data
            ok = ok and same
            line += "  equal to the file on disk" if same else "  DIFFERENT FROM THE FILE ON DISK"
        else:
            line += "  (no file on disk)"
            ok = False
        print(line)
cmds = json.loads(block(text, "local/commands.json"))
for c in cmds:
    print("command:", " ".join(c))
for key in ("cores", "memory"):
    i = text.index(f"        {key}")
    print(text[i:text.index("\n", i)].strip())
i = text.index('value     = "')
print("node:", text[i:text.index("\n", i)].strip())
print("ARCHIVE MEMBERS EQUAL TO DISK" if ok else "ARCHIVE MEMBERS DIFFER FROM DISK")
if len(sys.argv) > 2:
    root = sys.argv[2]
    work = os.path.join(root, "local", "work")
    os.makedirs(os.path.join(work, "results"), exist_ok=True)
    tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
    env = dict(os.environ)
    runs = [cmds[0], cmds[1][:8] + ["--levels", "600:602", "--square-slice", "0:321296:4096", "--chunk-levels", "1",
                                    "--per-level", "--label", "dryrun"]]
    for c in runs:
        print("running", " ".join(c), flush=True)
        r = subprocess.run([sys.executable, "-u", "-B"] + c, cwd=work, env=env)
        print("exit code", r.returncode, flush=True)
