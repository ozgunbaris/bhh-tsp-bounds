"""
Checks a job file written by cert/cluster/make_job.py for the independent M program, without contacting the cluster.

  1. prints the sha256 of the job file and of the source archive, every member with its size and sha256, and whether
     each member equals the file on disk (members are named relative to cert/);
  2. prints the commands, the resources and the node of the job;
  3. with an empty directory as second argument: unpacks the archive into <dir>/local/work as the bootstrap does
     (tarfile.extractall), then runs from <dir>/local/work the first command (the regression) and a dry run of the
     production grid on the first squares 6520..6527 (log file in <dir>), so that the paths and imports of the job
     are tested.

usage: python3 job_check_m.py <job file> [<empty directory>]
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
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))     # project root (parent of cert/)


def block(text, dest):
    i = text.index(f'destination = "{dest}"')
    j = text.index("<<EOF", i) + len("<<EOF")
    k = text.index("\nEOF", j)
    return text[j:k]


def main(argv):
    job = argv[0]
    text = open(job).read()
    raw = base64.b64decode("".join(block(text, "local/src.b64").split()))
    print("job file sha256", hashlib.sha256(open(job, "rb").read()).hexdigest())
    print("archive sha256", hashlib.sha256(raw).hexdigest(), "(header:", text.splitlines()[0].split()[-1] + ")")
    ok = True
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for m in tar.getmembers():
            data = tar.extractfile(m).read()
            line = f"  {m.name:58s} {len(data):7d} bytes sha256 {hashlib.sha256(data).hexdigest()}"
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
    if len(argv) > 1:
        root = argv[1]
        if os.listdir(root):
            print("the directory is not empty")
            return 2
        work = os.path.join(root, "local", "work")
        os.makedirs(os.path.join(work, "results"), exist_ok=True)
        tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
        env = dict(os.environ)
        env["NUMBA_CACHE_DIR"] = os.path.join(root, "numba_cache")
        run = cmds[1]
        dry = run[:7] + ["6520", "6528", "--label", "dryrun", "--parts", "2", "--log", os.path.join(root, "dry.log")]
        for c in (cmds[0], dry):
            print("running", " ".join(c), flush=True)
            r = subprocess.run([sys.executable, "-u", "-B"] + c, cwd=work, env=env)
            print("exit code", r.returncode, flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
