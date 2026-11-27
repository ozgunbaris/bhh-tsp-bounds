"""
Checks a job file of the independent program for W written by cert/cluster/make_job.py, without contacting the
cluster:
  1. prints the sha256 of the job file and of the source archive, every member with its size and sha256, and whether
     every member equals the file on disk (cert/<name>, or the path under ../explore/independent_checks/);
  2. prints the commands, the cores, the memory and the node of the job;
  3. with an empty directory as second argument: unpacks the archive into <dir>/local/work as the bootstrap does
     (tarfile.extractall), and runs from <dir>/local/work the first command (regress_w.py) and the main command on
     the grid n = 8, q = 1, s = 2 with the size grid of the main command (paths and imports of the job), with
     NUMBA_CACHE_DIR inside <dir>.

usage: python3 -I -B job_check.py <job file> [<empty directory>]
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
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))          # project root (parent of cert/)


def block(text, dest):
    i = text.index(f'destination = "{dest}"')
    j = text.index("<<EOF", i) + len("<<EOF")
    k = text.index("\nEOF", j)
    return text[j:k]


def main():
    job = sys.argv[1]
    text = open(job).read()
    raw = base64.b64decode("".join(block(text, "local/src.b64").split()))
    print("job file sha256", hashlib.sha256(open(job, "rb").read()).hexdigest())
    print("archive sha256", hashlib.sha256(raw).hexdigest(), "(header:", text.splitlines()[0].split()[-1] + ")")
    ok = True
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for m in tar.getmembers():
            data = tar.extractfile(m).read()
            line = f"  {m.name:52s} {len(data):7d} bytes sha256 {hashlib.sha256(data).hexdigest()[:16]}"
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
        root = os.path.abspath(sys.argv[2])
        work = os.path.join(root, "local", "work")
        os.makedirs(os.path.join(work, "results"), exist_ok=True)
        tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
        env = dict(os.environ)
        env["NUMBA_CACHE_DIR"] = os.path.join(root, "numba_cache")
        main_cmd = [c for c in cmds if c[0].endswith("run_w.py")][0]
        small = [main_cmd[0], main_cmd[1], main_cmd[2], "8", "1", "2"] + main_cmd[6:9] + ["--chunks", "3"]
        for c in (cmds[0], small):
            print("running", " ".join(c), flush=True)
            r = subprocess.run([sys.executable, "-u", "-B"] + c, cwd=work, env=env)
            print("exit code", r.returncode, flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
