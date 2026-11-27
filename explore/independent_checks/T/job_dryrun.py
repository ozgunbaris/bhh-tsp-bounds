"""
Dry run of a job file on the Mac: unpacks its source archive into <dir>/local/work exactly as the bootstrap of
cert/cluster/make_job.py does (tarfile.extractall), then runs the first command of the job (the regression) and a
small version of the second command from <dir>/local/work, so that paths and imports are checked.

usage: python3 job_dryrun.py <job file> <empty directory>
"""
import sys, os, base64, io, tarfile, subprocess, json

job, root = sys.argv[1], sys.argv[2]
text = open(job).read()
i = text.index('destination = "local/src.b64"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
raw = base64.b64decode("".join(text[j:k].split()))
work = os.path.join(root, "local", "work")
os.makedirs(os.path.join(work, "results"), exist_ok=True)
tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
i = text.index('destination = "local/commands.json"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
cmds = json.loads(text[j:k])
env = dict(os.environ)
first = cmds[0]
print("running", " ".join(first), flush=True)
r = subprocess.run([sys.executable, "-u"] + first, cwd=work, env=env)
print("exit code", r.returncode, flush=True)
# same script and options, small grid: h = 2^-5 below zeta = 1, 2^-4 above, first edge 0.02, growth 1.05, d = 0.02
opts = list(cmds[1][10:])
if "--chunks" in opts:
    opts[opts.index("--chunks") + 1] = "2"
small = [cmds[1][0], "0.54", "-0.08", "4", "3", "1.0", "0.02", "1.05", "5.5", "0.02"] + opts
print("running", " ".join(small), flush=True)
r = subprocess.run([sys.executable, "-u"] + small, cwd=work, env=env)
print("exit code", r.returncode, flush=True)
