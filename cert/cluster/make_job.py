"""
Writes a Nomad batch job file that runs scripts of the directory cert/ on the node mlds-deepdish5.

The job follows the pattern of Servers/toy.nomad (batch type, hostname constraint, docker driver, one attempt).
The Python sources travel inside the job file: a gzip tar archive of the listed files, base64 encoded, is written
to local/src.b64 by a template block.  Base64 text contains none of the sequences that HCL or the Go template
engine interpret.  A second template block holds the bootstrap script, which installs numpy and numba with pip,
unpacks the sources, sets the thread count to the number of reserved cores and runs the commands one after the
other.  Every result is printed to stdout, which Nomad keeps as the log of the task.

usage: python3 make_job.py <job name> <cores> <memory MB> <run tag> <output file> <command> [<command> ...]
       each command is one quoted string, for example "regress_u2.py" or "run_ext_u2.py 2 0.5 0.0 8 0.00125 0.5 0.01 1000 96 nolog"

The script only writes the job file.  It does not contact the cluster.
"""
import base64, gzip, io, json, os, sys, tarfile, hashlib

SOURCES = ["verified.py", "verified_ext.py", "verified_union.py", "verified_ext_u.py", "verified_ext_u2.py",
           "run_ext.py", "run_ext_u.py", "run_ext_u2.py", "regress_u.py", "regress_u2.py"]
# Further files of cert/ can be added through the variable BHH_EXTRA_SOURCES (names separated by commas).  Without
# it the archive holds the ten files above, and its sha256 equals that of the earlier jobs.
SOURCES = SOURCES + [f for f in os.environ.get("BHH_EXTRA_SOURCES", "").split(",") if f]
NUMPY = "2.3.5"; NUMBA = "0.62.1"          # the versions of the runs on the Mac

name, cores, memory, tag, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
commands = [c.split() for c in sys.argv[6:]]
assert commands and 1 <= cores <= 48 and 256 <= memory <= 90000
cert = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# The archive is built without time stamps, so equal source files give the same archive and the same sha256.
buf = io.BytesIO()
with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0) as gz:
    with tarfile.open(fileobj=gz, mode="w") as tar:
        for f in SOURCES:
            data = open(os.path.join(cert, f), "rb").read()
            info = tarfile.TarInfo(name=f); info.size = len(data); info.mtime = 0; info.mode = 0o644
            tar.addfile(info, io.BytesIO(data))
blob = base64.b64encode(buf.getvalue()).decode()
digest = hashlib.sha256(buf.getvalue()).hexdigest()
lines = "\n".join(blob[i:i + 100] for i in range(0, len(blob), 100))

bootstrap = '''import base64, hashlib, io, json, os, platform, subprocess, sys, tarfile, time

def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

print("bootstrap start " + stamp(), flush=True)
ncores = len(os.sched_getaffinity(0))
print("machine " + platform.machine() + ", python " + platform.python_version() + ", reserved cores " + str(ncores), flush=True)
subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "--no-cache-dir", "--root-user-action=ignore",
                       "numpy==NUMPY_VERSION", "numba==NUMBA_VERSION"])
raw = base64.b64decode(open("/local/src.b64").read())
print("source archive sha256 " + hashlib.sha256(raw).hexdigest(), flush=True)
work = "/local/work"
os.makedirs(work + "/results", exist_ok=True)
tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
import numpy, numba
print("numpy " + numpy.__version__ + ", numba " + numba.__version__ + ", llvmlite " + __import__("llvmlite").__version__, flush=True)
env = dict(os.environ)
env["NUMBA_NUM_THREADS"] = str(ncores)
env["OMP_NUM_THREADS"] = "1"
commands = json.loads(open("/local/commands.json").read())
failed = 0
for cmd in commands:
    print("")
    print("=== command: " + " ".join(cmd) + " | start " + stamp(), flush=True)
    t0 = time.time()
    r = subprocess.run([sys.executable, "-u"] + cmd, cwd=work, env=env)
    print("=== exit code " + str(r.returncode) + " after " + str(round(time.time() - t0)) + " s | end " + stamp(), flush=True)
    failed += r.returncode != 0
log = work + "/results/verified_log.txt"
if os.path.exists(log):
    print("")
    print("=== results/verified_log.txt of this job")
    print(open(log).read(), flush=True)
print("bootstrap end " + stamp() + ", failed commands: " + str(failed), flush=True)
sys.exit(1 if failed else 0)
'''.replace("NUMPY_VERSION", NUMPY).replace("NUMBA_VERSION", NUMBA)

for text in (bootstrap, lines, json.dumps(commands)):
    for bad in ("${", "%{", "{{"):
        assert bad not in text, "a template must not contain " + bad

job = '''# Written by cert/cluster/make_job.py.  Source archive sha256: DIGEST
job "NAME" {
  datacenters = ["dc1"]
  type        = "batch"

  meta {
    run_tag = "TAG"
  }

  constraint {
    attribute = "${attr.unique.hostname}"
    value     = "XHOSTX"
  }

  group "run" {
    count = 1

    # one attempt per submit: no local restart, no rescheduling
    restart {
      attempts = 0
      mode     = "fail"
    }

    reschedule {
      attempts  = 0
      unlimited = false
    }

    task "run" {
      driver = "docker"

      config {
        image   = "python:3.12-slim"
        command = "python3"
        args    = ["-u", "/local/bootstrap.py"]
      }

      template {
        destination = "local/bootstrap.py"
        data        = <<EOF
BOOTSTRAPEOF
      }

      template {
        destination = "local/commands.json"
        data        = <<EOF
COMMANDS
EOF
      }

      template {
        destination = "local/src.b64"
        data        = <<EOF
BLOB
EOF
      }

      resources {
        cores  = CORES
        memory = MEMORY
      }
    }
  }
}
'''
# the node comes from the variable BHH_NODE (default mlds-deepdish5)
job = (job.replace("XHOSTX", os.environ.get("BHH_NODE", "mlds-deepdish5")).replace("DIGEST", digest).replace("NAME", name).replace("TAG", tag).replace("CORES", str(cores))
          .replace("MEMORY", str(memory)).replace("BOOTSTRAP", bootstrap).replace("COMMANDS", json.dumps(commands))
          .replace("BLOB", lines))
with open(out, "w") as f:
    f.write(job)
print(f"wrote {out}: job {name}, {cores} cores, {memory} MB, {len(commands)} command(s), {len(job)} bytes, archive sha256 {digest}")
