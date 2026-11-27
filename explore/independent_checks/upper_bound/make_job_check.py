"""
make_job_check.py  (independent check of the upper bound)

Writes ONE Nomad batch job file that runs, on one node:
  1. checks of the job environment: compare_order.py (state order of the checker = engine) and test_enclosures.py,
  2. a smoke test: engine and checker on the grid 2 x 4 with w = 5 (about 20 s), table deleted afterwards,
  3. the engine upper/spur_final/run_ub.py for the case of Theorem 10.1(b) with --saveV,
  4. the checker ub_check.py on the saved table (upper pass, then the lower pass),
  5. deletion of the saved table.
The job layout follows upper/cluster/make_job_ub.py (docker image python:3.12-slim, pip installs of numpy 2.3.5,
numba 0.62.1 and mpmath 1.3.0, sources as a base64 tar archive inside a template block, results through stdout).
Differences: the archive holds the four engine files of upper/spur_final at the top level and the checker files
in the folder check/; the group requests an ephemeral disk for the saved table; the bootstrap prints the
SHA-256 hash of every unpacked file, the free disk space, and the checker log at the end.

The script only writes the job file.  It does not contact the cluster.

usage: python3 make_job_check.py <job name> <node> <cores> <memory MB> <disk MB> <output file>
"""
import base64
import gzip
import hashlib
import io
import json
import os
import sys
import tarfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
ENGINE_DIR = os.path.join(ROOT, 'upper', 'spur_final')
ENGINE_FILES = ["ub_classes.py", "ub_automaton.py", "ub_engine.py", "run_ub.py"]
CHECK_FILES = ["ivfix.py", "automaton_check.py", "classes_check.py", "kernels_check.py", "ub_check.py",
               "compare_order.py", "test_enclosures.py", "delete_file.py"]
NUMPY = "2.3.5"
NUMBA = "0.62.1"
MPMATH = "1.3.0"
S5B_DIGEST = "9528e90726af37c1047a19b0e2776367d2942bbfe108d57b978690e8ac838661"   # job bhh_ub_s5b (paper, App. B)

CASE = ["--rule", "late", "--w", "5", "--h2", "5", "--Ng", "6", "--Ny", "8", "--sub", "3", "--tail", "12",
        "--spur", "--spos", "2", "--emax", "1", "--ke", "2", "--c0", "0.1", "--step", "0.01", "--K", "256"]
SMOKE = ["--rule", "late", "--w", "5", "--h2", "5", "--Ng", "2", "--Ny", "4", "--sub", "3", "--tail", "12",
         "--spur", "--spos", "2", "--emax", "1", "--ke", "2", "--c0", "0.1", "--step", "0.01", "--K", "256"]
COMMANDS = [
    ["check/compare_order.py", ".", "4", "2", "5", "2"],
    ["check/test_enclosures.py", "300", "5"],
    ["run_ub.py"] + SMOKE + ["--dtype", "f8", "--saveV", "V_smoke.npy", "--log", "results/ub_log.txt", "--tag", "smoke-w5-2x4"],
    ["check/ub_check.py", "--V", "V_smoke.npy"] + SMOKE + ["--lower", "--engine-log", "results/ub_log.txt",
                                                             "--log", "results/check_log.txt", "--tag", "smoke-w5-2x4"],
    ["check/delete_file.py", "V_smoke.npy"],
    ["run_ub.py"] + CASE + ["--dtype", "f4", "--tol", "1e-8", "--maxseconds", "60000", "--saveV", "V_s5.npy",
                            "--log", "results/ub_log.txt", "--tag", "s5-6x8-saveV"],
    ["check/ub_check.py", "--V", "V_s5.npy"] + CASE + ["--lower", "--engine-log", "results/ub_log.txt",
                                                         "--bound", "0.8355996", "--expect-g", "0.8355995493792606",
                                                         "--log", "results/check_log.txt", "--tag", "s5-6x8-check"],
    ["check/delete_file.py", "V_s5.npy"],
]


def archive(entries):
    """deterministic tar.gz (no time stamps), as in make_job_ub.py; entries = [(name in archive, path)]"""
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as tar:
            for name, path in entries:
                data = open(path, "rb").read()
                info = tarfile.TarInfo(name=name)
                info.size = len(data)
                info.mtime = 0
                info.mode = 0o644
                tar.addfile(info, io.BytesIO(data))
    return buf.getvalue()


def main():
    name, node, cores, memory, disk, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    assert 1 <= cores <= 48 and 256 <= memory <= 130000 and 300 <= disk <= 200000
    eng_entries = [(f, os.path.join(ENGINE_DIR, f)) for f in ENGINE_FILES]
    chk_entries = [("check/" + f, os.path.join(HERE, f)) for f in CHECK_FILES]
    eng_digest = hashlib.sha256(archive(eng_entries)).hexdigest()
    raw = archive(eng_entries + chk_entries)
    digest = hashlib.sha256(raw).hexdigest()
    files = {n: hashlib.sha256(open(p, "rb").read()).hexdigest() for n, p in eng_entries + chk_entries}
    blob = base64.b64encode(raw).decode()
    lines = "\n".join(blob[i:i + 100] for i in range(0, len(blob), 100))

    bootstrap = '''import base64, hashlib, io, json, os, platform, shutil, subprocess, sys, tarfile, tempfile, time

def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

print("bootstrap start " + stamp(), flush=True)
ncores = len(os.sched_getaffinity(0))
print("machine " + platform.machine() + ", python " + platform.python_version() + ", reserved cores " + str(ncores), flush=True)
subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "--no-cache-dir", "--root-user-action=ignore",
                       "numpy==NUMPY_VERSION", "numba==NUMBA_VERSION", "mpmath==MPMATH_VERSION"])
raw = base64.b64decode(open("/local/src.b64").read())
print("source archive sha256 " + hashlib.sha256(raw).hexdigest(), flush=True)
work = "/local/work"
os.makedirs(work + "/results", exist_ok=True)
tar = tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz")
tar.extractall(work)
for member in tar.getnames():
    print("file sha256 " + hashlib.sha256(open(os.path.join(work, member), "rb").read()).hexdigest() + " " + member, flush=True)
du = shutil.disk_usage(work)
print("disk at start: free " + str(round(du.free / 1e9, 1)) + " GB of " + str(round(du.total / 1e9, 1)) + " GB", flush=True)
import numpy, numba, mpmath
print("numpy " + numpy.__version__ + ", numba " + numba.__version__ + ", llvmlite " + __import__("llvmlite").__version__ + ", mpmath " + mpmath.__version__, flush=True)
env = dict(os.environ)
env["NUMBA_NUM_THREADS"] = str(ncores)
env["NUMBA_CACHE_DIR"] = tempfile.mkdtemp(prefix="numba_cache_")   # no compiled code from an earlier job
env["OMP_NUM_THREADS"] = "1"
env["PYTHONDONTWRITEBYTECODE"] = "1"
commands = json.loads(open("/local/commands.json").read())
failed = 0
for cmd in commands:
    print("")
    print("=== command: " + " ".join(cmd) + " | start " + stamp(), flush=True)
    t0 = time.time()
    r = subprocess.run([sys.executable, "-u"] + cmd, cwd=work, env=env)
    print("=== exit code " + str(r.returncode) + " after " + str(round(time.time() - t0)) + " s | end " + stamp(), flush=True)
    failed += r.returncode != 0
for log in ("results/ub_log.txt", "results/check_log.txt"):
    if os.path.exists(work + "/" + log):
        print("")
        print("=== " + log + " of this job")
        print(open(work + "/" + log).read(), flush=True)
du = shutil.disk_usage(work)
print("disk at end: free " + str(round(du.free / 1e9, 1)) + " GB", flush=True)
print("bootstrap end " + stamp() + ", failed commands: " + str(failed), flush=True)
sys.exit(1 if failed else 0)
'''.replace("NUMPY_VERSION", NUMPY).replace("NUMBA_VERSION", NUMBA).replace("MPMATH_VERSION", MPMATH)

    for text in (bootstrap, lines, json.dumps(COMMANDS)):
        for bad in ("${", "%{", "{{"):
            assert bad not in text, "a template must not contain " + bad

    header = ["# Written by explore/independent_checks/upper_bound/make_job_check.py.",
              "# Source archive sha256: " + digest,
              "# The four engine files packed as by upper/cluster/make_job_ub.py give the sha256 " + eng_digest
              + (" (equal to the archive of job bhh_ub_s5b)" if eng_digest == S5B_DIGEST else " (DIFFERS from job bhh_ub_s5b)"),
              "# Files of the archive (sha256):"] + ["#   %s  %s" % (h, n) for n, h in files.items()]
    job = '''HEADER
job "NAME" {
  datacenters = ["dc1"]
  type        = "batch"

  meta {
    run_tag = "independent-check-of-the-upper-bound"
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

    # the saved table V takes 27.0 GB (6,752,305,152 single-precision entries)
    ephemeral_disk {
      size = XDISKX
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
XBOOTX
EOF
      }

      template {
        destination = "local/commands.json"
        data        = <<EOF
XCOMMANDSX
EOF
      }

      template {
        destination = "local/src.b64"
        data        = <<EOF
XBLOBX
EOF
      }

      resources {
        cores  = XCORESX
        memory = XMEMORYX
      }
    }
  }
}
'''
    job = (job.replace("HEADER", "\n".join(header)).replace("NAME", name).replace("XHOSTX", node)
              .replace("XDISKX", str(disk)).replace("XCORESX", str(cores)).replace("XMEMORYX", str(memory))
              .replace("XCOMMANDSX", json.dumps(COMMANDS)).replace("XBOOTX", bootstrap.rstrip("\n"))
              .replace("XBLOBX", lines))
    with open(out, "w") as f:
        f.write(job)
    print("wrote %s: job %s on %s, %d cores, %d MB memory, %d MB disk, %d commands, %d bytes, archive sha256 %s, "
          "engine files %s" % (out, name, node, cores, memory, disk, len(COMMANDS), len(job), digest,
                               "equal to job bhh_ub_s5b" if eng_digest == S5B_DIGEST else "DIFFERENT from job bhh_ub_s5b"))


if __name__ == '__main__':
    main()
