#!/usr/bin/env python3
"""Write a Nomad batch job that builds this Lean project on a node of the lab cluster.

Usage, from the folder lean/:
  python3 -I cluster/make_lean_job.py NAME CORES MEMORY_MB OUT.nomad [--extra FILE ...]
      [--exclude PATTERN ...] [--mount HOSTPATH:PATH[:ro]] -- CMD [CMD ...]

The node is the environment variable BHH_NODE (default mlds-deepdish5). The job file carries the
Lean sources of lean/ (without .lake, .lake.nosync, scratch and .git) and the files named by
--extra as a base64 tar archive in a template block (minus the files whose path relative to lean/
matches a --exclude pattern of fnmatch, where * also matches /), the same pattern as
upper/cluster/make_job_ub.py. The container (python:3.12-slim) installs curl, git and
ca-certificates with apt, installs elan from the official installer of leanprover, unpacks the
sources, runs `lake exe cache get` (the compiled Mathlib of lake-manifest.json) and then runs each
CMD with bash in the project folder. The output of each CMD goes to a file in the container; the
task log (stdout) gets its exit code, its time, its last 40 lines and every line with "error",
"sorry" or "depends on axioms". Container files are lost after the job, so the log is the
result. The script only writes the job file; it does not contact the cluster.

--mount (added 10 Dec 2026 for the repair of bhh-lean-lower-06656) adds one docker bind mount to the
task; a relative HOSTPATH is relative to the task folder on the node, so
`../../ALLOC/run/local:/old:ro` mounts the task folder of an earlier allocation ALLOC of the same
node read-only at /old (the node's docker plugin must allow volumes). Without --mount the job file
is unchanged.
"""
import base64
import fnmatch
import gzip
import hashlib
import io
import json
import os
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP = {'.lake', '.lake.nosync', 'scratch', '.git'}


def archive(extra, exclude=()):
    files = []
    for dp, dn, fn in os.walk(ROOT):
        rel = os.path.relpath(dp, ROOT)
        dn[:] = sorted(d for d in dn if not (rel == '.' and d in SKIP))
        for f in sorted(fn):
            r = os.path.normpath(os.path.join(rel, f))
            if not any(fnmatch.fnmatchcase(r, pat) for pat in exclude):
                files.append(r)
    files += [os.path.relpath(os.path.abspath(e), ROOT) for e in extra]
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode='wb', mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w') as tar:
            for rel in sorted(set(files)):
                data = open(os.path.join(ROOT, rel), 'rb').read()
                info = tarfile.TarInfo(name=rel)
                info.size, info.mtime, info.mode = len(data), 0, 0o644
                tar.addfile(info, io.BytesIO(data))
    return buf.getvalue(), len(set(files))


BOOTSTRAP = r'''import base64, hashlib, io, json, os, subprocess, tarfile, time

def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

def run(cmd, cwd=None, env=None, log=None):
    t0 = time.time()
    print("=== " + cmd + " | start " + stamp(), flush=True)
    out = open(log, "w") if log else None
    r = subprocess.run(["bash", "-c", cmd], cwd=cwd, env=env, stdout=out or None,
                       stderr=subprocess.STDOUT if out else None)
    if out:
        out.close()
        lines = open(log, errors="replace").read().splitlines()
        keep = [l for l in lines if "error" in l or "sorry" in l or "depends on axioms" in l]
        for l in keep[:200]:
            print("  | " + l[:400])
        print("  last lines:")
        for l in lines[-40:]:
            print("  | " + l[:400])
    print("=== exit code " + str(r.returncode) + " after " + str(round(time.time() - t0)) + " s", flush=True)
    return r.returncode

print("bootstrap start " + stamp() + ", cores " + str(len(os.sched_getaffinity(0))), flush=True)
if run("apt-get update -qq && apt-get install -y -qq curl git ca-certificates > /dev/null"):
    raise SystemExit(1)
home = os.path.expanduser("~")
if run("curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh"
       " && sh /tmp/elan-init.sh -y --default-toolchain none > /dev/null"):
    raise SystemExit(1)
env = dict(os.environ)
env["PATH"] = home + "/.elan/bin:" + env["PATH"]
raw = base64.b64decode(open("/local/src.b64").read())
print("source archive sha256 " + hashlib.sha256(raw).hexdigest(), flush=True)
work = "/local/work/lean"
os.makedirs(work, exist_ok=True)
tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz").extractall(work)
for d in ("scripts",):
    p = os.path.join(work, d)
    for f in os.listdir(p):
        os.chmod(os.path.join(p, f), 0o755)
if run("lake exe cache get", cwd=work, env=env, log="/local/cache.log"):
    raise SystemExit(1)
failed = 0
for i, cmd in enumerate(json.loads(open("/local/commands.json").read())):
    failed += run(cmd, cwd=work, env=env,
                  log="/local/cmd" + str(i) + ".log") != 0
print("bootstrap end " + stamp() + ", failed commands: " + str(failed), flush=True)
raise SystemExit(1 if failed else 0)
'''

JOB = '''# Written by lean/cluster/make_lean_job.py. Source archive sha256: DIGEST (NFILES files)
job "NAME" {
  datacenters = ["dc1"]
  type        = "batch"

  constraint {
    attribute = "${attr.unique.hostname}"
    value     = "XHOSTX"
  }

  group "run" {
    count = 1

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


def main():
    args = sys.argv[1:]
    if '--' not in args or len(args) < 6:
        sys.exit(__doc__)
    head, cmds = args[:args.index('--')], args[args.index('--') + 1:]
    name, cores, memory, out = head[0], int(head[1]), int(head[2]), head[3]
    extra = [head[i + 1] for i, a in enumerate(head) if a == '--extra']
    exclude = [head[i + 1] for i, a in enumerate(head) if a == '--exclude']
    mounts = [head[i + 1] for i, a in enumerate(head) if a == '--mount']
    assert cmds and 1 <= cores <= 48 and 1024 <= memory <= 180000 and len(mounts) <= 1
    raw, nfiles = archive(extra, exclude)
    blob = base64.b64encode(raw).decode()
    lines = '\n'.join(blob[i:i + 100] for i in range(0, len(blob), 100))
    for text in (BOOTSTRAP, lines, json.dumps(cmds)):
        for bad in ('${', '%{', '{{'):
            assert bad not in text, 'a template must not contain ' + bad
    job = JOB
    for key, val in (('DIGEST', hashlib.sha256(raw).hexdigest()), ('NFILES', str(nfiles)),
                     ('NAME', name), ('XHOSTX', os.environ.get('BHH_NODE', 'mlds-deepdish5')),
                     ('CORES', str(cores)), ('MEMORY', str(memory)), ('BOOTSTRAP', BOOTSTRAP),
                     ('COMMANDS', json.dumps(cmds)), ('BLOB', lines)):
        job = job.replace(key, val)
    if mounts:
        for bad in ('${', '%{', '{{', '"'):
            assert bad not in mounts[0]
        line = '        args    = ["-u", "/local/bootstrap.py"]\n'
        assert job.count(line) == 1
        job = job.replace(line, line + '        volumes = ["%s"]\n' % mounts[0])
    open(out, 'w', encoding='utf-8').write(job)
    print(f'wrote {out}: job {name}, {cores} cores, {memory} MB, {len(cmds)} command(s), '
          f'{nfiles} files, {len(job)} bytes')


if __name__ == '__main__':
    main()
