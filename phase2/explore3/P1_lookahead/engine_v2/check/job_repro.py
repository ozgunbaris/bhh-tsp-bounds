"""check/job_repro.py JOBFILE OUTDIR: unpack the source archive of a job file written by make_job_rs.py into OUTDIR
(a new empty folder), check its sha256 against the job header, and print the job's commands with --Ng 2 --Ny 4,
--log OUTDIR/results/ub_log.txt (one JSON list per command), for check/job_repro.sh."""
import base64, hashlib, io, json, os, re, sys, tarfile
job, out = sys.argv[1], sys.argv[2]
txt = open(job).read()
digest = re.search(r'Source archive sha256: ([0-9a-f]{64})', txt).group(1)
blob = re.search(r'destination = "local/src.b64"\s*\n\s*data\s*=\s*<<EOF\n(.*?)\nEOF', txt, re.S).group(1)
raw = base64.b64decode(''.join(blob.split()))
if hashlib.sha256(raw).hexdigest() != digest:
    sys.exit('archive sha256 differs from the job header')
cmds = json.loads(re.search(r'destination = "local/commands.json"\s*\n\s*data\s*=\s*<<EOF\n(.*?)\nEOF', txt, re.S).group(1))
os.makedirs(out, exist_ok=False)
os.makedirs(os.path.join(out, 'results'))
with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as tf:
    for m in tf.getmembers():
        if not m.isfile() or '/' in m.name or m.name.startswith('.'):
            sys.exit('unexpected archive member ' + m.name)
    tf.extractall(out, filter='data')
sys.stderr.write('archive sha256 %s ok, files %s\n' % (digest, sorted(os.listdir(out))))
for c in cmds:
    c = list(c)
    for key, val in (('--Ng', '2'), ('--Ny', '4'), ('--log', os.path.join(out, 'results', 'ub_log.txt'))):
        c[c.index(key) + 1] = val
    print(json.dumps(c))
