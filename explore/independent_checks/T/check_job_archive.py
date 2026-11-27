"""Lists the source archive of a job file written by cert/cluster/make_job.py and compares each member of this
folder with the file on disk (sha256).  usage: python3 check_job_archive.py <job file>"""
import sys, base64, io, tarfile, hashlib, os, json
text = open(sys.argv[1]).read()
i = text.index('destination = "local/src.b64"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
raw = base64.b64decode("".join(text[j:k].split()))
print("archive sha256", hashlib.sha256(raw).hexdigest())
here = os.path.dirname(os.path.abspath(__file__))
with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
    for m in tar.getmembers():
        data = tar.extractfile(m).read()
        line = f"  {m.name:55s} {len(data):7d} bytes sha256 {hashlib.sha256(data).hexdigest()[:16]}"
        if m.name.startswith("../explore/independent_checks/T/"):
            disk = open(os.path.join(here, os.path.basename(m.name)), "rb").read()
            line += "  equal to the file on disk" if disk == data else "  DIFFERENT FROM THE FILE ON DISK"
        print(line)
i = text.index('destination = "local/commands.json"')
j = text.index("<<EOF", i) + len("<<EOF")
k = text.index("\nEOF", j)
for cmd in json.loads(text[j:k]):
    print("command:", " ".join(cmd))
