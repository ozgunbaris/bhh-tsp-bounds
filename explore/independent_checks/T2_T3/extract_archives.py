"""
Extracts the source archives embedded in the two Nomad job files of the T2 and T3 runs into prod_t2/ and prod_t3/,
checks their SHA-256 against the hashes printed in cert/results/cluster_log.txt, and compares every extracted
file with the file of the same name in cert/.  Only file contents are read; nothing in cert/ is changed.
"""
import base64, hashlib, io, os, sys, tarfile, filecmp

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
CERT = os.path.join(ROOT, "cert")
JOBS = {"prod_t2": ("bhh_c08_fine.nomad", "fade88ba95a4ba6f9ead8a8510354b8ec280c9e152d55f16997e8e485c15a387"),
        "prod_t3": ("bhh_t3_c08.nomad", "dab185a416d2b624bda9478a6739653276c9b428d655adaf8bd54d5cbeebfe7c")}
HERE = os.path.dirname(os.path.abspath(__file__))
for out, (job, want) in JOBS.items():
    text = open(os.path.join(CERT, "cluster", job)).read().splitlines()
    i = next(n for n, l in enumerate(text) if 'destination = "local/src.b64"' in l)
    assert "<<EOF" in text[i + 1]
    j = next(n for n in range(i + 2, len(text)) if text[n].strip() == "EOF")
    raw = base64.b64decode("".join(l.strip() for l in text[i + 2:j]))
    got = hashlib.sha256(raw).hexdigest()
    print(job, "sha256", got, "matches log" if got == want else "DIFFERS FROM LOG " + want)
    dest = os.path.join(HERE, out)
    os.makedirs(dest, exist_ok=True)
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        names = tar.getnames()
        for m in tar.getmembers():
            assert m.isfile() and "/" not in m.name and not m.name.startswith(".")
        tar.extractall(dest)
    for n in names:
        same = filecmp.cmp(os.path.join(dest, n), os.path.join(CERT, n), shallow=False) if os.path.exists(os.path.join(CERT, n)) else None
        print("   ", n, "identical to cert/" + n if same else ("differs from cert/" + n if same is False else "not in cert/"))
