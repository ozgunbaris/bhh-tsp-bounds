"""Check the program archives that the job files of this repository carry.

usage: python3 -I -B tools/check_archives.py [--members]         check every job file (*.nomad)
       python3 -I -B tools/check_archives.py --extract JOB DIR    write the members of the archive of JOB into DIR

Every job file carries its program files as a base64 gzip tar archive (template "local/src.b64").  The check
decodes each archive in memory and prints one line per job file: whether the SHA-256 of the archive equals the
hash in the header comment, whether it equals the line "source archive sha256 ..." of each saved job log in the
folder results next to the job file, and how many archive members equal a repository file byte for byte.  With
--members it also prints every member with the repository files of the same SHA-256.  The check writes nothing.
It ends with exit code 1 if an archive differs from its header hash or from a saved log and with exit code 0
otherwise; members without an identical repository file are listed at the end.

--extract writes the members of one archive into a folder, for the tests that read a decoded copy of a job
archive (see the README); members whose path would leave the folder are skipped.
"""
import base64
import gzip
import hashlib
import io
import os
import re
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# the folders that .gitignore lists hold caches and copies, not repository files
SKIP_NAMES = {".git", ".venv", "__pycache__", "numba_cache"}
SKIP_PATHS = {"explore/independent_checks/T2_T3/prod_t2", "explore/independent_checks/T2_T3/prod_t3",
              "explore/review_2026-11-26/merge/decoded", "explore/deg_rev_code/orig_copy",
              "explore/deg_rev_code/mut", "explore/g4j_final_review/work", "explore/g4j_final_review/mutants",
              "explore/spur_rev_code/src", "explore/spur_rev_code/base", "explore/spur_rev_code/mut",
              "explore/spur_rev_code/nbcache", "explore/independent_checks/upper_bound/tables"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def archive_of(path):
    """Return the decoded archive of a job file as bytes."""
    lines = open(path, encoding="utf-8").read().splitlines()
    for i, line in enumerate(lines):
        if 'destination = "local/src.b64"' in line:
            start = next(j for j in range(i, len(lines)) if lines[j].rstrip().endswith("<<EOF")) + 1
            end = next(j for j in range(start, len(lines)) if lines[j].strip() == "EOF")
            return base64.b64decode("".join(lines[start:end]))
    raise SystemExit(f"{path}: no template local/src.b64")


def members_of(raw):
    """Return (name, data) for every regular file of a gzip tar archive."""
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(raw)), mode="r:") as tar:
        return [(m.name, tar.extractfile(m).read()) for m in tar.getmembers() if m.isfile()]


def extract(job, folder):
    top = os.path.realpath(folder)
    for name, data in members_of(archive_of(job)):
        target = os.path.realpath(os.path.join(top, name))
        if not target.startswith(top + os.sep):
            print(f"skipped {name}: the path leaves {folder}")
            continue
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "wb") as f:
            f.write(data)
        print(f"wrote {os.path.join(folder, os.path.relpath(target, top))}  sha256 {sha(data)}")
    return 0


def main(args):
    if args[:1] == ["--extract"] and len(args) == 3:
        return extract(args[1], args[2])
    if args not in ([], ["--members"]):
        raise SystemExit(__doc__)
    index, jobs = {}, []
    for top, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_NAMES
                         and os.path.relpath(os.path.join(top, d), ROOT).replace(os.sep, "/") not in SKIP_PATHS)
        for f in sorted(files):
            rel = os.path.relpath(os.path.join(top, f), ROOT)
            index.setdefault(sha(open(os.path.join(ROOT, rel), "rb").read()), []).append(rel)
            if f.endswith(".nomad"):
                jobs.append(rel)
    bad, unmatched = 0, []
    for rel in sorted(jobs):
        text = open(os.path.join(ROOT, rel), encoding="utf-8").read()
        head = re.search(r"Source archive sha256: ([0-9a-f]{64})", "\n".join(text.splitlines()[:5]))
        name = re.search(r'^job "([^"]+)"', text, re.M).group(1)
        raw = archive_of(os.path.join(ROOT, rel))
        h = sha(raw)
        same_head = head is not None and head.group(1) == h
        bad += not same_head
        resdir = os.path.join(ROOT, os.path.dirname(rel), "results")
        logs = sorted(f for f in (os.listdir(resdir) if os.path.isdir(resdir) else [])
                      if re.fullmatch(re.escape(name) + r"_[0-9a-f]{8}_stdout.*\.txt", f))
        notes = []
        for f in logs:
            m = re.search(r"^source archive sha256 ([0-9a-f]{64})",
                          open(os.path.join(resdir, f), encoding="utf-8").read(), re.M)
            if m is None:
                notes.append(f"{f} has no archive line")
            else:
                bad += m.group(1) != h
                notes.append(f"{f} {'equal' if m.group(1) == h else 'DIFFERS'}")
        members = members_of(raw)
        missing = [m for m, data in members if sha(data) not in index]
        unmatched += [(rel, m) for m in missing]
        print(f"{rel}: job {name}, archive {h[:16]}, header {'equal' if same_head else 'DIFFERS'}, "
              f"saved logs: {'; '.join(notes) if notes else 'none (the job did not run)'}; "
              f"{len(members) - len(missing)} of {len(members)} members equal to repository files")
        if args:
            for member, data in members:
                same = index.get(sha(data), [])
                print(f"    {member}  {len(data)} bytes  {sha(data)[:16]}  = "
                      f"{', '.join(same) if same else 'no file of the repository'}")
    print(f"{len(jobs)} job files; {bad} differences between archives, header hashes and saved logs; "
          f"{len(unmatched)} archive members without an identical repository file"
          + (":" if unmatched else ""))
    for rel, member in unmatched:
        print(f"    {rel}: {member}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
