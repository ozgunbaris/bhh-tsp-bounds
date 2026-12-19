# Alignment of the gap and overlap manifests of bhh-gap2-full (certificate)

Run 16 December 2026, 10:23 PM CST, on the Mac (arm64, Python 3.13.9, `nice -n 15`, one process, NUMBA_NUM_THREADS 1,
13 s wall). Script `ovl_manifest_alignment.py` (sha256 184a498101e982a19374f453c4f0d2a29965d460987e71d070d53056a2c7326a),
output `ovl_manifest_alignment.json` (446cf1a54e1db853363625ee67c2cfa66ff291de40970c140b962b73d444490c), console log
`ovl_manifest_alignment.log` (611e50b7699165c2a10efe110e23720d45b14626d49226a2710ee76ed3cb5601).

## Result

The correction manifest of the overlap run agrees with the audited manifest of the gap run in every shard and every
column-range field, and both are the manifests that the run used, reconstructed byte for byte.

- Both plan commands of the job were repeated from the source archive extracted from the job file
  `gap2/overlap/code/jobs/bhh_gap2_ovl_full_named_gap2full_serverA.nomad` (sha256 of the submitted file a71bea9a...; archive 082bf1c2...; the 19
  file hashes equal the job header and the `source` lines of the run log). Gap and overlap parts of the job use the
  same archive.
- `vp_run.py plan`: 150 levels, 3,450 shards, 458,623,433 cells, 4,411,748 table boxes (the counts of the run log).
  With `created = '2026-12-10 19:01:52 UTC'` (the last second of the plan command in the log) the manifest has sha256
  369896e7c6e489c4d8c77bc9a3e3137f263438a88000524819c7cfbbcde084ab, the `HASH manifest.json` line of the run log.
- `ovl_run.py plan --variant A`: 3,450 shards, 458,623,433 cells. With `created = '2026-12-13 20:14:28 CST'` and the
  audited hash above it has sha256 6ab994d616ce98b3c328bfffad7faa42c90717366c4b9baa1283b2fd3302dd5f, the
  `OVLHASH manifest.json` line of the run log.
- Shard by shard (id, j, t, band, col_lo, col_hi, n_cells, col_cells, col_r3lo, col_r3hi), the two manifests have 0
  mismatches over 3,450 shards and 34,568 columns; at each of the 150 levels the shards cover the columns
  0 .. n_cols - 1 once and hold the level's cell count (0 failures).
- Ties to the run log, for each of the 3,450 shards: `cells=` of the SHARD line equals n_cells of the manifest,
  `nsel=` of the OVL line equals `subpos=` of the SHARD line, and `audited_sha256=` of the OVL line equals `sha256=`
  of the SHARD line (0 failures).

## What this settles and what it does not

It settles the open item of `gap2/overlap/audit` that `ovl_sum.py` does not compare the column ranges of the two
manifests, for this run: the manifests the run used are identical in these fields. Within a shard, `ovl_run.py`
recomputes the column edges and cell counts with `vp_cells` and compares them with the manifest (lines 393 to 442 of
the archived `ovl_run.py`), and the number of L'_K equals the set bits of the audited mask. Later runs should add the
comparison to `ovl_sum.py`.
