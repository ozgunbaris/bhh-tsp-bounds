# Frozen definitions of the lean2 library

Nineteen definitions of the checker are frozen since 8 December 2026, 19:20 CST (task S0), because the soundness proofs speak about them: `gatherNext_spec` (`TSPConstant2/Upper/Gather.lean`) unfolds `gatherNext`, `gatherAB`, `gatherT` and reads `lpos`; `checkParU_spec` and its three loop lemmas (`TSPConstant2/Upper/CheckSpec.lean`, task L2) unfold `checkParU`, `checkLU`, `checkHiU`, `checkCfgU` and `checkFU`; and `certOp_le_of_certifyU2` (`TSPConstant2/Upper/U2Sound.lean`, task L2) unfolds `certifyU2`. A frozen definition may change only with a row in the change record (Section 4). Since task F1 (9 December 2026) every byte of `TSPCheck2/Upper/Layout.lean` and `TSPCheck2/Upper/Check.lean` is pinned as well (rule 5), and in `TSPCheck2/Upper/Sweep.lean` the call of the check in `certifyU2` and the commands before it (rule 3); every other definition, in particular the sweeps in `Sweep.lean`, may change freely.

The frozen definitions call phase-1 definitions (`rd32`, `wr32`, `zeroBytes`, `decodeList`, `prepCfg`, `rowsOfCfg`, `stateSumS`, `chunkLo`, `chunkHi`, `setupSOk`, `setupSInst` and the structures `Inst`, `SInst`, `UInst`, `Cfg`, `AutTables`), which the phase-1 build fixes; the phase-1 folder is read only.

## 1. Rules

1. Before changing a frozen definition, add a row to Section 4 with the date and time (CST), the task, the reason, the definitions changed, and the tests rerun (at least `scripts/run_tests.sh`, which runs T1 to T8 of `../lean_plan/LEAN_PLAN.md` Section 10 on 2 x 4 and 3 x 4 and the targeted probe of review R2, and fails if one of them fails; task F1); then replace its hash in Section 2 by the line that `python3 -I scripts/frozen_check.py --table` prints.
2. `python3 -I scripts/frozen_check.py` checks every frozen definition against Section 2 and exits with 1 if one changed or is missing. Since task F1 it also exits with 1 in four further cases, each of which can change what `native_decide` runs or what a name in a frozen definition denotes without changing the text of a frozen definition (review R2 showed the first two with mutation MC10, a new `def stateSumS` in `Check.lean` that shadowed the phase-1 `stateSumS` inside the unchanged `checkFU` and `residFU`):
   - `Layout.lean` or `Check.lean` differs from its hash in Section 3, or a Section 3 hash of these files other than that of task S0 appears in no row of Section 4 (rule 5);
   - the commands of `Sweep.lean` before `certifyU2`, other than declarations, are not exactly `import TSPCheck2.Upper.Check`, `namespace TSPCheck2.Upper`, `open TSPCheck.Upper` (rule 3);
   - a declaration in a library source has a name whose last component is an identifier of a frozen definition text (for example `stateSumS`, `rd32`, `setupSInst`), unless it is that frozen definition;
   - a library source contains, outside comments, `implemented_by`, `extern`, `unsafe`, an `attribute [...]` command, an attribute other than `inline`, `simp` and `reducible`, a `notation`, `infix`, `prefix`, `postfix`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `export`, `initialize` or `builtin_initialize` command, or a `set_option` other than `maxRecDepth`, `maxHeartbeats` and `pp.*`; or `lakefile.toml` names a library or program that the script does not scan. The library sources are every tree of `lakefile.toml` (`TSPCheck2`, `TSPConstant2`, `TSPShardsSmall2`, `TSPMainSmall2`, `TSPAudit2`, `TSPShards2`, `TSPMain2`, `TSPDiag2`), their root files and `U2Diag.lean`; until task F1 this scan covered only `TSPCheck2/` and `TSPConstant2/`.

   `../lean_plan/LEAN_PLAN.md` Section 5 forbids these attributes in the checker. The negative controls of task F1 (`scripts/f1/fc_mutations.py`, `logs/F1/F1_frozen_check_controls.out`) show each case. Run the script before every build that feeds a shard or a proof; every cluster job runs it on the node before `lake`.
3. In `certifyU2` only the call of the check is frozen: `if setupSOk P then let S := setupSInst P; checkParU S lay (T).1 gNum tasks else false`, where the table `T` is a sweep `(f S lay sweeps tasks)`. The script hashes `certifyU2` with `f` replaced by `SWEEP`, so replacing `iterateU` by another sweep function with the same arguments (for example the direct sweeps `iterateF`) keeps the frozen hash. Such a replacement needs no proof change: `certOp_le_of_certifyU2` (`TSPConstant2/Upper/U2Sound.lean`) unfolds `certifyU2` and passes the table to `certOp_le_of_checkParU` as `_`, so its proof never names the sweep and uses no property of it. The commands of `Sweep.lean` before `certifyU2` that are not declarations are pinned to `import TSPCheck2.Upper.Check`, `namespace TSPCheck2.Upper` and `open TSPCheck.Upper`, because they decide which constants `setupSOk`, `setupSInst` and `checkParU` in `certifyU2` denote; a change needs a row in Section 4 and the same change of `SWEEP_PREFIX` in `scripts/frozen_check.py`.
4. The hash covers the text of a definition from its first line (attributes and keyword) to its last line; doc comments are excluded, so editing a doc comment needs no record. The line numbers in Section 2 are those of task S0 and may move when other code in the file changes.
5. The file hashes of Section 3 pin `Layout.lean` and `Check.lean` byte for byte (task F1): a change of either file, also outside the frozen definitions (a new declaration, an `open` command, a comment), needs a row in Section 4 that names the first 16 hex digits of the new file hash, and the new hash in Section 3. `Sweep.lean` is expected to change (other definitions); its hash in Section 3 records the file at the freeze, and a changed hash of `Sweep.lean` alone is not a change of a frozen definition.

## 2. Frozen definitions

The hash is the sha256 of the definition text (UTF-8, lines joined by a newline, no final newline), computed by `scripts/frozen_check.py` (run, 8 December 2026, 19:20 CST). Every definition is a verbatim copy of `../lean_plan/proto/U2Proto.lean` (run: `python3 -I scripts/frozen_check.py --proto`, 0 differing).

| Definition | File | Lines | sha256 of the definition text |
|---|---|---|---|
| `Layout` | `TSPCheck2/Upper/Layout.lean` | 24-32 | `6a12bfb1eda5496c3931422bc9fb45314a970f3cfbce75b43847e4de76583d11` |
| `Layout.rel` | `TSPCheck2/Upper/Layout.lean` | 34-34 | `fc081f18b31bf68589821416d5ee2ba4212e541bd8ea86603e2a1fc11fac2c26` |
| `Layout.size` | `TSPCheck2/Upper/Layout.lean` | 36-36 | `46fb4bce31235669e2b6ab85d7eb79f437a4403b6c65c0601954a737a370e453` |
| `rflY` | `TSPCheck2/Upper/Layout.lean` | 38-38 | `34f5fc8a79e9590239a3d5db2d1a550b09baa70961a8a167d80b774662ff7ea7` |
| `lposGo` | `TSPCheck2/Upper/Layout.lean` | 42-47 | `c53200b30c14991f1f63c96729fc3ba9d5528400cf435485303170164a1dce0e` |
| `lpos` | `TSPCheck2/Upper/Layout.lean` | 50-54 | `e9e1fb2762005ebaf9808cddf055036d29b12507e09b1cf19963fa8fb20e604a` |
| `storedAt` | `TSPCheck2/Upper/Layout.lean` | 57-61 | `7a7e030b84675534e0c6e17ed017bedb2cfdb9746b7ccf60a14f0d6a9014dbfd` |
| `gatherT` | `TSPCheck2/Upper/Check.lean` | 22-25 | `a2d478a06a18e51a32a5bac2404f3caead6889adb2aa79a9e6c3fa3dc7931bb9` |
| `gatherAB` | `TSPCheck2/Upper/Check.lean` | 27-32 | `c83cc343dc24460787598bc8c7a2a9461924c87b1bc4a11daeca8e0fa6f52961` |
| `gatherNext` | `TSPCheck2/Upper/Check.lean` | 35-36 | `6696f33547794f4f44ca4a26e8dcadab480e3259fe7db7507afa0b1ba3ada1e7` |
| `checkFU` | `TSPCheck2/Upper/Check.lean` | 40-45 | `6c88b6e00f4226ec6a66635bb7f29c636aac33fe6e4162e592fb136590453291` |
| `checkCfgU` | `TSPCheck2/Upper/Check.lean` | 47-49 | `929ed25721128826bcccbc036a850e4123969a3ce727dd7e07c65a682d6d3fa1` |
| `checkHiU` | `TSPCheck2/Upper/Check.lean` | 51-53 | `0ec3014c08388c43ea03fbf85a72f9322e7c131c0a9e11fe1dbd1019e9cb6ed9` |
| `checkLU` | `TSPCheck2/Upper/Check.lean` | 55-58 | `5b16ece99c69fe654295b5e55710123b546ddf1ae63c65abea6a671f8ebc2f51` |
| `checkParU` | `TSPCheck2/Upper/Check.lean` | 60-65 | `9faff89b80054614e9648da26775b076112b8564f73362768af99806a93d3f05` |
| `residFU` | `TSPCheck2/Upper/Check.lean` | 69-76 | `83c21461ecd87e81954fd3f23d48a165ad70d0eab4234a636170524ecf30aa82` |
| `residLU` | `TSPCheck2/Upper/Check.lean` | 78-86 | `f95f2361db99912b373f506d9f7b82a9ab5103a3d0508a88400751edc35c18d8` |
| `residAllU` | `TSPCheck2/Upper/Check.lean` | 88-88 | `74057f2a2e5e3ba05601497a79f5c6e61ea77585cecc69dd54648efd810d8bd5` |
| `certifyU2` | `TSPCheck2/Upper/Sweep.lean` | 212-216 | `c27bf458d20e5bd51c234658e74b127166e93da332c39b75c63f2fc92c2fb9e8` |

What reads each group:
- `Layout`, `Layout.rel`, `rflY`, `lposGo`, `lpos`: the full table `Vfull(f, c) = rd32 Vst (lpos lay (decodeList c rad).toArray f)` that the check and the proofs speak about. `Layout.size` sizes the stored table in the sweeps; it sits in the same block of the file and is frozen with it.
- `storedAt`: no proof reads it; the sweeps and the layout tests use it to select the stored states. It is frozen because task S0 lists it.
- `gatherT`, `gatherAB`, `gatherNext`: the gathered next-state block; `gatherNext_spec` is proved about exactly these.
- `checkFU`, `checkCfgU`, `checkHiU`, `checkLU`, `checkParU`: the check of every state of the full table; `checkParU_spec` and its three loop lemmas (`TSPConstant2/Upper/CheckSpec.lean`) are proved about exactly these.
- `residFU`, `residLU`, `residAllU`: the largest residual over every state, the diagnostic from which gNum is chosen; no proof reads them, and a wrong residual can only make the check fail.
- `certifyU2`: the theorem `certOp_le_of_certifyU2` (`TSPConstant2/Upper/U2Sound.lean`) unfolds it (rule 3).

## 3. Files at the freeze

| File | sha256 at the freeze |
|---|---|
| `TSPCheck2/Upper/Layout.lean` | `5d565ba1a26d5bdb115fa127bb48bce1206485ad00a33a10e01caa1b51e7689f` |
| `TSPCheck2/Upper/Check.lean` | `d93331c4c07a4647390394ee4388054d509344772a9057d0e3d0f4fae44a9a56` |
| `TSPCheck2/Upper/Sweep.lean` | `3d36d9f9a9472b27534828a3ccdf09be5b8b5a96c29d169558fe01fb9da70b41` |

(run: `shasum -a 256`, 8 December 2026, 19:20 CST.) Every definition of `Check.lean` is frozen; `Layout.lean` also holds `heads`, `choiceList`, `directRel`, `relStep`, `relFix`, `mkLayout` and `lumpedCount`, which are not frozen as definitions (no proof needs them, because any layout defines some full table), but since task F1 their text is pinned through the file hash (rule 5); `Sweep.lean` holds the sweeps, which are not frozen. The hashes of `Layout.lean` and `Check.lean` above are still those of task S0 (run: `frozen_check.py`, 9 December 2026, 03:05 CST).

## 4. Change record

| Date and time (CST) | Task | Definitions | Change and reason | Tests rerun |
|---|---|---|---|---|
| 8 December 2026, 19:20 | S0 | all 19 | initial freeze: verbatim copies of the prototype `U2Proto.lean` | T1 to T5 on 2 x 4 and 3 x 4, T8 on 3 x 4 (`S0_SPLIT.md`) |
| 9 December 2026, 03:10 | F1 | none | no definition changed; rules 2, 3 and 5 extended (file pin of `Layout.lean` and `Check.lean`, pinned commands of `Sweep.lean` before `certifyU2`, shadowing check, scan of every library source), and the text corrected where it placed `checkParU_spec` in the prototype and said that `certOp_le_of_certifyU2` names the sweep (reviews R1 and R2) | the new `frozen_check.py` and its 14 negative controls; T1 to T8 and the CI build (`F1_FIXES.md`) |
