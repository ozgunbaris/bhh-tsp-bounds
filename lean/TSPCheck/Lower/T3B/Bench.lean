/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T3B

/-!
# Test entries of the check of `T₃` with choice (B)

Helper module of WP-N12b: monomorphic `Float` entries (WP-N11b's instance `FloatDir.instFast` at
`κ₀`, `c₀`) for the regression against the paper's program and for timings in native code. They
are not used by any proof or shard.

* `partsB zlo zhi d dth nR i j hk`: for the square `(i, j)` of side `2^-hk` and a level with the
  edge bounds `zlo`, `zhi`, the values of the high bins (bin `0` and the bins `i ≥ 1`) and of the
  low bins of the open vertices `k = 0, 1, 2` of `TSPCheck.T3B` (Proposition 8.18 with choice (B)
  of (vii) where it is certified), as a list of six pairs (value, flag);
* `partsA`: the same for WP-N6's `TSPCheck.T3` (choice (A) only);
* `cellB`, `cellA`: the cell value `∑_k Ψ_k` of both checks.
-/

namespace TSPCheck

namespace T3B

namespace Bench

/-- The high and low parts of the three open vertices of `T3B` (six pairs). -/
def partsB (zlo zhi d dth : Float) (nR : Nat) (i j : Int) (hk : Nat) : List (Float × Bool) :=
  letI : DirArith Float := FloatDir.instFast
  let κ := FloatDir.kappa0Fast
  let c := FloatDir.c0Fast
  let cd : TriCell.Cell Float := TriCell.cell i j hk
  [(0 : Fin 3), 1, 2].flatMap fun (k : Fin 3) =>
    if T3.kOk κ c (zlo, true) (zhi, true) cd k then
      let N := T3.kNum κ (zhi, true) cd.geo k
      let rb := (T2.rbarOf κ c (zlo, true)).1
      [hiPart cd k N rb d dth nR, loLoop cd k N rb dth nR T3.binFuel N.nlo Elem.zLo]
    else [(0, false), (0, false)]

/-- The high and low parts of the three open vertices of WP-N6's `T3` (six pairs). -/
def partsA (zlo zhi d dth : Float) (nR : Nat) (i j : Int) (hk : Nat) : List (Float × Bool) :=
  letI : DirArith Float := FloatDir.instFast
  let κ := FloatDir.kappa0Fast
  let c := FloatDir.c0Fast
  let cd : TriCell.Cell Float := TriCell.cell i j hk
  [(0 : Fin 3), 1, 2].flatMap fun (k : Fin 3) =>
    if T3.kOk κ c (zlo, true) (zhi, true) cd k then
      let N := T3.kNum κ (zhi, true) cd.geo k
      let rb := (T2.rbarOf κ c (zlo, true)).1
      let B0 := T3.bin0 N
      let v0 := if B0.2 then T3.binVal cd k B0.1 N.abar rb d nR else Elem.zLo
      let proper := Elem.leC N.nhi N.mlo && !(Elem.leC N.mlo N.nhi)
      let h := if proper then T3.hiLoop cd k N rb d dth nR T3.binFuel 0 N.mlo v0 else v0
      [h, T3.loLoop cd k N rb dth nR T3.binFuel N.nlo Elem.zLo]
    else [(0, false), (0, false)]

/-- The cell value `∑_k Ψ_k` of `T3B` (`cellPsi`). -/
def cellB (zlo zhi d dth : Float) (nR : Nat) (i j : Int) (hk : Nat) : Float × Bool :=
  @cellPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (d, dth) nR (zlo, true)
    (zhi, true) (@TriCell.cell Float FloatDir.instFast i j hk)

/-- The cell value `∑_k Ψ_k` of WP-N6's `T3` (`T3.cellPsi`). -/
def cellA (zlo zhi d dth : Float) (nR : Nat) (i j : Int) (hk : Nat) : Float × Bool :=
  @T3.cellPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (d, dth) nR (zlo, true)
    (zhi, true) (@TriCell.cell Float FloatDir.instFast i j hk)

/-- The enclosure of `|B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)|` with the exactness flag
(`Union3Lo.union3LoHi`): lower end, upper end, enclosure flag, exactness flag. -/
def union3 (cx cy r1 r2 r3 : Float) : Float × Float × Bool × Bool :=
  let u := @Union3Lo.union3LoHi Float FloatDir.instFast cx cy r1 r2 r3
  (u.1.lo, u.1.hi, u.1.ok, u.2)

/-- WP-N3b's upper bound `Union3.union3Hi` of the same union. -/
def union3Hi (cx cy r1 r2 r3 : Float) : Float × Bool :=
  @Union3.union3Hi Float FloatDir.instFast cx cy r1 r2 r3


end Bench

end T3B

end TSPCheck
