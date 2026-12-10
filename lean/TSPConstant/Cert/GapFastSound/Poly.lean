/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.GapRegions
import TSPCheck.Lower.GapFast

/-!
# Soundness of the fast gap check: the polynomial of Lemma 8.23

Helper module of WP-N7b. `polyR` is the real form of `TSPCheck.GapFast.polyIv`, the sum of
Lemma 8.23 (`lem:Gform`, paper:2055-2073) over the admissible exponents in a factored form;
`polyIv_sound` gives the enclosure, and `polyR_eq` the identity with the sum over the lists
`GapRegions.adm` of WP-N7 (written out in `adm000_eq` to `adm111_eq`, checked by `rfl`).
-/

namespace TSPConstant

namespace WP_N7b

open TSPCheck TSPCheck.GapRegions TSPCheck.GapFast DirArithModel WP_N7

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The polynomial of Lemma 8.23 -/

/-- The real form of `GapFast.fIv`. -/
noncomputable def fR (m : ℤ) (y : ℝ) : ℝ :=
  if m < 0 then 0 else if m = 0 then 1 else if m = 1 then 1 + y else (1 + y) + y ^ 2 * (1 / 2)

/-- The real form of `GapFast.mulF`. -/
noncomputable def mulFR (a : ℝ) (m : ℤ) (y : ℝ) : ℝ :=
  if m < 0 then 0 else if m = 0 then a else a * fR m y

/-- The real form of `GapFast.mulQ`. -/
noncomputable def mulQR (x : ℝ) (A m : ℤ) (y1 y2 : ℝ) : ℝ :=
  if A < 0 then 0
  else if A = 0 then mulFR x m y2
  else if m - 1 < 0 then mulFR x m y2 else mulFR x m y2 + mulFR (x * y1) (m - 1) y2

/-- The real form of `GapFast.polyIv`. -/
noncomputable def polyR (b1 b2 bt : Bool) (x1 y1 x2 y2 z : ℝ) : ℝ :=
  let A : ℤ := if b1 then 0 else 1
  let B : ℤ := if b2 then 1 else 2
  let M : ℤ := if bt then 1 else 2
  mulQR (fR M z) A B y1 y2 +
    mulFR (mulQR x1 (A - 1) (B - 1) y1 y2 + mulQR x2 A (B - 1) y1 y2) (M - 1) z +
    (if M < 2 ∨ B < 2 then 0
      else mulFR (mulQR (x1 * x2) (A - 1) (B - 2) y1 y2 +
        mulQR (x2 ^ 2 * (1 / 2)) A (B - 2) y1 y2) (M - 2) z)

theorem fIv_sound {y : Ival α} {Y : ℝ} (hy : Encl y Y) (m : ℤ) : Encl (fIv m y) (fR m Y) := by
  unfold fIv fR
  split_ifs
  · exact Encl.zero
  · exact Encl.one
  · exact Encl.one.add hy
  · exact (Encl.one.add hy).add (hy.sqr.mul halfIv_sound)

theorem mulF_sound {a y : Ival α} {A Y : ℝ} (ha : Encl a A) (hy : Encl y Y) (m : ℤ) :
    Encl (mulF a m y) (mulFR A m Y) := by
  unfold mulF mulFR
  split_ifs
  · exact Encl.zero
  · exact ha
  · exact ha.mul (fIv_sound hy m)

theorem mulQ_sound {x y1 y2 : Ival α} {X Y1 Y2 : ℝ} (hx : Encl x X) (h1 : Encl y1 Y1)
    (h2 : Encl y2 Y2) (A m : ℤ) : Encl (mulQ x A m y1 y2) (mulQR X A m Y1 Y2) := by
  unfold mulQ mulQR
  split_ifs
  · exact Encl.zero
  · exact mulF_sound hx h2 m
  · exact mulF_sound hx h2 m
  · exact (mulF_sound hx h2 m).add (mulF_sound (hx.mul h1) h2 (m - 1))

theorem encl_ite {p : Prop} [Decidable p] {I J : Ival α} {x y : ℝ} (hI : Encl I x)
    (hJ : Encl J y) : Encl (if p then I else J) (if p then x else y) := by
  split_ifs
  · exact hI
  · exact hJ

theorem polyIv_sound {x1 y1 x2 y2 z : Ival α} {X1 Y1 X2 Y2 Z : ℝ} (hx1 : Encl x1 X1)
    (hy1 : Encl y1 Y1) (hx2 : Encl x2 X2) (hy2 : Encl y2 Y2) (hz : Encl z Z) (b1 b2 bt : Bool) :
    Encl (polyIv b1 b2 bt x1 y1 x2 y2 z) (polyR b1 b2 bt X1 Y1 X2 Y2 Z) := by
  unfold polyIv polyR
  dsimp only
  exact ((mulQ_sound (fIv_sound hz _) hy1 hy2 _ _).add (mulF_sound
    ((mulQ_sound hx1 hy1 hy2 _ _).add (mulQ_sound hx2 hy1 hy2 _ _)) hz _)).add
    (encl_ite Encl.zero (mulF_sound ((mulQ_sound (hx1.mul hx2) hy1 hy2 _ _).add
      (mulQ_sound (hx2.sqr.mul halfIv_sound) hy1 hy2 _ _)) hz _))

/-! ## The identity with the sum over the admissible tuples -/

-- The `rfl` proofs below evaluate the filter of `3^7` tuples, which needs a deeper recursion.
set_option maxRecDepth 100000 in
/-- The admissible tuples `adm000` written out. -/
theorem adm000_eq : adm000 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩,
     ⟨0, 0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 2⟩,
     ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1⟩,
     ⟨0, 0, 0, 2, 0, 0, 2⟩, ⟨0, 0, 0, 2, 0, 1, 0⟩, ⟨0, 0, 0, 2, 0, 1, 1⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩,
     ⟨0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0, 1, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 1⟩,
     ⟨0, 0, 1, 1, 0, 1, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 1⟩,
     ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 1⟩, ⟨0, 1, 1, 0, 0, 0, 0⟩] := by
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm001` written out. -/
theorem adm001_eq : adm001 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩,
     ⟨0, 0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 2⟩,
     ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 1⟩,
     ⟨0, 0, 1, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 1⟩] := by
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm010` written out. -/
theorem adm010_eq : adm010 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩,
     ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1⟩,
     ⟨0, 0, 0, 2, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩,
     ⟨0, 1, 0, 1, 0, 0, 0⟩] := by
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm011` written out. -/
theorem adm011_eq : adm011 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩,
     ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩] :=
    by rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm100` written out. -/
theorem adm100_eq : adm100 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩,
     ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 2⟩, ⟨0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1⟩,
     ⟨0, 0, 0, 2, 0, 0, 2⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 1⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩,
     ⟨0, 0, 1, 1, 0, 0, 1⟩, ⟨0, 0, 2, 0, 0, 0, 0⟩] := by
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm101` written out. -/
theorem adm101_eq : adm101 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩,
     ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 2⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 1⟩] :=
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm110` written out. -/
theorem adm110_eq : adm110 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩,
     ⟨0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩] :=
  rfl

set_option maxRecDepth 100000 in
/-- The admissible tuples `adm111` written out. -/
theorem adm111_eq : adm111 =
    [⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩,
     ⟨0, 0, 1, 0, 0, 0, 0⟩] := by
  rfl

/-- The identity of the factored polynomial: the sum of Lemma 8.23 over the admissible
tuples. -/
theorem polyR_eq (lam del : Fin 3 → ℝ) (lam4 : ℝ) (b1 b2 bt : Bool) :
    ((adm b1 b2 bt).map (termR lam del lam4)).sum =
      polyR b1 b2 bt (lam 1) (del 1) (lam 2) (del 2) lam4 := by
  cases b1 <;> cases b2 <;> cases bt <;>
    simp only [adm, adm000_eq, adm001_eq, adm010_eq, adm011_eq, adm100_eq, adm101_eq, adm110_eq,
      adm111_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termR, polyR, mulQR,
      mulFR, fR] <;> norm_num <;> ring

end WP_N7b

end TSPConstant
