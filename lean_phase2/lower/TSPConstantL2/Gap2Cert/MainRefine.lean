/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainRowBox

/-!
# G12 (iv): refinement, `cellBounds` and the bounds `MainC`

* `colI_halves`, `colI_regions`: the integrals over a box are the sums over its eight halves and
  over its four sub-cells (boxes meeting in faces, `split_x`, `split_y`, `split_z`);
* `refineRegion_ok`: the row of `refineRegion` (a `boundsBox` row, or the sum over the eight
  halves) satisfies `RowOK` for the box;
* `cellBounds_sound`: the five rows of `cellBounds` (cell and sub-cells `k = 1 + ir + 2 js`) satisfy
  `RowOK` for the closed boxes of `regions B k` (`bestRow_ok` when the refined row has `ok`);
* `cellBounds_valid`: **every row of `cellBounds` with `ok` satisfies `MainC.Valid`** on every set
  `C` between the open and the closed box of its region, with the column map `mainCOf`
  (`W a b`, `I a b ↦ W (wCol a b)`, `V 10, 01, 11 ↦ V 0, 1, 2`) and any `V₀₀ ≥ ∫_C ρ Ē v₀₀`
  supplied from outside. Hypotheses: `TriAGHyp`, `TriHessHyp`, finite `zeroDn` and `zeroUp`,
  `LevelValid L κ c t`, `1/2 ≤ κ ≤ 1`, and `GeomBox B` (finite ordered ends, `0 ≤ s`,
  `s^hi ≤ r₃^lo`, `0 ≤ φ ≤ π`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Box MRow regions halves midIn addRow zeroRow bestRow CType
  boundsBox refineRegion cellBounds mIdx)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Sums of the integrals over sub-boxes -/

theorem colI_halves {κ c t : ℝ} {B : Box α} (hB : BoxOK B) :
    (halves B).foldl (fun I H => I + colI κ c t (cbox (boxLo H) (boxHi H))) 0 =
      colI κ c t (cbox (boxLo B) (boxHi B)) := by
  obtain ⟨-, la, ua⟩ := midIn_spec hB.f0 hB.f1 (hB.le 0)
  obtain ⟨-, lb, ub⟩ := midIn_spec hB.f2 hB.f3 (hB.le 1)
  obtain ⟨-, lc, uc⟩ := midIn_spec hB.f4 hB.f5 (hB.le 2)
  rw [halves_eq]
  simp only [List.foldl_cons, List.foldl_nil, cbox_eq]
  have m := fun x y : ℝ => (measurableSet_Icc : MeasurableSet (Icc x y))
  have sx := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_x hf la ua _ ((m (val B.slo) (val B.shi)).prod (m (val B.phlo) (val B.phhi)))
  have sy0 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_y hf _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi))) lb ub _ (m (val B.phlo) (val B.phhi))
  have sy1 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_y hf _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi)) lb ub _ (m (val B.phlo) (val B.phhi))
  have sz00 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_z hf _ _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi)))
      (m (val B.slo) (val (midIn B.slo B.shi))) lc uc
  have sz01 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_z hf _ _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi)))
      (m (val (midIn B.slo B.shi)) (val B.shi)) lc uc
  have sz10 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_z hf _ _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi))
      (m (val B.slo) (val (midIn B.slo B.shi))) lc uc
  have sz11 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_z hf _ _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi))
      (m (val (midIn B.slo B.shi)) (val B.shi)) lc uc
  rw [sx, sy0, sy1, sz00, sz01, sz10, sz11]
  abel

omit [DirArithModel α] in
theorem regions_lit (B : Box α) :
    regions B 1 = ⟨B.r3lo, midIn B.r3lo B.r3hi, B.slo, midIn B.slo B.shi, B.phlo, B.phhi⟩ ∧
    regions B 2 = ⟨midIn B.r3lo B.r3hi, B.r3hi, B.slo, midIn B.slo B.shi, B.phlo, B.phhi⟩ ∧
    regions B 3 = ⟨B.r3lo, midIn B.r3lo B.r3hi, midIn B.slo B.shi, B.shi, B.phlo, B.phhi⟩ ∧
    regions B 4 = ⟨midIn B.r3lo B.r3hi, B.r3hi, midIn B.slo B.shi, B.shi, B.phlo, B.phhi⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem colI_regions {κ c t : ℝ} {B : Box α} (hB : BoxOK B) :
    ([1, 2, 3, 4] : List (Fin 5)).foldl
        (fun I k => I + colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) 0 =
      colI κ c t (cbox (boxLo B) (boxHi B)) := by
  obtain ⟨-, la, ua⟩ := midIn_spec hB.f0 hB.f1 (hB.le 0)
  obtain ⟨-, lb, ub⟩ := midIn_spec hB.f2 hB.f3 (hB.le 1)
  obtain ⟨e1, e2, e3, e4⟩ := regions_lit B
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, e3, e4, cbox_eq]
  have m := fun x y : ℝ => (measurableSet_Icc : MeasurableSet (Icc x y))
  have sx := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_x hf la ua _ ((m (val B.slo) (val B.shi)).prod (m (val B.phlo) (val B.phhi)))
  have sy0 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_y hf _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi))) lb ub _ (m (val B.phlo) (val B.phhi))
  have sy1 := colI_split (κ := κ) (c := c) (t := t) fun f hf =>
    split_y hf _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi)) lb ub _ (m (val B.phlo) (val B.phhi))
  rw [sx, sy0, sy1]
  abel

/-! ## Refinement -/

theorem filter_one : (List.finRange 5).filter (fun x : Fin 5 => decide (x.val < 1)) = [0] := by
  decide

theorem filter_five :
    (List.finRange 5).filter (fun x : Fin 5 => decide (x.val < 5)) = [0, 1, 2, 3, 4] := by
  decide

theorem boundsBox_one_ok (hz : isFin (zeroDn : α) = true) (hAG : TriAGHyp α) (hH : TriHessHyp α)
    {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1)
    {B : Box α} (hB : GeomBox B) :
    RowOK ((boundsBox L B 1).1.headD zeroRow) (colI κ c t (cbox (boxLo B) (boxHi B))) := by
  obtain ⟨f, hf, hok⟩ := boundsBox_sound hz hAG hH hL hκh hκ1 hB 1
  rw [hf, filter_one]
  exact hok 0 (by decide)

/-- **The row of `refineRegion`** on a box with `GeomBox`. -/
theorem refineRegion_ok (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) :
    ∀ (fuel : Nat) {B : Box α}, GeomBox B →
      RowOK (refineRegion L fuel B) (colI κ c t (cbox (boxLo B) (boxHi B)))
  | 0, B, hB => by
    rw [refineRegion]
    exact boundsBox_one_ok hz hAG hH hL hκh hκ1 hB
  | fuel + 1, B, hB => by
    rw [refineRegion]
    split_ifs
    · have h := foldl_addRow (refineRegion L fuel) (fun H => colI κ c t (cbox (boxLo H) (boxHi H)))
        (halves B) zeroRow 0 (fun H hmem =>
          refineRegion_ok hz hzu hAG hH hL hκh hκ1 fuel
            (hB.sub (halves_ok hB.ok H hmem).1 (halves_ok hB.ok H hmem).2))
        (zeroRow_ok hz hzu)
      rwa [colI_halves hB.ok] at h
    · exact boundsBox_one_ok hz hAG hH hL hκh hκ1 hB

/-! ## `cellBounds` -/

/-- The refinement depth of `cellBounds` for a cell type. -/
def depOf (t : CType) : Option Nat :=
  if t = .count2 || t = .drop3 then some 1 else if t = .plain then some 0 else none

/-- The refined rows of `cellBounds`: the sum over the sub-cells, then the four sub-cells. -/
def refinedOf (L : LevelC α) (B : Box α) (d : Nat) : List (MRow α) :=
  let sub : List (MRow α) := ([1, 2, 3, 4] : List (Fin 5)).map fun k => refineRegion L d (regions B k)
  sub.foldl addRow zeroRow :: sub

omit [DirArithModel α] in
theorem cellBounds_eq (L : LevelC α) (B : Box α) : cellBounds L B =
    match depOf (boundsBox L B 5).2 with
    | none => boundsBox L B 5
    | some d => (((boundsBox L B 5).1.zip (refinedOf L B d)).map fun p =>
        if p.2.ok then bestRow p.1 p.2 else p.1, (boundsBox L B 5).2) := rfl

theorem refinedOf_ok (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (d : Nat) (k : Fin 5) :
    RowOK ((refinedOf L B d).getD k.val zeroRow)
      (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) := by
  have hR : ∀ k : Fin 5, RowOK (refineRegion L d (regions B k))
      (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) := fun k =>
    refineRegion_ok hz hzu hAG hH hL hκh hκ1 d
      (hB.sub (regions_ok hB.ok k).1 (regions_ok hB.ok k).2)
  fin_cases k
  · show RowOK ((([1, 2, 3, 4] : List (Fin 5)).map fun k => refineRegion L d (regions B k)).foldl
      addRow zeroRow) (colI κ c t (cbox (boxLo B) (boxHi B)))
    rw [List.foldl_map]
    have h := foldl_addRow (fun k => refineRegion L d (regions B k))
      (fun k => colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) [1, 2, 3, 4]
      zeroRow 0 (fun k _ => hR k) (zeroRow_ok hz hzu)
    rwa [colI_regions hB.ok] at h
  · exact hR 1
  · exact hR 2
  · exact hR 3
  · exact hR 4

/-- **The rows of `cellBounds`**: row `k` satisfies `RowOK` for the closed box of `regions B k`. -/
theorem cellBounds_sound (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) :
    ∃ g : Fin 5 → MRow α, (cellBounds L B).1 = (List.finRange 5).map g ∧
      ∀ k : Fin 5, RowOK (g k) (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) := by
  obtain ⟨f, hf, hok⟩ := boundsBox_sound hz hAG hH hL hκh hκ1 hB 5
  rw [filter_five] at hf
  have hok' : ∀ k : Fin 5, RowOK (f k)
      (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) := fun k => hok k k.isLt
  rw [cellBounds_eq]
  rcases depOf (boundsBox L B 5).2 with _ | d
  · refine ⟨f, ?_, hok'⟩
    show (boundsBox L B 5).1 = _
    rw [hf]
    rfl
  · refine ⟨fun k => if ((refinedOf L B d).getD k.val zeroRow).ok then
      bestRow (f k) ((refinedOf L B d).getD k.val zeroRow) else f k, ?_, fun k => ?_⟩
    · show ((boundsBox L B 5).1.zip (refinedOf L B d)).map _ = _
      rw [hf]
      rfl
    · have hr := refinedOf_ok hz hzu hAG hH hL hκh hκ1 hB d k
      by_cases ho : ((refinedOf L B d).getD k.val zeroRow).ok = true
      · dsimp only
        rw [if_pos ho]
        exact bestRow_ok hz (colI_G_nonneg κ c t _) (colI_D_nonneg κ c t _) (colI_E_le_R κ c t _)
          (hok' k) hr ho
      · dsimp only
        rw [if_neg ho]
        exact hok' k

/-! ## The bounds `MainC` -/

/-- The `W`, `I` column of the pattern `ab`: `00, 10, 01, 11 ↦ 0, 1, 2, 3`. -/
def wCol : Bool → Bool → Fin 4
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

/-- The bounds `MainC` of a row of `cellBounds` (`val` of its columns); `v00` is the column
`V₀₀`, which the checker does not compute. -/
def mainCOf (r : MRow α) (v00 : ℝ) : MainC where
  M := val r.M
  W a b := val (r.W (wCol a b))
  I a b := val (r.W (wCol a b))
  V a b := match a, b with
    | false, false => v00
    | true, false => val (r.V 0)
    | false, true => val (r.V 1)
    | true, true => val (r.V 2)
  Dp := val r.Dp
  Dm := val r.Dm

theorem rowOK_valid {r : MRow α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ}
    (h : RowOK r (colI κ c t (cbox lo hi))) (hok : r.ok = true) {C : Set P3}
    (h1 : obox lo hi ⊆ C) (h2 : C ⊆ cbox lo hi) {v00 : ℝ}
    (hv : ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00) :
    (mainCOf r v00).Valid κ c t C := by
  obtain ⟨-, hM, hW, hV, hDp, hDm⟩ := h hok
  have e := fun f => setIntegral_eq_cbox h1 h2 f
  refine ⟨?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, ?_, ?_⟩
  · rw [e]; exact hM
  · rw [e]; cases a <;> cases b <;> exact hW _
  · rw [e]; cases a <;> cases b <;> exact hW _
  · cases a <;> cases b
    · exact hv
    · rw [e]; exact hV 1
    · rw [e]; exact hV 0
    · rw [e]; exact hV 2
  · rw [e]; exact hDp
  · rw [e]; exact hDm

/-- **G12 (iv), the main-cell columns**: on a cell `B` with `GeomBox B`, every row `k` of
`cellBounds L B` with `ok` gives bounds `MainC` valid on every set `C` between the open and the
closed box of `regions B k` (`k = 0`: the cell; `k = 1 + ir + 2 js`: its sub-cells), with any
`V₀₀ ≥ ∫_C ρ Ē v₀₀`. -/
theorem cellBounds_valid (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) :
    ∃ g : Fin 5 → MRow α, (cellBounds L B).1 = (List.finRange 5).map g ∧
      ∀ k : Fin 5, (g k).ok = true → ∀ C : Set P3,
        obox (boxLo (regions B k)) (boxHi (regions B k)) ⊆ C →
        C ⊆ cbox (boxLo (regions B k)) (boxHi (regions B k)) →
        ∀ v00 : ℝ, ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00 →
          (mainCOf (g k) v00).Valid κ c t C := by
  obtain ⟨g, hg, hok⟩ := cellBounds_sound hz hzu hAG hH hL hκh hκ1 hB
  exact ⟨g, hg, fun k ho C h1 h2 v00 hv => rowOK_valid (hok k) ho h1 h2 hv⟩

/-- `cellBounds_valid` for the row at position `k` of the list. -/
theorem cellBounds_valid_get (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (k : Fin 5) {r : MRow α}
    (hr : (cellBounds L B).1[k.val]? = some r) (ho : r.ok = true) {C : Set P3}
    (h1 : obox (boxLo (regions B k)) (boxHi (regions B k)) ⊆ C)
    (h2 : C ⊆ cbox (boxLo (regions B k)) (boxHi (regions B k))) {v00 : ℝ}
    (hv : ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00) :
    (mainCOf r v00).Valid κ c t C := by
  obtain ⟨g, hg, hok⟩ := cellBounds_valid hz hzu hAG hH hL hκh hκ1 hB
  rw [hg] at hr
  have e : g k = r := by simpa using hr
  subst e
  exact hok k ho C h1 h2 v00 hv

end MainCell

end

end Gap2

end TSPConstantL2
