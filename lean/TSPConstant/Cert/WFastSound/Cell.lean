/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WFastSound.FineL
import TSPConstant.Geom.Group4

/-!
# The size integrals of the table and the sums of a coarse cell (WP-N9b)

* `IpBin_corr`: `IpBin 7 u + (u - U) IpBin 9 u ≤ IpBin 7 U` for `0 < U ≤ u`, so a table row at
  `u ≥ Ū` serves a cell whose area bound is `Ū` (Proposition 8.47, size integral (8.31));
* `ipv_lf`: an entry of the table `TSPCheck.WFast.mkRows` bounds the size integral of one interval
  from below;
* `recSum_lf`, `cellBins_lf`: the rounded-down sums over the fine records and over the intervals.
-/

/-! ## The size integrals of the table -/

namespace TSPConstant.WP_N9b

open TSPCheck TSPCheck.FloatDir TSPCheck.WFast TSPConstant.WP_N11 TSPConstant.WP_N9 Finset
open BHHBounds (Pt euclidDist)
open MeasureTheory Set

/-- **The first-order correction of a size integral in `U`**: for `0 < U ≤ u` and `0 ≤ a ≤ b`,
`IpBin 7 u + (u - U) IpBin 9 u ≤ IpBin 7 U`, because `e^{-t²U} ≥ e^{-t²u} (1 + t² (u - U))`. -/
theorem IpBin_corr {U u a b : ℝ} (hU : 0 < U) (hUu : U ≤ u) (ha : 0 ≤ a) (hab : a ≤ b) :
    IpBin 7 u a (some b) + (u - U) * IpBin 9 u a (some b) ≤ IpBin 7 U a (some b) := by
  have hu : 0 < u := hU.trans_le hUu
  rw [Gamma.IpBin_eq_integral 7 hu hab, Gamma.IpBin_eq_integral 9 hu hab,
    Gamma.IpBin_eq_integral 7 hU hab]
  have i7 := (Elem.integrable_pow_mul_exp_neg_sq_mul (7 - 1) hu).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  have i9 := (Elem.integrable_pow_mul_exp_neg_sq_mul (9 - 1) hu).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  have i7' := (Elem.integrable_pow_mul_exp_neg_sq_mul (7 - 1) hU).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  rw [show (u - U) * (2 * ∫ t in a..b, t ^ (9 - 1) * Real.exp (-(t ^ 2 * u))) =
      2 * ∫ t in a..b, (u - U) * (t ^ (9 - 1) * Real.exp (-(t ^ 2 * u))) by
    rw [intervalIntegral.integral_const_mul]; ring, ← mul_add,
    ← intervalIntegral.integral_add i7 (i9.const_mul _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on hab (i7.add (i9.const_mul _)) i7'
  intro t ht
  have ht0 : 0 ≤ t := ha.trans ht.1
  have he : Real.exp (-(t ^ 2 * U)) = Real.exp (-(t ^ 2 * u)) * Real.exp (t ^ 2 * (u - U)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 := Real.add_one_le_exp (t ^ 2 * (u - U))
  have h2 : 0 ≤ Real.exp (-(t ^ 2 * u)) := (Real.exp_pos _).le
  have h3 : 0 ≤ t ^ 6 := by positivity
  rw [he, show (7 : ℕ) - 1 = 6 from rfl, show (9 : ℕ) - 1 = 8 from rfl]
  calc t ^ 6 * Real.exp (-(t ^ 2 * u)) + (u - U) * (t ^ 8 * Real.exp (-(t ^ 2 * u)))
      = t ^ 6 * Real.exp (-(t ^ 2 * u)) * (t ^ 2 * (u - U) + 1) := by ring
    _ ≤ t ^ 6 * Real.exp (-(t ^ 2 * u)) * Real.exp (t ^ 2 * (u - U)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)
    _ = _ := by ring

theorem mem_mkRows {bs : List (W.Bin Float)} {r : Float × List BinRow} (h : r ∈ mkRows bs) :
    r.2 = bs.map (mkRow r.1) := by
  unfold mkRows at h
  rw [List.mem_toArray] at h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
  rfl

theorem findRow_spec {rows : Array (Float × List BinRow)} {U : Float} {r : Float × List BinRow}
    (h : findRow rows U = some r) : r ∈ rows ∧ rowOk U r = true := by
  unfold findRow at h
  dsimp only at h
  generalize (if (U - 5.0) * 128.0 ≤ 0.0 then 0 else ((U - 5.0) * 128.0).ceil.toUInt64.toNat) = m
    at h
  rcases h0 : rows[m]? with _ | r0 <;> rw [h0] at h
  · simp at h
  · by_cases h1 : rowOk U r0 = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Array.mem_of_getElem? h0, h1⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      rcases h2 : rows[m + 1]? with _ | r1 <;> rw [h2] at h
      · simp at h
      · by_cases h3 : rowOk U r1 = true
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨Array.mem_of_getElem? h2, h3⟩
        · simp [h3] at h

theorem rowOk_spec {U : Float} {r : Float × List BinRow} (h : rowOk U r = true) :
    isFin U = true ∧ isFin r.1 = true ∧ fval U ≤ fval r.1 := by
  unfold rowOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, le_sound' _ _ h.1.1 h.1.2 h.2⟩

/-- **The size integral of one interval from the table**: for an upper bound `Ū ≤ u` of `U₄`,
`t₇ + d · t₉` bounds `IpBin 7 U₄` from below. -/
theorem ipv_lf {u Ubar : Float} {U4v lo hi : ℝ} (_hu : isFin u = true)
    (_hUb : isFin Ubar = true)
    (hle : fval Ubar ≤ fval u) (hU4 : U4v ≤ fval Ubar) (hU0 : 0 < U4v) (b : W.Bin Float)
    (hlo : fval b.lo = lo) (hhi : fval b.hi = hi) (hlo0 : 0 < lo) (hlh : lo ≤ hi) :
    LF (addDn (mkRow u b).t7 (mulDn (posLo (subDn u Ubar)) (mkRow u b).t9))
      (IpBin 7 U4v lo (some hi)) := by
  have hu0 : 0 < fval u := hU0.trans_le (hU4.trans hle)
  have hb0 : (0 : ℝ) ≤ fval b.lo := by rw [hlo]; exact hlo0.le
  have hb1 : fval b.lo ≤ fval b.hi := by rw [hlo, hhi]; exact hlh
  have h7 : LF (mkRow u b).t7 (IpBin 7 (fval u) lo (some hi)) := by
    apply lf_ent
    have := Gamma.ipBinLo_sound 7 (Elem.hi_chk u) (Elem.hi_chk b.lo) (Elem.lo_chk b.hi) hu0 hb0 hb1
    change Elem.Lo _ (IpBin 7 (fval u) (fval b.lo) (some (fval b.hi))) at this
    rwa [hlo, hhi] at this
  have h9 : LF (mkRow u b).t9 (IpBin 9 (fval u) lo (some hi)) := by
    apply lf_ent
    have := Gamma.ipBinLo_sound 9 (Elem.hi_chk u) (Elem.hi_chk b.lo) (Elem.lo_chk b.hi) hu0 hb0 hb1
    change Elem.Lo _ (IpBin 9 (fval u) (fval b.lo) (some (fval b.hi))) at this
    rwa [hlo, hhi] at this
  have hd : LF (posLo (subDn u Ubar)) (fval u - fval Ubar) := by
    have := lf_posLo (lf_subDn (lf_self u) (hf_self Ubar))
    rwa [max_eq_left (by linarith)] at this
  have h9n : 0 ≤ IpBin 9 (fval u) lo (some hi) :=
    Gamma.IpBin_nonneg 9 hu0 hlo0.le (fun d hd => by cases hd; exact hlh)
  have hm := lf_mulDn hd h9 (fun f _ => Or.inl (posLo_nonneg _ f)) (by linarith) h9n
  refine (lf_addDn h7 hm).mono ?_
  calc IpBin 7 (fval u) lo (some hi) + (fval u - fval Ubar) * IpBin 9 (fval u) lo (some hi)
      ≤ IpBin 7 (fval u) lo (some hi) + (fval u - U4v) * IpBin 9 (fval u) lo (some hi) := by
        gcongr
    _ ≤ _ := IpBin_corr hU0 (hU4.trans hle) hlo0.le hlh

/-! ## Values of doubles as nonnegative reals -/

/-- The nonnegative real that a lower bound of a nonnegative number bounds (`0` when it is not
finite). -/
noncomputable def vF (x : Float) : ℝ := if isFin x = true then max (fval x) 0 else 0

theorem vF_nonneg (x : Float) : 0 ≤ vF x := by
  unfold vF; split_ifs <;> simp

theorem lf_vF (x : Float) : LF x (vF x) := fun h => by
  simp only [vF, h, ↓reduceIte]; exact le_max_left _ _

theorem vF_le {x : Float} {X : ℝ} (h : LF x X) (hX : 0 ≤ X) : vF x ≤ X := by
  unfold vF; split_ifs with hf
  · exact max_le (h hf) hX
  · exact hX

theorem fineLF_nonneg (R : FRec) (sp sm : Float) (h : isFin (fineLF R sp sm) = true) :
    0 ≤ fval (fineLF R sp sm) := by
  unfold fineLF at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · rw [zero_val]
  · rw [zero_val]
  · exact posLo_nonneg _ h
  · rw [zero_val]

theorem lf_nat (m : ℕ) : LF (ofDyadicDn (m : ℤ) 0) (m : ℝ) := fun h => by
  have := ofDyadicDn_le' (m : ℤ) 0 h
  simpa using this

/-- The fine records' sum for one size interval. -/
theorem recSum_lf (sp sm : Float) :
    ∀ recs : List (W.FineRec Float), LF (recSum sp sm (recs.map ofRec))
      ((recs.map fun R => (R.nu : ℝ) * vF (fineLF (ofRec R) sp sm)).sum)
  | [] => by simpa [recSum] using lf_zero (A := 0) le_rfl
  | R :: l => by
    simp only [List.map_cons, recSum, List.sum_cons]
    exact lf_addDn (lf_mulDn (lf_nat R.nu) (lf_vF _)
      (fun _ f => Or.inr (fineLF_nonneg _ _ _ f)) (Nat.cast_nonneg _) (vF_nonneg _))
      (recSum_lf sp sm l)

theorem sum_nonneg' {β : Type} {l : List β} {f : β → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx

/-- The cell sum over the size intervals of a table row. -/
theorem cellBins_lf (recs : List (W.FineRec Float)) (u d : Float) :
    ∀ bs : List (W.Bin Float), LF (cellBins (recs.map ofRec) d (bs.map (mkRow u)))
      ((bs.map fun b => (recs.map fun R => (R.nu : ℝ) *
        vF (fineLF (ofRec R) (ent b.sp) (ent b.sm))).sum *
          vF (addDn (mkRow u b).t7 (mulDn d (mkRow u b).t9))).sum)
  | [] => by simpa [cellBins] using lf_zero (A := 0) le_rfl
  | b :: l => by
    simp only [List.map_cons, cellBins, List.sum_cons]
    have hS := recSum_lf (ent b.sp) (ent b.sm) recs
    have hS0 : 0 ≤ (recs.map fun R => (R.nu : ℝ) *
        vF (fineLF (ofRec R) (ent b.sp) (ent b.sm))).sum :=
      sum_nonneg' fun R _ => mul_nonneg (Nat.cast_nonneg _) (vF_nonneg _)
    have hP := lf_posLo hS
    rw [max_eq_left hS0] at hP
    exact lf_addDn (lf_mulDn hP (lf_vF _) (fun f _ => Or.inl (posLo_nonneg _ f)) hS0
      (vF_nonneg _)) (cellBins_lf recs u d l)

end TSPConstant.WP_N9b
