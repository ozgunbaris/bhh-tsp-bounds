/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriPairSound

/-!
# Soundness of the angle primitives of `TSPCheckL2/Gap2/TriGeom.lean`

* `pairG_sound`: `pairG_sound'` for a configuration of the box and a crossing pair;
* `atanIv_sound`: `atanIv T` encloses `arctan t`;
* **`atan2Iv_sound`**: if `atan2Iv Y X` is valid, `(x, y) ≠ 0` and it encloses an angle `θ` with
  `(x, y) = |(x, y)| (cos θ, sin θ)`;
* **`arcTest_sound`**: the second component encloses `ψ - 2πk` for an integer `k`; the answer `1`
  gives `|ψ - 2πk| < δ` for that `k`, the answer `-1` gives `δ < ψ - 2πk < 2π - δ` for some `k`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 ltC PairB PairG pairB pairG relCross atanIv quotIv atan2Iv arcTest widenTiny
  shiftK twoPiIv halfPiIv badI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `pairG_sound'` for a configuration of the box. -/
theorem pairG_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (h : (pairB B i j).rel = relCross) :
    Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).ux ((x.cx j - x.cx i) / cdist x i j) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).uy ((x.cy j - x.cy i) / cdist x i j) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).h (trH (cdist x i j) (x.rr i) (x.rr j)) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).aij (trA (cdist x i j) (x.rr i) (x.rr j)) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).aji (trA (cdist x i j) (x.rr j) (x.rr i)) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).dij
        (Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j))) ∧
      Encl (pairG (B.rr i) (B.rr j) (pairB B i j)).dji
        (Real.arccos (trGam (cdist x i j) (x.rr j) (x.rr i))) := by
  obtain ⟨h1, h2, h3⟩ := pairB_sound hx i j
  exact pairG_sound' (pairB_cross h hx) h1 h2 h3 (hx i 2) (hx j 2)

/-! ## `arctan` and the polar angle -/

theorem atanIv_sound {T : Ival α} {t : ℝ} (hT : Encl T t) : Encl (atanIv T) (Real.arctan t) := by
  unfold atanIv
  rw [AF.atanLoF_fun, AF.atanHiF_fun]
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hTo, hl⟩, hh⟩, hsg⟩ := hok
  obtain ⟨hlo, hhi⟩ := Elem.lo_hi_of_encl hT
  have fl := hT.fin_lo hTo
  have fh := hT.fin_hi hTo
  constructor
  · split_ifs at hl ⊢ with h1
    · have h0 : 0 ≤ t := (isNonneg_sound h1).2.trans (hT.lo_le hTo)
      exact ((Elem.atanLo_sound hlo h0) hl).2
    · have hn : Elem.Hi (neg T.lo, T.ok) (-t) := fun _ => by
        obtain ⟨f, v⟩ := val_neg _ fl
        exact ⟨f, by rw [v]; linarith [hT.lo_le hTo]⟩
      have := ((Elem.lo_neg (Elem.atanHi_sound hn)) hl).2
      rwa [Real.arctan_neg, neg_neg] at this
  · split_ifs at hh ⊢ with h1
    · exact ((Elem.atanHi_sound hhi) hh).2
    · have hnp : isNonpos T.hi = true := hsg.resolve_left h1
      have h0 : 0 ≤ -t := by linarith [(isNonpos_sound hnp).2, hT.le_hi hTo]
      have hn : Elem.Lo (neg T.hi, T.ok) (-t) := fun _ => by
        obtain ⟨f, v⟩ := val_neg _ fh
        exact ⟨f, by rw [v]; linarith [hT.le_hi hTo]⟩
      have := ((Elem.hi_neg (Elem.atanLo_sound hn h0)) hh).2
      rwa [Real.arctan_neg, neg_neg] at this

theorem quotIv_encl {N D : Ival α} {n d : ℝ} (hN : Encl N n) (hD : Encl D d) :
    Encl (quotIv N D) (n / d) := by
  unfold quotIv
  have hW := widenTiny_encl hN
  split_ifs
  · exact hW.div hD
  · exact (hW.div hD.neg).neg.congr (by rw [div_neg, neg_neg])

theorem twoPiIv_encl : Encl (twoPiIv : Ival α) (2 * Real.pi) :=
  encl_two.mul Lens.piIv_sound

theorem halfPiIv_encl : Encl (halfPiIv : Ival α) (Real.pi / 2) :=
  Elem.encl_of_lo_hi Elem.piHalfLo_sound Elem.piHalfHi_sound

/-- `√(x² + y²) = x √(1 + (y/x)²)` for `x > 0`. -/
theorem norm_eq_mul_sqrt {x y : ℝ} (hx : 0 < x) : √(x ^ 2 + y ^ 2) = x * √(1 + (y / x) ^ 2) := by
  have e : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]

/-- The polar form from `θ = arctan(y/x)` for `x > 0`. -/
theorem polar_of_pos {x y : ℝ} (hx : 0 < x) :
    x = √(x ^ 2 + y ^ 2) * Real.cos (Real.arctan (y / x)) ∧
      y = √(x ^ 2 + y ^ 2) * Real.sin (Real.arctan (y / x)) := by
  have hs : 0 < √(1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cos_arctan, Real.sin_arctan, norm_eq_mul_sqrt hx]
  constructor
  · field_simp
  · field_simp

/-- **`atan2Iv` encloses a polar angle of `(x, y)`.** -/
theorem atan2Iv_sound {Y X : Ival α} {y x : ℝ} (hY : Encl Y y) (hX : Encl X x)
    (hok : (atan2Iv Y X).ok = true) :
    0 < x ^ 2 + y ^ 2 ∧ ∃ θ : ℝ, Encl (atan2Iv Y X) θ ∧
      x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  unfold atan2Iv at hok ⊢
  split_ifs at hok ⊢ with h0 h1 h2 h3 h4
  · simp [TSPCheckL2.Gap2.Tri.badI] at hok
  all_goals
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h0
    obtain ⟨hXo, hYo⟩ := h0
  · -- `x > 0`
    have hx : 0 < x := (isPos_sound h1).2.trans_le (hX.lo_le hXo)
    refine ⟨by positivity, _, atanIv_sound (quotIv_encl hY hX), polar_of_pos hx⟩
  · -- `x < 0`
    have hp := (isPos_sound h2).2
    rw [(val_neg _ (hX.fin_hi hXo)).2] at hp
    have hx : 0 < -x := by linarith [hX.le_hi hXo]
    refine ⟨by nlinarith, _, (atanIv_sound (quotIv_encl hY hX)).add Lens.piIv_sound, ?_⟩
    obtain ⟨e1, e2⟩ := polar_of_pos (y := -y) hx
    rw [neg_div_neg_eq, neg_sq, neg_sq] at e1 e2
    rw [Real.cos_add_pi, Real.sin_add_pi]
    constructor <;> linarith
  · -- `y > 0`
    have hy : 0 < y := (isPos_sound h3).2.trans_le (hY.lo_le hYo)
    refine ⟨by positivity, _, halfPiIv_encl.sub (atanIv_sound (quotIv_encl hX hY)), ?_⟩
    obtain ⟨e1, e2⟩ := polar_of_pos (y := x) hy
    rw [add_comm (y ^ 2)] at e1 e2
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨e2, e1⟩
  · -- `y < 0`
    have hp := (isPos_sound h4).2
    rw [(val_neg _ (hY.fin_hi hYo)).2] at hp
    have hy : 0 < -y := by linarith [hY.le_hi hYo]
    refine ⟨by nlinarith, _, halfPiIv_encl.neg.sub (atanIv_sound (quotIv_encl hX hY)), ?_⟩
    obtain ⟨e1, e2⟩ := polar_of_pos (y := -x) hy
    rw [neg_div_neg_eq, neg_sq, neg_sq, add_comm (y ^ 2)] at e1 e2
    have c1 : Real.cos (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.sin (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.cos_neg, add_comm, Real.cos_add_pi_div_two]
    have c2 : Real.sin (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.cos (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.sin_neg, add_comm, Real.sin_add_pi_div_two]
    rw [c1, c2]
    constructor <;> linarith
  · simp [TSPCheckL2.Gap2.Tri.badI] at hok

/-! ## The arc test -/

/-- **Soundness of `_arc_test`.** -/
theorem arcTest_sound {A D : Ival α} {ψ δ : ℝ} (hA : Encl A ψ) (hD : Encl D δ) :
    (∃ k : ℤ, Encl (arcTest A D).2 (ψ - 2 * Real.pi * k)) ∧
      ((arcTest A D).1 = 1 → ∃ k : ℤ, Encl (arcTest A D).2 (ψ - 2 * Real.pi * k) ∧
        -δ < ψ - 2 * Real.pi * k ∧ ψ - 2 * Real.pi * k < δ) ∧
      ((arcTest A D).1 = -1 → ∃ k : ℤ,
        δ < ψ - 2 * Real.pi * k ∧ ψ - 2 * Real.pi * k < 2 * Real.pi - δ) := by
  have hR : Encl (if shiftK A == 0 then A else A.sub ((Ival.ofInt (shiftK A)).mul twoPiIv))
      (ψ - 2 * Real.pi * (shiftK A : ℝ)) := by
    split_ifs with hk
    · have : shiftK A = 0 := by simpa using hk
      rw [this]
      simpa using hA
    · exact (hA.sub ((Encl.ofInt _).mul twoPiIv_encl)).congr (by ring)
  unfold arcTest
  by_cases g : (!(A.ok && D.ok && (twoPiIv : Ival α).ok && ltC (subUp A.hi A.lo) (ofIntDn 6))) = true
  · rw [if_pos g]
    refine ⟨⟨0, by simpa using hA⟩, fun h => by simp at h, fun h => by simp at h⟩
  rw [if_neg g]
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at g
  obtain ⟨⟨⟨hAo, hDo⟩, hTo⟩, -⟩ := g
  dsimp only
  generalize (if shiftK A == 0 then A else A.sub ((Ival.ofInt (shiftK A)).mul twoPiIv)) = R at hR ⊢
  set ψ' := ψ - 2 * Real.pi * (shiftK A : ℝ) with hψ'
  have fdl := hD.fin_lo hDo
  have fdh := hD.fin_hi hDo
  have tp := twoPiIv_encl (α := α)
  have ftp := tp.fin_lo hTo
  have vtp := tp.lo_le hTo
  by_cases hRo : (!R.ok) = true
  · rw [if_pos hRo]
    exact ⟨⟨_, hR⟩, fun h => by simp at h, fun h => by simp at h⟩
  rw [if_neg hRo]
  have hRo' : R.ok = true := by simpa using hRo
  have rl := hR.lo_le hRo'
  have rh := hR.le_hi hRo'
  split_ifs with c1 c2 c3
  · refine ⟨⟨_, hR⟩, fun _ => ⟨_, hR, ?_, ?_⟩, fun h => by simp at h⟩
    · simp only [Bool.and_eq_true] at c1
      obtain ⟨-, -, e⟩ := ltC_sound c1.1
      rw [(val_neg _ fdl).2] at e
      linarith [hD.lo_le hDo]
    · simp only [Bool.and_eq_true] at c1
      obtain ⟨-, -, e⟩ := ltC_sound c1.2
      linarith [hD.lo_le hDo]
  · refine ⟨⟨_, hR⟩, fun h => by simp at h, fun _ => ⟨shiftK A, ?_, ?_⟩⟩
    · simp only [Bool.and_eq_true] at c2
      obtain ⟨-, -, e⟩ := ltC_sound c2.1
      linarith [hD.le_hi hDo]
    · simp only [Bool.and_eq_true] at c2
      obtain ⟨-, f, e⟩ := ltC_sound c2.2
      have := subDn_le _ _ ftp fdh f
      linarith [hD.le_hi hDo]
  · refine ⟨⟨_, hR⟩, fun h => by simp at h, fun _ => ⟨shiftK A - 1, ?_, ?_⟩⟩
    · simp only [Bool.and_eq_true] at c3
      obtain ⟨f, -, e⟩ := ltC_sound c3.1
      have := le_subUp _ _ fdh ftp f
      push_cast
      linarith [hD.le_hi hDo]
    · simp only [Bool.and_eq_true] at c3
      obtain ⟨-, -, e⟩ := ltC_sound c3.2
      rw [(val_neg _ fdh).2] at e
      push_cast
      linarith [hD.le_hi hDo]
  · exact ⟨⟨_, hR⟩, fun h => by simp at h, fun h => by simp at h⟩

end T3

end Gap2

end

end TSPConstantL2
