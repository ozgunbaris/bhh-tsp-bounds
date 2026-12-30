/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Site

/-!
# Soundness of the claim checker: the bounds of a pair of squares

`TSPCheckL2.Claim.cgeo` adds to the bounds of the phase-1 `Mbar.geo` (`WP_N8b.GeoBounds`) the
bounds of `θ_ij = |ξ_i - ξ_j| - |ξ_i|` for each pair (`thijC`, equal to the phase-1 `thijIv`), of
`μ_j = min_{i ≠ j} max(|ξ_j|, |ξ_i - ξ_j|)`, the flags `pn` (`x_i` may be a nearest star point of
`x_j`) and the test `k3ok` with the number `K₃` of the star points surely nearer than `1` to
`ξ₃ = (1, 0)`. `CGeoBounds` states these bounds at every point of the cell; `cgeo_sound` proves
them from `GeoBounds` and the bounds of the phase-1 proof (`thij_low`).
-/

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

variable {α : Type} [DirArith α] [DirArithModel α]

omit [DirArithModel α] in
theorem thijC_eq (a1x a1y a2x a2y δ : α) (i j : ℕ) :
    thijC a1x a1y a2x a2y δ i j = thijIv a1x a1y a2x a2y δ i j := rfl

/-- The lower bound of `θ_ij` of the phase-1 proof (the part `hthij` of `WP_N8b.geo_sound`). -/
theorem thij_low {a1x a1y a2x a2y δ : α} (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1)
    (h0 : val (DirArith.zeroDn : α) = 0) (hδ : 0 ≤ val δ) {ξ : ℕ → Pt}
    (hξ : ∀ j < 3, nrm (ξ j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)) {i j : ℕ} (hi : i < 3)
    (hj : j < 3) : LowEncl (thijIv a1x a1y a2x a2y δ i j) (nrm (ξ i - ξ j) - nrm (ξ i)) := by
  set a := WP_N8b.siteR a1x a1y a2x a2y with ha
  have hdl : ∀ j, val (dlv δ j) = if j = 2 then 0 else val δ := by
    intro j
    simp only [dlv, beq_iff_eq]
    split_ifs <;> simp [h0]
  have hdl0 : ∀ j, 0 ≤ val (dlv δ j) := by
    intro j
    rw [hdl]
    split_ifs <;> simp [hδ]
  have ha2 : a 2 = (1, 0) := by simp [ha, WP_N8b.siteR, siteX, siteY, h1, h0]
  have hξ2 : ξ 2 = (1, 0) := by
    have h := hξ 2 (by norm_num)
    simp only [hdl, ↓reduceIte, ha2] at h
    set q := ξ 2 - (1, 0) with hq
    have h' : nrm q = 0 := le_antisymm h (nrm_nonneg _)
    rw [nrm, Real.sqrt_eq_zero (by positivity)] at h'
    have e1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have e2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    rw [hq] at e1 e2
    simp only [Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at e1 e2
    exact Prod.ext e1 e2
  have hn1 : nrm ((1 : ℝ), (0 : ℝ)) = 1 := by simp [nrm]
  have hnrm : ∀ j, Encl (nrmIv a1x a1y a2x a2y j) (nrm (a j)) := fun j => encl_nrm _ _
  have hdist : ∀ i j, Encl (distIv a1x a1y a2x a2y i j) (nrm (a i - a j)) := fun i j =>
    encl_dist _ _ _ _
  have hξa : ∀ j < 3, nrm (ξ j) ≤ nrm (a j) + val (dlv δ j) := fun j hj =>
    (nrm_le_add (ξ j) (a j)).trans (by linarith [hξ j hj])
  have hrh : HighEncl (rhIv a1x a1y a2x a2y δ i) (nrm (ξ i)) := by
    unfold rhIv
    by_cases h2 : i = 2
    · subst h2
      exact ⟨1, Encl.one, by rw [hξ2, hn1]⟩
    · have h2' : (i == 2) = false := by simpa using h2
      rw [h2']
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, (hnrm i).add (pt_sound δ), ?_⟩
      have := hξa i hi
      simp only [hdl, h2, ↓reduceIte] at this
      exact this
  have hll : LowEncl (llIv a1x a1y a2x a2y δ i j) (nrm (ξ i - ξ j)) := by
    refine ⟨_, Encl.zero.max (((hdist i j).sub (pt_sound _)).sub (pt_sound _)), ?_⟩
    refine max_le (nrm_nonneg _) ?_
    have e : a i - a j = (ξ i - ξ j) + (a i - ξ i) + (ξ j - a j) := by abel
    have h3 := nrm_add_le ((ξ i - ξ j) + (a i - ξ i)) (ξ j - a j)
    have h4 := nrm_add_le (ξ i - ξ j) (a i - ξ i)
    rw [← e] at h3
    rw [nrm_sub_comm (a i)] at h4
    linarith [hξ i hi, hξ j hj]
  have hb : LowEncl ((llIv a1x a1y a2x a2y δ i j).sub (rhIv a1x a1y a2x a2y δ i))
      (nrm (ξ i - ξ j) - nrm (ξ i)) := by
    obtain ⟨x, hx, hxl⟩ := hll
    obtain ⟨y, hy, hyl⟩ := hrh
    exact ⟨x - y, hx.sub hy, by linarith⟩
  unfold thijIv
  dsimp only
  split_ifs with h2
  · exact hb
  · split
    · rename_i g hg
      split_ifs
      · exact gradBound_sound hg (hdl0 j) (hξ i hi) (hξ j hj)
      · exact hb
    · exact hb

/-- `μ_j` at the points `ξ`. -/
def muN (ξ : ℕ → Pt) (j : ℕ) : ℝ :=
  min (max (nrm (ξ j)) (nrm (ξ ((j + 1) % 3) - ξ j)))
    (max (nrm (ξ j)) (nrm (ξ ((j + 2) % 3) - ξ j)))

/-- The fields `mub j`, `mul j` of `CGeo`. -/
def mubN (C : CGeo α) (j : ℕ) : α := sel3 C.mub0 C.mub1 C.mub2 j
def mulN (C : CGeo α) (j : ℕ) : α := sel3 C.mul0 C.mul1 C.mul2 j

/-- The bounds of `CGeo` at the points `ξ` of the cell. -/
structure CGeoBounds (C : CGeo α) (ξ : ℕ → Pt) : Prop where
  th : ∀ i < 3, ∀ j < 3, i ≠ j → isFin (C.th i j) = true ∧
    val (C.th i j) ≤ nrm (ξ i - ξ j) - nrm (ξ i)
  mub : ∀ j < 3, muN ξ j ≤ val (mubN C j)
  mul : ∀ j < 3, val (mulN C j) ≤ muN ξ j
  pn02 : nrm (ξ 2 - ξ 0) ≤ nrm (ξ 1 - ξ 0) → C.pn02 = true
  pn20 : nrm (ξ 0 - ξ 2) ≤ nrm (ξ 1 - ξ 2) → C.pn20 = true
  pn12 : nrm (ξ 2 - ξ 1) ≤ nrm (ξ 0 - ξ 1) → C.pn12 = true
  pn21 : nrm (ξ 1 - ξ 2) ≤ nrm (ξ 0 - ξ 2) → C.pn21 = true
  k3 : C.k3ok = true → nrm (ξ 0 - ξ 2) ≠ 1 ∧ nrm (ξ 1 - ξ 2) ≠ 1 ∧
    (C.K3 : ℤ) = (if nrm (ξ 0 - ξ 2) < 1 then 1 else 0) + (if nrm (ξ 1 - ξ 2) < 1 then 1 else 0)

theorem mayNear_true {ll lh : α} {x y : ℝ} (hll : val ll ≤ x) (hxy : x ≤ y) (hlh : y ≤ val lh) :
    mayNear ll lh = true := by
  unfold mayNear
  by_contra h
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at h
  have := ((pt_sound ll).sub (pt_sound lh)).pos_of_certPos h
  linarith

theorem minMax_encl (p a b : α) :
    Encl (minMax p a b) (min (max (val p) (val a)) (max (val p) (val b))) :=
  ((pt_sound p).max (pt_sound a)).min ((pt_sound p).max (pt_sound b))

theorem minMax_hi {p a b : α} {x y z : ℝ} (hp : x ≤ val p) (ha : y ≤ val a) (hb : z ≤ val b)
    (hok : (minMax p a b).ok = true) : min (max x y) (max x z) ≤ val (minMax p a b).hi :=
  (min_le_min (max_le_max hp ha) (max_le_max hp hb)).trans ((minMax_encl p a b).le_hi hok)

theorem minMax_lo {p a b : α} {x y z : ℝ} (hp : val p ≤ x) (ha : val a ≤ y) (hb : val b ≤ z)
    (hok : (minMax p a b).ok = true) : val (minMax p a b).lo ≤ min (max x y) (max x z) :=
  ((minMax_encl p a b).lo_le hok).trans (min_le_min (max_le_max hp ha) (max_le_max hp hb))

/-- `ξ₃ = (1, 0)` at the points of the cell. -/
theorem xi2_eq {a1x a1y a2x a2y δ : α} (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1)
    (h0 : val (DirArith.zeroDn : α) = 0) {ξ : ℕ → Pt}
    (hξ : ∀ j < 3, nrm (ξ j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)) : ξ 2 = (1, 0) := by
  have ha2 : WP_N8b.siteR a1x a1y a2x a2y 2 = (1, 0) := by
    simp [WP_N8b.siteR, siteX, siteY, h1, h0]
  have h := hξ 2 (by norm_num)
  simp only [dlv, ha2] at h
  simp only [beq_self_eq_true, ↓reduceIte, h0] at h
  set q := ξ 2 - (1, 0) with hq
  have h' : nrm q = 0 := le_antisymm h (nrm_nonneg _)
  rw [nrm, Real.sqrt_eq_zero (by positivity)] at h'
  have e1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  have e2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  rw [hq] at e1 e2
  simp only [Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at e1 e2
  exact Prod.ext e1 e2

theorem k3_one {rl lh ll rh : α} {d : ℝ} (hrl : val rl ≤ 1) (hrh : 1 ≤ val rh) (hlh : d ≤ val lh)
    (hll : val ll ≤ d)
    (h : ((pt rl).sub (pt lh)).certPos = true ∨ ((pt ll).sub (pt rh)).certPos = true) :
    d ≠ 1 ∧ ((if ((pt rl).sub (pt lh)).certPos then 1 else 0 : ℕ) : ℤ) =
      (if d < 1 then 1 else 0) := by
  by_cases hlt : ((pt rl).sub (pt lh)).certPos = true
  · have := ((pt_sound rl).sub (pt_sound lh)).pos_of_certPos hlt
    have hd : d < 1 := by linarith
    simp [hlt, hd, hd.ne]
  · have hgt := h.resolve_left hlt
    have := ((pt_sound ll).sub (pt_sound rh)).pos_of_certPos hgt
    have hd : 1 < d := by linarith
    simp only [Bool.not_eq_true] at hlt
    simp [hlt, not_lt.mpr hd.le, hd.ne']

/-- **Soundness of `cgeo`.** -/
theorem cgeo_sound {a1x a1y a2x a2y δ : α} (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1)
    (h0 : val (DirArith.zeroDn : α) = 0) (hδ : 0 ≤ val δ)
    (hgok : (geo a1x a1y a2x a2y δ).ok = true)
    (hok : (cgeo a1x a1y a2x a2y δ (geoV (geo a1x a1y a2x a2y δ))).ok = true) {ξ : ℕ → Pt}
    (hξ : ∀ j < 3, nrm (ξ j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)) :
    CGeoBounds (cgeo a1x a1y a2x a2y δ (geoV (geo a1x a1y a2x a2y δ))) ξ := by
  have hG := geo_sound h1 h0 hδ hgok hξ
  have hξ2 : nrm (ξ 2) = 1 := by rw [xi2_eq h1 h0 hξ]; simp [nrm]
  set G := geo a1x a1y a2x a2y δ with hGdef
  unfold cgeo at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok01, ok02⟩, ok10⟩, ok12⟩, ok20⟩, ok21⟩, okb0⟩, okb1⟩, okb2⟩, okl0⟩, okl1⟩,
    okl2⟩ := hok
  have hT : ∀ i < 3, ∀ j < 3, (thijC a1x a1y a2x a2y δ i j).ok = true →
      isFin (thijC a1x a1y a2x a2y δ i j).lo = true ∧
        val (thijC a1x a1y a2x a2y δ i j).lo ≤ nrm (ξ i - ξ j) - nrm (ξ i) :=
    fun i hi j hj hok => (thij_low h1 h0 hδ hξ hi hj).lo hok
  have rh := fun j (hj : j < 3) => (hG.rh j hj).2
  have rl := fun j (hj : j < 3) => (hG.rl j hj).2
  have ll := fun i (hi : i < 3) j (hj : j < 3) (h : i ≠ j) => (hG.ll i hi j hj h).2
  have lh := fun i (hi : i < 3) j (hj : j < 3) (h : i ≠ j) => (hG.lh i hi j hj h).2
  refine ⟨fun i hi j hj hij => ?_, fun j hj => ?_, fun j hj => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact hT 0 (by norm_num) 1 (by norm_num) ok01
    · exact hT 0 (by norm_num) 2 (by norm_num) ok02
    · exact hT 1 (by norm_num) 0 (by norm_num) ok10
    · exact absurd rfl hij
    · exact hT 1 (by norm_num) 2 (by norm_num) ok12
    · exact hT 2 (by norm_num) 0 (by norm_num) ok20
    · exact hT 2 (by norm_num) 1 (by norm_num) ok21
    · exact absurd rfl hij
  · interval_cases j
    · exact minMax_hi (rh 0 (by norm_num)) (lh 1 (by norm_num) 0 (by norm_num) (by norm_num))
        (lh 2 (by norm_num) 0 (by norm_num) (by norm_num)) okb0
    · exact minMax_hi (rh 1 (by norm_num)) (lh 2 (by norm_num) 1 (by norm_num) (by norm_num))
        (lh 0 (by norm_num) 1 (by norm_num) (by norm_num)) okb1
    · exact minMax_hi (rh 2 (by norm_num)) (lh 0 (by norm_num) 2 (by norm_num) (by norm_num))
        (lh 1 (by norm_num) 2 (by norm_num) (by norm_num)) okb2
  · interval_cases j
    · exact minMax_lo (rl 0 (by norm_num)) (ll 1 (by norm_num) 0 (by norm_num) (by norm_num))
        (ll 2 (by norm_num) 0 (by norm_num) (by norm_num)) okl0
    · exact minMax_lo (rl 1 (by norm_num)) (ll 2 (by norm_num) 1 (by norm_num) (by norm_num))
        (ll 0 (by norm_num) 1 (by norm_num) (by norm_num)) okl1
    · exact minMax_lo (rl 2 (by norm_num)) (ll 0 (by norm_num) 2 (by norm_num) (by norm_num))
        (ll 1 (by norm_num) 2 (by norm_num) (by norm_num)) okl2
  · exact mayNear_true (ll 2 (by norm_num) 0 (by norm_num) (by norm_num)) h
      (lh 1 (by norm_num) 0 (by norm_num) (by norm_num))
  · exact mayNear_true (ll 0 (by norm_num) 2 (by norm_num) (by norm_num)) h
      (lh 1 (by norm_num) 2 (by norm_num) (by norm_num))
  · exact mayNear_true (ll 2 (by norm_num) 1 (by norm_num) (by norm_num)) h
      (lh 0 (by norm_num) 1 (by norm_num) (by norm_num))
  · exact mayNear_true (ll 1 (by norm_num) 2 (by norm_num) (by norm_num)) h
      (lh 0 (by norm_num) 2 (by norm_num) (by norm_num))
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    have hrl2 : val (G.rl 2) ≤ 1 := hξ2 ▸ rl 2 (by norm_num)
    have hrh2 : 1 ≤ val (G.rh 2) := hξ2 ▸ rh 2 (by norm_num)
    obtain ⟨a0, b0⟩ := k3_one hrl2 hrh2 (lh 0 (by norm_num) 2 (by norm_num) (by norm_num))
      (ll 0 (by norm_num) 2 (by norm_num) (by norm_num)) h.1
    obtain ⟨a1, b1⟩ := k3_one hrl2 hrh2 (lh 1 (by norm_num) 2 (by norm_num) (by norm_num))
      (ll 1 (by norm_num) 2 (by norm_num) (by norm_num)) h.2
    refine ⟨a0, a1, ?_⟩
    rw [← b0, ← b1]
    push_cast
    rfl

end

end ClaimCert

end TSPConstantL2
