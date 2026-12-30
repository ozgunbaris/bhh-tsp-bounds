/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainPois
import TSPConstantL2.Gap2Cert.MainRho
import TSPConstantL2.Gap2Cert.MainD23
import TSPConstantL2.Gap2.JgBridge
import TSPConstantL2.Overlap.Sector

/-!
# G12 (iv): the real functions of the main-cell jets and the integrands of S1

The functions that the jets of `geomFromBase`, `jpartJets` and `hJets`
(`TSPCheckL2/Gap2/MainGeom.lean`) enclose, as functions of the cell coordinates `q = (r₃, s, φ)`:
the lens areas `b2oF = |O ∩ B₂|`, `b3oF = |O ∩ B₃|`, `b23F = |B₂ ∩ B₃|`, `q2F = |D₁ ∩ B₂|`,
`q3F = |D₁ ∩ B₃|`, the three-disc areas `b23oF`, `q23F`, the atom means `UF`, `a2F`, `a3F`, the
pattern fractions `piF`, the `J` parts `fJs`, `fVs` of a count state `(k₂, k₃)` and the nine `h`
(`hF`). At a point `Good` (`r₃ ≥ 0`, `r₂ > 0`, `w₂ ≥ 0`, `w₃ ≥ 0`):

* `areaU_eq_UF`, `areaA_eq_a2F`, `areaB_eq_a3F`: the atom areas of `JgBridge` are `UF`, `a2F`, `a3F`;
* `frac_*`: the `p₁` averages of the pattern indicators are `1`, `q2F/(πr₂²)`, `q3F/(πr₂²)`,
  `q23F/(πr₂²)` (the circle `|p₁| = r₂` is a null set, `volume_nrm_eq`);
* `GmQ_eq`, `DltQ_eq`, `EvQ_eq`: when `(k₂', k₃') = (k₂, k₃)` the integrands `G`, `Δ_X`, `Ē v_ab` of
  `Gap2/Defs.lean` are `hF k₂ k₃ 1`, `hF k₂ k₃ (2 + i)`, `hF k₂ k₃ (6 + i)`;
* `piF_mem`, `hF_mem`: the fractions and the `h` lie in `[0, 1]`; `k2c_eq`, `k3c_eq`: the counts
  `k₂'`, `k₃'` in terms of `r₂ - w₂`, `r₃ - w₃`, `d₂₃ - w₂`, `d₂₃ - w₃`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPConstant
open BHHBounds (Pt euclidDist)
open TSPCheckL2.Gap2.MainCell (patOf mIdx)

/-! ## The real functions -/

section Fun

variable (κ c t : ℝ)

/-- The nine coordinates `(p₂, w₂), (p₃, w₃), (o, r₃)` of `B₂ ∩ B₃ ∩ O`. -/
def xbF (k : Fin 9) (q : P3) : ℝ :=
  match k with
  | 0 => r2F q * Real.cos (crd q 2) | 1 => r2F q * Real.sin (crd q 2) | 2 => w2F κ c t q
  | 3 => crd q 0 | 4 => 0 | 5 => w3F κ c t q | 6 => 0 | 7 => 0 | 8 => crd q 0

/-- The nine coordinates `(o, r₂), (p₂, w₂), (p₃, w₃)` of `D₁ ∩ B₂ ∩ B₃`. -/
def xqF (k : Fin 9) (q : P3) : ℝ :=
  match k with
  | 0 => 0 | 1 => 0 | 2 => r2F q | 3 => r2F q * Real.cos (crd q 2)
  | 4 => r2F q * Real.sin (crd q 2) | 5 => w2F κ c t q | 6 => crd q 0 | 7 => 0 | 8 => w3F κ c t q

/-- `|O ∩ B₂|` (lens `l1`). -/
def b2oF (q : P3) : ℝ := lens (crd q 0) (w2F κ c t q) (r2F q)
/-- `|O ∩ B₃|` (lens `l2`). -/
def b3oF (q : P3) : ℝ := lens (crd q 0) (w3F κ c t q) (crd q 0)
/-- `|B₂ ∩ B₃|` (lens `l3`). -/
def b23F (q : P3) : ℝ := lens (w2F κ c t q) (w3F κ c t q) (d23F q)
/-- `|D₁ ∩ B₂|` (lens `l4`). -/
def q2F (q : P3) : ℝ := lens (r2F q) (w2F κ c t q) (r2F q)
/-- `|D₁ ∩ B₃|` (lens `l5`). -/
def q3F (q : P3) : ℝ := lens (r2F q) (w3F κ c t q) (crd q 0)
/-- `|B₂ ∩ B₃ ∩ O|`. -/
def b23oF (q : P3) : ℝ := triΦ fun k => xbF κ c t k q
/-- `|D₁ ∩ B₂ ∩ B₃|`. -/
def q23F (q : P3) : ℝ := triΦ fun k => xqF κ c t k q
/-- `U = |B₂ ∩ B₃ \ O|`. -/
def UF (q : P3) : ℝ := b23F κ c t q - b23oF κ c t q
/-- `a₂ = |B₂ \ B₃ \ O|`. -/
def a2F (q : P3) : ℝ := Real.pi * (w2F κ c t q * w2F κ c t q) - b2oF κ c t q - UF κ c t q
/-- `a₃ = |B₃ \ B₂ \ O|`. -/
def a3F (q : P3) : ℝ := Real.pi * (w3F κ c t q * w3F κ c t q) - b3oF κ c t q - UF κ c t q
/-- `|D₁| = π r₂²`. -/
def d1F (q : P3) : ℝ := Real.pi * (r2F q * r2F q)

/-- The pattern fractions `π₀₀, π₁₀, π₀₁, π₁₁` (index of `patOf`). -/
def piF : Fin 4 → P3 → ℝ
  | 0 => fun q => 1 - (q2F κ c t q + q3F κ c t q - q23F κ c t q) * (1 / d1F q)
  | 1 => fun q => (q2F κ c t q - q23F κ c t q) * (1 / d1F q)
  | 2 => fun q => (q3F κ c t q - q23F κ c t q) * (1 / d1F q)
  | 3 => fun q => q23F κ c t q * (1 / d1F q)

/-- `Σ_i π_i P_i` in the order of `pSum`. -/
def pSumF (P : Fin 4 → P3 → ℝ) (q : P3) : ℝ :=
  0 + piF κ c t 0 q * P 0 q + piF κ c t 1 q * P 1 q + piF κ c t 2 q * P 2 q +
    piF κ c t 3 q * P 3 q

/-- The `J` part `J(k + i)` of a count state as a function of the cell coordinates. -/
def fJs (k2 k3 : ℕ) (ii : Fin 4) : P3 → ℝ := fJ k2 k3 ii (a2F κ c t) (a3F κ c t) (UF κ c t)

/-- The mass `v_X(k + i)` of a count state. -/
def fVs (k2 k3 : ℕ) (ii : Fin 4) (iv : Fin 3) : P3 → ℝ :=
  fV k2 k3 ii iv (a2F κ c t) (a3F κ c t) (UF κ c t)

/-- The nine `h` of `h_jets` for the count state `(k₂, k₃)`. -/
def hF (k2 k3 : ℕ) : Fin 9 → P3 → ℝ
  | 0 => fun _ => 1
  | 1 => pSumF κ c t (fJs κ c t k2 k3)
  | 2 => fJs κ c t k2 k3 0
  | 3 => fVs κ c t k2 k3 0 0
  | 4 => fVs κ c t k2 k3 0 1
  | 5 => fVs κ c t k2 k3 0 2
  | 6 => pSumF κ c t fun ii => fVs κ c t k2 k3 ii 0
  | 7 => pSumF κ c t fun ii => fVs κ c t k2 k3 ii 1
  | 8 => pSumF κ c t fun ii => fVs κ c t k2 k3 ii 2

/-- The nine integrands `ρ h`. -/
def intF (k2 k3 : ℕ) (j : Fin 9) (q : P3) : ℝ := rhoF q * hF κ c t k2 k3 j q

end Fun

/-! ## Points of the identification -/

/-- The points where the jets compute the integrands of S1. -/
structure Good (κ c t : ℝ) (q : P3) : Prop where
  r3 : 0 ≤ crd q 0
  r2 : 0 < r2F q
  w2 : 0 ≤ w2F κ c t q
  w3 : 0 ≤ w3F κ c t q

theorem cfg_fst (q : P3) : (cfg q).1 = pt2 (crd q 0) (crd q 1) (crd q 2) := rfl

theorem cfg_snd (q : P3) : (cfg q).2 = pt3 (crd q 0) := rfl

theorem nrm_cfg1 {q : P3} (h : 0 < r2F q) : nrm (cfg q).1 = r2F q := by
  rw [cfg_fst, nrm_pt2]
  · rfl
  · unfold r2F at h; linarith

theorem nrm_cfg2 {q : P3} (h : 0 ≤ crd q 0) : nrm (cfg q).2 = crd q 0 := by
  rw [cfg_snd, nrm_pt3 h]

theorem euclidDist_comm' (p q : Pt) : euclidDist p q = euclidDist q p := by
  unfold euclidDist BHHBounds.sqDist
  congr 1; ring

theorem dist_cfg (q : P3) : euclidDist (cfg q).1 (cfg q).2 = d23F q := by
  rw [cfg_fst, cfg_snd]
  unfold d23F QF euclidDist BHHBounds.sqDist pt2 pt3
  congr 1
  rw [sigF_eq]
  have := Real.sin_sq_add_cos_sq (crd q 2)
  simp only [crd] at this ⊢
  linear_combination (q.1 - q.2.1) ^ 2 * this

theorem wR2_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    wR κ c t (nrm (cfg q).1) (nrm (cfg q).2) = w2F κ c t q := by
  rw [nrm_cfg1 G.r2, nrm_cfg2 G.r3]
  unfold wR w2F r2F; ring

theorem wR3_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    wR κ c t (nrm (cfg q).2) (nrm (cfg q).2) = w3F κ c t q := by
  rw [nrm_cfg2 G.r3]
  unfold wR w3F; ring

/-- The discs `B₂`, `B₃` of a configuration. -/
theorem gdisk2_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    gdisk κ c t (nrm (cfg q).2) (cfg q).1 = cdisk (cfg q).1 (w2F κ c t q) := by
  unfold gdisk; rw [wR2_eq G]

theorem gdisk3_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    gdisk κ c t (nrm (cfg q).2) (cfg q).2 = cdisk (cfg q).2 (w3F κ c t q) := by
  unfold gdisk; rw [wR3_eq G]

theorem triΦ_eq (y : Fin 9 → ℝ) :
    triΦ y = tri3 (y 0, y 1) (y 3, y 4) (y 6, y 7) (y 2) (y 5) (y 8) := rfl

theorem tri_xb {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    tri3 (cfg q).1 (cfg q).2 (0, 0) (w2F κ c t q) (w3F κ c t q) (nrm (cfg q).2) =
      b23oF κ c t q := by
  rw [nrm_cfg2 G.r3, b23oF, triΦ_eq]
  rfl

theorem tri_xq {κ c t : ℝ} {q : P3} :
    tri3 (0, 0) (cfg q).1 (cfg q).2 (r2F q) (w2F κ c t q) (w3F κ c t q) = q23F κ c t q := by
  rw [q23F, triΦ_eq]
  rfl

/-! ## Atom areas -/

theorem areaU_eq_UF {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    areaU κ c t (cfg q).1 (cfg q).2 = UF κ c t q := by
  rw [areaU_eq_lens_tri3, wR2_eq G, wR3_eq G, dist_cfg, tri_xb G]
  rfl

theorem areaA_eq_a2F {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    areaA κ c t (cfg q).1 (cfg q).2 = a2F κ c t q := by
  rw [areaA_eq_lens_tri3 _ _ _ _ _ (by rw [wR2_eq G]; exact G.w2), wR2_eq G, wR3_eq G, dist_cfg,
    tri_xb G]
  have e : euclidDist (cfg q).1 (0, 0) = r2F q := nrm_cfg1 G.r2
  rw [e, nrm_cfg2 G.r3, lens_comm (w2F κ c t q) (crd q 0)]
  unfold a2F UF b2oF b23F; ring

theorem areaB_eq_a3F {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    areaB κ c t (cfg q).1 (cfg q).2 = a3F κ c t q := by
  rw [areaB_eq_lens_tri3 _ _ _ _ _ (by rw [wR3_eq G]; exact G.w3), wR2_eq G, wR3_eq G, dist_cfg,
    tri_xb G]
  have e : euclidDist (cfg q).2 (0, 0) = crd q 0 := nrm_cfg2 G.r3
  rw [e, nrm_cfg2 G.r3, lens_comm (w3F κ c t q) (crd q 0)]
  unfold a3F UF b3oF b23F; ring

theorem UF_nonneg {κ c t : ℝ} {q : P3} (G : Good κ c t q) : 0 ≤ UF κ c t q := by
  rw [← areaU_eq_UF G]; exact area_nonneg'

theorem a2F_nonneg {κ c t : ℝ} {q : P3} (G : Good κ c t q) : 0 ≤ a2F κ c t q := by
  rw [← areaA_eq_a2F G]; exact area_nonneg'

theorem a3F_nonneg {κ c t : ℝ} {q : P3} (G : Good κ c t q) : 0 ≤ a3F κ c t q := by
  rw [← areaB_eq_a3F G]; exact area_nonneg'

/-! ## The circle is a null set -/

theorem nrm_eq_ed (q : Pt) : nrm q = Overlap.ed q (0, 0) := by
  simp [nrm, euclidDist, BHHBounds.sqDist, Overlap.ed]

/-- **The circle `|q| = r` is a null set.** -/
theorem volume_nrm_eq (r : ℝ) : volume {q : Pt | nrm q = r} = 0 := by
  have hsub : {q : Pt | nrm q = r} ⊆ Overlap.polarSet {r} (-Real.pi) Real.pi ∪ {(0, 0)} := by
    intro q hq
    have he : Overlap.ed q (0, 0) = r := by rw [← nrm_eq_ed]; exact hq
    by_cases h0 : 0 < Overlap.ed q (0, 0)
    · exact Or.inl ⟨h0, he, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    · right
      have hz : Overlap.ed q (0, 0) = 0 := le_antisymm (not_lt.1 h0) (Overlap.ed_nonneg _ _)
      have := Overlap.ed_eq_norm q (0, 0)
      rw [hz] at this
      have h' : Overlap.toC q = Overlap.toC (0, 0) := by
        have := this.symm
        rwa [norm_eq_zero, sub_eq_zero] at this
      simp only [Overlap.toC, Complex.mk.injEq] at h'
      exact Prod.ext h'.1 h'.2
  have hfin : volume (Overlap.polarSet {r} (-Real.pi) Real.pi) ≠ ⊤ :=
    Overlap.volume_ne_top_of_ed_le (ρ1 := r) fun y hy => le_of_eq hy.2.1
  have hreal := Overlap.volume_real_polarSet (measurableSet_singleton r) (le_refl (-Real.pi))
    (by linarith [Real.pi_pos]) (le_refl Real.pi)
  have hint : ∫ x in Ioi 0 ∩ {r}, x = 0 := by
    have : volume (Ioi (0 : ℝ) ∩ {r}) = 0 :=
      measure_mono_null inter_subset_right (Real.volume_singleton)
    rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]
  rw [hint, mul_zero] at hreal
  have h0 : volume (Overlap.polarSet {r} (-Real.pi) Real.pi) = 0 :=
    (measureReal_eq_zero_iff hfin).1 hreal
  have hpt : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  exact measure_mono_null hsub (measure_union_null h0 hpt)

/-- The open and the closed disc of radius `r` have the same area on every set. -/
theorem area_odisk_inter (r : ℝ) (S : Set Pt) :
    area ({q : Pt | nrm q < r} ∩ S) = area (cdisk (0, 0) r ∩ S) := by
  unfold area
  congr 1
  refine measure_eq_measure_of_null_sdiff (fun q hq => ⟨?_, hq.2⟩) ?_
  · show euclidDist q (0, 0) ≤ r
    exact le_of_lt hq.1
  · refine measure_mono_null (fun q hq => ?_) (volume_nrm_eq r)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    have h1' : nrm q ≤ r := h1
    have : ¬ nrm q < r := fun h => h3 ⟨h, h2⟩
    exact le_antisymm h1' (not_lt.1 this)

/-! ## Pattern fractions -/

theorem p1Avg_patInd {r : ℝ} {B2 B3 : Set Pt} (h2 : MeasurableSet B2)
    (h3 : MeasurableSet B3) (a b : Bool) :
    p1Avg r (fun p1 => 1 * patInd B2 B3 a b p1) =
      area (cdisk (0, 0) r ∩ patSet B2 B3 a b) * (1 / (Real.pi * (r * r))) := by
  have hm : MeasurableSet (patSet B2 B3 a b) := measurableSet_patSet h2 h3 a b
  have ho : MeasurableSet {q : Pt | nrm q < r} :=
    measurableSet_lt continuous_nrm.measurable measurable_const
  unfold p1Avg
  simp only [one_mul, patInd]
  rw [integral_indicator_one hm, measureReal_restrict_apply hm, inter_comm,
    show volume.real ({q : Pt | nrm q < r} ∩ patSet B2 B3 a b) =
      area ({q : Pt | nrm q < r} ∩ patSet B2 B3 a b) from rfl, area_odisk_inter]
  rw [sq]; ring

theorem patSet_ff (B2 B3 : Set Pt) : patSet B2 B3 false false = univ := by
  simp [patSet]

theorem patSet_tf (B2 B3 : Set Pt) : patSet B2 B3 true false = B2 := by
  simp [patSet]

theorem patSet_ft (B2 B3 : Set Pt) : patSet B2 B3 false true = B3 := by
  simp [patSet]

theorem patSet_tt (B2 B3 : Set Pt) : patSet B2 B3 true true = B2 ∩ B3 := by
  simp [patSet]

/-- The four pattern fractions of a configuration. -/
theorem frac_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) (a b : Bool) :
    p1Avg (nrm (cfg q).1) (fun p1 => 1 * patInd (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) a b p1) =
      (match a, b with
        | false, false => 1
        | true, false => q2F κ c t q * (1 / d1F q)
        | false, true => q3F κ c t q * (1 / d1F q)
        | true, true => q23F κ c t q * (1 / d1F q)) := by
  rw [nrm_cfg1 G.r2, p1Avg_patInd (measurableSet_gdisk _ _ _ _ _)
    (measurableSet_gdisk _ _ _ _ _), gdisk2_eq G, gdisk3_eq G]
  have hd : 0 < d1F q := by unfold d1F; have := G.r2; positivity
  have e0 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).1 = r2F q := by
    rw [euclidDist_comm']; exact nrm_cfg1 G.r2
  have e1 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).2 = crd q 0 := by
    rw [euclidDist_comm']; exact nrm_cfg2 G.r3
  cases a <;> cases b
  · rw [patSet_ff, inter_univ, WP_N3a.area_cdisk_eq _ G.r2.le]
    unfold d1F at hd ⊢; have := G.r2.ne'; field_simp
  · rw [patSet_ft, area_cdisk_inter, e1]; rfl
  · rw [patSet_tf, area_cdisk_inter, e0]; rfl
  · rw [patSet_tt, ← inter_assoc, ← tri_xq]; rfl

theorem frac_ff {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    p1Avg (nrm (cfg q).1) (fun p1 => 1 * patInd (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) false false p1) = 1 := frac_eq G false false

theorem frac_tf {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    p1Avg (nrm (cfg q).1) (fun p1 => 1 * patInd (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) true false p1) = q2F κ c t q * (1 / d1F q) :=
  frac_eq G true false

theorem frac_ft {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    p1Avg (nrm (cfg q).1) (fun p1 => 1 * patInd (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) false true p1) = q3F κ c t q * (1 / d1F q) :=
  frac_eq G false true

theorem frac_tt {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    p1Avg (nrm (cfg q).1) (fun p1 => 1 * patInd (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) true true p1) = q23F κ c t q * (1 / d1F q) :=
  frac_eq G true true

/-! ## `J` and the masses of a count state -/

theorem poisF_apply (A2 A3 Uf : P3 → ℝ) (q : P3) :
    (fun k => poisF A2 A3 Uf k q) = ![A2 q, A3 q, Uf q] := by
  funext k; fin_cases k <;> rfl

theorem fJs_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) (k2 k3 : ℕ) (ii : Fin 4) :
    fJs κ c t k2 k3 ii q =
      Jg κ c t (cfg q).1 (cfg q).2 (k2 + (patOf ii).1) (k3 + (patOf ii).2) := by
  have h2 : 3 - (3 - nT2 k2 ii) = 3 - (k2 + (patOf ii).1) := by unfold nT2; omega
  have h3 : 3 - (3 - nT3 k3 ii) = 3 - (k3 + (patOf ii).2) := by unfold nT3; omega
  unfold fJs fJ
  rw [pP_mob false false _ _ (by unfold nT2; omega) (by unfold nT3; omega)]
  simp only [mob]
  rw [h2, h3, Jg_eq_JexpN, JexpN, Jexp_eq_JF, areaA_eq_a2F G, areaB_eq_a3F G, areaU_eq_UF G]
  rfl

theorem fVs_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) {k2 k3 : ℕ} (hk2 : k2 ≤ 2) (hk3 : k3 ≤ 2)
    (ii : Fin 4) (iv : Fin 3) :
    fVs κ c t k2 k3 ii iv q =
      mob (Jg κ c t (cfg q).1 (cfg q).2) (k2 + (patOf ii).1) (k3 + (patOf ii).2)
        (mIdx iv).1 (mIdx iv).2 := by
  have hp : (patOf ii).1 ≤ 1 ∧ (patOf ii).2 ≤ 1 := by fin_cases ii <;> simp [patOf]
  have h2 : 3 - nT2 k2 ii = k2 + (patOf ii).1 := by unfold nT2; omega
  have h3 : 3 - nT3 k3 ii = k3 + (patOf ii).2 := by unfold nT3; omega
  unfold fVs fV
  rw [pP_mob _ _ _ _ (by unfold nT2; omega) (by unfold nT3; omega), h2, h3]
  congr 1
  funext n2 n3
  rw [Jg_eq_JexpN, JexpN, Jexp_eq_JF, areaA_eq_a2F G, areaB_eq_a3F G, areaU_eq_UF G]
  rfl

/-! ## The integrands of S1 -/

theorem integrableOn_one_odisk (r : ℝ) :
    IntegrableOn (fun _ : Pt => (1 : ℝ)) {q : Pt | nrm q < r} := by
  refine integrableOn_const (ne_top_of_le_ne_top (volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ)) r)
    (measure_mono fun q hq => ?_))
  show euclidDist q (0, 0) ≤ r
  exact le_of_lt hq

/-- `p₁` averages of a function of the pattern bits, in the pattern fractions. -/
theorem p1Avg_bits_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) (J : ℕ → ℕ → ℝ) (n2 n3 : ℕ) :
    p1Avg (nrm (cfg q).1) (fun p1 => J (n2 + bit (gdisk κ c t (nrm (cfg q).2) (cfg q).1) p1)
      (n3 + bit (gdisk κ c t (nrm (cfg q).2) (cfg q).2) p1)) =
      pSumF κ c t (fun ii _ => J (n2 + (patOf ii).1) (n3 + (patOf ii).2)) q := by
  have hJ := p1Avg_mul_J_eq J n2 n3 (nrm (cfg q).1) (fun _ => 1)
    (B2 := gdisk κ c t (nrm (cfg q).2) (cfg q).1) (B3 := gdisk κ c t (nrm (cfg q).2) (cfg q).2)
    (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _) (integrableOn_one_odisk _)
  simp only [one_mul] at hJ
  rw [hJ]
  simp only [Fintype.sum_bool]
  have e1 := frac_ff G
  have e2 := frac_tf G
  have e3 := frac_ft G
  have e4 := frac_tt G
  simp only [one_mul] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  unfold pSumF piF
  simp only [mob, patOf, add_zero]
  ring

theorem GmQ_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    GmQ κ c t q = hF κ c t (k2c κ c t (cfg q).1 (cfg q).2) (k3c κ c t (cfg q).1 (cfg q).2) 1 q := by
  unfold GmQ Gmain
  rw [p1Avg_bits_eq G]
  simp only [hF]
  unfold pSumF
  simp only [fJs_eq G]

/-- The column map of `W` and `I`: `00, 10, 01, 11`. -/
def wIdx : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | 3 => (true, true)

theorem DltQ_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q)
    (hk2 : k2c κ c t (cfg q).1 (cfg q).2 ≤ 2) (hk3 : k3c κ c t (cfg q).1 (cfg q).2 ≤ 2)
    (i : Fin 4) :
    DltQ κ c t q (wIdx i).1 (wIdx i).2 =
      hF κ c t (k2c κ c t (cfg q).1 (cfg q).2) (k3c κ c t (cfg q).1 (cfg q).2)
        ⟨2 + i.val, by omega⟩ q := by
  unfold DltQ Dlt vab
  fin_cases i
  · show mob _ _ _ false false = fJs _ _ _ _ _ 0 q
    rw [fJs_eq G]; rfl
  · show mob _ _ _ true false = fVs _ _ _ _ _ 0 0 q
    rw [fVs_eq G hk2 hk3]; rfl
  · show mob _ _ _ false true = fVs _ _ _ _ _ 0 1 q
    rw [fVs_eq G hk2 hk3]; rfl
  · show mob _ _ _ true true = fVs _ _ _ _ _ 0 2 q
    rw [fVs_eq G hk2 hk3]; rfl

theorem EvQ_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q)
    (hk2 : k2c κ c t (cfg q).1 (cfg q).2 ≤ 2) (hk3 : k3c κ c t (cfg q).1 (cfg q).2 ≤ 2)
    (iv : Fin 3) :
    EvQ κ c t q (mIdx iv).1 (mIdx iv).2 =
      hF κ c t (k2c κ c t (cfg q).1 (cfg q).2) (k3c κ c t (cfg q).1 (cfg q).2)
        ⟨6 + iv.val, by omega⟩ q := by
  unfold EvQ Ev vab
  rw [p1Avg_bits_eq G (fun n2 n3 => mob (Jg κ c t (cfg q).1 (cfg q).2) n2 n3 (mIdx iv).1 (mIdx iv).2)]
  have e : ∀ ii : Fin 4, mob (Jg κ c t (cfg q).1 (cfg q).2)
      (k2c κ c t (cfg q).1 (cfg q).2 + (patOf ii).1) (k3c κ c t (cfg q).1 (cfg q).2 + (patOf ii).2)
      (mIdx iv).1 (mIdx iv).2 = fVs κ c t (k2c κ c t (cfg q).1 (cfg q).2)
        (k3c κ c t (cfg q).1 (cfg q).2) ii iv q := fun ii => (fVs_eq G hk2 hk3 ii iv).symm
  fin_cases iv <;> (unfold pSumF; simp only [hF, e]) <;> rfl

/-! ## Ranges -/

theorem area_D (r : ℝ) (hr : 0 ≤ r) : area (cdisk ((0 : ℝ), (0 : ℝ)) r) = Real.pi * (r * r) := by
  rw [WP_N3a.area_cdisk_eq _ hr]; ring

theorem area_le_D {r : ℝ} (hr : 0 ≤ r) {S : Set Pt} (h : S ⊆ cdisk (0, 0) r) :
    area S ≤ Real.pi * (r * r) := by
  rw [← area_D r hr]
  exact area_le_area h (volume_cdisk_ne_top _ _)

/-- The pattern fractions are areas of the four exclusive atoms of `D₁` divided by `|D₁|`. -/
theorem piF_area {κ c t : ℝ} {q : P3} (G : Good κ c t q) (i : Fin 4) :
    ∃ S ⊆ cdisk ((0 : ℝ), (0 : ℝ)) (r2F q), piF κ c t i q = area S * (1 / d1F q) := by
  set D := cdisk ((0 : ℝ), (0 : ℝ)) (r2F q)
  set B2 := cdisk (cfg q).1 (w2F κ c t q)
  set B3 := cdisk (cfg q).2 (w3F κ c t q)
  have hD : volume D ≠ ⊤ := volume_cdisk_ne_top _ _
  have m2 : MeasurableSet B2 := measurableSet_cdisk' _ _
  have m3 : MeasurableSet B3 := measurableSet_cdisk' _ _
  have e0 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).1 = r2F q := by
    rw [euclidDist_comm']; exact nrm_cfg1 G.r2
  have e1 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).2 = crd q 0 := by
    rw [euclidDist_comm']; exact nrm_cfg2 G.r3
  have aq2 : area (D ∩ B2) = q2F κ c t q := by rw [area_cdisk_inter, e0]; rfl
  have aq3 : area (D ∩ B3) = q3F κ c t q := by rw [area_cdisk_inter, e1]; rfl
  have aq23 : area (D ∩ B2 ∩ B3) = q23F κ c t q := by rw [← tri_xq]; rfl
  have ad : area D = d1F q := by rw [area_D _ G.r2.le]; rfl
  have hd : 0 < d1F q := by unfold d1F; have := G.r2; positivity
  fin_cases i
  · refine ⟨(D \ B2) \ B3, fun x hx => hx.1.1, ?_⟩
    have k1 := area_sdiff_eq (s := D \ B2) (ne_top_of_le_ne_top hD (measure_mono sdiff_subset)) m3
    have k2 := area_sdiff_eq (s := D) hD m2
    have k3 := area_sdiff_eq (s := D ∩ B3) (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m2
    have s1 : (D \ B2) ∩ B3 = (D ∩ B3) \ B2 := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    have s2 : D ∩ B3 ∩ B2 = D ∩ B2 ∩ B3 := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [s1, k3, s2] at k1
    rw [k1, k2, aq2, aq3, aq23, ad]
    show 1 - _ = _
    field_simp
    ring
  · refine ⟨(D ∩ B2) \ B3, fun x hx => hx.1.1, ?_⟩
    rw [area_sdiff_eq (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m3, aq2, aq23]
    rfl
  · refine ⟨(D ∩ B3) \ B2, fun x hx => hx.1.1, ?_⟩
    have s2 : D ∩ B3 ∩ B2 = D ∩ B2 ∩ B3 := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [area_sdiff_eq (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m2, s2, aq3, aq23]
    rfl
  · exact ⟨D ∩ B2 ∩ B3, fun x hx => hx.1.1, by rw [aq23]; rfl⟩

theorem piF_mem {κ c t : ℝ} {q : P3} (G : Good κ c t q) (i : Fin 4) :
    0 ≤ piF κ c t i q ∧ piF κ c t i q ≤ 1 := by
  obtain ⟨S, hS, e⟩ := piF_area G i
  have hd : 0 < d1F q := by unfold d1F; have := G.r2; positivity
  have h1 : area S ≤ d1F q := area_le_D G.r2.le hS
  rw [e]
  refine ⟨mul_nonneg area_nonneg' (by positivity), ?_⟩
  rw [mul_one_div, div_le_one hd]; exact h1

theorem piF_sum (κ c t : ℝ) (q : P3) :
    piF κ c t 0 q + piF κ c t 1 q + piF κ c t 2 q + piF κ c t 3 q = 1 := by
  simp only [piF]; ring

theorem pSumF_mem {κ c t : ℝ} {q : P3} (G : Good κ c t q) {P : Fin 4 → P3 → ℝ}
    (hP : ∀ i, 0 ≤ P i q ∧ P i q ≤ 1) : 0 ≤ pSumF κ c t P q ∧ pSumF κ c t P q ≤ 1 := by
  have p0 := piF_mem G 0
  have p1 := piF_mem G 1
  have p2 := piF_mem G 2
  have p3 := piF_mem G 3
  have s := piF_sum κ c t q
  have m0 := hP 0
  have m1 := hP 1
  have m2 := hP 2
  have m3 := hP 3
  unfold pSumF
  constructor
  · nlinarith [mul_nonneg p0.1 m0.1, mul_nonneg p1.1 m1.1, mul_nonneg p2.1 m2.1, mul_nonneg p3.1 m3.1]
  · nlinarith [mul_le_mul_of_nonneg_left m0.2 p0.1, mul_le_mul_of_nonneg_left m1.2 p1.1,
      mul_le_mul_of_nonneg_left m2.2 p2.1, mul_le_mul_of_nonneg_left m3.2 p3.1]

theorem nonneg3_poisF {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    nonneg3 fun k => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) k q := by
  intro k; fin_cases k
  · exact a2F_nonneg G
  · exact a3F_nonneg G
  · exact UF_nonneg G

theorem fJs_mem {κ c t : ℝ} {q : P3} (G : Good κ c t q) (k2 k3 : ℕ) (ii : Fin 4) :
    0 ≤ fJs κ c t k2 k3 ii q ∧ fJs κ c t k2 k3 ii q ≤ 1 := by
  unfold fJs fJ; exact pP_unit _ _ _ _ (nonneg3_poisF G)

theorem fVs_mem {κ c t : ℝ} {q : P3} (G : Good κ c t q) (k2 k3 : ℕ) (ii : Fin 4) (iv : Fin 3) :
    0 ≤ fVs κ c t k2 k3 ii iv q ∧ fVs κ c t k2 k3 ii iv q ≤ 1 := by
  unfold fVs fV; exact pP_unit _ _ _ _ (nonneg3_poisF G)

theorem hF_mem {κ c t : ℝ} {q : P3} (G : Good κ c t q) (k2 k3 : ℕ) (j : Fin 9) :
    0 ≤ hF κ c t k2 k3 j q ∧ hF κ c t k2 k3 j q ≤ 1 := by
  match j with
  | 0 => exact ⟨zero_le_one, le_rfl⟩
  | 1 => exact pSumF_mem (P := fJs κ c t k2 k3) G fun i => fJs_mem G k2 k3 i
  | 2 => exact fJs_mem G k2 k3 0
  | 3 => exact fVs_mem G k2 k3 0 0
  | 4 => exact fVs_mem G k2 k3 0 1
  | 5 => exact fVs_mem G k2 k3 0 2
  | 6 => exact pSumF_mem (P := fun ii => fVs κ c t k2 k3 ii 0) G fun i => fVs_mem G k2 k3 i 0
  | 7 => exact pSumF_mem (P := fun ii => fVs κ c t k2 k3 ii 1) G fun i => fVs_mem G k2 k3 i 1
  | 8 => exact pSumF_mem (P := fun ii => fVs κ c t k2 k3 ii 2) G fun i => fVs_mem G k2 k3 i 2

/-! ## Counts -/

/-- `1` if `x ≤ 0`, else `0` (the bit of a membership function). -/
def bitF (x : ℝ) : ℕ := if x ≤ 0 then 1 else 0

theorem k2c_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    k2c κ c t (cfg q).1 (cfg q).2 =
      bitF (r2F q - w2F κ c t q) + bitF (d23F q - w2F κ c t q) := by
  have e0 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).1 = r2F q := by
    rw [euclidDist_comm']; exact nrm_cfg1 G.r2
  have e1 : euclidDist (cfg q).2 (cfg q).1 = d23F q := by rw [euclidDist_comm']; exact dist_cfg q
  unfold k2c
  rw [gdisk2_eq G, known_cons, known_singleton, known_singleton]
  simp only [cdisk, mem_ofPred_eq, e0, e1, bitF, sub_nonpos]

theorem k3c_eq {κ c t : ℝ} {q : P3} (G : Good κ c t q) :
    k3c κ c t (cfg q).1 (cfg q).2 =
      bitF (crd q 0 - w3F κ c t q) + bitF (d23F q - w3F κ c t q) := by
  have e0 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).2 = crd q 0 := by
    rw [euclidDist_comm']; exact nrm_cfg2 G.r3
  have e1 : euclidDist (cfg q).1 (cfg q).2 = d23F q := dist_cfg q
  unfold k3c
  rw [gdisk3_eq G, known_cons, known_singleton, known_singleton]
  simp only [cdisk, mem_ofPred_eq, e0, e1, bitF, sub_nonpos]

theorem bitF_le_one (x : ℝ) : bitF x ≤ 1 := by unfold bitF; split_ifs <;> omega

theorem bitF_mono {x y : ℝ} (h : y ≤ x) : bitF x ≤ bitF y := by
  unfold bitF; split_ifs <;> first | omega | (exfalso; linarith)

/-- `o ∈ B₂` implies `o ∈ B₃` (`r₃ - w₃ ≤ r₂ - w₂` for `s ≥ 0`, `κ ≤ 1`). -/
theorem bit_ord1 {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {q : P3} (hs : 0 ≤ crd q 1) :
    bitF (r2F q - w2F κ c t q) ≤ bitF (crd q 0 - w3F κ c t q) := by
  apply bitF_mono
  unfold r2F w2F w3F
  have : crd q 1 ≤ crd q 1 / κ := by rw [le_div_iff₀ hκ]; nlinarith
  have e : (crd q 0 - crd q 1 - c - t) / κ = (crd q 0 - c - t) / κ - crd q 1 / κ := by ring
  rw [e]; linarith

/-- `p₃ ∈ B₂` implies `p₂ ∈ B₃` (`w₂ ≤ w₃`). -/
theorem bit_ord2 {κ c t : ℝ} (hκ : 0 < κ) {q : P3} (hs : 0 ≤ crd q 1) :
    bitF (d23F q - w2F κ c t q) ≤ bitF (d23F q - w3F κ c t q) := by
  apply bitF_mono
  unfold w2F w3F
  have : 0 ≤ crd q 1 / κ := div_nonneg hs hκ.le
  have e : (crd q 0 - crd q 1 - c - t) / κ = (crd q 0 - c - t) / κ - crd q 1 / κ := by ring
  rw [e]; linarith

end MainCell

end

end Gap2

end TSPConstantL2
