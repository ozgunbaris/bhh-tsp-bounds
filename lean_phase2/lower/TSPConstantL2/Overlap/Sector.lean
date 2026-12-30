/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Polar
import TSPConstantL2.Overlap.BoxDiscs

/-!
# Lemma O5: sector areas, and `ν ≤ σ`

Statement O5 of `lean_lower2/PLAN.md` Section 3.3 (Lemma O5 of `gap2/overlap/DESIGN_OVERLAP.md`,
Section 4.8 of the proof note), area part.

* `volume_real_polarSet`: in polar coordinates about `o`, the set `{y ≠ o : |y| ∈ I, ψ₀ < arg y ≤ ψ₁}`
  has area `(ψ₁ - ψ₀) ∫_{I ∩ (0, ∞)} r dr` for `-π ≤ ψ₀ ≤ ψ₁ ≤ π` and a measurable radial set `I`.
* `sector_area_ge`, `sector_area_le`: for the sector `sectorSet x_c ψ₀ ψ₁ J` about `x_c`
  (`|y - x_c| ∈ J`, `ψ₀ < arg(y - x_c) ≤ ψ₁`) and a measurable set `W`: a radial set `S ⊆ J` whose rays
  lie in `W` gives `(ψ₁ - ψ₀) ∫_{S ∩ (0,∞)} r dr ≤ |sector ∩ W|`, and a radial set `P` containing every
  radius at which a ray meets `W` gives `|sector ∩ W| ≤ (ψ₁ - ψ₀) ∫_{P ∩ J ∩ (0,∞)} r dr`.
* `quadSet b k = {r ≥ 0 : r² - 2br + k ≤ 0}` is the sure set (`b = b_min`) or the possible set
  (`b = b_max`) of a disc `B(c, R)`, `k = d² - R²`; `ray_mem_disc_of_quad`, `quad_of_ray_mem_disc`,
  `quadSet_eq_Icc` (`[max(0, r₋), r₊]`), `quadSet_eq_empty`.
* `sector_area_discs_ge`, `sector_area_discs_le`: Lemma O5 for `D₁ ∩ … ∩ D_m \ (E₁ ∪ … ∪ E_n)`, with the
  bounds `b_min ≤ b(ψ) ≤ b_max` over the sector as hypotheses (`b(ψ) = (c - x_c)·e(ψ)`, `bDot`).
* `nu_le_sigma`: `ν ≤ σ` from `X_s ⊆ X`, `B_j^in ⊆ B_j ⊆ B_j^out`, `O ⊆ B(o, r₃^hi)` (Lemma O4(c)).

Sectors are half-open in the angle, so the sectors `(ψ_k, ψ_{k+1}]` of `[-π, π]` are disjoint and cover
every direction; a sector of directions outside `[-π, π]` is shifted by a multiple of `2π` first
(`e(ψ)` has period `2π`).
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### Polar sets about the origin -/

/-- `{y ≠ o : |y| ∈ I, ψ₀ < arg y ≤ ψ₁}`. -/
def polarSet (I : Set ℝ) (ψ0 ψ1 : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 < ed y (0, 0) ∧ ed y (0, 0) ∈ I ∧ ψ0 < argPt y ∧ argPt y ≤ ψ1}

theorem measurableSet_polarSet {I : Set ℝ} (hI : MeasurableSet I) (ψ0 ψ1 : ℝ) :
    MeasurableSet (polarSet I ψ0 ψ1) := by
  have h0 := continuous_ed0.measurable
  have h1 := measurable_argPt
  change MeasurableSet ({y : ℝ × ℝ | 0 < ed y (0, 0)} ∩ ((fun y => ed y (0, 0)) ⁻¹' I ∩
    ({y | ψ0 < argPt y} ∩ {y | argPt y ≤ ψ1})))
  exact (measurableSet_lt measurable_const h0).inter ((h0 hI).inter
    ((measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)))

/-- Every point is `|y| e(arg y)`. -/
theorem eq_smulPt_ePt (y : ℝ × ℝ) : y = smulPt (ed y (0, 0)) (ePt (argPt y)) := by
  have h := Complex.norm_mul_cos_add_sin_mul_I (toC y)
  have hn : ‖toC y‖ = ed y (0, 0) := by
    have h0 : toC (0, 0) = 0 := Complex.ext rfl rfl
    rw [ed_eq_norm, h0, sub_zero]
  rw [hn, Complex.ext_iff] at h
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, mul_zero, sub_zero, mul_one, zero_add, add_zero, zero_mul] at h
  simp only [toC] at h
  unfold smulPt ePt argPt
  exact Prod.ext h.1.symm h.2.symm

/-- **Area of a polar set**: `|{y ≠ o : |y| ∈ I, ψ₀ < arg y ≤ ψ₁}| = (ψ₁ - ψ₀) ∫_{(0,∞) ∩ I} r dr`. -/
theorem volume_real_polarSet {I : Set ℝ} (hI : MeasurableSet I) {ψ0 ψ1 : ℝ} (hψ0 : -π ≤ ψ0)
    (hψ : ψ0 ≤ ψ1) (hψ1 : ψ1 ≤ π) :
    volume.real (polarSet I ψ0 ψ1) = (ψ1 - ψ0) * ∫ r in Ioi 0 ∩ I, r := by
  set E := polarSet I ψ0 ψ1
  set A : Set ℝ := Ioo (-π) π ∩ Ioc ψ0 ψ1
  set box : Set (ℝ × ℝ) := (Ioi 0 ∩ I) ×ˢ A
  have hA : MeasurableSet A := measurableSet_Ioo.inter measurableSet_Ioc
  have hbox : MeasurableSet box := (measurableSet_Ioi.inter hI).prod hA
  have hsub : box ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2.1⟩
  have hmem : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ E ↔ p ∈ box := by
    intro p hp
    have h1 : (0 : ℝ) < p.1 := hp.1
    simp only [E, box, A, polarSet, mem_setOf_eq, ed_polarCoord_symm hp, argPt_polarCoord_symm hp,
      mem_prod, mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨⟨h1, h.2.1⟩, hp.2, h.2.2⟩, fun h => ⟨h1, h.1.2, h.2.2⟩⟩
  rw [← integral_indicator_one (measurableSet_polarSet hI ψ0 ψ1), ← integral_comp_polarCoord_symm]
  have h1 : ∫ p in polarCoord.target, p.1 • E.indicator (1 : ℝ × ℝ → ℝ) (polarCoord.symm p) =
      ∫ p in polarCoord.target, box.indicator (fun q : ℝ × ℝ => q.1 * (1 : ℝ)) p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    by_cases h : p ∈ box
    · rw [indicator_of_mem ((hmem p hp).2 h), indicator_of_mem h, smul_eq_mul, Pi.one_apply]
    · rw [indicator_of_notMem (fun h' => h ((hmem p hp).1 h')), indicator_of_notMem h, smul_zero]
  have hpm := setIntegral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => x)
    (fun _ : ℝ => (1 : ℝ)) (Ioi 0 ∩ I) A
  have hAv : volume.real A = ψ1 - ψ0 := by
    have hAI : A ⊆ Icc ψ0 ψ1 := fun x hx => ⟨hx.2.1.le, hx.2.2⟩
    have hIA : Ioo ψ0 ψ1 ⊆ A := fun x hx =>
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.1, hx.2.le⟩
    have hlo := measureReal_mono (μ := volume) hIA
      (ne_top_of_le_ne_top (measure_Icc_lt_top (a := ψ0) (b := ψ1)).ne (measure_mono hAI))
    have hhi := measureReal_mono (μ := volume) hAI measure_Icc_lt_top.ne
    rw [Real.volume_real_Ioo_of_le hψ] at hlo
    rw [Real.volume_real_Icc_of_le hψ] at hhi
    linarith
  rw [h1, setIntegral_indicator hbox, inter_eq_right.2 hsub, Measure.volume_eq_prod]
  change ∫ x in (Ioi 0 ∩ I) ×ˢ A, x.1 * 1 ∂(volume.prod volume) = _
  rw [hpm, setIntegral_const, hAv, smul_eq_mul, mul_one, mul_comm]

/-! ### Sectors about a point -/

/-- The sector `{y : |y - x_c| ∈ J, ψ₀ < arg(y - x_c) ≤ ψ₁}`. -/
def sectorSet (xc : ℝ × ℝ) (ψ0 ψ1 : ℝ) (J : Set ℝ) : Set (ℝ × ℝ) :=
  {y | ed y xc ∈ J ∧ ψ0 < argPt (y - xc) ∧ argPt (y - xc) ≤ ψ1}

theorem ed_add_left (xc y : ℝ × ℝ) : ed (xc + y) xc = ed y (0, 0) := by
  unfold ed; simp

theorem rayPt_eq_add (xc : ℝ × ℝ) (ψ r : ℝ) : rayPt xc (ePt ψ) r = xc + smulPt r (ePt ψ) := rfl

theorem measurableSet_sectorSet (xc : ℝ × ℝ) (ψ0 ψ1 : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (sectorSet xc ψ0 ψ1 J) := by
  have h0 : Measurable fun y : ℝ × ℝ => ed y xc := by
    have : Continuous fun y : ℝ × ℝ => ed y xc := by unfold ed; fun_prop
    exact this.measurable
  have h1 : Measurable fun y : ℝ × ℝ => argPt (y - xc) :=
    measurable_argPt.comp (measurable_id.sub_const xc)
  exact (h0 hJ).inter ((measurableSet_lt measurable_const h1).inter
    (measurableSet_le h1 measurable_const))

/-- The translate of `sectorSet x_c … ∩ W` to the origin. -/
theorem volume_real_sector_translate (xc : ℝ × ℝ) (T : Set (ℝ × ℝ)) :
    volume.real T = volume.real ((fun y => xc + y) ⁻¹' T) := by
  simp only [measureReal_def]
  rw [measure_preimage_add]

/-- **Lemma O5, lower area bound**: if every ray `x_c + r e(ψ)`, `ψ ∈ (ψ₀, ψ₁]`, `r ∈ S`, `r > 0`,
lies in `W`, and `S ⊆ J ⊆ (-∞, g]`, then `(ψ₁ - ψ₀) ∫_{(0,∞) ∩ S} r dr ≤ |sectorSet x_c ψ₀ ψ₁ J ∩ W|`. -/
theorem sector_area_ge {xc : ℝ × ℝ} {ψ0 ψ1 g : ℝ} (hψ0 : -π ≤ ψ0) (hψ : ψ0 ≤ ψ1) (hψ1 : ψ1 ≤ π)
    {S J : Set ℝ} (hS : MeasurableSet S) (hSJ : S ⊆ J) (hJg : J ⊆ Iic g) {W : Set (ℝ × ℝ)}
    (hin : ∀ ψ ∈ Ioc ψ0 ψ1, ∀ r ∈ S, 0 < r → rayPt xc (ePt ψ) r ∈ W) :
    (ψ1 - ψ0) * ∫ r in Ioi 0 ∩ S, r ≤ volume.real (sectorSet xc ψ0 ψ1 J ∩ W) := by
  rw [← volume_real_polarSet hS hψ0 hψ hψ1,
    volume_real_sector_translate xc (sectorSet xc ψ0 ψ1 J ∩ W)]
  refine measureReal_mono (fun y hy => ?_) (volume_ne_top_of_ed_le (ρ1 := g) fun y hy => ?_)
  · obtain ⟨h0, hS', ha0, ha1⟩ := hy
    have hy' := eq_smulPt_ePt y
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show ed (xc + y) xc ∈ J
      rw [ed_add_left]; exact hSJ hS'
    · show ψ0 < argPt (xc + y - xc); rwa [add_sub_cancel_left]
    · show argPt (xc + y - xc) ≤ ψ1; rwa [add_sub_cancel_left]
    · show xc + y ∈ W
      have := hin _ ⟨ha0, ha1⟩ _ hS' h0
      rwa [rayPt_eq_add, ← hy'] at this
  · have h := hy.1.1
    change ed (xc + y) xc ∈ J at h
    rw [ed_add_left] at h
    exact hJg h

/-- **Lemma O5, upper area bound**: if every `r ∈ J`, `r > 0`, at which a ray `x_c + r e(ψ)`,
`ψ ∈ (ψ₀, ψ₁]`, meets `W` lies in `P`, and `J ⊆ (-∞, g]`, then
`|sectorSet x_c ψ₀ ψ₁ J ∩ W| ≤ (ψ₁ - ψ₀) ∫_{(0,∞) ∩ (P ∩ J)} r dr`. -/
theorem sector_area_le {xc : ℝ × ℝ} {ψ0 ψ1 g : ℝ} (hψ0 : -π ≤ ψ0) (hψ : ψ0 ≤ ψ1) (hψ1 : ψ1 ≤ π)
    {P J : Set ℝ} (hP : MeasurableSet P) (hJ : MeasurableSet J) (hJg : J ⊆ Iic g)
    {W : Set (ℝ × ℝ)}
    (hout : ∀ ψ ∈ Ioc ψ0 ψ1, ∀ r ∈ J, 0 < r → rayPt xc (ePt ψ) r ∈ W → r ∈ P) :
    volume.real (sectorSet xc ψ0 ψ1 J ∩ W) ≤ (ψ1 - ψ0) * ∫ r in Ioi 0 ∩ (P ∩ J), r := by
  rw [← volume_real_polarSet (hP.inter hJ) hψ0 hψ hψ1,
    volume_real_sector_translate xc (sectorSet xc ψ0 ψ1 J ∩ W)]
  have hfin : volume (polarSet (P ∩ J) ψ0 ψ1) ≠ ∞ :=
    volume_ne_top_of_ed_le (ρ1 := g) fun y hy => hJg hy.2.1.2
  have hsub : (fun y => xc + y) ⁻¹' (sectorSet xc ψ0 ψ1 J ∩ W) ⊆
      polarSet (P ∩ J) ψ0 ψ1 ∪ {(0, 0)} := by
    intro y hy
    obtain ⟨⟨hJ', ha0, ha1⟩, hW⟩ := hy
    change ed (xc + y) xc ∈ J at hJ'
    change ψ0 < argPt (xc + y - xc) at ha0
    change argPt (xc + y - xc) ≤ ψ1 at ha1
    rw [ed_add_left] at hJ'
    rw [add_sub_cancel_left] at ha0 ha1
    by_cases hy0 : y = (0, 0)
    · exact Or.inr hy0
    · left
      have hpos : 0 < ed y (0, 0) := by
        rcases (ed_nonneg y (0, 0)).lt_or_eq with h | h
        · exact h
        · exfalso; apply hy0
          rw [eq_smulPt_ePt y, ← h]; simp [smulPt]
      have hW' : rayPt xc (ePt (argPt y)) (ed y (0, 0)) ∈ W := by
        rw [rayPt_eq_add, ← eq_smulPt_ePt y]; exact hW
      exact ⟨hpos, ⟨hout _ ⟨ha0, ha1⟩ _ hJ' hpos hW', hJ'⟩, ha0, ha1⟩
  calc volume.real ((fun y => xc + y) ⁻¹' (sectorSet xc ψ0 ψ1 J ∩ W))
      ≤ volume.real (polarSet (P ∩ J) ψ0 ψ1 ∪ {(0, 0)}) :=
        measureReal_mono hsub (measure_union_ne_top hfin (by simp))
    _ ≤ volume.real (polarSet (P ∩ J) ψ0 ψ1) + volume.real ({(0, 0)} : Set (ℝ × ℝ)) :=
        measureReal_union_le _ _
    _ = volume.real (polarSet (P ∩ J) ψ0 ψ1) := by
        have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
          rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
          simp
        rw [show volume.real ({(0, 0)} : Set (ℝ × ℝ)) = 0 by
          rw [measureReal_def, h0, ENNReal.toReal_zero], add_zero]

/-! ### Sure and possible radial sets of a disc -/

/-- `b(ψ) = (c - x_c)·e(ψ)`. -/
def bDot (c xc : ℝ × ℝ) (ψ : ℝ) : ℝ := (c.1 - xc.1) * Real.cos ψ + (c.2 - xc.2) * Real.sin ψ

/-- `{r ≥ 0 : r² - 2br + k ≤ 0}`. -/
def quadSet (b k : ℝ) : Set ℝ := {r | 0 ≤ r ∧ r ^ 2 - 2 * b * r + k ≤ 0}

theorem measurableSet_quadSet (b k : ℝ) : MeasurableSet (quadSet b k) := by
  have e : quadSet b k = {r : ℝ | 0 ≤ r} ∩ {r | r ^ 2 - 2 * b * r + k ≤ 0} := rfl
  rw [e]
  exact (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem quadSet_subset_Ici (b k : ℝ) : quadSet b k ⊆ Ici 0 := fun _ h => h.1

/-- Sure set: `b_min ≤ b(ψ)` and `r ∈ quadSet b_min (d² - R²)` put `x_c + r e(ψ)` in `B(c, R)`. -/
theorem ray_mem_disc_of_quad {xc c : ℝ × ℝ} {R bmin r ψ : ℝ} (hR : 0 ≤ R)
    (hb : bmin ≤ bDot c xc ψ) (hr : r ∈ quadSet bmin (ed c xc ^ 2 - R ^ 2)) :
    rayPt xc (ePt ψ) r ∈ disc c R :=
  (mem_disc_ray_iff (ePt_norm ψ) hR r).2 (ray_sure hb hr.1 hr.2)

/-- Possible set: `b(ψ) ≤ b_max` and `x_c + r e(ψ) ∈ B(c, R)`, `r ≥ 0`, give `r ∈ quadSet b_max (d² - R²)`. -/
theorem quad_of_ray_mem_disc {xc c : ℝ × ℝ} {R bmax r ψ : ℝ} (hR : 0 ≤ R)
    (hb : bDot c xc ψ ≤ bmax) (hr : 0 ≤ r) (h : rayPt xc (ePt ψ) r ∈ disc c R) :
    r ∈ quadSet bmax (ed c xc ^ 2 - R ^ 2) :=
  ⟨hr, ray_possible hb hr ((mem_disc_ray_iff (ePt_norm ψ) hR r).1 h)⟩

/-- The interval form `[max(0, r₋(b)), r₊(b)]`, `r_± = b ± √(b² - k)`. -/
theorem quadSet_eq_Icc {b k : ℝ} (hk : k ≤ b ^ 2) :
    quadSet b k = Icc (max 0 (b - Real.sqrt (b ^ 2 - k))) (b + Real.sqrt (b ^ 2 - k)) := by
  ext r
  simp only [quadSet, mem_setOf_eq, mem_Icc, max_le_iff, ray_quad_iff hk]
  tauto

theorem quadSet_eq_empty {b k : ℝ} (hk : b ^ 2 < k) : quadSet b k = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ h => ray_quad_empty hk h.2

/-- The region `D₁ ∩ … ∩ D_m \ (E₁ ∪ … ∪ E_n)`. -/
def discRegion {m n : ℕ} (cD : Fin m → ℝ × ℝ) (RD : Fin m → ℝ) (cE : Fin n → ℝ × ℝ)
    (RE : Fin n → ℝ) : Set (ℝ × ℝ) :=
  (⋂ i, disc (cD i) (RD i)) \ ⋃ j, disc (cE j) (RE j)

/-- The radial set `[0, g] ∩ ⋂ quadSet(b_i^D) \ ⋃ quadSet(b_j^E)`: with `b^D = b_min`, `b^E = b_max` it is
the sure set, and with `b^D = b_max`, `b^E = b_min` the possible set of Lemma O5. -/
def radSet {m n : ℕ} (xc : ℝ × ℝ) (g : ℝ) (cD : Fin m → ℝ × ℝ) (RD bD : Fin m → ℝ)
    (cE : Fin n → ℝ × ℝ) (RE bE : Fin n → ℝ) : Set ℝ :=
  (Icc 0 g ∩ ⋂ i, quadSet (bD i) (ed (cD i) xc ^ 2 - RD i ^ 2)) \
    ⋃ j, quadSet (bE j) (ed (cE j) xc ^ 2 - RE j ^ 2)

theorem measurableSet_radSet {m n : ℕ} (xc : ℝ × ℝ) (g : ℝ) (cD : Fin m → ℝ × ℝ)
    (RD bD : Fin m → ℝ) (cE : Fin n → ℝ × ℝ) (RE bE : Fin n → ℝ) :
    MeasurableSet (radSet xc g cD RD bD cE RE bE) :=
  (measurableSet_Icc.inter (MeasurableSet.iInter fun _ => measurableSet_quadSet _ _)).diff
    (MeasurableSet.iUnion fun _ => measurableSet_quadSet _ _)

theorem radSet_subset_Icc {m n : ℕ} (xc : ℝ × ℝ) (g : ℝ) (cD : Fin m → ℝ × ℝ)
    (RD bD : Fin m → ℝ) (cE : Fin n → ℝ × ℝ) (RE bE : Fin n → ℝ) :
    radSet xc g cD RD bD cE RE bE ⊆ Icc 0 g := fun _ h => h.1.1

/-- **Lemma O5, lower bound for disc regions**:
`(ψ₁ - ψ₀) ∫_{sure set} r dr ≤ |sector ∩ D₁ ∩ … ∩ D_m \ (E₁ ∪ … ∪ E_n)|`. -/
theorem sector_area_discs_ge {m n : ℕ} {xc : ℝ × ℝ} {ψ0 ψ1 g : ℝ} (hψ0 : -π ≤ ψ0) (hψ : ψ0 ≤ ψ1)
    (hψ1 : ψ1 ≤ π) (cD : Fin m → ℝ × ℝ) (RD bD : Fin m → ℝ) (cE : Fin n → ℝ × ℝ)
    (RE bE : Fin n → ℝ) (hRD : ∀ i, 0 ≤ RD i) (hRE : ∀ j, 0 ≤ RE j)
    (hbD : ∀ i, ∀ ψ ∈ Ioc ψ0 ψ1, bD i ≤ bDot (cD i) xc ψ)
    (hbE : ∀ j, ∀ ψ ∈ Ioc ψ0 ψ1, bDot (cE j) xc ψ ≤ bE j) :
    (ψ1 - ψ0) * ∫ r in Ioi 0 ∩ radSet xc g cD RD bD cE RE bE, r ≤
      volume.real (sectorSet xc ψ0 ψ1 (Icc 0 g) ∩ discRegion cD RD cE RE) := by
  refine sector_area_ge hψ0 hψ hψ1 (measurableSet_radSet _ _ _ _ _ _ _ _)
    (radSet_subset_Icc _ _ _ _ _ _ _ _) (fun _ h => h.2) fun ψ hψ' r hr _ => ?_
  refine ⟨mem_iInter.2 fun i => ray_mem_disc_of_quad (hRD i) (hbD i ψ hψ') (mem_iInter.1 hr.1.2 i),
    fun hE => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hE
  exact hr.2 (mem_iUnion.2 ⟨j, quad_of_ray_mem_disc (hRE j) (hbE j ψ hψ') hr.1.1.1 hj⟩)

/-- **Lemma O5, upper bound for disc regions** (sure and possible sets exchanged):
`|sector ∩ D₁ ∩ … ∩ D_m \ (E₁ ∪ … ∪ E_n)| ≤ (ψ₁ - ψ₀) ∫_{possible set} r dr`. -/
theorem sector_area_discs_le {m n : ℕ} {xc : ℝ × ℝ} {ψ0 ψ1 g : ℝ} (hψ0 : -π ≤ ψ0) (hψ : ψ0 ≤ ψ1)
    (hψ1 : ψ1 ≤ π) (cD : Fin m → ℝ × ℝ) (RD bD : Fin m → ℝ) (cE : Fin n → ℝ × ℝ)
    (RE bE : Fin n → ℝ) (hRD : ∀ i, 0 ≤ RD i) (hRE : ∀ j, 0 ≤ RE j)
    (hbD : ∀ i, ∀ ψ ∈ Ioc ψ0 ψ1, bDot (cD i) xc ψ ≤ bD i)
    (hbE : ∀ j, ∀ ψ ∈ Ioc ψ0 ψ1, bE j ≤ bDot (cE j) xc ψ) :
    volume.real (sectorSet xc ψ0 ψ1 (Icc 0 g) ∩ discRegion cD RD cE RE) ≤
      (ψ1 - ψ0) * ∫ r in Ioi 0 ∩ (radSet xc g cD RD bD cE RE bE ∩ Icc 0 g), r := by
  refine sector_area_le hψ0 hψ hψ1 (measurableSet_radSet _ _ _ _ _ _ _ _) measurableSet_Icc
    (fun _ h => h.2) fun ψ hψ' r hr hr0 hW => ?_
  refine ⟨⟨hr, mem_iInter.2 fun i =>
    quad_of_ray_mem_disc (hRD i) (hbD i ψ hψ') hr.1 (mem_iInter.1 hW.1 i)⟩, fun hE => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hE
  exact hW.2 (mem_iUnion.2 ⟨j, ray_mem_disc_of_quad (hRE j) (hbE j ψ hψ') hj⟩)

/-! ### `ν ≤ σ` -/

/-- **`ν ≤ σ`** (proof note Section 4.8): with `X_s ⊆ X`, `B_j^in ⊆ B_j ⊆ B_j^out` and
`O ⊆ B(o, r₃^hi)`, the three shared areas of the inner discs are at most those of the true discs. -/
theorem nu_le_sigma {Xs X B2in B2 B2out B3in B3 B3out O Ohi : Set (ℝ × ℝ)} (hX : Xs ⊆ X)
    (h2 : B2in ⊆ B2) (h2' : B2 ⊆ B2out) (h3 : B3in ⊆ B3) (h3' : B3 ⊆ B3out) (hO : O ⊆ Ohi)
    (hfin : volume X ≠ ∞) :
    volume.real ((Xs ∩ B2in ∩ B3in) \ Ohi) ≤ volume.real ((X ∩ B2 ∩ B3) \ O) ∧
      volume.real ((Xs ∩ B2in) \ (B3out ∪ Ohi)) ≤ volume.real ((X ∩ B2) \ (B3 ∪ O)) ∧
      volume.real ((Xs ∩ B3in) \ (B2out ∪ Ohi)) ≤ volume.real ((X ∩ B3) \ (B2 ∪ O)) := by
  refine ⟨measureReal_mono ?_ (ne_top_of_le_ne_top hfin (measure_mono fun x hx => hx.1.1.1)),
    measureReal_mono ?_ (ne_top_of_le_ne_top hfin (measure_mono fun x hx => hx.1.1)),
    measureReal_mono ?_ (ne_top_of_le_ne_top hfin (measure_mono fun x hx => hx.1.1))⟩
  · exact fun x hx => ⟨⟨⟨hX hx.1.1.1, h2 hx.1.1.2⟩, h3 hx.1.2⟩, fun h => hx.2 (hO h)⟩
  · exact fun x hx => ⟨⟨hX hx.1.1, h2 hx.1.2⟩, fun h => hx.2 (h.elim (fun h => Or.inl (h3' h))
      fun h => Or.inr (hO h))⟩
  · exact fun x hx => ⟨⟨hX hx.1.1, h3 hx.1.2⟩, fun h => hx.2 (h.elim (fun h => Or.inl (h2' h))
      fun h => Or.inr (hO h))⟩

end

end TSPConstantL2.Overlap
