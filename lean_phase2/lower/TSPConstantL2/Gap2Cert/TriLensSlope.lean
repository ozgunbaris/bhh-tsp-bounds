/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriLipSlope
import TSPConstantL2.Gap2Cert.FcDeriv

/-!
# G12 (iii): lens caps of the radius rows of `lipG`

`lipLG` (`TSPCheckL2/Gap2/TriGeom.lean`) caps the radius row `i` of `lipG` by the upper end of the
`rᵢ`-partial `2 rᵢ arccos γᵢⱼ` of the lens `|Dᵢ ∩ Dⱼ|` (`lensRHi`, from `LensJ.lensGradIv`) for the pairs
`j = i + 1`, `j = i + 2` whose centre distance and radii are certified positive.

* `area_step_le`: for `D₁ ⊆ D₂` and `S ⊆ T`, `|D₂ ∩ S| - |D₁ ∩ S| ≤ |D₂ ∩ T| - |D₁ ∩ T|`;
* `radius_step_lens`: when radius `i` grows, the three-disc area grows by at most the lens of disc
  `i` with disc `j` (the added annulus meets the other two discs inside `Dⱼ`);
* `lens_rad_step`: the mean value theorem for `ρ ↦ Λ(ρ, rⱼ, d)` off the three tangency values;
* `lensRHi_le`: `0 ≤ u` and `ΔA / t ≤ u` for `lensRHi B i j = some u`;
* **`lipLG_slopes`**: `TriSlopes B (lipLG B)`.
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 lipG lipLG lensRHi nxt prv pairB)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Areas -/

/-- For `D₁ ⊆ D₂` and `S ⊆ T`: `|D₂ ∩ S| - |D₁ ∩ S| ≤ |D₂ ∩ T| - |D₁ ∩ T|`. -/
theorem area_step_le {D1 D2 S T : Set Pt} (h12 : D1 ⊆ D2) (hD1 : MeasurableSet D1)
    (hST : S ⊆ T) (hfin : volume D2 ≠ ⊤) :
    area (D2 ∩ S) - area (D1 ∩ S) ≤ area (D2 ∩ T) - area (D1 ∩ T) := by
  have fin : ∀ U : Set Pt, U ⊆ D2 → volume U ≠ ⊤ := fun U h =>
    ne_top_of_le_ne_top hfin (measure_mono h)
  have e1 := measure_inter_add_sdiff (μ := volume) (D2 ∩ S) hD1
  have e2 := measure_inter_add_sdiff (μ := volume) (D2 ∩ T) hD1
  have s1 : ∀ U : Set Pt, D2 ∩ U ∩ D1 = D1 ∩ U := fun U => by
    ext z
    constructor
    · rintro ⟨⟨-, hU⟩, h1⟩; exact ⟨h1, hU⟩
    · rintro ⟨h1, hU⟩; exact ⟨⟨h12 h1, hU⟩, h1⟩
  rw [s1] at e1 e2
  have m : volume ((D2 ∩ S) \ D1) ≤ volume ((D2 ∩ T) \ D1) :=
    measure_mono (sdiff_subset_sdiff_left (inter_subset_inter_right _ hST))
  have f1 := fin (D1 ∩ S) (inter_subset_left.trans h12)
  have f2 := fin ((D2 ∩ S) \ D1) (sdiff_subset.trans inter_subset_left)
  have f3 := fin (D1 ∩ T) (inter_subset_left.trans h12)
  have f4 := fin ((D2 ∩ T) \ D1) (sdiff_subset.trans inter_subset_left)
  have r1 : area (D2 ∩ S) = area (D1 ∩ S) + (volume ((D2 ∩ S) \ D1)).toReal := by
    unfold area; rw [← e1, ENNReal.toReal_add f1 f2]
  have r2 : area (D2 ∩ T) = area (D1 ∩ T) + (volume ((D2 ∩ T) \ D1)).toReal := by
    unfold area; rw [← e2, ENNReal.toReal_add f3 f4]
  have := ENNReal.toReal_mono f4 m
  linarith

theorem nxt_eq_add_one (i : Fin 3) : nxt i = i + 1 := by fin_cases i <;> rfl

theorem prv_eq_add_two (i : Fin 3) : prv i = i + 2 := by fin_cases i <;> rfl

/-- Moving the radius `i` by `t`: the area is `|D(cᵢ, rᵢ + t) ∩ R|` with `R ⊆ Dⱼ` for `j = i + 1, i + 2`. -/
theorem triArea_radius_split (x : V9 ℝ) (i : Fin 3) {j : Fin 3} (hj : j = nxt i ∨ j = prv i) :
    ∃ R : Set Pt, R ⊆ cdisk (csOf x j) (x.rr j) ∧
      ∀ t, triArea (addE x i 2 t) = area (cdisk (csOf x i) (x.rr i + t) ∩ R) := by
  refine ⟨cdisk (csOf x (i + 1)) (x.rr (i + 1)) ∩ cdisk (csOf x (i + 2)) (x.rr (i + 2)), ?_,
    fun t => ?_⟩
  · rcases hj with rfl | rfl
    · rw [nxt_eq_add_one]; exact inter_subset_left
    · rw [prv_eq_add_two]; exact inter_subset_right
  · rw [triArea_split (addE x i 2 t) i]
    have h1 := addE_other x 2 t (i := i) (j := i + 1) (by fin_cases i <;> decide)
    have h2 := addE_other x 2 t (i := i) (j := i + 2) (by fin_cases i <;> decide)
    obtain ⟨hp, hr⟩ := addE_radius x i t
    rw [h1.1, h1.2, h2.1, h2.2, hp, hr]

/-- **The radius step against the lens**: with `Λ(ρ) = lens ρ rⱼ |cᵢ - cⱼ|`, `ΔA ≤ Λ(rᵢ + t) - Λ(rᵢ)`
for `t ≥ 0` and `ΔA ≥ Λ(rᵢ + t) - Λ(rᵢ)` for `t ≤ 0`. -/
theorem radius_step_lens (x : V9 ℝ) (i : Fin 3) {j : Fin 3} (hj : j = nxt i ∨ j = prv i) (t : ℝ) :
    (0 ≤ t → triArea (addE x i 2 t) - triArea x ≤
      lens (x.rr i + t) (x.rr j) (cdist x i j) - lens (x.rr i) (x.rr j) (cdist x i j)) ∧
    (t ≤ 0 → lens (x.rr i + t) (x.rr j) (cdist x i j) - lens (x.rr i) (x.rr j) (cdist x i j) ≤
      triArea (addE x i 2 t) - triArea x) := by
  obtain ⟨R, hRj, hA⟩ := triArea_radius_split x i hj
  have h0 := hA 0
  rw [addE_zero, add_zero] at h0
  rw [hA t, h0]
  have hL : ∀ ρ, area (cdisk (csOf x i) ρ ∩ cdisk (csOf x j) (x.rr j)) =
      lens ρ (x.rr j) (cdist x i j) := fun ρ => by
    rw [area_cdisk_inter, euclid_csOf]
  constructor
  · intro ht
    have := area_step_le (D1 := cdisk (csOf x i) (x.rr i)) (D2 := cdisk (csOf x i) (x.rr i + t))
      (S := R) (T := cdisk (csOf x j) (x.rr j))
      (cdisk_subset_cdisk (by rw [BHHBounds.euclidDist_self]; linarith))
      (measurableSet_cdisk' _ _) hRj (volume_cdisk_ne_top _ _)
    rwa [hL, hL] at this
  · intro ht
    have := area_step_le (D1 := cdisk (csOf x i) (x.rr i + t)) (D2 := cdisk (csOf x i) (x.rr i))
      (S := R) (T := cdisk (csOf x j) (x.rr j))
      (cdisk_subset_cdisk (by rw [BHHBounds.euclidDist_self]; linarith))
      (measurableSet_cdisk' _ _) hRj (volume_cdisk_ne_top _ _)
    rw [hL, hL] at this
    linarith

/-! ## The lens in the first radius -/

/-- **Mean value theorem for `ρ ↦ Λ(ρ, b, d)`** with the `ρ`-partial `2 ρ arccos(lensCos ρ b d)` bounded
above by `U` on `[lo, hi]`. -/
theorem lens_rad_step {b d lo hi U : ℝ} (hb : 0 < b) (hd : 0 < d) (hlo : 0 < lo)
    (hU : ∀ ρ ∈ Icc lo hi, 2 * ρ * Real.arccos (lensCos ρ b d) ≤ U) {x1 x2 : ℝ}
    (h1 : x1 ∈ Icc lo hi) (h2 : x2 ∈ Icc lo hi) (h12 : x1 ≤ x2) :
    lens x2 b d - lens x1 b d ≤ U * (x2 - x1) := by
  have hc : ContinuousOn (fun ρ => lens ρ b d) (Icc lo hi) :=
    continuousOn_lens_comp continuousOn_id continuousOn_const continuousOn_const
      fun y hy => ⟨hlo.trans_le hy.1, hb, hd⟩
  have hD : ∀ ρ ∈ Ioo lo hi, ρ ∉ ({d - b, d + b, b - d} : Finset ℝ) →
      HasDerivAt (fun ρ => lens ρ b d) (2 * ρ * Real.arccos (lensCos ρ b d)) ρ := by
    intro ρ hρ hρS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρS
    obtain ⟨n1, n2, n3⟩ := hρS
    have h := hasDerivAt_lens_clamp (hasDerivAt_id ρ) (hasDerivAt_const ρ b) (hasDerivAt_const ρ d)
      (hlo.trans hρ.1) hb hd (by intro e; apply n1; simp only [id] at e; linarith)
      (by intro e; apply n2; simp only [id] at e; linarith)
      (by intro e; apply n3; simp only [id] at e; linarith)
    convert h using 1
    · rfl
    · unfold lensDC; simp
  have hB0 : ∀ ρ ∈ Icc lo hi, 2 * ρ * Real.arccos (lensCos ρ b d) ∈ Icc 0 U := fun ρ hρ =>
    ⟨mul_nonneg (by linarith [hρ.1]) (Real.arccos_nonneg _), hU ρ hρ⟩
  exact (slope_bounds_off _ hc hD hB0 h1 h2 h12).2

/-! ## `lensRHi` -/

/-- **The lens cap**: if `lensRHi B i j = some u` (`j = i + 1` or `i + 2`), then `0 ≤ u` and, for
every `x` and `x + t eᵢᵣ` in the box with `t ≠ 0`, `ΔA / t ≤ u`. -/
theorem lensRHi_le {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (hj : j = nxt i ∨ j = prv i) {u : α} (hu : lensRHi B i j = some u) {t : ℝ}
    (hy : InBox B (addE x i 2 t)) :
    0 ≤ val u ∧ (t ≠ 0 → (triArea (addE x i 2 t) - triArea x) / t ≤ val u) := by
  unfold lensRHi at hu
  simp only at hu
  split_ifs at hu with h1 h2
  cases hu
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨dok, riok⟩, rjok⟩, pd⟩, pri⟩, prj⟩ := h1
  have hD := (pairB_sound hx i j).2.2
  have hR : Encl (B.ent i 2) (x.ent i 2) := hx i 2
  have hS : Encl (B.ent j 2) (x.ent j 2) := hx j 2
  have hR' : Encl (B.ent i 2) ((addE x i 2 t).ent i 2) := hy i 2
  rw [ent_addE, if_pos ⟨rfl, rfl⟩] at hR'
  have riok' : (B.ent i 2).ok = true := riok
  have rjok' : (B.ent j 2).ok = true := rjok
  have pri' : isPos (B.ent i 2).lo = true := pri
  have prj' : isPos (B.ent j 2).lo = true := prj
  have hd0 : 0 < cdist x i j := (isPos_sound pd).2.trans_le (hD.lo_le dok)
  have hb0 : 0 < x.ent j 2 := (isPos_sound prj').2.trans_le (hS.lo_le rjok')
  have hlo := (isPos_sound pri').2
  have hG : ∀ ρ ∈ Icc (val (B.ent i 2).lo) (val (B.ent i 2).hi),
      Encl (TSPCheckL2.Gap2.LensJ.lensGradIv (pairB B i j).d.lo (pairB B i j).d.hi (B.ent i 2).lo
        (B.ent i 2).hi (B.ent j 2).lo (B.ent j 2).hi).2.1
        (2 * ρ * Real.arccos (lensCos ρ (x.ent j 2) (cdist x i j))) := fun ρ hρ =>
    (Lens.lensGradIv_sound (hR.fin_lo riok') (hR.fin_hi riok') (hS.fin_lo rjok')
      (hS.fin_hi rjok') (hD.fin_hi dok) (fun _ => hD.lo_le dok) (hD.le_hi dok) hρ
      ⟨hS.lo_le rjok', hS.le_hi rjok'⟩ (hlo.trans_le hρ.1) hb0 hd0).2.1
  have hU : ∀ ρ ∈ Icc (val (B.ent i 2).lo) (val (B.ent i 2).hi),
      2 * ρ * Real.arccos (lensCos ρ (x.ent j 2) (cdist x i j)) ≤ val _ := fun ρ hρ =>
    (hG ρ hρ).le_hi h2
  have m0 : x.ent i 2 ∈ Icc (val (B.ent i 2).lo) (val (B.ent i 2).hi) :=
    ⟨hR.lo_le riok', hR.le_hi riok'⟩
  have m1 : x.ent i 2 + t ∈ Icc (val (B.ent i 2).lo) (val (B.ent i 2).hi) :=
    ⟨hR'.lo_le riok', hR'.le_hi riok'⟩
  refine ⟨(mul_nonneg (by linarith [m0.1]) (Real.arccos_nonneg _)).trans (hU _ m0), fun ht0 => ?_⟩
  obtain ⟨s1, s2⟩ := radius_step_lens x i hj t
  rcases lt_or_gt_of_ne ht0 with hn | hp
  · have k := lens_rad_step hb0 hd0 hlo hU m1 m0 (by linarith)
    have k2 := s2 hn.le
    rw [div_le_iff_of_neg hn]
    simp only [V9.rr] at k2 ⊢
    linarith
  · have k := lens_rad_step hb0 hd0 hlo hU m0 m1 (by linarith)
    have k2 := s1 hp.le
    rw [div_le_iff₀ hp]
    simp only [V9.rr] at k2 ⊢
    linarith

/-! ## `lipLG` -/

/-- The cap of `lipLG`: `u` if `u ≤ h`, else `h` (`h` when there is no `u`). -/
def capO (h : α) (o : Option α) : α :=
  match o with
  | some u => if le u h then u else h
  | none => h

theorem le_capO {θ : ℝ} {h : α} {o : Option α} (hh : θ ≤ val h)
    (ho : ∀ u, o = some u → θ ≤ val u) : θ ≤ val (capO h o) := by
  unfold capO
  rcases o with _ | u
  · exact hh
  · dsimp only
    split_ifs
    · exact ho u rfl
    · exact hh

theorem lipLG_ent (B : V9 (Ival α)) (i c : Fin 3) :
    (lipLG B).ent i c =
      if c.val = 2 && ((lipG B).ent i c).ok then
        Ival.mkChk zeroDn (capO (capO ((lipG B).ent i c).hi (lensRHi B i (nxt i)))
          (lensRHi B i (prv i))) true
      else (lipG B).ent i c := by
  unfold lipLG
  rw [ent_ofFn9]
  rfl

/-- The radius row of `lipG`, when valid, has a positive radius end and an upper end at least `2π rᵢ`. -/
theorem lipG_rad_hi (B : V9 (Ival α)) (i : Fin 3) (hl : ((lipG B).ent i 2).ok = true) :
    (B.rr i).ok = true ∧ isPos (B.rr i).hi = true ∧
      2 * Real.pi * val (B.rr i).hi ≤ val ((lipG B).ent i 2).hi := by
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [lipG_ent, if_pos h2] at hl ⊢
  simp only [Ival.mkChk, Bool.and_eq_true] at hl ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hro, hpos⟩, f2⟩, fL⟩, hpi⟩, fR⟩, -⟩, -⟩ := hl
  have hp := (isPos_sound hpos).2
  obtain ⟨fpi, lpi⟩ := Elem.piHi_sound hpi
  have hL : 2 * val (B.rr i).hi ≤ val (mulUp (ofIntUp 2 : α) (B.rr i).hi) :=
    le_mulUp_of_le f2 (isPos_sound hpos).1 fL (by norm_num) hp.le
      (by exact_mod_cast le_val_ofIntUp 2 f2) le_rfl
  have := le_mulUp_of_le fpi fL fR Real.pi_pos.le (by linarith) lpi hL
  refine ⟨hro, hpos, ?_⟩
  have e2 : 2 * Real.pi * val (B.rr i).hi = Real.pi * (2 * val (B.rr i).hi) := by ring
  linarith

/-- **`lipLG` gives slopes.** -/
theorem lipLG_slopes (B : V9 (Ival α)) : TriSlopes B (lipLG B) := by
  intro x hx i c t hy
  rw [lipLG_ent]
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc2, hl⟩ := hc
    have hc2' : c = 2 := Fin.ext hc2
    subst hc2'
    obtain ⟨hro, hpos, hhi⟩ := lipG_rad_hi B i hl
    have hp := (isPos_sound hpos).2
    have hR1 : x.rr i ≤ val (B.rr i).hi := (hx i 2).le_hi hro
    have hR2 : x.rr i + t ≤ val (B.rr i).hi := by
      have := (hy i 2).le_hi hro
      rwa [ent_addE, if_pos ⟨rfl, rfl⟩] at this
    obtain ⟨θ', h0', -, he'⟩ := slope_radius x i hR1 hR2 hp.le
    obtain ⟨θ0, hθ0, he0⟩ := lipG_slopes B x hx i 2 t hy
    have hcap : ∀ {j : Fin 3}, (j = nxt i ∨ j = prv i) → ∀ u, lensRHi B i j = some u →
        (if t = 0 then 0 else (triArea (addE x i 2 t) - triArea x) / t) ≤ val u :=
      fun hj u hu => by
        obtain ⟨u0, u1⟩ := lensRHi_le hx hj hu hy
        split_ifs with h0
        · exact u0
        · exact u1 h0
    refine ⟨if t = 0 then 0 else (triArea (addE x i 2 t) - triArea x) / t,
      Encl.mkChk fun _ hlo _ => ⟨?_, ?_⟩, ?_⟩
    · refine (val_zeroDn_le hlo).trans ?_
      split_ifs with h0
      · exact le_rfl
      · rw [he', mul_div_assoc, div_self h0, mul_one]; exact h0'
    · refine le_capO (le_capO ?_ (hcap (Or.inl rfl))) (hcap (Or.inr rfl))
      split_ifs with h0
      · nlinarith [Real.pi_pos]
      · rw [he0, mul_div_assoc, div_self h0, mul_one]; exact hθ0.le_hi hl
    · split_ifs with h0
      · rw [h0, addE_zero]; ring
      · field_simp
  · exact lipG_slopes B x hx i c t hy

end T3

end Gap2

end

end TSPConstantL2
