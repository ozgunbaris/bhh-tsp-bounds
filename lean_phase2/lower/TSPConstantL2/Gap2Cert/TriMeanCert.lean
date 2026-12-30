/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriGradCert

/-!
# G12 (iii): the mean-value enclosure of the three-disc area over a certified box

* `seg m x t`: the segment between two configurations;
* `continuousOn_triArea_seg`: on a certified box the area is the radial integral about the fixed
  point of the certificate, so it is continuous along segments in the box;
* **`valMV_sound`**: `valMV B` encloses the area of every configuration of the box (mean value theorem
  with the gradient of `gradCert0_sound` and the value of `valCert_sound` at the midpoint).
-/

open Set Filter Topology MeasureTheory

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 rotQ ArrData arrCert gradCert0 valCert valMV midsIn mvSumC midBox midOf
  pt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Segments -/

/-- `m + t (x - m)`. -/
def seg (m x : V9 ℝ) (t : ℝ) : V9 ℝ := V9.ofFn fun i c => m.ent i c + t * (x.ent i c - m.ent i c)

theorem seg_ent (m x : V9 ℝ) (t : ℝ) (i c : Fin 3) :
    (seg m x t).ent i c = m.ent i c + t * (x.ent i c - m.ent i c) := by
  unfold seg; rw [ent_ofFn]

theorem seg_zero (m x : V9 ℝ) : seg m x 0 = m := by
  unfold seg V9.ofFn; cases m; simp [V9.ent]

theorem seg_one (m x : V9 ℝ) : seg m x 1 = x := by
  unfold seg V9.ofFn; cases m; cases x; simp [V9.ent]

theorem inBox_seg {B : V9 (Ival α)} {m x : V9 ℝ} (hm : InBox B m) (hx : InBox B x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : InBox B (seg m x t) := by
  intro i c hok
  obtain ⟨f1, f2, l1, h1⟩ := hm i c hok
  obtain ⟨-, -, l2, h2⟩ := hx i c hok
  rw [seg_ent]
  refine ⟨f1, f2, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

theorem rotR1_ent (y : V9 ℝ) (i c : Fin 3) :
    (rotR1 y).ent i c = if c = 0 then -y.ent i 1 else if c = 1 then y.ent i 0 else y.ent i 2 := by
  fin_cases i <;> fin_cases c <;> rfl

theorem continuous_rotRQ_ent {Y : ℝ → V9 ℝ} (hY : ∀ i c, Continuous fun t => (Y t).ent i c) :
    ∀ q i c, Continuous fun t => (rotRQ q (Y t)).ent i c
  | 0 => hY
  | q + 1 => fun i c => by
    have ih := continuous_rotRQ_ent hY q
    show Continuous fun t => (rotR1 (rotRQ q (Y t))).ent i c
    simp only [rotR1_ent]
    split_ifs
    · exact (ih i 1).neg
    · exact ih i 0
    · exact ih i 2

/-! ## Continuity along a segment -/

/-- The radial integrand about `z` of the turned configuration. -/
def radInt (q : ℕ) (zx zy : ℝ) (Y : V9 ℝ) (φ : ℝ) : ℝ :=
  min (min (radR (zx - (rotRQ q Y).ent 0 0, zy - (rotRQ q Y).ent 0 1) ((rotRQ q Y).ent 0 2) φ)
      (radR (zx - (rotRQ q Y).ent 1 0, zy - (rotRQ q Y).ent 1 1) ((rotRQ q Y).ent 1 2) φ))
    (radR (zx - (rotRQ q Y).ent 2 0, zy - (rotRQ q Y).ent 2 1) ((rotRQ q Y).ent 2 2) φ) ^ 2 / 2

theorem triArea_eq_radInt {B : V9 (Ival α)} {D : ArrData α} (hD : arrCert B = some D) {y : V9 ℝ}
    (hy : InBox B y) :
    triArea y = ∫ φ in Ioo (-Real.pi) Real.pi, radInt D.q (val D.zx) (val D.zy) y φ := by
  obtain ⟨hpos, hin, -⟩ := arrCert_sound hD hy
  rw [← triArea_rotRQ y D.q]
  unfold triArea radInt
  generalize rotRQ D.q y = Y at hpos hin ⊢
  have e := area_inter3_eq_integral (z := (val D.zx, val D.zy)) (c1 := csOf Y 0) (c2 := csOf Y 1)
    (c3 := csOf Y 2) (hpos 0) (hpos 1) (hpos 2) (hin 0) (hin 1) (hin 2)
  simp only [csOf, V9.cx, V9.cy, V9.rr] at e
  exact e

theorem continuousOn_triArea_seg {B : V9 (Ival α)} {D : ArrData α} (hD : arrCert B = some D)
    {m x : V9 ℝ} (hm : InBox B m) (hx : InBox B x) :
    ContinuousOn (fun t => triArea (seg m x t)) (Icc 0 1) := by
  have hY : ∀ i c, Continuous fun t => (seg m x t).ent i c := by
    intro i c; simp only [seg_ent]; fun_prop
  have hR := continuous_rotRQ_ent hY D.q
  have hcont : Continuous (fun p : ℝ × ℝ => radInt D.q (val D.zx) (val D.zy) (seg m x p.1) p.2) := by
    have h := fun i c => (hR i c).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    unfold radInt radR rayP rayS
    fun_prop
  have hF : Continuous fun t => ∫ φ in Icc (-Real.pi) Real.pi,
      radInt D.q (val D.zx) (val D.zy) (seg m x t) φ :=
    continuous_parametric_integral_of_continuous (f := fun t φ =>
      radInt D.q (val D.zx) (val D.zy) (seg m x t) φ) hcont isCompact_Icc
  refine hF.continuousOn.congr fun t ht => ?_
  show triArea (seg m x t) = ∫ φ in Icc (-Real.pi) Real.pi, radInt D.q (val D.zx) (val D.zy) (seg m x t) φ
  rw [triArea_eq_radInt hD (inBox_seg hm hx ht), integral_Icc_eq_integral_Ioo]

/-! ## The mean-value enclosure -/

theorem ent_midBox (B : V9 (Ival α)) (i c : Fin 3) :
    (midBox B).ent i c = pt (midOf (B.ent i c)) := by
  fin_cases i <;> fin_cases c <;> rfl

theorem mvSumC_encl {B G : V9 (Ival α)} {g d : V9 ℝ} (hG : ∀ i c, Encl (G.ent i c) (g.ent i c))
    (hd : ∀ i c, Encl ((B.ent i c).sub (pt (midOf (B.ent i c)))) (d.ent i c)) :
    Encl (mvSumC B G) (∑ i, ∑ c, g.ent i c * d.ent i c) := by
  unfold mvSumC
  simp only [Fin.sum_univ_three]
  have t := fun i c => (hG i c).mul (hd i c)
  exact ((((t 0 0).add (t 0 1)).add (t 0 2)).add (((t 1 0).add (t 1 1)).add (t 1 2))).add
    (((t 2 0).add (t 2 1)).add (t 2 2)) |>.congr (by ring)

/-- **Soundness of the mean-value enclosure**: `valMV B` encloses the three-disc area of every
configuration of the box. -/
theorem valMV_sound {B : V9 (Ival α)} {A : Ival α} (hA : valMV B = some A) {x : V9 ℝ}
    (hx : InBox B x) : Encl A (triArea x) := by
  unfold valMV at hA
  split_ifs at hA with hmid
  split at hA
  · rename_i V G hV hG
    simp only [Option.some.injEq] at hA
    subst hA
    unfold midsIn at hmid
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_finRange,
      forall_const, Bool.and_eq_true] at hmid
    -- the midpoint
    set m : V9 ℝ := V9.ofFn fun i c => val (midOf (B.ent i c)) with hmdef
    have hment : ∀ i c, m.ent i c = val (midOf (B.ent i c)) := fun i c => by rw [hmdef, ent_ofFn]
    have hmB : InBox B m := by
      intro i c hok
      obtain ⟨f1, -, l1⟩ := leFin_sound (hmid i c).1
      obtain ⟨-, f2, l2⟩ := leFin_sound (hmid i c).2
      rw [hment]; exact ⟨f1, f2, l1, l2⟩
    have hmM : InBox (midBox B) m := by
      intro i c; rw [ent_midBox, hment]; exact Encl.point _
    have hVm := valCert_sound hV hmM
    -- the certificate of the box
    have hD : ∃ D, arrCert B = some D := by
      unfold gradCert0 at hG
      split at hG
      · simp at hG
      · rename_i D hD; exact ⟨D, hD⟩
    obtain ⟨D, hD⟩ := hD
    -- the gradient along the segment
    have hex : ∀ t : ℝ, ∃ g : V9 ℝ, t ∈ Ioo (0 : ℝ) 1 →
        (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
        HasDerivAt (fun y => triArea (seg m x y)) (∑ i, ∑ c, g.ent i c * (x.ent i c - m.ent i c)) t := by
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · obtain ⟨g, hg, hder⟩ := gradCert0_sound hG (inBox_seg hmB hx (Ioo_subset_Icc_self ht))
        refine ⟨g, fun _ => ⟨hg, ?_⟩⟩
        have hv : ∀ i c, HasDerivAt (fun y => (seg m x y).ent i c)
            ((V9.ofFn fun i c => x.ent i c - m.ent i c).ent i c) t := by
          intro i c
          simp only [seg_ent, ent_ofFn]
          simpa using ((hasDerivAt_id t).mul_const (x.ent i c - m.ent i c)).const_add (m.ent i c)
        have hb : ∀ᶠ y in 𝓝 t, InBox B (seg m x y) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy =>
            inBox_seg hmB hx (Ioo_subset_Icc_self hy)
        have := hder rfl hb hv
        simpa only [ent_ofFn] using this
      · exact ⟨x, fun h => absurd h ht⟩
    choose gf hgf using hex
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => triArea (seg m x y))
      (fun y => ∑ i, ∑ c, (gf y).ent i c * (x.ent i c - m.ent i c)) zero_lt_one
      (continuousOn_triArea_seg hD hmB hx) fun t ht => (hgf t ht).2
    simp only [seg_zero, seg_one, sub_zero, div_one] at hslope
    have hval : triArea x = triArea m + ∑ i, ∑ c, (gf ξ).ent i c * (x.ent i c - m.ent i c) := by
      rw [hslope]; ring
    rw [hval]
    refine hVm.add (mvSumC_encl (d := V9.ofFn fun i c => x.ent i c - m.ent i c) (hgf ξ hξ).1
      fun i c => ?_) |>.congr (by simp only [ent_ofFn])
    rw [ent_ofFn, hment]
    exact (hx i c).sub (Encl.point _)
  · simp at hA

end T3

end Gap2

end

end TSPConstantL2
