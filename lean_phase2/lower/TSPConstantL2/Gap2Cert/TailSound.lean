/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FarTabSound
import TSPCheckL2.Gap2.Tail

/-!
# Soundness of the tail `τ` (`tailTau` of `TSPCheckL2/Gap2/Tail.lean`)

**`tailTau_sound`**: if the flag of `tailTau L B u_max` holds, then every configuration `(r₃, s, φ)`
of the box has `τ_U ≤ τ` at `U = u_max` (`tailQ`, the hypothesis `τ_U ≤ tau` of `TabC.Valid`).
The steps cover `r₃ + u_max < |x| ≤ r₃ + u_R`; beyond `u_R` the far points lie in `R₂`
(`baseOut_bounded`). On `|x| ≥ r₃ + u` the integrand is at most `qUp(A⁻, k⁻)` (`tailQAt_sound`):
Lemma A for `A⁻ = A(r₃^{lo}, u)`, and the sure counts from `mem_gdisk_tail`.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC Box aLo areaLo qUp gPt rhoPt koSure tailCov tailUR tailG tailK
  tailQAt tailFac tailAdd tailLen tailUb tailNext tailLoop tailTau remTol)
open TSPCheck.Elem (withFlag zHi cUp piHi chk)
open BHHBounds (Pt euclidDist)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `p ∈ X` on the whole circle `|x| ≥ r₃ + u` from the value at `(r₃^{hi}, u)`, for `|p| = r₃ - d`,
`d ≥ d^{lo}`: `g - ρ - (r₃ - d)` decreases in `r₃` and increases in `|x|` and `d`. -/
theorem mem_gdisk_tail {κ c t : ℝ} (hK : KapOk κ) {r3 r3hi u d dlo : ℝ} {x p : Pt}
    (hr : r3 ≤ r3hi) (hd : dlo ≤ d) (hp : nrm p = r3 - d) (hx : r3 + u ≤ nrm x)
    (h : 0 ≤ Overlap.gR κ c t r3hi (r3hi + u) - (r3hi + u) - (r3hi - dlo)) :
    p ∈ gdisk κ c t r3 x := by
  have hκ := hK.pos
  apply mem_gdisk_of_norm_add_le
  unfold wR
  unfold Overlap.gR at h
  rw [hp]
  have e : (nrm x - c - t) / κ =
      (r3hi + u - c - t) / κ + (nrm x - r3 - u) / κ - (r3hi - r3) / κ := by ring
  have h1 : nrm x - r3 - u ≤ (nrm x - r3 - u) / κ := by
    rw [le_div_iff₀ hκ]; nlinarith [hK.lt1]
  have h2 : (r3hi - r3) / κ ≤ 2 * (r3hi - r3) := by
    rw [div_le_iff₀ hκ]; nlinarith [hK.half]
  linarith

variable {L : LevelC α} {B : Box α} {κ c t r3 s φ : ℝ}

/-- **The constant of a tail step.** -/
theorem tailQAt_sound (hL : LevelValid L κ c t) (hK : KapOk κ) (hB : InBox B r3 s) {u : α}
    (hu : 0 ≤ val u) (h : (tailQAt L B u).2 = true) {x : Pt} (hx : r3 + val u ≤ nrm x) :
    Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤ val (tailQAt L B u).1 := by
  have hκ := hK.pos
  have hA : Aform κ c t (val B.r3lo) (val u) ≤ Ax κ c t (pt3 r3) x := by
    rw [Ax_cfg κ c t r3 hB.r3pos.le]
    exact Aform_box hκ hK.lt1.le hK.lemA hK.lt2 hB.r3loPos hB.mr3.1 hu (by linarith)
  have hg := (gPt_encl hL u B.r3hi).sub (rhoPt_encl u B.r3hi)
  have hn3 : nrm (pt3 r3) = r3 := nrm_pt3' hB.r3pos.le
  have ho : (tailG L B u).certNonneg = true → ((0, 0) : Pt) ∈ gdisk κ c t (nrm (pt3 r3)) x := by
    intro hc; rw [hn3]; exact origin_mem_of_koSure hL hK (u := u) hc hB.mr3.2 hx
  have h2 : ((tailG L B u).sub ((Ival.point B.r3hi).sub (Ival.point B.slo))).certNonneg = true →
      pt2 r3 s φ ∈ gdisk κ c t (nrm (pt3 r3)) x := by
    intro hc
    have := Encl.nonneg_of_certNonneg (hg.sub ((Encl.point B.r3hi).sub (Encl.point B.slo))) hc
    rw [hn3]
    exact mem_gdisk_tail hK hB.mr3.2 hB.ms.1 (nrm_pt2' hB.r2pos.le) hx this
  have h3 : ((tailG L B u).sub (Ival.point B.r3hi)).certNonneg = true →
      pt3 r3 ∈ gdisk κ c t (nrm (pt3 r3)) x := by
    intro hc
    have := Encl.nonneg_of_certNonneg (hg.sub (Encl.point B.r3hi)) hc
    rw [hn3]
    exact mem_gdisk_tail hK hB.mr3.2 (le_refl 0) (by rw [hn3]; ring) hx (by linarith)
  have hk : tailK L B u ≤ k0x κ c t (pt2 r3 s φ) (pt3 r3) x :=
    k0x_ge κ c t _ _ x _ _ _ ho h2 h3
  have hH : Hi (tailQAt L B u) (Qf (tailK L B u) (Ax κ c t (pt3 r3) x)) :=
    hi_withFlag_of _ fun ha => qUp_sound (areaLo_nonneg ha).2 _
      (areaLo_spec (Ax_nonneg _ _ _ _ _) ((aLo_sound hL u B.r3lo).mono hA) ha).2.2
  exact (Qx_le hk le_rfl).trans (hH h).2

theorem tailQAt_nonneg {u : α} (h : (tailQAt L B u).2 = true) : 0 ≤ val (tailQAt L B u).1 := by
  have hH : Hi (tailQAt L B u) (Qf (tailK L B u) (val (areaLo (aLo L u B.r3lo)).1)) :=
    hi_withFlag_of _ fun ha => qUp_sound (areaLo_nonneg ha).2 _ le_rfl
  exact (Qf_nonneg _ _).trans (hH h).2

/-- The factor `2π (u_b - u)(r₃^{hi} + (u + u_b)/2)`. -/
theorem tailFac_sound {u ub : α} (hu : 0 ≤ val u) (hub : val u ≤ val ub) (hr : 0 ≤ val B.r3hi)
    (h : (tailFac B u ub).2 = true) :
    2 * Real.pi * (val ub - val u) * (val B.r3hi + (1 / 2) * (val u + val ub)) ≤
      val (tailFac B u ub).1 := by
  have g1 : 0 ≤ 2 * Real.pi := by positivity
  have g2 : 0 ≤ val ub - val u := by linarith
  have g4 : 0 ≤ val B.r3hi + (1 / 2) * (val u + val ub) := by linarith
  have hH : Hi (tailFac B u ub)
      (2 * Real.pi * (val ub - val u) * (val B.r3hi + (1 / 2) * (val u + val ub))) :=
    hi_mul (hi_mul (hi_mul ((hi_cUp (α := α) 2 0).mono (by norm_num)) piHi_sound
      (by norm_num) Real.pi_pos.le) (hi_sub (hi_chk ub) (lo_chk u)) g1 g2)
      (hi_add (hi_chk B.r3hi) (hi_mul hi_half (hi_add (hi_chk u) (hi_chk ub))
      (by norm_num) (by linarith))) (mul_nonneg g1 g2) g4
  exact (hH h).2

theorem tailFac_nonneg {u ub : α} (hu : 0 ≤ val u) (hub : val u ≤ val ub) (hr : 0 ≤ val B.r3hi)
    (h : (tailFac B u ub).2 = true) : 0 ≤ val (tailFac B u ub).1 :=
  le_trans (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    (tailFac_sound hu hub hr h)

theorem tailAdd_sound {tau : α} {f q : α × Bool} {x y : ℝ} (h : (tailAdd tau f q).2 = true)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ val f.1) (hy : y ≤ val q.1) :
    val tau + x * y ≤ val (tailAdd tau f q).1 := by
  unfold tailAdd at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ft⟩, ff⟩, fq⟩, fm⟩, fs⟩ := h
  have v1 := le_mulUp_of_le ff fq fm hx0 hy0 hx hy
  exact le_addUp_of_le ft fm fs le_rfl v1

/-! ## The regions of the tail -/

/-- The far points outside `R₂ ∪ R₃` with `ρ_a < |x| ≤ ρ_b`. -/
def tailSet (κ r3 s φ U ρa ρb : ℝ) : Set Pt :=
  baseOut κ (pt2 r3 s φ) (pt3 r3) U ∩ {x | ρa < nrm x ∧ nrm x ≤ ρb}

theorem measurableSet_tailSet {U ρa ρb : ℝ} : MeasurableSet (tailSet κ r3 s φ U ρa ρb) :=
  measurableSet_baseOut.inter
    ((measurableSet_lt measurable_const continuous_nrm.measurable).inter
      (measurableSet_le continuous_nrm.measurable measurable_const))

theorem intQ_tail (hκ : 0 < κ) (hκ1 : κ < 1) {U : ℝ} (hU : 0 ≤ U) (ρa ρb : ℝ) :
    IntegrableOn (fun x => Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x))
      (tailSet κ r3 s φ U ρa ρb) :=
  integrableOn_Qx_sub hκ hκ1 false false (inter_subset_left.trans (baseOut_subset_cls hU))

theorem integral_tailSet_split (hκ : 0 < κ) (hκ1 : κ < 1) {U : ℝ} (hU : 0 ≤ U) {ρa ρb ρc : ℝ}
    (hab : ρa ≤ ρb) (hbc : ρb ≤ ρc) :
    ∫ x in tailSet κ r3 s φ U ρa ρc, Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) =
      (∫ x in tailSet κ r3 s φ U ρa ρb, Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x)
        (Ax κ c t (pt3 r3) x)) +
      ∫ x in tailSet κ r3 s φ U ρb ρc, Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x)
        (Ax κ c t (pt3 r3) x) := by
  have hU' : tailSet κ r3 s φ U ρa ρc = tailSet κ r3 s φ U ρa ρb ∪ tailSet κ r3 s φ U ρb ρc := by
    ext x
    simp only [tailSet, mem_inter_iff, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt (nrm x) ρb with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, h3.trans hbc⟩
      · exact ⟨h1, lt_of_le_of_lt hab h2, h3⟩
  have hD : Disjoint (tailSet κ r3 s φ U ρa ρb) (tailSet κ r3 s φ U ρb ρc) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩
    linarith
  rw [hU']
  exact setIntegral_union hD measurableSet_tailSet (intQ_tail hκ hκ1 hU _ _)
    (intQ_tail hκ hκ1 hU _ _)

/-- One tail step `(r₃ + u, r₃ + u_b]` with the constant of `u_q ≤ u`. -/
theorem tail_step_le (hL : LevelValid L κ c t) (hK : KapOk κ) (hB : InBox B r3 s) {U : ℝ}
    (hU : 0 ≤ U) {uq u ub : α} (huq : 0 ≤ val uq) (hqu : val uq ≤ val u) (hub : val u ≤ val ub)
    (hq : (tailQAt L B uq).2 = true) (hf : (tailFac B u ub).2 = true) :
    ∫ x in tailSet κ r3 s φ U (r3 + val u) (r3 + val ub),
        Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
      val (tailFac B u ub).1 * val (tailQAt L B uq).1 := by
  have hK1 := hK.lt1
  have hr3hi : 0 ≤ val B.r3hi := by linarith [hB.mr3.2, hB.r3pos]
  have hq0 := tailQAt_nonneg hq
  have hu : 0 ≤ val u := huq.trans hqu
  have h := setIntegral_annulus_le (R := tailSet κ r3 s φ U (r3 + val u) (r3 + val ub))
    (f := fun x => Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x))
    measurableSet_tailSet (intQ_tail hK.pos hK1 hU _ _)
    (fun x _ => Qf_nonneg _ _) (show 0 ≤ r3 + val u by linarith [hB.r3pos]) (by linarith)
    (fun x hx => hx.2) hq0 (fun x hx => tailQAt_sound hL hK hB huq hq
      (show r3 + val uq ≤ nrm x by linarith [hx.2.1]))
  have hF := tailFac_sound hu hub hr3hi hf
  refine h.trans ?_
  have e : Real.pi * ((r3 + val ub) ^ 2 - (r3 + val u) ^ 2) =
      2 * Real.pi * (val ub - val u) * (r3 + (1 / 2) * (val u + val ub)) := by ring
  rw [e, mul_comm (val (tailFac B u ub).1)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hF) hq0
  have h4 : 0 ≤ 2 * Real.pi * (val ub - val u) := by
    have := Real.pi_pos; nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith [hB.mr3.2]) h4

theorem tailLoop_succ (L : LevelC α) (B : Box α) (uR : α) (n : ℕ) (u tau : α) :
    tailLoop L B uR (n + 1) u tau = if leFin uR u = true then (tau, isFin tau)
      else tailNext B uR (tailLoop L B uR n) u tau (tailUb uR u) (tailQAt L B u) := rfl

/-- **The loop of the tail.** -/
theorem tailLoop_sound (hL : LevelValid L κ c t) (hK : KapOk κ) (hB : InBox B r3 s) {U : ℝ}
    (hU : 0 ≤ U) (uR : α) : ∀ (n : ℕ) (u tau : α), 0 ≤ val u →
      (tailLoop L B uR n u tau).2 = true →
      val tau + ∫ x in tailSet κ r3 s φ U (r3 + val u) (r3 + val uR),
          Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
        val (tailLoop L B uR n u tau).1
  | 0, _, _, _, h => by simp [tailLoop] at h
  | n + 1, u, tau, hu, h => by
    have hK1 := hK.lt1
    have hr3hi : 0 ≤ val B.r3hi := by linarith [hB.mr3.2, hB.r3pos]
    rw [tailLoop_succ] at h ⊢
    split_ifs at h ⊢ with hR
    · -- `u_R ≤ u`: the region is empty
      obtain ⟨-, -, hle⟩ := leFin_sound hR
      have hem : tailSet κ r3 s φ U (r3 + val u) (r3 + val uR) = ∅ := by
        ext x
        simp only [tailSet, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, h1, h2⟩; linarith
      simp only [hem, Measure.restrict_empty, integral_zero_measure, add_zero, le_refl]
    · set ub := tailUb uR u
      set q := tailQAt L B u
      unfold tailNext at h ⊢
      simp only at h ⊢
      split_ifs at h ⊢ with hS
      · -- early stop
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨h1, hub⟩, hbR⟩, -⟩, h2⟩ := h
        have hub' := (leFin_sound hub).2.2
        have hbR' := (leFin_sound hbR).2.2
        have hsplit := integral_tailSet_split (c := c) (t := t) (r3 := r3) (s := s) (φ := φ) hK.pos hK1 hU
          (show r3 + val u ≤ r3 + val ub by linarith) (show r3 + val ub ≤ r3 + val uR by linarith)
        have f1 : (tailFac B u ub).2 = true := by
          unfold tailAdd at h1; simp only [Bool.and_eq_true] at h1; tauto
        have q1 : q.2 = true := by
          unfold tailAdd at h1; simp only [Bool.and_eq_true] at h1; tauto
        have f2 : (tailFac B ub uR).2 = true := by
          unfold tailAdd at h2; simp only [Bool.and_eq_true] at h2; tauto
        have s1 := tail_step_le (φ := φ) hL hK hB hU hu le_rfl hub' q1 f1
        have s2 := tail_step_le (φ := φ) hL hK hB hU hu hub' hbR' q1 f2
        have hq0 := tailQAt_nonneg q1
        have a1 := tailAdd_sound h1 (tailFac_nonneg hu hub' hr3hi f1) hq0 le_rfl le_rfl
        have a2 := tailAdd_sound h2 (tailFac_nonneg (hu.trans hub') hbR' hr3hi f2) hq0 le_rfl le_rfl
        rw [hsplit]
        linarith
      · -- the next steps
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨h1, hub⟩, hbR⟩, -⟩, h2⟩ := h
        have hub' := (leFin_sound hub).2.2
        have hbR' := (leFin_sound hbR).2.2
        have hsplit := integral_tailSet_split (c := c) (t := t) (r3 := r3) (s := s) (φ := φ) hK.pos hK1 hU
          (show r3 + val u ≤ r3 + val ub by linarith) (show r3 + val ub ≤ r3 + val uR by linarith)
        have f1 : (tailFac B u ub).2 = true := by
          unfold tailAdd at h1; simp only [Bool.and_eq_true] at h1; tauto
        have q1 : q.2 = true := by
          unfold tailAdd at h1; simp only [Bool.and_eq_true] at h1; tauto
        have s1 := tail_step_le (φ := φ) hL hK hB hU hu le_rfl hub' q1 f1
        have hq0 := tailQAt_nonneg q1
        have a1 := tailAdd_sound h1 (tailFac_nonneg hu hub' hr3hi f1) hq0 le_rfl le_rfl
        have ih := tailLoop_sound hL hK hB hU uR n ub _ (hu.trans hub') h2
        rw [hsplit]
        linarith

/-- **Soundness of the tail `τ`.** -/
theorem tailTau_sound (hL : LevelValid L κ c t) (hK : KapOk κ) (hB : InBox B r3 s) {umax : α}
    (h : (tailTau L B umax).2 = true) :
    tailQ κ c t (pt2 r3 s φ) (pt3 r3) (val umax) ≤ val (tailTau L B umax).1 := by
  unfold tailTau at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hcov⟩, hum⟩, hz⟩ := h
  have hU := (isNonneg_sound hum).2
  set uR := tailUR L B
  have ih := tailLoop_sound (φ := φ) hL hK hB hU uR 100000 umax _ hU hl
  have hz0 : 0 ≤ val (ofDyadicUp (α := α) 0 0) := zero_le_val_zeroUp hz
  -- the far points outside `R₂` end at `r₃ + u_R`
  have hc := Encl.nonneg_of_certNonneg ((((Encl.point uR).mul hL.2.1).add ((Encl.point B.slo).mul
    (hL.2.1.add (Encl.ofInt 2)))).sub ((Encl.point B.r3hi).mul (Encl.ofInt 2))) hcov
  have hκ := hK.pos
  have hn3 : nrm (pt3 r3) = r3 := nrm_pt3' hB.r3pos.le
  have hn2 : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hB.r2pos.le
  have hend : ∀ x ∈ baseOut κ (pt2 r3 s φ) (pt3 r3) (val umax), nrm x ≤ nrm (pt3 r3) + val uR := by
    refine baseOut_bounded hκ hK.lt1 ?_
    rw [hn3, hn2]
    -- `(u_R + s)/κ - (2 r₃ - s + u_R) ≥ 0` from the value at `(r₃^{hi}, s^{lo})`
    have hs := hB.ms.1
    have hr := hB.mr3.2
    have e : (r3 + val uR - (r3 - s)) / κ = (val uR + s) * (1 / κ) := by ring
    rw [e]
    push_cast at hc
    have hk1 : 0 ≤ 1 / κ - 1 + 2 := by linarith [hK.lt2, (show (1 : ℝ) ≤ 1 / κ by
      rw [le_div_iff₀ hκ]; linarith [hK.lt1])]
    nlinarith
  have heq : tailQ κ c t (pt2 r3 s φ) (pt3 r3) (val umax) =
      ∫ x in tailSet κ r3 s φ (val umax) (r3 + val umax) (r3 + val uR),
        Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) := by
    have hS : baseOut κ (pt2 r3 s φ) (pt3 r3) (val umax) =
        tailSet κ r3 s φ (val umax) (r3 + val umax) (r3 + val uR) := by
      ext x
      simp only [tailSet, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro hx
        have h1 : nrm (pt3 r3) + val umax < nrm x := hx.1
        have h2 := hend x hx
        rw [hn3] at h1 h2
        exact ⟨hx, h1, h2⟩
      · rintro ⟨hx, -, -⟩; exact hx
    unfold tailQ
    rw [hS]
  rw [heq]
  linarith

end Gap2

end

end TSPConstantL2
