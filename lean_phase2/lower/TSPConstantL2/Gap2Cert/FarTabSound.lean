/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FarPointSound
import TSPConstantL2.Gap2Cert.FarFastEq

/-!
# Soundness of the far tables (`farTab`, `binTab` of `TSPCheckL2/Gap2/FarTab.lean`)

**`binTab_far_sound`**: if the box check `boxOk` and the flag of the table of the bin
`[φ_lo, φ_hi]` hold, then for every configuration `(r₃, s, φ)` of the box with `φ` in the bin and
`0 ≤ φ ≤ π`, and every class `ab`,
`IQ_ab^in ≤ u_ab` and `l_ab ≤ K_ab^in` with `U = u_max` (the last grid point), the hypotheses
`IQp`, `Km` of `TabC.Valid` (`Subcell.lean`). The proof adds the steps of `mkSteps`
(`binStep_normal_upper`, `binStep_normal_lower`, `binStep_rem_upper`) over the radial intervals
`(r₃ + u_a, r₃ + u_b]`, which split the class set (`integral_clsStep_split`).
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (Hw AI ArcSets StepQ Acc8 LevelC Box FarPt farPoint stepQ normalStep
  StepRec angOk minLo acc0 binStep binTab mkSteps farSteps farUmax remVal remStep addFU addFL
  farSweep farSweepL boxOk sortedChk binTabs remTol qUp areaLo)
open TSPCheck.Elem (withFlag zHi zLo chk cUp cDn piHi)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Rounded additions of the bin loop -/

theorem addFU_sound {acc : α} {f : α × Bool} {r : α} (h : (addFU acc f r).2 = true) :
    f.2 = true ∧ val acc + val f.1 * val r ≤ val (addFU acc f r).1 := by
  unfold addFU at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, fa⟩, ff⟩, fr⟩, fm⟩, fs⟩ := h
  have v1 := le_mulUp f.1 r ff fr fm
  have v2 := le_addUp acc (mulUp f.1 r) fa fm fs
  exact ⟨hf, by linarith⟩

theorem addFL_sound {acc : α} {f : α × Bool} {r : α} {use : Bool} (h : (addFL acc f r use).2 = true) :
    val (addFL acc f r use).1 ≤ val acc + (if use && isNonneg r then val f.1 * val r else 0) := by
  unfold addFL at h ⊢
  split_ifs at h ⊢ with hu
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨fa, ff⟩, fr⟩, fm⟩, fs⟩ := h
    have v1 := mulDn_le f.1 r ff fr fm
    have v2 := addDn_le acc (mulDn f.1 r) fa fm fs
    linarith
  · simp

theorem Acc8_mk_u (u00 u10 u01 u11 l00 l10 l01 l11 : α) (o : Bool) (a b : Bool) :
    (⟨u00, u10, u01, u11, l00, l10, l01, l11, o⟩ : Acc8 α).u a b =
      (if a then (if b then u11 else u10) else (if b then u01 else u00)) := by
  cases a <;> cases b <;> rfl

theorem Acc8_mk_l (u00 u10 u01 u11 l00 l10 l01 l11 : α) (o : Bool) (a b : Bool) :
    (⟨u00, u10, u01, u11, l00, l10, l01, l11, o⟩ : Acc8 α).l a b =
      (if a then (if b then l11 else l10) else (if b then l01 else l00)) := by
  cases a <;> cases b <;> rfl

theorem binStep_ok {phl phh : α} {T : Acc8 α} {st : StepRec α}
    (h : (binStep phl phh T st).ok = true) : T.ok = true := by
  unfold binStep at h
  split_ifs at h <;> simp only [Bool.and_eq_true] at h <;> tauto

theorem foldl_binStep_ok {phl phh : α} : ∀ (sts : List (StepRec α)) (T : Acc8 α),
    (sts.foldl (binStep phl phh) T).ok = true → T.ok = true
  | [], _, h => h
  | st :: sts, T, h => binStep_ok (foldl_binStep_ok sts _ h)

/-- The normal branch of `binStep`. -/
theorem binStep_normal {phl phh : α} {T : Acc8 α} {st : StepRec α} (hn : st.normal = true)
    (h : (binStep phl phh T st).ok = true) (a b : Bool) :
    (farSweep st.S (st.arcs phl phh) st.E0).ok = true ∧ st.fu.2 = true ∧
      val (T.u a b) + val st.fu.1 * val ((farSweep st.S (st.arcs phl phh) st.E0).u a b) ≤
        val ((binStep phl phh T st).u a b) ∧
      val ((binStep phl phh T st).l a b) ≤ val (T.l a b) +
        (if st.lok && isNonneg ((farSweep st.S (st.arcs phl phh) st.E0).l a b)
          then val st.flc.1 * val ((farSweep st.S (st.arcs phl phh) st.E0).l a b) else 0) := by
  unfold binStep at h ⊢
  rw [if_pos hn] at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hA⟩, h00⟩, h10⟩, h01⟩, h11⟩, s00⟩, s10⟩, s01⟩, s11⟩ := h
  refine ⟨hA, (addFU_sound h00).1, ?_, ?_⟩
  · rw [Acc8_mk_u]
    cases a <;> cases b
    · exact (addFU_sound h00).2
    · exact (addFU_sound h01).2
    · exact (addFU_sound h10).2
    · exact (addFU_sound h11).2
  · rw [Acc8_mk_l]
    cases a <;> cases b
    · exact addFL_sound s00
    · exact addFL_sound s01
    · exact addFL_sound s10
    · exact addFL_sound s11

/-- The remainder branch of `binStep`. -/
theorem binStep_rem {phl phh : α} {T : Acc8 α} {st : StepRec α} (hn : st.normal = false)
    (h : (binStep phl phh T st).ok = true) (a b : Bool) :
    st.rem.2 = true ∧ isFin (ofDyadicUp (α := α) 1 0) = true ∧
      val (T.u a b) + val (ofDyadicUp (α := α) 1 0) * val st.rem.1 ≤
        val ((binStep phl phh T st).u a b) ∧
      (binStep phl phh T st).l a b = T.l a b := by
  unfold binStep at h ⊢
  rw [if_neg (by simp [hn])] at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hr⟩, h00⟩, h10⟩, h01⟩, h11⟩ := h
  refine ⟨hr, (addFU_sound h00).1, ?_, ?_⟩
  · rw [Acc8_mk_u]
    cases a <;> cases b
    · exact (addFU_sound h00).2
    · exact (addFU_sound h01).2
    · exact (addFU_sound h10).2
    · exact (addFU_sound h11).2
  · rw [Acc8_mk_l]
    cases a <;> cases b <;> rfl

/-! ## The configuration -/

/-- The level, the box and the bin of a configuration. -/
structure CfgOK (L : LevelC α) (B : Box α) (phl phh : α) (κ c t r3 s φ : ℝ) : Prop where
  hL : LevelValid L κ c t
  hK : KapOk κ
  hB : InBox B r3 s
  hφ : φ ∈ Icc (val phl) (val phh)
  hφ0 : 0 ≤ φ
  hφ1 : φ ≤ Real.pi

variable {L : LevelC α} {B : Box α} {phl phh : α} {κ c t r3 s φ : ℝ}

theorem hi_half : Hi (cUp (α := α) 1 1) (1 / 2) := (hi_cUp (α := α) 1 1).mono (by norm_num)

theorem lo_half : Lo (cDn (α := α) 1 1) (1 / 2) := (lo_cDn (α := α) 1 1).mono (by norm_num)

/-! ## A normal step -/

theorem farSweep_eq (S : StepQ α) (X : ArcSets α) (E0 : List α) :
    farSweep S X E0 = farSweepL S X (List.merge E0 (TSPCheckL2.Gap2.endsPhi X) fun a b => le a b) :=
  farSweepLF_eq S X _

theorem farSweep_angOk {S : StepQ α} {X : ArcSets α} {E0 : List α}
    (hA : (farSweep S X E0).ok = true) : angOk (α := α) = true := by
  rw [farSweep_eq] at hA
  generalize List.merge _ _ _ = E at hA
  cases E with
  | nil => simp [farSweepL] at hA
  | cons p rest =>
    simp only [farSweepL, Bool.and_eq_true] at hA
    exact hA.1.1.1.2

/-- **Upper sums of a normal step.** -/
theorem binStep_normal_upper (hC : CfgOK L B phl phh κ c t r3 s φ) {ua ub : α} (hua : 0 ≤ val ua)
    (hub : val ua ≤ val ub) {T : Acc8 α}
    (h : (binStep phl phh T (normalStep B ua ub (farPoint L B ua) (farPoint L B ub))).ok = true)
    (a b : Bool) :
    val (T.u a b) + ∫ x in clsStep κ c t r3 s φ a b (r3 + val ua) (r3 + val ub),
        Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
      val ((binStep phl phh T (normalStep B ua ub (farPoint L B ua) (farPoint L B ub))).u a b) := by
  have hK := hC.hK
  have hB := hC.hB
  have eS : (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).S =
      stepQ (farPoint L B ua) (farPoint L B ub) := rfl
  obtain ⟨hA, hfu, hu, -⟩ := binStep_normal (st := normalStep B ua ub (farPoint L B ua)
    (farPoint L B ub)) rfl h a b
  have hang := farSweep_angOk hA
  rw [farSweep_eq, eS] at hA hu
  obtain ⟨h0, hint⟩ := farSweepL_upper hK.pos hK.lt1
    (normalStep_arcsOK hC.hL hK.pos hK.lt1.le hang hB hua hC.hφ hC.hφ0 hC.hφ1)
    (stepQ_ok hC.hL hK hB hua) hB.r3pos hB.r2pos hB.s0 (by linarith) (by linarith) hA a b
  -- the radial factor
  have hfu' : Hi (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).fu
      ((val ub - val ua) * (val B.r3hi + (1 / 2) * (val ua + val ub))) := by
    have hr3hi : 0 ≤ val B.r3hi := by linarith [hB.mr3.2, hB.r3pos]
    exact hi_mul (hi_sub (hi_chk ub) (lo_chk ua)) (hi_add (hi_chk B.r3hi)
      (hi_mul hi_half (hi_add (hi_chk ua) (hi_chk ub)) (by norm_num) (by linarith)))
      (by linarith) (by linarith)
  obtain ⟨-, vfu⟩ := hfu' hfu
  have hrad := radial_area_le (r3 := r3) hB.mr3.2 hub
  have e : (val ub - val ua) * (val B.r3hi + (1 / 2) * (val ua + val ub)) =
      (val ub - val ua) * (val B.r3hi + (val ua + val ub) / 2) := by ring
  rw [e] at vfu
  have := mul_le_mul_of_nonneg_right (hrad.trans vfu) h0
  have := mul_le_mul_of_nonneg_right vfu h0
  linarith

/-- **Lower sums of a normal step.** -/
theorem binStep_normal_lower (hC : CfgOK L B phl phh κ c t r3 s φ) {ua ub : α} (hua : 0 ≤ val ua)
    (hub : val ua ≤ val ub) {T : Acc8 α}
    (h : (binStep phl phh T (normalStep B ua ub (farPoint L B ua) (farPoint L B ub))).ok = true)
    (a b : Bool) :
    val ((binStep phl phh T (normalStep B ua ub (farPoint L B ua) (farPoint L B ub))).l a b) ≤
      val (T.l a b) + ∫ x in clsStep κ c t r3 s φ a b (r3 + val ua) (r3 + val ub),
        fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
          dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) := by
  have hK := hC.hK
  have hB := hC.hB
  have eS : (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).S =
      stepQ (farPoint L B ua) (farPoint L B ub) := rfl
  obtain ⟨hA, -, -, hl⟩ := binStep_normal (st := normalStep B ua ub (farPoint L B ua)
    (farPoint L B ub)) rfl h a b
  have hang := farSweep_angOk hA
  rw [farSweep_eq, eS] at hA hl
  refine hl.trans (add_le_add le_rfl ?_)
  have hint0 : 0 ≤ ∫ x in clsStep κ c t r3 s φ a b (r3 + val ua) (r3 + val ub),
      fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
        dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) :=
    setIntegral_nonneg (measurableSet_clsStep a b) fun x _ => mul_nonneg (fcx_nonneg x)
      (dQf_nonneg _ _)
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨hlok, hAl⟩ := hc
    have hlok2 : ((farPoint L B ua).fcl.2 && isNonneg (farPoint L B ua).fcl.1 &&
        (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).flc.2 &&
        isNonneg (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).flc.1) = true := hlok
    simp only [Bool.and_eq_true] at hlok2
    obtain ⟨⟨⟨hf2, hfn⟩, hflc2⟩, -⟩ := hlok2
    obtain ⟨-, hF0⟩ := isNonneg_sound hfn
    obtain ⟨-, hl0⟩ := isNonneg_sound hAl
    have hF : ∀ x, InStep (r3 + val ua) (r3 + val ub) x →
        val (farPoint L B ua).fcl.1 ≤ fcx κ c t (pt2 r3 s φ) (pt3 r3) x :=
      fun x hx => fcl_le hC.hL hK hB hua hf2 hx
    have hlow := farSweepL_lower hK.pos hK.lt1
      (normalStep_arcsOK hC.hL hK.pos hK.lt1.le hang hB hua hC.hφ hC.hφ0 hC.hφ1)
      (stepQ_ok hC.hL hK hB hua) hB.r3pos hB.r2pos hB.s0 (by linarith) (by linarith) hA a b hF0 hF
    -- `flc ≤ (u_b - u_a)(r₃^{lo} + (u_a + u_b)/2) F`
    have hr3lo : 0 ≤ val B.r3lo := hB.r3loPos.le
    have g1 : 0 ≤ val ub - val ua := by linarith
    have g2 : 0 ≤ val B.r3lo + (1 / 2) * (val ua + val ub) := by linarith
    have hflc : Lo (normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).flc
        ((val ub - val ua) * (val B.r3lo + (1 / 2) * (val ua + val ub)) *
          val (farPoint L B ua).fcl.1) :=
      lo_mul (lo_mul (lo_sub (lo_chk ub) (hi_chk ua)) (lo_add (lo_chk B.r3lo)
        (lo_mul lo_half (lo_add (lo_chk ua) (lo_chk ub)) (by norm_num) (by linarith))) g1 g2)
        (fun _ => ⟨(isNonneg_sound hfn).1, le_rfl⟩) (mul_nonneg g1 g2) hF0
    obtain ⟨-, vflc⟩ := hflc hflc2
    have hrad := radial_area_ge (r3 := r3) hB.mr3.1 hub
    have h1 := mul_le_mul_of_nonneg_right vflc hl0
    have h2 := mul_le_mul_of_nonneg_right hrad (mul_nonneg hF0 hl0)
    linarith
  · exact hint0

/-! ## The remainder step -/

theorem remVal_sound (hC : CfgOK L B phl phh κ c t r3 s φ) {ub umax : α} (hub : 0 ≤ val ub)
    (hum : val ub ≤ val umax) (h : (remVal B ub umax (farPoint L B ub)).2 = true) (a b : Bool) :
    ∫ x in clsStep κ c t r3 s φ a b (r3 + val ub) (r3 + val umax),
        Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
      val (remVal B ub umax (farPoint L B ub)).1 ∧ 0 ≤ val (remVal B ub umax (farPoint L B ub)).1 := by
  have hK := hC.hK
  have hB := hC.hB
  have hκ := hK.pos
  set aL := aLval (farPoint L B ub).alo
  have hq : Hi (withFlag (areaLo (farPoint L B ub).alo).2 (qUp (areaLo (farPoint L B ub).alo).1 0))
      (Qf 0 aL) := by
    refine hi_withFlag_of _ fun ha => ?_
    have h0 := (areaLo_nonneg ha).2
    have := qUp_sound h0 0 le_rfl
    show Hi _ (Qf 0 (aLval _))
    unfold aLval; rw [if_pos ha]; exact this
  have hr3hi : 0 ≤ val B.r3hi := by linarith [hB.mr3.2, hB.r3pos]
  have hrem : Hi (remVal B ub umax (farPoint L B ub))
      (2 * Real.pi * (val umax - val ub) * (val B.r3hi + (1 / 2) * (val ub + val umax)) *
        Qf 0 aL) := by
    have g1 : 0 ≤ 2 * Real.pi := by positivity
    have g2 : 0 ≤ val umax - val ub := by linarith
    have g3 : 0 ≤ 2 * Real.pi * (val umax - val ub) := mul_nonneg g1 g2
    have g4 : 0 ≤ val B.r3hi + (1 / 2) * (val ub + val umax) := by linarith
    refine hi_mul (hi_mul (hi_mul (hi_mul ((hi_cUp (α := α) 2 0).mono (by norm_num)) piHi_sound
      (by norm_num) Real.pi_pos.le) (hi_sub (hi_chk umax) (lo_chk ub)) g1 g2)
      (hi_add (hi_chk B.r3hi) (hi_mul hi_half (hi_add (hi_chk ub) (hi_chk umax))
      (by norm_num) (by linarith))) g3 g4) hq (mul_nonneg g3 g4) (Qf_nonneg _ _)
  obtain ⟨-, vr⟩ := hrem h
  have hQ0 := Qf_nonneg 0 aL
  have hpos : 0 ≤ 2 * Real.pi * (val umax - val ub) * (val B.r3hi + (1 / 2) * (val ub + val umax)) *
      Qf 0 aL := by
    have : 0 ≤ 2 * Real.pi * (val umax - val ub) := by nlinarith [Real.pi_pos]
    have : 0 ≤ val B.r3hi + (1 / 2) * (val ub + val umax) := by linarith
    positivity
  refine ⟨?_, hpos.trans vr⟩
  -- `Q(k₀, A_x) ≤ Q(0, aL)` beyond `u_b`
  have hle : ∀ x ∈ clsStep κ c t r3 s φ a b (r3 + val ub) (r3 + val umax),
      Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤ Qf 0 aL := by
    intro x hx
    refine Qx_le (Nat.zero_le _) ?_
    have hA : Aform κ c t (val B.r3lo) (val ub) ≤ Ax κ c t (pt3 r3) x := by
      rw [Ax_cfg κ c t r3 hB.r3pos.le]
      exact Aform_box hκ hK.lt1.le hK.lemA hK.lt2 hB.r3loPos hB.mr3.1 hub (by linarith [hx.2.1])
    show aLval _ ≤ _
    unfold aLval
    split_ifs with ha
    · exact (areaLo_spec (Ax_nonneg _ _ _ _ _) ((aLo_sound hC.hL ub B.r3lo).mono hA) ha).2.2
    · exact Ax_nonneg _ _ _ _ _
  have hint := setIntegral_annulus_le (measurableSet_clsStep a b)
    (integrableOn_Qx_sub hκ hK.lt1 a b inter_subset_left) (fun x _ => Qf_nonneg _ _)
    (show 0 ≤ r3 + val ub by linarith [hB.r3pos]) (by linarith) (fun x hx => hx.2) hQ0 hle
  refine hint.trans (le_trans ?_ vr)
  have e : Real.pi * ((r3 + val umax) ^ 2 - (r3 + val ub) ^ 2) =
      2 * Real.pi * (val umax - val ub) * (r3 + (1 / 2) * (val ub + val umax)) := by ring
  rw [e]
  have h3 : r3 + (1 / 2) * (val ub + val umax) ≤ val B.r3hi + (1 / 2) * (val ub + val umax) := by
    linarith [hB.mr3.2]
  have h4 : 0 ≤ 2 * Real.pi * (val umax - val ub) := by nlinarith [Real.pi_pos]
  calc Qf 0 aL * (2 * Real.pi * (val umax - val ub) * (r3 + (1 / 2) * (val ub + val umax)))
      ≤ Qf 0 aL * (2 * Real.pi * (val umax - val ub) *
          (val B.r3hi + (1 / 2) * (val ub + val umax))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) hQ0
    _ = _ := by ring

/-- **Upper sums of the remainder step.** -/
theorem binStep_rem_upper (hC : CfgOK L B phl phh κ c t r3 s φ) {ub umax : α} (hub : 0 ≤ val ub)
    (hum : val ub ≤ val umax) {T : Acc8 α}
    (h : (binStep phl phh T (remStep ub umax (remVal B ub umax (farPoint L B ub)))).ok = true)
    (a b : Bool) :
    val (T.u a b) + ∫ x in clsStep κ c t r3 s φ a b (r3 + val ub) (r3 + val umax),
        Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
      val ((binStep phl phh T (remStep ub umax (remVal B ub umax (farPoint L B ub)))).u a b) ∧
    (binStep phl phh T (remStep ub umax (remVal B ub umax (farPoint L B ub)))).l a b = T.l a b := by
  obtain ⟨hr, f1, hu, hl⟩ := binStep_rem (st := remStep ub umax (remVal B ub umax (farPoint L B ub)))
    rfl h a b
  obtain ⟨hint, h0⟩ := remVal_sound hC hub hum hr a b
  refine ⟨?_, hl⟩
  have er : (remStep ub umax (remVal B ub umax (farPoint L B ub))).rem =
      remVal B ub umax (farPoint L B ub) := rfl
  rw [er] at hu
  have v1 : 1 ≤ val (ofDyadicUp (α := α) 1 0) := by
    have := le_ofDyadicUp (α := α) 1 0 f1; norm_num at this; exact this
  have : val (remVal B ub umax (farPoint L B ub)).1 ≤
      val (ofDyadicUp (α := α) 1 0) * val (remVal B ub umax (farPoint L B ub)).1 := by nlinarith
  exact le_trans (by linarith) hu

/-! ## The steps of the grid -/

theorem integral_clsStep_split {f : Pt → ℝ} {a b : Bool} {ρa ρb ρc : ℝ} (hab : ρa ≤ ρb)
    (hbc : ρb ≤ ρc) (hf : IntegrableOn f (clsStep κ c t r3 s φ a b ρa ρc)) :
    ∫ x in clsStep κ c t r3 s φ a b ρa ρc, f x =
      (∫ x in clsStep κ c t r3 s φ a b ρa ρb, f x) + ∫ x in clsStep κ c t r3 s φ a b ρb ρc, f x := by
  have hU : clsStep κ c t r3 s φ a b ρa ρc =
      clsStep κ c t r3 s φ a b ρa ρb ∪ clsStep κ c t r3 s φ a b ρb ρc := by
    ext x
    simp only [clsStep, mem_inter_iff, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt (nrm x) ρb with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, h3.trans hbc⟩
      · exact ⟨h1, lt_of_le_of_lt hab h2, h3⟩
  have hD : Disjoint (clsStep κ c t r3 s φ a b ρa ρb) (clsStep κ c t r3 s φ a b ρb ρc) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩
    linarith
  rw [hU]
  exact setIntegral_union hD (measurableSet_clsStep a b)
    (hf.mono_set (hU ▸ subset_union_left)) (hf.mono_set (hU ▸ subset_union_right))

theorem getLast_cons_cons_getD (p q : α) (rest : List α) :
    (p :: q :: rest).getLast?.getD p = (q :: rest).getLast?.getD q := by
  rw [List.getLast?_cons_cons]
  cases h' : (q :: rest).getLast? with
  | none => simp at h'
  | some v => rfl

theorem pairAll_le_last : ∀ {p : α} {rest : List α},
    PairAll (fun p q : α => val p ≤ val q) (p :: rest) → val p ≤ val ((p :: rest).getLast?.getD p)
  | p, [], _ => by simp
  | p, q :: rest, h => by
    have := pairAll_le_last h.2
    rw [getLast_cons_cons_getD]; exact h.1.trans this

theorem intQ_cls (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) (ρa ρb : ℝ) :
    IntegrableOn (fun x => Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x))
      (clsStep κ c t r3 s φ a b ρa ρb) :=
  integrableOn_Qx_sub hκ hκ1 a b inter_subset_left

theorem intK_cls (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) (ρa ρb : ℝ) :
    IntegrableOn (fun x => fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
      dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x))
      (clsStep κ c t r3 s φ a b ρa ρb) :=
  integrableOn_fc_dQ_sub hκ hκ1 a b inter_subset_left

theorem mkSteps_one (umax ua : α) (P0 : FarPt α) (ub : α) :
    mkSteps L B umax ua P0 [ub] = [normalStep B ua ub P0 (farPoint L B ub)] := rfl

theorem mkSteps_cc (umax ua : α) (P0 : FarPt α) (ub v : α) (rest' : List α) :
    mkSteps L B umax ua P0 (ub :: v :: rest') =
      if ((remVal B ub umax (farPoint L B ub)).2 &&
          leFin (remVal B ub umax (farPoint L B ub)).1 remTol) = true then
        [normalStep B ua ub P0 (farPoint L B ub), remStep ub umax (remVal B ub umax (farPoint L B ub))]
      else normalStep B ua ub P0 (farPoint L B ub) ::
        mkSteps L B umax ub (farPoint L B ub) (v :: rest') := rfl

/-- **The steps of the grid, upper and lower sums.** -/
theorem mkSteps_sound (hC : CfgOK L B phl phh κ c t r3 s φ) (umax : α) (a b : Bool) :
    ∀ (rest : List α) (ua : α) (T : Acc8 α), rest ≠ [] →
      PairAll (fun p q : α => val p ≤ val q) (ua :: rest) → 0 ≤ val ua →
      (ua :: rest).getLast?.getD ua = umax →
      ((mkSteps L B umax ua (farPoint L B ua) rest).foldl (binStep phl phh) T).ok = true →
      val (T.u a b) + ∫ x in clsStep κ c t r3 s φ a b (r3 + val ua) (r3 + val umax),
          Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
        val (((mkSteps L B umax ua (farPoint L B ua) rest).foldl (binStep phl phh) T).u a b) ∧
      val (((mkSteps L B umax ua (farPoint L B ua) rest).foldl (binStep phl phh) T).l a b) ≤
        val (T.l a b) + ∫ x in clsStep κ c t r3 s φ a b (r3 + val ua) (r3 + val umax),
          fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
            dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x)
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | ub :: rest, ua, T, _, hs, hua, hlast, hok => by
    have hK := hC.hK
    have hub : val ua ≤ val ub := hs.1
    have hum : val ub ≤ val umax := by
      have := pairAll_le_last hs.2
      have e := getLast_cons_cons_getD ua ub rest
      rw [hlast] at e
      rwa [← e] at this
    have hub0 : 0 ≤ val ub := hua.trans hub
    have hab : r3 + val ua ≤ r3 + val ub := by linarith
    have hbc : r3 + val ub ≤ r3 + val umax := by linarith
    have splitQ := integral_clsStep_split (f := fun x => Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x)
      (Ax κ c t (pt3 r3) x)) hab hbc (intQ_cls hK.pos hK.lt1 a b _ _)
    have splitK := integral_clsStep_split (f := fun x => fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
      dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x)) hab hbc
      (intK_cls hK.pos hK.lt1 a b _ _)
    have hK0 : 0 ≤ ∫ x in clsStep κ c t r3 s φ a b (r3 + val ub) (r3 + val umax),
        fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
          dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) :=
      setIntegral_nonneg (measurableSet_clsStep a b) fun x _ => mul_nonneg (fcx_nonneg x)
        (dQf_nonneg _ _)
    cases rest with
    | nil =>
      -- the last step
      have hu : ub = umax := by simpa using hlast
      subst hu
      rw [mkSteps_one] at hok ⊢
      simp only [List.foldl_cons, List.foldl_nil] at hok ⊢
      exact ⟨binStep_normal_upper hC hua hub hok a b, binStep_normal_lower hC hua hub hok a b⟩
    | cons v rest' =>
      rw [mkSteps_cc] at hok ⊢
      split_ifs at hok ⊢ with hr
      · -- early stop: the remainder step
        simp only [List.foldl_cons, List.foldl_nil] at hok ⊢
        have h1 := binStep_ok hok
        have u1 := binStep_normal_upper hC hua hub h1 a b
        have l1 := binStep_normal_lower hC hua hub h1 a b
        obtain ⟨u2, l2⟩ := binStep_rem_upper hC hub0 hum hok a b
        rw [l2]
        constructor
        · rw [splitQ]; linarith
        · rw [splitK]; linarith
      · simp only [List.foldl_cons] at hok ⊢
        have h1 := foldl_binStep_ok _ _ hok
        have u1 := binStep_normal_upper hC hua hub h1 a b
        have l1 := binStep_normal_lower hC hua hub h1 a b
        have e : (ub :: v :: rest').getLast?.getD ub = umax := by
          have e' := getLast_cons_cons_getD ua ub (v :: rest')
          rw [hlast] at e'
          exact e'.symm
        obtain ⟨u2, l2⟩ := mkSteps_sound hC umax a b (v :: rest') ub _ (List.cons_ne_nil _ _)
          hs.2 hub0 e hok
        constructor
        · rw [splitQ]; linarith
        · rw [splitK]; linarith

/-! ## The table of one bin -/

theorem clsIn_eq_clsStep (hr3 : 0 ≤ r3) (U : ℝ) (a b : Bool) {u0 : ℝ} (h0 : u0 = 0) :
    clsIn κ c t (pt2 r3 s φ) (pt3 r3) U a b = clsStep κ c t r3 s φ a b (r3 + u0) (r3 + U) := by
  ext x
  subst h0
  simp only [clsIn, clsStep, mem_inter_iff, add_zero, nrm_pt3' hr3]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : nrm (pt3 r3) < nrm x := h1.1
    rw [nrm_pt3' hr3] at h0
    exact ⟨h1, h0, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

/-- **Soundness of the far table of one bin.** -/
theorem binTab_far_sound (hC : CfgOK L B phl phh κ c t r3 s φ) {grid : List α}
    (hbox : boxOk B grid = true) (hok : (binTab phl phh (farSteps L B grid)).ok = true)
    (a b : Bool) :
    IQin κ c t (pt2 r3 s φ) (pt3 r3) (val (farUmax grid)) a b ≤
        val ((binTab phl phh (farSteps L B grid)).u a b) ∧
      val ((binTab phl phh (farSteps L B grid)).l a b) ≤
        Kin κ c t (pt2 r3 s φ) (pt3 r3) (val (farUmax grid)) a b := by
  have hB := hC.hB
  have hK := hC.hK
  cases grid with
  | nil => simp [boxOk] at hbox
  | cons u0 rest =>
  simp only [boxOk, Bool.and_eq_true] at hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hsort⟩, hu0⟩ := hbox
  have v0 : val u0 = 0 := le_antisymm (isNonpos_sound hu0.2).2 (isNonneg_sound hu0.1).2
  obtain ⟨hsorted, -⟩ := sortedChk_sound hsort
  have hacc := foldl_binStep_ok _ _ hok
  have hz := acc0_u_nonneg (α := α) hacc a b
  have hz' := acc0_l_nonpos (α := α) hacc a b
  unfold IQin Kin
  rw [clsIn_eq_clsStep hB.r3pos.le _ a b v0]
  cases rest with
  | nil =>
    -- one grid point: the region is empty
    have e : farUmax (u0 :: []) = u0 := rfl
    rw [e]
    have hem : clsStep κ c t r3 s φ a b (r3 + val u0) (r3 + val u0) = ∅ := by
      ext x; simp only [clsStep, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩; linarith
    simp only [hem, Measure.restrict_empty, integral_zero_measure]
    simp only [binTab, farSteps, mkSteps, List.foldl_nil]
    exact ⟨hz, hz'⟩
  | cons u1 rest' =>
    unfold binTab farSteps at hok ⊢
    obtain ⟨hu, hl⟩ := mkSteps_sound hC (farUmax (u0 :: u1 :: rest')) a b (u1 :: rest') u0 acc0
      (List.cons_ne_nil _ _) hsorted (by rw [v0]) rfl hok
    exact ⟨by linarith, by linarith⟩

end Gap2

end

end TSPConstantL2
