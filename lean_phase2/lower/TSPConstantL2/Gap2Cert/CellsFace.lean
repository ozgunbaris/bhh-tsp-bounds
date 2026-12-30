/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsJet

/-!
# G12 (v): the curve faces `φ_k* = arccos cc_k` as `u`-jets

`curveJet_sem`: for jets `r₂, r₃, w` with first-order semantics and valid second-derivative rows for
functions `g₃ - g_s`, `g₃`, `g_w` on a box, and corner hulls `f₁ … f₄` enclosing `w - s`, `w + s`,
`2r₃ - s - w`, `2r₃ - s + w`, a certified `curveJet` has first-order semantics and valid
second-derivative rows for `arccos (ccR g_w g₃ g_s)`, and its value outputs enclose `cc` and
`arccos cc`. The derivative rows of `arccos` are enclosed only on the range of `cc` on the box
(`1 - cc ∈ a`, `1 + cc ∈ b` from the corner products), so the chain rules of `CellsRule`
(`jCompose_sem_rng`, `jCompose_derH_rng`) are used.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd JVal JSem1 JDerH CentreOK jMul_sem jRecip_sem jScale_sem
  jAdd_sem jSub_sem jMul_derH jRecip_derH jScale_derH jAdd_derH jSub_derH jTighten_sem jTighten_h
  jTighten_g derH_of_rows)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Jet jSub jAdd jMul jScale jRecip jTighten twoI posI)
open TSPCheckL2.Gap2.Cells (linCorner Corners curveJet isectV acosIv fn1 zeroPi St emptyI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Small facts -/

/-- An interval enclosing two numbers encloses every number between them. -/
theorem encl_between {I : Ival α} {y z x : ℝ} (hy : Encl I y) (hz : Encl I z)
    (h1 : min y z ≤ x) (h2 : x ≤ max y z) : Encl I x := by
  intro hok
  obtain ⟨f1, f2, a1, a2⟩ := hy hok
  obtain ⟨-, -, b1, b2⟩ := hz hok
  exact ⟨f1, f2, (le_min a1 b1).trans h1, h2.trans (max_le a2 b2)⟩

theorem posI_pos {I : Ival α} {x : ℝ} (h : posI I = true) (hx : Encl I x) : 0 < x := by
  simp only [posI, Bool.and_eq_true] at h
  obtain ⟨-, l⟩ := isPos_sound h.2
  exact l.trans_le (hx.lo_le h.1)

theorem isectV_val {o : Jet α} {J : Ival α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (ho : JVal o F a b) (hJ : ∀ u ∈ cbox a b, Encl J (F u)) : JVal (isectV o J) F a b := by
  intro u hu
  show Encl (if o.v.ok then o.v.meet J else J) (F u)
  split_ifs
  · exact (ho u hu).meet (hJ u hu)
  · exact hJ u hu

theorem isectV_sem1 {o : Jet α} {J : Ival α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (ho : JSem1 o F a b) (hJ : ∀ u ∈ cbox a b, Encl J (F u)) : JSem1 (isectV o J) F a b :=
  JSem1.revalue ho (isectV_val ho.1 hJ) rfl

theorem isectV_derH {o : Jet α} {J : Ival α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (ho : JDerH o F a b) : JDerH (isectV o J) F a b :=
  derH_of_rows ho rfl rfl

theorem acosIv_encl {I : Ival α} {x : ℝ} (h : Encl I x) : Encl (acosIv I) (Real.arccos x) :=
  Elem.encl_of_lo_hi (Elem.acosLo_sound (Elem.lo_hi_of_encl h).2)
    (Elem.acosHi_sound (Elem.lo_hi_of_encl h).1)

theorem zeroPi_encl (hz : isFin (zeroDn : α) = true) {x : ℝ} (h0 : 0 ≤ x) (hp : x ≤ Real.pi) :
    Encl (zeroPi : Ival α) x := by
  apply Encl.mkChk
  intro hok _ _
  exact ⟨(val_zeroDn_le hz).trans h0, hp.trans (Elem.piHi_sound hok).2⟩

/-- The derivative of `-1/√(1 - y²)`. -/
theorem hasDerivAt_acosD {y : ℝ} (h : 0 < 1 - y ^ 2) :
    HasDerivAt (fun y => -(1 / √(1 - y ^ 2))) (-(y / √(1 - y ^ 2) ^ 3)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub 1
  have h2 := h1.sqrt h.ne'
  have hs : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h3 := (h2.inv hs).neg
  have e : (fun y : ℝ => -(1 / √(1 - y ^ 2))) = fun y => -(√(1 - y ^ 2))⁻¹ := by
    funext y; rw [one_div]
  rw [e]
  convert h3 using 1
  field_simp

theorem one_sub_sq_pos {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : 0 < 1 - x ^ 2 := by nlinarith

theorem hasDerivAt_arccos' {y : ℝ} (h : 0 < 1 - y ^ 2) :
    HasDerivAt Real.arccos (-(1 / √(1 - y ^ 2))) y := by
  have h1 : y ≠ -1 := by rintro rfl; norm_num at h
  have h2 : y ≠ 1 := by rintro rfl; norm_num at h
  exact Real.hasDerivAt_arccos h1 h2

/-! ## `arccos` of a jet on the range -/

section Acos

variable {CC : Jet α} {f : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ} {A B : Ival α}

theorem sn_encl (hA : ∀ u ∈ cbox a b, Encl A (1 - f u)) (hB : ∀ u ∈ cbox a b, Encl B (1 + f u))
    {q q' : MainCell.P3} (hq : q ∈ cbox a b) (hq' : q' ∈ cbox a b) {x : ℝ}
    (h1 : min (f q) (f q') ≤ x) (h2 : x ≤ max (f q) (f q')) :
    Encl (A.mul B).sqrt √(1 - x ^ 2) := by
  rcases le_total (f q) (f q') with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    have eA : Encl A (1 - x) := encl_between (hA q hq) (hA q' hq')
      (min_le_of_right_le (by linarith)) (le_max_of_le_left (by linarith))
    have eB : Encl B (1 + x) := encl_between (hB q hq) (hB q' hq')
      (min_le_of_left_le (by linarith)) (le_max_of_le_right (by linarith))
    exact (eA.mul eB).sqrt.congr (by rw [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring])
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    have eA : Encl A (1 - x) := encl_between (hA q hq) (hA q' hq')
      (min_le_of_left_le (by linarith)) (le_max_of_le_right (by linarith))
    have eB : Encl B (1 + x) := encl_between (hB q hq) (hB q' hq')
      (min_le_of_right_le (by linarith)) (le_max_of_le_left (by linarith))
    exact (eA.mul eB).sqrt.congr (by rw [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring])

/-- **`arccos` of a jet**: slopes and derivatives of `arccos` on the range of `f`. -/
theorem acosJet_sem (hS : JSem1 CC f a b) (hD : JDerH CC f a b)
    (hA : ∀ u ∈ cbox a b, Encl A (1 - f u)) (hB : ∀ u ∈ cbox a b, Encl B (1 + f u))
    (h1 : ∀ u ∈ cbox a b, 0 < 1 - f u) (h2 : ∀ u ∈ cbox a b, 0 < 1 + f u) :
    JSem1 (fn1 CC (acosIv CC.v) (Ival.one.div (A.mul B).sqrt).neg
        (CC.v.div ((A.mul B).sqrt.npow 3)).neg) (fun u => Real.arccos (f u)) a b ∧
      JDerH (fn1 CC (acosIv CC.v) (Ival.one.div (A.mul B).sqrt).neg
        (CC.v.div ((A.mul B).sqrt.npow 3)).neg) (fun u => Real.arccos (f u)) a b := by
  have hp : ∀ u ∈ cbox a b, 0 < 1 - f u ^ 2 := fun u hu => by
    have := mul_pos (h1 u hu) (h2 u hu); nlinarith
  have gE : ∀ q ∈ cbox a b, ∀ q' ∈ cbox a b, ∀ x, min (f q) (f q') ≤ x → x ≤ max (f q) (f q') →
      Encl (Ival.one.div (A.mul B).sqrt).neg (-(1 / √(1 - x ^ 2))) :=
    fun q hq q' hq' x l u => (Encl.one.div (sn_encl hA hB hq hq' l u)).neg
  refine ⟨?_, ?_⟩
  · refine jCompose_sem_rng 2 1 (X := fun _ => CC) (Fs := fun _ => f) (fun _ => hS)
      (Φ := fun y => Real.arccos (y 0)) (fun q hq => acosIv_encl (hS.1 q hq)) ?_
    intro q hq q' hq'
    show ∃ θ : Fin 1 → ℝ, _ ∧ Real.arccos (f q') - Real.arccos (f q) = _
    simp only [Fin.sum_univ_one]
    have r1 := h1 q hq; have r2 := h2 q hq; have r3 := h1 q' hq'; have r4 := h2 q' hq'
    rcases lt_trichotomy (f q) (f q') with h | h | h
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Real.arccos (fun x => -(1 / √(1 - x ^ 2)))
        h Real.continuous_arccos.continuousOn
        (fun x hx => hasDerivAt_arccos' (one_sub_sq_pos (by linarith [hx.1]) (by linarith [hx.2])))
      refine ⟨fun _ => -(1 / √(1 - ξ ^ 2)),
        fun _ => gE q hq q' hq' ξ ((min_le_left _ _).trans hξ.1.le)
          (hξ.2.le.trans (le_max_right _ _)), ?_⟩
      show _ = -(1 / √(1 - ξ ^ 2)) * _
      rw [he]; field_simp [sub_ne_zero.2 h.ne']
    · refine ⟨fun _ => -(1 / √(1 - f q ^ 2)),
        fun _ => gE q hq q' hq' (f q) (min_le_left _ _) (le_max_left _ _), ?_⟩
      rw [h]; ring
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Real.arccos (fun x => -(1 / √(1 - x ^ 2)))
        h Real.continuous_arccos.continuousOn
        (fun x hx => hasDerivAt_arccos' (one_sub_sq_pos (by linarith [hx.1]) (by linarith [hx.2])))
      refine ⟨fun _ => -(1 / √(1 - ξ ^ 2)),
        fun _ => gE q hq q' hq' ξ ((min_le_right _ _).trans hξ.1.le)
          (hξ.2.le.trans (le_max_left _ _)), ?_⟩
      show _ = -(1 / √(1 - ξ ^ 2)) * _
      rw [he]; field_simp [sub_ne_zero.2 h.ne]; ring
  · refine jCompose_derH_rng 2 1 (X := fun _ => CC) (Fs := fun _ => f) (fun _ => hD)
      (Φ := fun y => Real.arccos (y 0)) ?_
    intro cv vv w τ hc hv hw
    obtain ⟨p, hpb, ep⟩ := hc.self_of_nhds
    have ex : cv τ 0 = f p := by rw [ep]
    have hpos : 0 < 1 - (cv τ 0) ^ 2 := by rw [ex]; exact hp p hpb
    have snE : Encl (A.mul B).sqrt √(1 - (cv τ 0) ^ 2) := by
      rw [ex]; exact sn_encl hA hB hpb hpb (min_le_left _ _) (le_max_left _ _)
    refine ⟨fun _ => -(1 / √(1 - (cv τ 0) ^ 2)), fun _ => -(1 / √(1 - (cv τ 0) ^ 2)),
      fun _ _ => -(cv τ 0 / √(1 - (cv τ 0) ^ 2) ^ 3), fun _ => (Encl.one.div snE).neg,
      fun _ => (Encl.one.div snE).neg, fun _ _ => ?_, fun _ _ => rfl, ?_, ?_⟩
    · exact ((show Encl CC.v (cv τ 0) by rw [ex]; exact hS.1 p hpb).div (snE.npow 3)).neg
    · simp only [Fin.sum_univ_one]
      exact HasDerivAt.comp τ (h₂ := Real.arccos) (h := fun r => cv r 0) (hasDerivAt_arccos' hpos)
        ((hv.self_of_nhds) 0)
    · simp only [Fin.sum_univ_one]
      have hd : HasDerivAt (fun r => -(1 / √(1 - (cv r 0) ^ 2)) * vv r 0)
          (-(1 / √(1 - cv τ 0 ^ 2)) * w 0 +
            -(cv τ 0 / √(1 - cv τ 0 ^ 2) ^ 3) * vv τ 0 * vv τ 0) τ := by
        have := (HasDerivAt.comp τ (h₂ := fun y => -(1 / √(1 - y ^ 2))) (h := fun r => cv r 0)
          (hasDerivAt_acosD hpos) ((hv.self_of_nhds) 0)).mul (hw 0)
        exact this.congr_deriv (by simp only [Function.comp]; ring)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hc, hv] with r hr hd'
      obtain ⟨q, hq, e⟩ := hr
      have hq2 : 0 < 1 - (cv r 0) ^ 2 := by rw [e]; exact hp q hq
      exact (HasDerivAt.comp r (h₂ := Real.arccos) (h := fun r => cv r 0) (hasDerivAt_arccos' hq2)
        (hd' 0)).deriv

end Acos

/-! ## The quotient `cc` -/

/-- The function `N · (1/DN)` of the jet `CC0` of `curveJet`. -/
theorem cc_eq (w r s : ℝ) :
    ((r - s) * (r - s) + r * r - w * w) * (1 / (2 * ((r - s) * r))) = ccR w r s := by
  unfold ccR; ring

theorem ccJet_sem {r2 r3 w : Jet α} {a b : Fin 3 → ℝ} {g3 gs gw : MainCell.P3 → ℝ}
    (s2 : JSem1 r2 (fun u => g3 u - gs u) a b) (s3 : JSem1 r3 g3 a b) (sw : JSem1 w gw a b)
    (d2 : JDerH r2 (fun u => g3 u - gs u) a b) (d3 : JDerH r3 g3 a b) (dw : JDerH w gw a b)
    (hpos : ∀ u ∈ cbox a b, 0 < 2 * ((g3 u - gs u) * g3 u)) :
    JSem1 (jMul 2 (jSub (jAdd (jMul 2 r2 r2) (jMul 2 r3 r3)) (jMul 2 w w))
        (jRecip 2 (jScale twoI (jMul 2 r2 r3)))) (fun u => ccR (gw u) (g3 u) (gs u)) a b ∧
      JDerH (jMul 2 (jSub (jAdd (jMul 2 r2 r2) (jMul 2 r3 r3)) (jMul 2 w w))
        (jRecip 2 (jScale twoI (jMul 2 r2 r3)))) (fun u => ccR (gw u) (g3 u) (gs u)) a b := by
  have h2I : Encl (twoI : Ival α) 2 := (Encl.ofInt (α := α) 2).congr (by norm_num)
  have SN := jSub_sem (jAdd_sem (jMul_sem 2 s2 s2) (jMul_sem 2 s3 s3)) (jMul_sem 2 sw sw)
  have SD := jScale_sem h2I (jMul_sem 2 s2 s3)
  have DN := jSub_derH (jAdd_derH (jMul_derH 2 s2.1 s2.1 d2 d2) (jMul_derH 2 s3.1 s3.1 d3 d3))
    (jMul_derH 2 sw.1 sw.1 dw dw)
  have DD := jScale_derH h2I (jMul_derH 2 s2.1 s3.1 d2 d3)
  have e : (fun u => ccR (gw u) (g3 u) (gs u)) = fun u =>
      ((g3 u - gs u) * (g3 u - gs u) + g3 u * g3 u - gw u * gw u) *
        (1 / (2 * ((g3 u - gs u) * g3 u))) := by
    funext u; rw [cc_eq]
  rw [e]
  have R := jRecip_sem 2 SD hpos
  exact ⟨jMul_sem 2 SN R, jMul_derH 2 SN.1 R.1 DN (jRecip_derH 2 SD.1 DD hpos)⟩

theorem one_sub_cc {w r s : ℝ} (h : 2 * ((r - s) * r) ≠ 0) :
    1 - ccR w r s = (w - s) * (w + s) / (2 * ((r - s) * r)) := by
  have h1 : r - s ≠ 0 := fun e => h (by rw [e]; ring)
  have h2 : r ≠ 0 := fun e => h (by rw [e]; ring)
  unfold ccR; field_simp; ring

theorem one_add_cc {w r s : ℝ} (h : 2 * ((r - s) * r) ≠ 0) :
    1 + ccR w r s = (2 * r - s - w) * (2 * r - s + w) / (2 * ((r - s) * r)) := by
  have h1 : r - s ≠ 0 := fun e => h (by rw [e]; ring)
  have h2 : r ≠ 0 := fun e => h (by rw [e]; ring)
  unfold ccR; field_simp; ring

/-- A tightened jet keeps the first-order semantics with centre data and the derivative rows. -/
theorem tightO_sem {o : Jet α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ} (hS : JSem1 o F a b)
    (hD : JDerH o F a b) {c : Option (Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α} (hc : CentreOK c F a b hw) :
    JSem1 (TSPCheckL2.Gap2.Cells.tightO o c hw) F a b ∧
      JDerH (TSPCheckL2.Gap2.Cells.tightO o c hw) F a b := by
  cases c with
  | none => exact ⟨hS, hD⟩
  | some v =>
    obtain ⟨m, hm, hcv, hd⟩ := hc v rfl
    exact ⟨jTighten_sem hS hm hcv hd, derH_of_rows hD (jTighten_g _ _ _) (jTighten_h _ _ _)⟩

/-- **The curve face** `arccos cc` of `curveJet`. -/
theorem curveJet_sem (hz : isFin (zeroDn : α) = true) {L : LevelC α} {r2 r3 w : Jet α}
    {two : Bool} {Cr : Corners α} {cen : Option (Ival α × Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    {a b : Fin 3 → ℝ} {g3 gs gw : MainCell.P3 → ℝ}
    (s2 : JSem1 r2 (fun u => g3 u - gs u) a b) (s3 : JSem1 r3 g3 a b) (sw : JSem1 w gw a b)
    (d2 : JDerH r2 (fun u => g3 u - gs u) a b) (d3 : JDerH r3 g3 a b) (dw : JDerH w gw a b)
    {cw2 cw3 : ℤ} (e2 : (if two = true then 1 else 0) = cw2) (e3 : 1 - cw2 = cw3)
    (hf : ∀ u ∈ cbox a b,
      Encl (linCorner L Cr cw2 cw3 0 (-1)) (gw u - gs u) ∧
      Encl (linCorner L Cr cw2 cw3 0 1) (gw u + gs u) ∧
      Encl (linCorner L Cr (-cw2) (-cw3) 2 (-1)) (2 * g3 u - gs u - gw u) ∧
      Encl (linCorner L Cr cw2 cw3 2 (-1)) (2 * g3 u - gs u + gw u))
    (hcen : ∀ p, cen = some p →
      CentreOK (some p.1) (fun u => ccR (gw u) (g3 u) (gs u)) a b hw ∧
      CentreOK (some p.2) (fun u => Real.arccos (ccR (gw u) (g3 u) (gs u))) a b hw)
    (hok : (curveJet L r2 r3 w two Cr cen hw).2 = St.ok) :
    JSem1 (curveJet L r2 r3 w two Cr cen hw).1.1
        (fun u => Real.arccos (ccR (gw u) (g3 u) (gs u))) a b ∧
      JDerH (curveJet L r2 r3 w two Cr cen hw).1.1
        (fun u => Real.arccos (ccR (gw u) (g3 u) (gs u))) a b ∧
      ∀ u ∈ cbox a b, Encl (curveJet L r2 r3 w two Cr cen hw).1.2.1 (ccR (gw u) (g3 u) (gs u)) ∧
        Encl (curveJet L r2 r3 w two Cr cen hw).1.2.2
          (Real.arccos (ccR (gw u) (g3 u) (gs u))) := by
  subst e3; subst e2
  have h2I : Encl (twoI : Ival α) 2 := (Encl.ofInt (α := α) 2).congr (by norm_num)
  have eD : ∀ u ∈ cbox a b,
      Encl (jScale twoI (jMul 2 r2 r3)).v (2 * ((g3 u - gs u) * g3 u)) := fun u hu =>
    (jScale_sem h2I (jMul_sem 2 s2 s3)).1 u hu
  -- the centre data as `Option`s of each kind
  have hc1 : CentreOK (cen.map (·.1)) (fun u => ccR (gw u) (g3 u) (gs u)) a b hw := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact (hcen p hp).1 _ rfl
  have hc2 : CentreOK (cen.map (·.2)) (fun u => Real.arccos (ccR (gw u) (g3 u) (gs u))) a b hw := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact (hcen p hp).2 _ rfl
  rcases cen with _ | p
  all_goals
    unfold curveJet at hok ⊢
    dsimp only at hok ⊢
    set f1 := linCorner L Cr (if two = true then 1 else 0) (1 - if two = true then 1 else 0) 0 (-1)
    set f2 := linCorner L Cr (if two = true then 1 else 0) (1 - if two = true then 1 else 0) 0 1
    set f3 := linCorner L Cr (-(if two = true then 1 else 0)) (-(1 - if two = true then 1 else 0)) 2
      (-1)
    set f4 := linCorner L Cr (if two = true then 1 else 0) (1 - if two = true then 1 else 0) 2 (-1)
    set d := (jScale twoI (jMul 2 r2 r3)).v
    split_ifs at hok ⊢ with c1 c2 c3 c4 c5
    all_goals try (simp at hok; done)
    have k1 : posI f1 = true ∧ posI f3 = true ∧ posI f2 = true ∧ posI f4 = true := by
      simpa [Bool.and_assoc] using c1
    have k2 : posI d = true := by simpa using c2
    have hpos : ∀ u ∈ cbox a b, 0 < 2 * ((g3 u - gs u) * g3 u) := fun u hu => posI_pos k2 (eD u hu)
    obtain ⟨SC, DC⟩ := ccJet_sem s2 s3 sw d2 d3 dw hpos
    have eA : ∀ u ∈ cbox a b, Encl ((f1.mul f2).div d) (1 - ccR (gw u) (g3 u) (gs u)) := by
      intro u hu
      rw [one_sub_cc (hpos u hu).ne']
      exact (((hf u hu).1.mul (hf u hu).2.1).div (eD u hu))
    have eB : ∀ u ∈ cbox a b, Encl ((f3.mul f4).div d) (1 + ccR (gw u) (g3 u) (gs u)) := by
      intro u hu
      rw [one_add_cc (hpos u hu).ne']
      exact (((hf u hu).2.2.1.mul (hf u hu).2.2.2).div (eD u hu))
    have p1 : ∀ u ∈ cbox a b, 0 < 1 - ccR (gw u) (g3 u) (gs u) := by
      intro u hu
      rw [one_sub_cc (hpos u hu).ne']
      exact div_pos (mul_pos (posI_pos k1.1 (hf u hu).1) (posI_pos k1.2.2.1 (hf u hu).2.1))
        (hpos u hu)
    have p2 : ∀ u ∈ cbox a b, 0 < 1 + ccR (gw u) (g3 u) (gs u) := by
      intro u hu
      rw [one_add_cc (hpos u hu).ne']
      exact div_pos (mul_pos (posI_pos k1.2.1 (hf u hu).2.2.1)
        (posI_pos k1.2.2.2 (hf u hu).2.2.2)) (hpos u hu)
    have S1 := isectV_sem1 (isectV_sem1 SC fun u hu => (Encl.one.sub (eA u hu)).congr (by ring))
      fun u hu => ((eB u hu).sub Encl.one).congr (by ring)
    have D1 := isectV_derH (J := Ival.sub ((f3.mul f4).div d) Ival.one)
      (isectV_derH (J := Ival.one.sub ((f1.mul f2).div d)) DC)
    obtain ⟨SCC, DCC⟩ := tightO_sem S1 D1 hc1
    obtain ⟨SO, DO⟩ := acosJet_sem SCC DCC eA eB p1 p2
    obtain ⟨SO1, DO1⟩ := tightO_sem SO DO hc2
    refine ⟨isectV_sem1 SO1 fun u _ => zeroPi_encl hz (Real.arccos_nonneg _) (Real.arccos_le_pi _),
      isectV_derH DO1, fun u hu => ⟨SCC.1 u hu, SO1.1 u hu⟩⟩

end Cells

end

end Gap2

end TSPConstantL2
