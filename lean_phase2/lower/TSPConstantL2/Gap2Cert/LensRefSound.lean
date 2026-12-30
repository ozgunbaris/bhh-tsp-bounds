/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensJetSound

/-!
# Soundness of the corner rule of the gradient (`gradCorner`, `lensGradIv`)

On a box of region `1` every point is a crossing point. The partial `2aα` (`α = lensAng a b d`) has
the derivatives `hAA` in `a`, `hAD` in `d` and `hAB > 0` in `b` (`hasDerivAt_fA_a`, `_d`, `_b`,
from `hasDerivAt_lensAng_comp`), so certified signs of `hAA` and `hAD` on the box put its extremes
at the corners chosen by `gradCorner` (`fA_corner`).

* `gradCorner_sound`, `lensGradIv_sound`: `lensGradIv` encloses the three clamped partials at every
  point of the box with `a, b, d > 0`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Lens

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheck.Elem TSPCheckL2.Gap2.LensJ

/-! ## Monotonicity from the sign of a derivative -/

theorem mono_of_deriv {g g' : ℝ → ℝ} {x1 x2 : ℝ} (h12 : x1 ≤ x2)
    (hd : ∀ x ∈ Icc x1 x2, HasDerivAt g (g' x) x) :
    ((∀ x ∈ Icc x1 x2, 0 ≤ g' x) → g x1 ≤ g x2) ∧ ((∀ x ∈ Icc x1 x2, g' x ≤ 0) → g x2 ≤ g x1) := by
  have hc : ContinuousOn g (Icc x1 x2) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hd' : ∀ x ∈ interior (Icc x1 x2), HasDerivWithinAt g (g' x) (interior (Icc x1 x2)) x :=
    fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  have m1 : x1 ∈ Icc x1 x2 := ⟨le_rfl, h12⟩
  have m2 : x2 ∈ Icc x1 x2 := ⟨h12, le_rfl⟩
  constructor
  · intro h
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x1 x2) hc hd'
      (fun x hx => h x (interior_subset hx)) m1 m2 h12
  · intro h
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x1 x2) hc hd'
      (fun x hx => h x (interior_subset hx)) m1 m2 h12

/-! ## The derivatives of `2aα` -/

/-- `2aα` as a function of `(d, a, b)`. -/
def fA (d a b : ℝ) : ℝ := 2 * a * lensAng a b d

theorem hasDerivAt_fA_a {a b d : ℝ} (hc : LensCross a b d) :
    HasDerivAt (fun x => fA d x b) (hAA a b d) a := by
  have h := hasDerivAt_lensAng_comp (s := fun y => y) (t := fun _ => b) (ρ := fun _ => d)
    (hasDerivAt_id a) (hasDerivAt_const a b) (hasDerivAt_const a d) hc
  have hP := sqrtP_pos hc
  have ha := hc.1
  refine (((hasDerivAt_id a).const_mul 2).mul h).congr_deriv ?_
  unfold hAA
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_fA_d {a b d : ℝ} (hc : LensCross a b d) :
    HasDerivAt (fun x => fA x a b) (hAD a b d) d := by
  have h := hasDerivAt_lensAng_comp (s := fun _ => a) (t := fun _ => b) (ρ := fun y => y)
    (hasDerivAt_const d a) (hasDerivAt_const d b) (hasDerivAt_id d) hc
  have hP := sqrtP_pos hc
  have hd := hc.rho_pos
  refine (h.const_mul (2 * a)).congr_deriv ?_
  unfold hAD
  field_simp
  ring

theorem hasDerivAt_fA_b {a b d : ℝ} (hc : LensCross a b d) :
    HasDerivAt (fun x => fA d a x) (hAB a b d) b := by
  have h := hasDerivAt_lensAng_comp (s := fun _ => a) (t := fun y => y) (ρ := fun _ => d)
    (hasDerivAt_const b a) (hasDerivAt_id b) (hasDerivAt_const b d) hc
  have hP := sqrtP_pos hc
  refine (h.const_mul (2 * a)).congr_deriv ?_
  unfold hAB
  field_simp
  ring

theorem hAB_pos {a b d : ℝ} (hc : LensCross a b d) : 0 < hAB a b d := by
  unfold hAB
  have := sqrtP_pos hc
  have := hc.1
  have := hc.2.1
  positivity

/-- **Corner rule of `2aα`**: on a box of crossing points with certified signs `sd` of `hAD` and
`sa` of `hAA` (`±1`), `2aα` lies between its values at the corners chosen by `gradCorner`. -/
theorem fA_corner {dl dh al ah bl bh : ℝ} {sd sa : Int}
    (hbox : ∀ d a b, InBoxR dl dh al ah bl bh d a b → LensCross a b d)
    (hsd : SignOn sd dl dh al ah bl bh (fun d a b => hAD a b d))
    (hsa : SignOn sa dl dh al ah bl bh (fun d a b => hAA a b d))
    (rd : sd = 1 ∨ sd = -1) (ra : sa = 1 ∨ sa = -1) {d a b : ℝ}
    (hp : InBoxR dl dh al ah bl bh d a b) :
    fA (if sd < 0 then dh else dl) (if sa > 0 then al else ah) bl ≤ fA d a b ∧
      fA d a b ≤ fA (if sd < 0 then dl else dh) (if sa > 0 then ah else al) bh := by
  obtain ⟨hd, ha, hb⟩ := hp
  have mem : ∀ {x y z}, x ∈ Icc dl dh → y ∈ Icc al ah → z ∈ Icc bl bh →
      InBoxR dl dh al ah bl bh x y z := fun hx hy hz => ⟨hx, hy, hz⟩
  have dL : dl ∈ Icc dl dh := ⟨le_rfl, hd.1.trans hd.2⟩
  have dH : dh ∈ Icc dl dh := ⟨hd.1.trans hd.2, le_rfl⟩
  have aL : al ∈ Icc al ah := ⟨le_rfl, ha.1.trans ha.2⟩
  have aH : ah ∈ Icc al ah := ⟨ha.1.trans ha.2, le_rfl⟩
  have bL : bl ∈ Icc bl bh := ⟨le_rfl, hb.1.trans hb.2⟩
  have bH : bh ∈ Icc bl bh := ⟨hb.1.trans hb.2, le_rfl⟩
  -- one-coordinate steps inside the box
  have sb : ∀ x y, x ∈ Icc dl dh → y ∈ Icc al ah → ∀ z1 z2, z1 ∈ Icc bl bh → z2 ∈ Icc bl bh →
      z1 ≤ z2 → fA x y z1 ≤ fA x y z2 := by
    intro x y hx hy z1 z2 hz1 hz2 h12
    refine (mono_of_deriv (g := fun z => fA x y z) (g' := fun z => hAB y z x) h12
      fun z hz => hasDerivAt_fA_b (hbox x y z (mem hx hy ⟨hz1.1.trans hz.1, hz.2.trans hz2.2⟩))).1
      fun z hz => (hAB_pos (hbox x y z (mem hx hy ⟨hz1.1.trans hz.1, hz.2.trans hz2.2⟩))).le
  have sa' : ∀ x z, x ∈ Icc dl dh → z ∈ Icc bl bh → ∀ y1 y2, y1 ∈ Icc al ah → y2 ∈ Icc al ah →
      y1 ≤ y2 → (sa = 1 → fA x y1 z ≤ fA x y2 z) ∧ (sa = -1 → fA x y2 z ≤ fA x y1 z) := by
    intro x z hx hz y1 y2 hy1 hy2 h12
    have hm : ∀ y ∈ Icc y1 y2, y ∈ Icc al ah := fun y hy => ⟨hy1.1.trans hy.1, hy.2.trans hy2.2⟩
    have M := mono_of_deriv (g := fun y => fA x y z) (g' := fun y => hAA y z x) h12
      fun y hy => hasDerivAt_fA_a (hbox x y z (mem hx (hm y hy) hz))
    exact ⟨fun hs => M.1 fun y hy => hsa.1 hs x y z (mem hx (hm y hy) hz),
      fun hs => M.2 fun y hy => hsa.2 hs x y z (mem hx (hm y hy) hz)⟩
  have sd' : ∀ y z, y ∈ Icc al ah → z ∈ Icc bl bh → ∀ x1 x2, x1 ∈ Icc dl dh → x2 ∈ Icc dl dh →
      x1 ≤ x2 → (sd = 1 → fA x1 y z ≤ fA x2 y z) ∧ (sd = -1 → fA x2 y z ≤ fA x1 y z) := by
    intro y z hy hz x1 x2 hx1 hx2 h12
    have hm : ∀ x ∈ Icc x1 x2, x ∈ Icc dl dh := fun x hx => ⟨hx1.1.trans hx.1, hx.2.trans hx2.2⟩
    have M := mono_of_deriv (g := fun x => fA x y z) (g' := fun x => hAD y z x) h12
      fun x hx => hasDerivAt_fA_d (hbox x y z (mem (hm x hx) hy hz))
    exact ⟨fun hs => M.1 fun x hx => hsd.1 hs x y z (mem (hm x hx) hy hz),
      fun hs => M.2 fun x hx => hsd.2 hs x y z (mem (hm x hx) hy hz)⟩
  rcases rd with rfl | rfl <;> rcases ra with rfl | rfl <;> norm_num
  · exact ⟨((sd' al bl aL bL dl d dL hd hd.1).1 rfl).trans (((sa' d bl hd bL al a aL ha ha.1).1
      rfl).trans (sb d a hd ha bl b bL hb hb.1)),
      ((sb d a hd ha b bh hb bH hb.2).trans ((sa' d bh hd bH a ah ha aH ha.2).1 rfl)).trans
        ((sd' ah bh aH bH d dh hd dH hd.2).1 rfl)⟩
  · exact ⟨((sd' ah bl aH bL dl d dL hd hd.1).1 rfl).trans (((sa' d bl hd bL a ah ha aH ha.2).2
      rfl).trans (sb d a hd ha bl b bL hb hb.1)),
      ((sb d a hd ha b bh hb bH hb.2).trans ((sa' d bh hd bH al a aL ha ha.1).2 rfl)).trans
        ((sd' al bh aL bH d dh hd dH hd.2).1 rfl)⟩
  · exact ⟨((sd' al bl aL bL d dh hd dH hd.2).2 rfl).trans (((sa' d bl hd bL al a aL ha ha.1).1
      rfl).trans (sb d a hd ha bl b bL hb hb.1)),
      ((sb d a hd ha b bh hb bH hb.2).trans ((sa' d bh hd bH a ah ha aH ha.2).1 rfl)).trans
        ((sd' ah bh aH bH dl d dL hd hd.1).2 rfl)⟩
  · exact ⟨((sd' ah bl aH bL d dh hd dH hd.2).2 rfl).trans (((sa' d bl hd bL a ah ha aH ha.2).2
      rfl).trans (sb d a hd ha bl b bL hb hb.1)),
      ((sb d a hd ha b bh hb bH hb.2).trans ((sa' d bh hd bH al a aL ha ha.1).2 rfl)).trans
        ((sd' al bh aL bH dl d dL hd hd.1).2 rfl)⟩

/-! ## `gradCorner` and `lensGradIv` -/

variable {α : Type} [DirArith α] [DirArithModel α]

theorem derivCorner_lo_sound {d a b : α} (hd : 0 ≤ val d) (ha : 0 ≤ val a) :
    Lo (derivCorner d a b true) (2 * val a * angH (val a) (val d) (val b)) := by
  unfold derivCorner
  simp only [if_true]
  have t := lo_mul (lo_chk a) (angLoZ_sound (zcLo_sound (R := b) ha hd) (angH_nonneg _ _ _)) ha
    (angH_nonneg _ _ _)
  exact (lo_add t t).mono (le_of_eq (by ring))

theorem derivCorner_hi_sound {d a b : α} (hd : 0 ≤ val d) (ha : 0 ≤ val a) :
    Hi (derivCorner d a b false) (2 * val a * angH (val a) (val d) (val b)) := by
  unfold derivCorner
  simp only [Bool.false_eq_true, if_false]
  have t := hi_mul (hi_chk a) (angHiZ_sound (zcHi_sound (R := b) ha hd) (angH_le_pi _ _ _)) ha
    (angH_nonneg _ _ _)
  exact (hi_add t t).mono (le_of_eq (by ring))

theorem fA_eq_angH {d a b : ℝ} (hc : LensCross a b d) :
    2 * a * angH a d b = fA d a b := by
  unfold fA; rw [angH_eq_lensAng hc.1 hc.rho_pos hc.2.1.le]

/-- **`gradCorner`**: on a box of crossing points with the signs of `hAD` and `hAA` given by
`sd`, `sa`, an enclosure `cur` of `2aα` stays an enclosure. -/
theorem gradCorner_sound {dl dh al ah bl bh : α} {sd sa : Int} {cur : Ival α}
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hsd : SignOn sd (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => hAD a b d))
    (hsa : SignOn sa (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => hAA a b d))
    (hsd3 : sd = 1 ∨ sd = -1 ∨ sd = 0) (hsa3 : sa = 1 ∨ sa = -1 ∨ sa = 0) {d a b : ℝ}
    (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b)
    (hcur : Encl cur (fA d a b)) : Encl (gradCorner dl dh al ah bl bh sd sa cur) (fA d a b) := by
  unfold gradCorner
  by_cases hc : (decide (sd ≠ 0) && decide (sa ≠ 0)) = true
  · rw [if_pos hc]
    dsimp only
    simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    have rd : sd = 1 ∨ sd = -1 := by
      rcases hsd3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hc.1
    have ra : sa = 1 ∨ sa = -1 := by
      rcases hsa3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hc.2
    have C := fA_corner hbox hsd hsa rd ra hp
    simp only [← val_ite] at C
    obtain ⟨hd, ha, hb⟩ := hp
    have md : ∀ c : Prop, ∀ [Decidable c], val (if c then dh else dl) ∈ Icc (val dl) (val dh) ∧
        val (if c then dl else dh) ∈ Icc (val dl) (val dh) := by
      intro c _
      split_ifs
      · exact ⟨⟨hd.1.trans hd.2, le_rfl⟩, ⟨le_rfl, hd.1.trans hd.2⟩⟩
      · exact ⟨⟨le_rfl, hd.1.trans hd.2⟩, ⟨hd.1.trans hd.2, le_rfl⟩⟩
    have ma : ∀ c : Prop, ∀ [Decidable c], val (if c then al else ah) ∈ Icc (val al) (val ah) ∧
        val (if c then ah else al) ∈ Icc (val al) (val ah) := by
      intro c _
      split_ifs
      · exact ⟨⟨le_rfl, ha.1.trans ha.2⟩, ⟨ha.1.trans ha.2, le_rfl⟩⟩
      · exact ⟨⟨ha.1.trans ha.2, le_rfl⟩, ⟨le_rfl, ha.1.trans ha.2⟩⟩
    have bL : val bl ∈ Icc (val bl) (val bh) := ⟨le_rfl, hb.1.trans hb.2⟩
    have bH : val bh ∈ Icc (val bl) (val bh) := ⟨hb.1.trans hb.2, le_rfl⟩
    have c1 := hbox _ _ _ ⟨(md (sd < 0)).1, (ma (sa > 0)).1, bL⟩
    have c2 := hbox _ _ _ ⟨(md (sd < 0)).2, (ma (sa > 0)).2, bH⟩
    apply encl_of_lo_hi
    · refine lo_max (lo_hi_of_encl hcur).1 ((derivCorner_lo_sound c1.rho_pos.le c1.1.le).mono ?_)
      rw [fA_eq_angH c1]
      exact C.1
    · refine hi_min (lo_hi_of_encl hcur).2 ((derivCorner_hi_sound c2.rho_pos.le c2.1.le).mono ?_)
      rw [fA_eq_angH c2]
      exact C.2
  · rw [if_neg hc]
    exact hcur

theorem hAD_swap (a b d : ℝ) : hAD b a d = hBD a b d := by
  unfold hAD hBD; rw [lensP_comm]; ring

theorem hAA_swap (a b d : ℝ) : hAA b a d = hBB a b d := by
  unfold hAA hBB; rw [lensP_comm]; ring

theorem sgnI_mem (I : Ival α) : sgnI I = 1 ∨ sgnI I = -1 ∨ sgnI I = 0 := (sgnI_spec I).2.2

/-- **`lensGradIv` encloses the three clamped partial derivatives** of `hasDerivAt_lens_clamp`
at every point of the box with `a, b, d > 0` (`lensGradBase_sound` with the corner rule). -/
theorem lensGradIv_sound {dl0 dh0 al ah bl bh : α} {d a b : ℝ} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (fdh : isFin dh0 = true) (hdl : isFin dl0 = true → val dl0 ≤ d) (hdh : d ≤ val dh0)
    (ha : a ∈ Icc (val al) (val ah)) (hb : b ∈ Icc (val bl) (val bh)) (ha0 : 0 < a)
    (hb0 : 0 < b) (hd0 : 0 < d) :
    Encl (lensGradIv dl0 dh0 al ah bl bh).1 (-2 * a * √(1 - lensCos a b d ^ 2)) ∧
      Encl (lensGradIv dl0 dh0 al ah bl bh).2.1 (2 * a * Real.arccos (lensCos a b d)) ∧
      Encl (lensGradIv dl0 dh0 al ah bl bh).2.2 (2 * b * Real.arccos (lensCos b a d)) := by
  have B := lensGradBase_sound fal fah fbl fbh fdh hdl hdh ha hb ha0 hb0 hd0
  unfold lensGradIv
  dsimp only
  split_ifs with h1
  · simp only [beq_iff_eq] at h1
    rcases hH : hessFromAngles (lensAngles (clampLo dl0) (clampHi dh0) al ah bl bh) with _ | H
    · exact B
    · dsimp only
      have hbox : ∀ d' a' b', InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah)
          (val bl) (val bh) d' a' b' → LensCross a' b' d' := fun d' a' b' hp =>
        ((lensReg_sound fal fah fbl fbh (fun _ => hp.1.1) (fun _ => hp.1.2) hp.2.1
          hp.2.2).2.1 h1).1
      have R1 := (lensReg_sound fal fah fbl fbh (fun _ => (by
        have := (lensReg_sound fal fah fbl fbh (d := d) (a := a) (b := b)
          (fun hf => clampLo_le hf hdl hd0.le) (fun hf => clampHi_ge hf hdh hd0.le) ha hb).2.1 h1
        exact clampLo_le this.2.2.2.1 hdl hd0.le)) (fun hf => clampHi_ge hf hdh hd0.le) ha hb).2.1 h1
      obtain ⟨-, hal, hbl, fdl, fdh', hdl0⟩ := R1
      have hE : ∀ d' a' b', InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah)
          (val bl) (val bh) d' a' b' → HessEncl H a' b' d' := fun d' a' b' hp => by
        obtain ⟨hA, hB', hG⟩ := lensAngles_sound fdl fdh' fal fah fbl fbh hal.le hbl.le hdl0
          hp.1 hp.2.1 hp.2.2 (hbox d' a' b' hp)
        exact hessFromAngles_sound (hbox d' a' b' hp) hA hB' hG hH
      have hp : InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah) (val bl)
          (val bh) d a b := ⟨⟨clampLo_le fdl hdl hd0.le, clampHi_ge fdh' hdh hd0.le⟩, ha, hb⟩
      refine ⟨B.1, ?_, ?_⟩
      · have := gradCorner_sound (cur := (lensGradBase dl0 dh0 al ah bl bh).2.1) hbox
          (sgnI_signOn fun d' a' b' hp' => (hE d' a' b' hp').2.1)
          (sgnI_signOn fun d' a' b' hp' => (hE d' a' b' hp').2.2.2.1)
          (sgnI_mem _) (sgnI_mem _) hp (B.2.1.congr rfl)
        exact this
      · have hbox' : ∀ d' x y, InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val bl) (val bh)
            (val al) (val ah) d' x y → LensCross x y d' := fun d' x y hp' =>
          (hbox d' y x ⟨hp'.1, hp'.2.2, hp'.2.1⟩).symm
        have := gradCorner_sound (cur := (lensGradBase dl0 dh0 al ah bl bh).2.2) hbox'
          (sgnI_signOn fun d' x y hp' => by
            rw [hAD_swap]; exact (hE d' y x ⟨hp'.1, hp'.2.2, hp'.2.1⟩).2.2.1)
          (sgnI_signOn fun d' x y hp' => by
            rw [hAA_swap]; exact (hE d' y x ⟨hp'.1, hp'.2.2, hp'.2.1⟩).2.2.2.2.2)
          (sgnI_mem _) (sgnI_mem _) ⟨hp.1, hp.2.2, hp.2.1⟩ (B.2.2.congr rfl)
        exact this
  · exact B

end Lens

end Gap2

end

end TSPConstantL2
