/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Arcs
import TSPCheckL2.Gap2.Area
import TSPConstant.Geom.Lens
import TSPConstantL2.Gap2Cert.AtanFastEq

/-!
# Soundness of `gPt`, `aLo`, `aHi`, `koSure`, `koNever` (`TSPCheckL2/Gap2/Area.lean`)

`LevelValid L κ c t`: the four intervals enclose `1/κ`, `1/κ - 1`, `-c - t`, `(-c - t)/κ`.
Then `gPt` encloses `g_{r₃}(r₃ + u)`, `aLo ≤ A(r₃, u) ≤ aHi` (`Aform` of `Arcs.lean`, by
`Aform_eq`: `A = π S² - Λ(S, r₃, r₃ + u)` with `S = max(g, 0)`), and `koSure`, `koNever` decide
`o ∈ X` (`origin_mem_gdisk_iff`). `Aform_box_hi` is the upper half of Lemma A on a box.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC gPt rhoPt aLo aHi koSure koNever)
open TSPConstant.DirArithModel (val)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The level constants are enclosed. -/
def LevelValid (L : LevelC α) (κ c t : ℝ) : Prop :=
  Encl L.ik (1 / κ) ∧ Encl L.k1 (1 / κ - 1) ∧ Encl L.ct (-c - t) ∧ Encl L.w0 ((-c - t) / κ)

theorem gPt_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (u r3 : α) :
    Encl (gPt L u r3) (Overlap.gR κ c t (val r3) (val r3 + val u)) :=
  ((((Encl.point r3).add (Encl.point u)).add hL.2.2.1).mul hL.1).sub (Encl.point r3) |>.congr
    (by unfold Overlap.gR; ring)

theorem rhoPt_encl (u r3 : α) : Encl (rhoPt u r3) (val r3 + val u) :=
  (Encl.point r3).add (Encl.point u)

/-- `A = π S² - Λ(S, r₃, r₃ + u)` with `S = max(g, 0)`. -/
theorem Aform_eq (κ c t r3 u : ℝ) :
    Aform κ c t r3 u = Real.pi * max (Overlap.gR κ c t r3 (r3 + u)) 0 ^ 2 -
      lens (max (Overlap.gR κ c t r3 (r3 + u)) 0) r3 (r3 + u) := by
  unfold Aform
  congr 1
  rw [lens_comm]
  rcases le_total (Overlap.gR κ c t r3 (r3 + u)) 0 with h | h
  · rw [max_eq_right h, lens_of_nonpos_left h, lens_of_nonpos_left le_rfl]
  · rw [max_eq_left h]

theorem lo_of_encl {I : Ival α} {x : ℝ} (h : Encl I x) : Lo (I.lo, I.ok) x := fun hok =>
  ⟨h.fin_lo hok, h.lo_le hok⟩

theorem hi_of_encl {I : Ival α} {x : ℝ} (h : Encl I x) : Hi (I.hi, I.ok) x := fun hok =>
  ⟨h.fin_hi hok, h.le_hi hok⟩

/-- **`aLo`** is a lower bound of `A(r₃, u)`. -/
theorem aLo_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (u r3 : α) :
    Lo (aLo L u r3) (Aform κ c t (val r3) (val u)) := by
  unfold aLo
  dsimp only
  rw [AF.diffLoF_fun]
  rw [Aform_eq]
  exact Lens.diffLo_sound ((lo_of_encl (gPt_encl hL u r3)).mono (le_max_left _ _))
    (hi_chk r3) (lo_of_encl (rhoPt_encl u r3)) (le_max_right _ _)

/-- **`aHi`** is an upper bound of `A(r₃, u)` for `r₃ + u ≥ 0`. -/
theorem aHi_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (u r3 : α)
    (h0 : 0 ≤ val r3 + val u) : Hi (aHi L u r3) (Aform κ c t (val r3) (val u)) := by
  unfold aHi
  dsimp only
  rw [AF.diffHiF_fun]
  rw [Aform_eq]
  refine Lens.diffHi_sound ?_ (lo_chk r3) (hi_of_encl (rhoPt_encl u r3)) (le_max_right _ _) h0
  intro hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  obtain ⟨f1, f2, f3, v⟩ := DirArithModel.maxChk_spec h2
  refine ⟨f3, ?_⟩
  rw [v]
  exact max_le_max ((gPt_encl hL u r3).le_hi h1) (DirArithModel.zero_le_val_zeroUp f2)

/-- `koSure` certifies `g - ρ ≥ 0`. -/
theorem koSure_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) {u r3 : α}
    (h : koSure L u r3 = true) :
    val r3 + val u ≤ Overlap.gR κ c t (val r3) (val r3 + val u) := by
  have := Encl.nonneg_of_certNonneg ((gPt_encl hL u r3).sub (rhoPt_encl u r3)) h
  linarith

/-- `koNever` certifies `g - ρ < 0`. -/
theorem koNever_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) {u r3 : α}
    (h : koNever L u r3 = true) :
    Overlap.gR κ c t (val r3) (val r3 + val u) < val r3 + val u := by
  have := Encl.pos_of_certPos ((gPt_encl hL u r3).sub (rhoPt_encl u r3)).neg h
  linarith

/-- **Lemma A on a box, upper half**: `A(r₃, u) ≤ A(r₃^{hi}, u_b)`. -/
theorem Aform_box_hi {κ c t r3 r3hi u ub : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hk : Real.pi ^ 2 / 12 ≤ 1 / κ - 1) (hk2 : 1 / κ - 1 < 2) (hr : 0 < r3) (h2 : r3 ≤ r3hi)
    (hu : 0 ≤ u) (h4 : u ≤ ub) : Aform κ c t r3 u ≤ Aform κ c t r3hi ub := by
  have h := (Overlap.lemmaA_box (θ := 0) (c := c) (t := t) hκ hκ1 hk hk2 hr le_rfl h2 hu le_rfl
    h4).2
  rwa [Overlap.volume_real_sdiff_eq (by linarith) hr.le,
    Overlap.volume_real_sdiff_eq (by linarith) (by linarith)] at h

end Gap2

end

end TSPConstantL2
