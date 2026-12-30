/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensReal
import TSPCheckL2.Gap2.LensAng
import TSPConstant.Num.IntervalSound
import TSPConstant.Num.ElemSound
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Geom.Lens
import TSPConstantL2.Gap2Cert.AtanFastEq

/-!
# Soundness of the half-angle enclosures (`TSPCheckL2/Gap2/LensAng.lean`)

The bounds of `z = tan(H/2)` are read through `2 arctan`: `ZLo z H` (`none`: `H ≥ π`; `some p`:
`2 arctan p ≤ H`) and `ZHi z H` (`none`: no bound; `some p`: `H ≤ 2 arctan p`).

* `zcLo_sound`, `zcHi_sound`: the bounds at a point; `zcritHi_sound`: the edge maximum;
  `edgeMono_sound`: the certified sign of the edge derivative;
* `zLoBox_sound`, `zHiBox_sound`: Proposition H over a box (`angH_corner_lo`, `angH_exit`,
  `angH_edge`, `angH_le_crit` of `LensReal.lean`);
* `halfAngC_sound`: `halfAngC` encloses `angH ρ r R` at every point of the box;
* `zRangeP_sound`: the `z`-range of a box;
* `angFromZ_sound`, `cosFromZ_sound`, `sinFromZ_sound`, `cscFromZ_sound`, `cotFromZ_sound`: the
  angle, `cos H`, `sin H`, `1/sin H`, `cos H/sin H` from a `z`-range.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Lens

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheck.Elem TSPCheckL2.Gap2.LensJ

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Semantics of the bounds of `z` -/

/-- `z` is a lower bound of `tan(H/2)`, read as `2 arctan z ≤ H`; `none` means `H ≥ π`. -/
def ZLo (z : ZB α) (H : ℝ) : Prop :=
  match z with
  | none => Real.pi ≤ H
  | some p => p.2 = true → isFin p.1 = true ∧ 2 * Real.arctan (val p.1) ≤ H

/-- `z` is an upper bound of `tan(H/2)`, read as `H ≤ 2 arctan z`; `none` is no bound. -/
def ZHi (z : ZB α) (H : ℝ) : Prop :=
  match z with
  | none => True
  | some p => p.2 = true → isFin p.1 = true ∧ H ≤ 2 * Real.arctan (val p.1)

/-- A set flag means a finite value. -/
def FinZ (z : ZB α) : Prop := ∀ p, z = some p → p.2 = true → isFin p.1 = true

theorem two_arctan_lt_pi (x : ℝ) : 2 * Real.arctan x < Real.pi := by
  have := Real.arctan_lt_pi_div_two x; linarith

theorem two_arctan_mono {x y : ℝ} (h : x ≤ y) : 2 * Real.arctan x ≤ 2 * Real.arctan y := by
  have := Real.arctan_strictMono.monotone h; linarith

theorem two_arctan_nonpos {x : ℝ} (h : x ≤ 0) : 2 * Real.arctan x ≤ 0 := by
  have := two_arctan_mono h; simpa using this

theorem two_arctan_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * Real.arctan x := by
  have := two_arctan_mono h; simpa using this

theorem finZ_none : FinZ (none : ZB α) := fun _ h => by cases h

theorem ZLo.finZ {z : ZB α} {H : ℝ} (h : ZLo z H) : FinZ z := by
  rintro p rfl hp; exact (h hp).1

theorem ZHi.finZ {z : ZB α} {H : ℝ} (h : ZHi z H) : FinZ z := by
  rintro p rfl hp; exact (h hp).1

theorem ZLo.of_pi_le {z : ZB α} {H : ℝ} (hf : FinZ z) (h : Real.pi ≤ H) : ZLo z H := by
  rcases z with _ | p
  · exact h
  · intro hp; exact ⟨hf p rfl hp, (two_arctan_lt_pi _).le.trans h⟩

theorem ZLo.mono {z : ZB α} {H H' : ℝ} (h : ZLo z H) (hH : H ≤ H') : ZLo z H' := by
  rcases z with _ | p
  · exact (show Real.pi ≤ H from h).trans hH
  · intro hp; exact ⟨(h hp).1, (h hp).2.trans hH⟩

theorem ZHi.anti {z : ZB α} {H H' : ℝ} (h : ZHi z H) (hH : H' ≤ H) : ZHi z H' := by
  rcases z with _ | p
  · trivial
  · intro hp; exact ⟨(h hp).1, hH.trans (h hp).2⟩

theorem finZ_zminB {a b : ZB α} (ha : FinZ a) (hb : FinZ b) : FinZ (zminB a b) := by
  rintro p hp hp2
  rcases a with _ | ⟨a1, a2⟩ <;> rcases b with _ | ⟨b1, b2⟩ <;> simp only [zminB] at hp
  · cases hp
  · exact hb p hp hp2
  · exact ha p hp hp2
  · cases hp
    split_ifs at hp2 ⊢ with h1 h2 h3
    · exact ha _ rfl hp2
    · exact hb _ rfl hp2

theorem finZ_zmaxB {a b : ZB α} (ha : FinZ a) (hb : FinZ b) : FinZ (zmaxB a b) := by
  rintro p hp hp2
  rcases a with _ | ⟨a1, a2⟩ <;> rcases b with _ | ⟨b1, b2⟩ <;> simp only [zmaxB] at hp
  · cases hp
  · cases hp
  · cases hp
  · cases hp
    split_ifs at hp2 ⊢ with h1 h2 h3
    · exact hb _ rfl hp2
    · exact ha _ rfl hp2

/-- The minimum of two lower bounds is a lower bound of what either bounds. -/
theorem zminB_lo {a b : ZB α} {x : ℝ} (ha : FinZ a) (hb : FinZ b) (h : ZLo a x ∨ ZLo b x) :
    ZLo (zminB a b) x := by
  rcases a with _ | ⟨a1, a2⟩ <;> rcases b with _ | ⟨b1, b2⟩
  · simp only [zminB]; rcases h with h | h <;> exact h
  · simp only [zminB]; rcases h with h | h
    · exact ZLo.of_pi_le hb h
    · exact h
  · simp only [zminB]; rcases h with h | h
    · exact h
    · exact ZLo.of_pi_le ha h
  · simp only [zminB]
    intro hp
    split_ifs at hp ⊢ with h1 h2 h3
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨ha2, hb2⟩, hfa⟩, hfb⟩ := h1
      refine ⟨hfa, ?_⟩
      rcases h with h | h
      · exact (h ha2).2
      · exact (two_arctan_mono (le_sound a1 b1 hfa hfb h2)).trans (h hb2).2
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨ha2, hb2⟩, hfa⟩, hfb⟩ := h1
      refine ⟨hfb, ?_⟩
      rcases h with h | h
      · exact (two_arctan_mono (le_sound b1 a1 hfb hfa h3)).trans (h ha2).2
      · exact (h hb2).2

/-- The maximum of two upper bounds is an upper bound of what either bounds. -/
theorem zmaxB_hi {a b : ZB α} {x : ℝ} (h : ZHi a x ∨ ZHi b x) : ZHi (zmaxB a b) x := by
  rcases a with _ | ⟨a1, a2⟩ <;> rcases b with _ | ⟨b1, b2⟩
  · trivial
  · trivial
  · trivial
  · simp only [zmaxB]
    intro hp
    split_ifs at hp ⊢ with h1 h2 h3
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨ha2, hb2⟩, hfa⟩, hfb⟩ := h1
      refine ⟨hfb, ?_⟩
      rcases h with h | h
      · exact (h ha2).2.trans (two_arctan_mono (le_sound a1 b1 hfa hfb h2))
      · exact (h hb2).2
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨ha2, hb2⟩, hfa⟩, hfb⟩ := h1
      refine ⟨hfa, ?_⟩
      rcases h with h | h
      · exact (h ha2).2
      · exact (h hb2).2.trans (two_arctan_mono (le_sound b1 a1 hfb hfa h3))

/-! ## Tests -/

theorem isZ_spec {x : α} (h : isZ x = true) : isFin x = true ∧ val x ≤ 0 := by
  obtain ⟨hx, h0, hle⟩ := leFin_sound h
  exact ⟨hx, hle.trans (val_zeroDn_le h0)⟩

theorem ltC_spec {x y : α} (h : ltC x y = true) :
    isFin x = true ∧ isFin y = true ∧ val x < val y := by
  simp only [ltC, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hp⟩ := h
  obtain ⟨hf, hv⟩ := isPos_sound hp
  have := subDn_le y x hy hx hf
  exact ⟨hx, hy, by linarith⟩

theorem zeroOK_spec (h : zeroOK (α := α) = true) :
    isFin (zeroDn : α) = true ∧ val (zeroDn : α) = 0 ∧ isFin (zeroUp : α) = true ∧
      val (zeroUp : α) = 0 := by
  obtain ⟨hu, hd, hle⟩ := leFin_sound h
  have h1 := val_zeroDn_le hd
  have h2 := zero_le_val_zeroUp hu
  exact ⟨hd, by linarith, hu, by linarith⟩

theorem isNegC_spec {x : α} (h : isNegC x = true) : isFin x = true ∧ val x < 0 := by
  simp only [isNegC, Bool.and_eq_true] at h
  obtain ⟨hx, hp⟩ := h
  obtain ⟨-, hv⟩ := isPos_sound hp
  rw [(val_neg x hx).2] at hv
  exact ⟨hx, by linarith⟩

theorem clampLo_spec {x : α} {y : ℝ} (hz : zeroOK (α := α) = true)
    (hxy : isFin x = true → val x ≤ y) (hy : 0 ≤ y) :
    isFin (clampLo x) = true ∧ 0 ≤ val (clampLo x) ∧ val (clampLo x) ≤ y := by
  unfold clampLo
  split_ifs with h
  · obtain ⟨hf, h0⟩ := isNonneg_sound h
    exact ⟨hf, h0, hxy hf⟩
  · obtain ⟨hd, hd0, -, -⟩ := zeroOK_spec hz
    exact ⟨hd, hd0.ge, hd0 ▸ hy⟩

theorem clampHi_spec {x : α} {y : ℝ} (hz : zeroOK (α := α) = true) (hx : isFin x = true)
    (hxy : y ≤ val x) (hy : 0 ≤ y) : isFin (clampHi x) = true ∧ y ≤ val (clampHi x) := by
  unfold clampHi
  split_ifs with h
  · obtain ⟨-, hx0⟩ := isZ_spec h
    obtain ⟨-, -, hu, hu0⟩ := zeroOK_spec hz
    exact ⟨hu, by rw [hu0]; linarith⟩
  · exact ⟨hx, hxy⟩

theorem lo_le_of {p : α × Bool} {x : ℝ} (h : Lo p x) (hp : p.2 = true) : val p.1 ≤ x := (h hp).2

theorem le_hi_of {p : α × Bool} {x : ℝ} (h : Hi p x) (hp : p.2 = true) : x ≤ val p.1 := (h hp).2

/-! ## Set flags mean finite values -/

/-- A set flag means a finite value. -/
def FinB (p : α × Bool) : Prop := p.2 = true → isFin p.1 = true

theorem finB_chk (x : α) : FinB (chk x) := fun h => h

theorem finB_zLo : FinB (zLo : α × Bool) := finB_chk _

theorem finB_zHi : FinB (zHi : α × Bool) := finB_chk _

theorem finB_of_lo {p : α × Bool} {x : ℝ} (h : Lo p x) : FinB p := fun hp => (h hp).1

theorem finB_of_hi {p : α × Bool} {x : ℝ} (h : Hi p x) : FinB p := fun hp => (h hp).1

theorem finB_maxLo {a b : α × Bool} (ha : FinB a) (hb : FinB b) : FinB (maxLo a b) := by
  unfold maxLo; split_ifs
  · exact hb
  · exact ha
  · exact ha
  · exact hb

theorem finB_minHi {a b : α × Bool} (ha : FinB a) (hb : FinB b) : FinB (minHi a b) := by
  unfold minHi; split_ifs
  · exact ha
  · exact hb
  · exact ha
  · exact hb

theorem finB_sqrtLo (a : α × Bool) : FinB (sqrtLo a) := by
  unfold sqrtLo; split_ifs
  · intro h; simp only [Bool.and_eq_true] at h; exact h.2
  · exact finB_zLo

theorem finB_divHi (a b : α × Bool) : FinB (divHi a b) := by
  unfold divHi; split_ifs
  · intro h; simp only [Bool.and_eq_true] at h; exact h.2
  · intro h; simp at h

/-! ## Bounds at a point -/

/-- `zcLo` is a lower bound of the angle at the point. -/
theorem zcLo_sound {ρ r R : α} (hρ : 0 ≤ val ρ) (hr : 0 ≤ val r) :
    ZLo (zcLo ρ r R) (angH (val ρ) (val r) (val R)) := by
  have hf3 : Hi (subHi (addHi (chk ρ) (chk r)) (chk R)) (val ρ + val r - val R) :=
    hi_sub (hi_add (hi_chk ρ) (hi_chk r)) (lo_chk R)
  have hf4 : Hi (addHi (addHi (chk ρ) (chk r)) (chk R)) (val ρ + val r + val R) :=
    hi_add (hi_add (hi_chk ρ) (hi_chk r)) (hi_chk R)
  have hf1 : Lo (subLo (addLo (chk R) (chk r)) (chk ρ)) (val R + val r - val ρ) :=
    lo_sub (lo_add (lo_chk R) (lo_chk r)) (hi_chk ρ)
  have hf2 : Lo (subLo (addLo (chk R) (chk ρ)) (chk r)) (val R + val ρ - val r) :=
    lo_sub (lo_add (lo_chk R) (lo_chk ρ)) (hi_chk r)
  unfold zcLo
  dsimp only
  split_ifs with h3 h12
  · simp only [Bool.and_eq_true] at h3
    have := le_hi_of hf3 h3.1
    have := (nonpos_spec h3.2).2
    show Real.pi ≤ _
    rw [angH_of_whole (by linarith)]
  · simp only [Bool.and_eq_true] at h12
    obtain ⟨⟨⟨hfl1, hfl2⟩, hp1⟩, hp2⟩ := h12
    have e1 := lo_le_of hf1 hfl1
    have e2 := lo_le_of hf2 hfl2
    have p1 := (pos_spec hp1).2
    have p2 := (pos_spec hp2).2
    have hR : 0 ≤ val R := by linarith
    have hmid : |val ρ - val r| ≤ val R := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    by_cases hw : val ρ + val r ≤ val R
    · refine ZLo.of_pi_le ?_ (by rw [angH_of_whole hw])
      rintro p hp hp2
      cases hp
      exact finB_maxLo (finB_sqrtLo _) finB_zLo hp2
    · push Not at hw
      have hpos3 : 0 < val ρ + val r - val R := by linarith
      rw [angH_eq_two_arctan hρ hr hmid hw, tz_cC_eq (pos_of_mid hρ hr hmid hw).1
        (pos_of_mid hρ hr hmid hw).2 hw hR]
      have hX : Lo (maxLo (sqrtLo (divLo (mulLo (subLo (addLo (chk R) (chk r)) (chk ρ))
          (subLo (addLo (chk R) (chk ρ)) (chk r))) (mulHi (subHi (addHi (chk ρ) (chk r)) (chk R))
          (addHi (addHi (chk ρ) (chk r)) (chk R))))) zLo)
          (√((val R + val r - val ρ) * (val R + val ρ - val r) /
            ((val ρ + val r - val R) * (val ρ + val r + val R)))) :=
        lo_max (lo_sqrt (lo_div (lo_mul hf1 hf2 (by linarith) (by linarith))
          (hi_mul hf3 hf4 hpos3.le (by linarith)) (by nlinarith) (mul_pos hpos3 (by linarith))))
          (lo_zLo (Real.sqrt_nonneg _))
      intro hp
      exact ⟨(hX hp).1, two_arctan_mono (hX hp).2⟩
  · intro hp
    have := lo_zLo (α := α) (x := 0) le_rfl hp
    exact ⟨this.1, (two_arctan_nonpos this.2).trans (angH_nonneg _ _ _)⟩

/-- `zcHi` is an upper bound of the angle at the point. -/
theorem zcHi_sound {ρ r R : α} (hρ : 0 ≤ val ρ) (hr : 0 ≤ val r) :
    ZHi (zcHi ρ r R) (angH (val ρ) (val r) (val R)) := by
  have hf1 : Hi (subHi (addHi (chk R) (chk r)) (chk ρ)) (val R + val r - val ρ) :=
    hi_sub (hi_add (hi_chk R) (hi_chk r)) (lo_chk ρ)
  have hf2 : Hi (subHi (addHi (chk R) (chk ρ)) (chk r)) (val R + val ρ - val r) :=
    hi_sub (hi_add (hi_chk R) (hi_chk ρ)) (lo_chk r)
  have hf3 : Lo (subLo (addLo (chk ρ) (chk r)) (chk R)) (val ρ + val r - val R) :=
    lo_sub (lo_add (lo_chk ρ) (lo_chk r)) (hi_chk R)
  have hf4 : Lo (addLo (addLo (chk ρ) (chk r)) (chk R)) (val ρ + val r + val R) :=
    lo_add (lo_add (lo_chk ρ) (lo_chk r)) (lo_chk R)
  unfold zcHi
  dsimp only
  split_ifs with hneg h3 hden hnn
  · intro hp
    have hz := hi_zHi (α := α) (x := 0) le_rfl hp
    refine ⟨hz.1, ?_⟩
    have h0 : angH (val ρ) (val r) (val R) = 0 := by
      apply angH_of_empty hρ hr
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hneg
      rcases hneg with ⟨hfl, hn⟩ | ⟨hfl, hn⟩
      · have := le_hi_of hf1 hfl
        have := (isNegC_spec hn).2
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · have := le_hi_of hf2 hfl
        have := (isNegC_spec hn).2
        exact lt_of_lt_of_le (show val R < -(val ρ - val r) by linarith) (neg_le_abs _)
    rw [h0]
    exact two_arctan_nonneg hz.2
  · intro hp
    simp only [Bool.and_eq_true] at h3
    have e3 := lo_le_of hf3 h3.1
    have p3 := (pos_spec h3.2).2
    have hlt : val R < val ρ + val r := by linarith
    by_cases hmid : |val ρ - val r| ≤ val R
    · have hR : 0 ≤ val R := (abs_nonneg _).trans hmid
      obtain ⟨hρ0, hr0⟩ := pos_of_mid hρ hr hmid hlt
      have q1 : 0 ≤ val R + val r - val ρ := by linarith [le_abs_self (val ρ - val r)]
      have q2 : 0 ≤ val R + val ρ - val r := by linarith [neg_le_abs (val ρ - val r)]
      rw [angH_eq_two_arctan hρ hr hmid hlt, tz_cC_eq hρ0 hr0 hlt hR]
      have hv := hi_sqrt (hi_div (hi_mul hf1 hf2 q1 q2)
        (lo_mul hf3 hf4 (by linarith) (by linarith)) (mul_nonneg q1 q2))
        (div_nonneg (mul_nonneg q1 q2) (mul_nonneg (by linarith) (by linarith)))
      exact ⟨(hv hp).1, two_arctan_mono (hv hp).2⟩
    · push Not at hmid
      rw [angH_of_empty hρ hr hmid]
      exact ⟨(nonneg_spec hnn).1, two_arctan_nonneg (nonneg_spec hnn).2⟩
  · intro hp; simp at hp
  · trivial
  · trivial

/-- `zcritHi v R` bounds the angle on the line where one radius is `v`. -/
theorem zcritHi_sound {v R : α} {w : ℝ} (hw : 0 < w) :
    ZHi (zcritHi v R) (angH (val v) w (val R)) := by
  unfold zcritHi
  dsimp only
  split_ifs with hc hd
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨hRv, hR0⟩ := hc
    obtain ⟨-, -, hle⟩ := leC_spec hRv
    have hR := (nonneg_spec hR0).2
    have ha : Lo (maxLo (subLo (chk v) (chk R)) zLo) (val v - val R) :=
      lo_max (lo_sub (lo_chk v) (hi_chk R)) (lo_zLo (by linarith))
    have hp : Lo (maxLo (mulLo (maxLo (subLo (chk v) (chk R)) zLo) (addLo (chk v) (chk R))) zLo)
        (val v ^ 2 - val R ^ 2) :=
      (lo_max (lo_mul ha (lo_add (lo_chk v) (lo_chk R)) (by linarith) (by linarith))
        (lo_zLo (mul_nonneg (by linarith) (by linarith)))).mono (le_of_eq (by ring))
    have hsq := lo_max (lo_sqrt hp) (lo_zLo (α := α) (Real.sqrt_nonneg (val v ^ 2 - val R ^ 2)))
    have hq := hi_div (hi_chk R) (lo_add (lo_chk v) hsq) hR
    intro hfl
    exact ⟨(hq hfl).1, (angH_le_crit hw hR hle).trans (two_arctan_mono (hq hfl).2)⟩
  · trivial
  · trivial

/-- A successful `edgeMono` certifies the sign of `w² + (R - v)(R + v)` on `[wl, wh]`. -/
theorem edgeMono_sound {v wl wh R : α} (hwl : 0 ≤ val wl) (h : edgeMono v wl wh R = true) :
    (∀ x ∈ Icc (val wl) (val wh), 0 ≤ x ^ 2 + (val R - val v) * (val R + val v)) ∨
      (∀ x ∈ Icc (val wl) (val wh), x ^ 2 + (val R - val v) * (val R + val v) ≤ 0) := by
  have hp : Encl (((Ival.point R).sub (Ival.point v)).mul ((Ival.point R).add (Ival.point v)))
      ((val R - val v) * (val R + val v)) :=
    ((Encl.point R).sub (Encl.point v)).mul ((Encl.point R).add (Encl.point v))
  unfold edgeMono at h
  dsimp only at h
  set P := ((Ival.point R).sub (Ival.point v)).mul ((Ival.point R).add (Ival.point v)) with hP
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hfl, hnn⟩ | ⟨hfl, hnp⟩
  · left
    have hplo : Lo (P.lo, P.ok) ((val R - val v) * (val R + val v)) :=
      fun hok => ⟨(hp hok).1, (hp hok).2.2.1⟩
    have hgl := lo_add (lo_mul (lo_chk wl) (lo_chk wl) hwl hwl) hplo
    intro x hx
    have := (nonneg_spec hnn).2.trans (lo_le_of hgl hfl)
    nlinarith [hx.1]
  · right
    have hphi : Hi (P.hi, P.ok) ((val R - val v) * (val R + val v)) :=
      fun hok => ⟨(hp hok).2.1, (hp hok).2.2.2⟩
    intro x hx
    have hwh : 0 ≤ val wh := hwl.trans (hx.1.trans hx.2)
    have hgh := hi_add (hi_mul (hi_chk wh) (hi_chk wh) hwh hwh) hphi
    have := (le_hi_of hgh hfl).trans (nonpos_spec hnp).2
    have hx0 : 0 ≤ x := hwl.trans hx.1
    nlinarith [hx.2]

/-! ## Proposition H over a box -/

theorem angH_zero_anti {r rl R : ℝ} (hrl : 0 ≤ rl) (hr : rl ≤ r) :
    angH 0 r R ≤ angH 0 rl R := by
  by_cases h : r ≤ R
  · rw [angH_of_whole (by linarith), angH_of_whole (by linarith)]
  · push Not at h
    have h' : R < |0 - r| := by rw [zero_sub, abs_neg, abs_of_nonneg (hrl.trans hr)]; exact h
    rw [angH_of_empty le_rfl (hrl.trans hr) h']
    exact angH_nonneg _ _ _

/-- **Lower end of Proposition H**: on a box on which every arc is nonempty, `zLoBox` is a lower
bound of the angle. -/
theorem zLoBox_sound {ρl ρh rl rh R : α} {ρ r : ℝ} (hρl : 0 ≤ val ρl) (hrl : 0 ≤ val rl)
    (hρ : ρ ∈ Icc (val ρl) (val ρh)) (hr : r ∈ Icc (val rl) (val rh)) (hR : 0 ≤ val R)
    (h1 : val ρh - val rl ≤ val R) (h2 : val rh - val ρl ≤ val R) :
    ZLo (zLoBox ρl ρh rl rh R) (angH ρ r (val R)) := by
  have hρh : 0 ≤ val ρh := hρl.trans (hρ.1.trans hρ.2)
  have hrh : 0 ≤ val rh := hrl.trans (hr.1.trans hr.2)
  have c1 := zcLo_sound (R := R) hρl hrl
  have c2 := zcLo_sound (R := R) hρl hrh
  have c3 := zcLo_sound (R := R) hρh hrl
  have c4 := zcLo_sound (R := R) hρh hrh
  unfold zLoBox
  dsimp only
  have f1 : FinZ (if (isZ ρl || isZ rl) = true then none else zcLo ρl rl R) := by
    split_ifs
    · exact finZ_none
    · exact c1.finZ
  have f2 : FinZ (if isZ ρl = true then none else zcLo ρl rh R) := by
    split_ifs
    · exact finZ_none
    · exact c2.finZ
  have f3 : FinZ (if isZ rl = true then none else zcLo ρh rl R) := by
    split_ifs
    · exact finZ_none
    · exact c3.finZ
  have fall := finZ_zminB (finZ_zminB (finZ_zminB f1 f2) f3) c4.finZ
  rcases (hρl.trans hρ.1).eq_or_lt with hρ0 | hρ0
  · refine ZLo.of_pi_le fall ?_
    have : val ρl = 0 := le_antisymm (hρ0 ▸ hρ.1) hρl
    rw [← hρ0, angH_of_whole (by linarith [hr.2])]
  rcases (hrl.trans hr.1).eq_or_lt with hr0 | hr0
  · refine ZLo.of_pi_le fall ?_
    have : val rl = 0 := le_antisymm (hr0 ▸ hr.1) hrl
    rw [← hr0, angH_of_whole (by linarith [hρ.2])]
  have nz : ∀ x : α, 0 < val x → isZ x = false := fun x hx => by
    cases h : isZ x
    · rfl
    · exact absurd (isZ_spec h).2 (not_le.2 hx)
  apply zminB_lo (finZ_zminB (finZ_zminB f1 f2) f3) c4.finZ
  rcases angH_corner_lo hρl hrl hρ hr hρ0 hr0 hR h1 h2 with ⟨p1, q1, k⟩ | ⟨p1, k⟩ | ⟨q1, k⟩ | k
  · left
    apply zminB_lo (finZ_zminB f1 f2) f3
    left
    apply zminB_lo f1 f2
    left
    rw [nz _ p1, nz _ q1]
    exact c1.mono k
  · left
    apply zminB_lo (finZ_zminB f1 f2) f3
    left
    apply zminB_lo f1 f2
    right
    rw [nz _ p1]
    exact c2.mono k
  · left
    apply zminB_lo (finZ_zminB f1 f2) f3
    right
    rw [nz _ q1]
    exact c3.mono k
  · right
    exact c4.mono k

theorem addCrit_keep {z : ZB α} {v wl wh R : α} {x : ℝ} (h : ZHi z x) :
    ZHi (addCrit z v wl wh R) x := by
  rcases z with _ | p
  · trivial
  · simp only [addCrit]
    split_ifs
    · exact h
    · exact zmaxB_hi (Or.inl h)

theorem addCrit_crit {z : ZB α} {v wl wh R : α} {x : ℝ} (h : ZHi (zcritHi v R) x)
    (hz : isZ v = false) (he : edgeMono v wl wh R = false) : ZHi (addCrit z v wl wh R) x := by
  rcases z with _ | p
  · trivial
  · simp only [addCrit, hz, he, Bool.false_or, Bool.false_eq_true, ite_false]
    exact zmaxB_hi (Or.inr h)

/-- **Upper end of Proposition H**: `zHiBox` is an upper bound of the angle at every point of the
box (lower ends `≥ 0`). -/
theorem zHiBox_sound {ρl ρh rl rh R : α} {ρ r : ℝ} (hρl : 0 ≤ val ρl) (hrl : 0 ≤ val rl)
    (hρ : ρ ∈ Icc (val ρl) (val ρh)) (hr : r ∈ Icc (val rl) (val rh)) :
    ZHi (zHiBox ρl ρh rl rh R) (angH ρ r (val R)) := by
  have hρh : 0 ≤ val ρh := hρl.trans (hρ.1.trans hρ.2)
  have hrh : 0 ≤ val rh := hrl.trans (hr.1.trans hr.2)
  have c1 := zcHi_sound (R := R) hρl hrl
  have c2 := zcHi_sound (R := R) hρl hrh
  have c3 := zcHi_sound (R := R) hρh hrl
  have c4 := zcHi_sound (R := R) hρh hrh
  set x := angH ρ r (val R) with hx
  have hρ0 : 0 ≤ ρ := hρl.trans hρ.1
  have hr0 : 0 ≤ r := hrl.trans hr.1
  have corner : ∀ z, (z = zcHi ρl rl R ∨ z = zcHi ρl rh R ∨ z = zcHi ρh rl R ∨
      z = zcHi ρh rh R) → ZHi z x → ZHi (zHiBox ρl ρh rl rh R) x := by
    intro z hz h
    unfold zHiBox
    dsimp only
    refine addCrit_keep (addCrit_keep (addCrit_keep (addCrit_keep ?_)))
    rcases hz with rfl | rfl | rfl | rfl
    · exact zmaxB_hi (Or.inl (zmaxB_hi (Or.inl (zmaxB_hi (Or.inl h)))))
    · exact zmaxB_hi (Or.inl (zmaxB_hi (Or.inl (zmaxB_hi (Or.inr h)))))
    · exact zmaxB_hi (Or.inl (zmaxB_hi (Or.inr h)))
    · exact zmaxB_hi (Or.inr h)
  have nz : ∀ y : α, 0 < val y → isZ y = false := fun y hy => by
    cases h : isZ y
    · rfl
    · exact absurd (isZ_spec h).2 (not_le.2 hy)
  by_cases hRn : val R < 0
  · have : x = 0 := angH_of_empty hρ0 hr0 (lt_of_lt_of_le hRn (abs_nonneg _))
    exact corner _ (Or.inl rfl) (c1.anti (this ▸ angH_nonneg _ _ _))
  push Not at hRn
  rcases hρ0.eq_or_lt with hρ0' | hρ0'
  · have e : val ρl = 0 := le_antisymm (hρ0' ▸ hρ.1) hρl
    refine corner _ (Or.inl rfl) (c1.anti ?_)
    rw [hx, ← hρ0', e]
    exact angH_zero_anti hrl hr.1
  rcases hr0.eq_or_lt with hr0' | hr0'
  · have e : val rl = 0 := le_antisymm (hr0' ▸ hr.1) hrl
    refine corner _ (Or.inl rfl) (c1.anti ?_)
    rw [hx, ← hr0', e, angH_comm, angH_comm 0 (val ρl)]
    exact angH_zero_anti hρl hρ.1
  rcases angH_exit hρl hrl hρ hr hρ0' hr0' hRn with ⟨e1, e2⟩ | ⟨p1, w, hw, hw0, k⟩ |
    ⟨q1, w, hw, hw0, k⟩
  · refine corner _ (Or.inl rfl) (c1.anti ?_)
    rw [e1, e2, angH_of_whole (by linarith)]
    exact angH_le_pi _ _ _
  · cases he : edgeMono ρl rl rh R
    · unfold zHiBox
      dsimp only
      refine addCrit_keep (addCrit_keep (addCrit_keep ?_))
      exact addCrit_crit ((zcritHi_sound hw0).anti k) (nz _ p1) he
    · have hE := angH_edge p1 hw hw0 hrl hRn
      rcases edgeMono_sound hrl he with hm | hm
      · exact corner _ (Or.inl rfl) (c1.anti (k.trans (hE.1 hm)))
      · exact corner _ (Or.inr (Or.inl rfl)) (c2.anti (k.trans (hE.2 hm)))
  · rw [angH_comm (val rl) w] at k
    cases he : edgeMono rl ρl ρh R
    · unfold zHiBox
      dsimp only
      refine addCrit_keep ?_
      exact addCrit_crit ((zcritHi_sound hw0).anti k) (nz _ q1) he
    · have hE := angH_edge q1 hw hw0 hρl hRn
      rcases edgeMono_sound hρl he with hm | hm
      · refine corner _ (Or.inl rfl) (c1.anti (k.trans ((hE.1 hm).trans_eq ?_)))
        exact angH_comm _ _ _
      · refine corner _ (Or.inr (Or.inr (Or.inl rfl))) (c3.anti (k.trans ((hE.2 hm).trans_eq ?_)))
        exact angH_comm _ _ _

/-! ## Angles from bounds of `z` -/

theorem angLoZ_sound {z : ZB α} {H : ℝ} (hz : ZLo z H) (h0 : 0 ≤ H) : Lo (angLoZ z) H := by
  rcases z with _ | p
  · exact piLo_sound.mono hz
  · simp only [angLoZ, AF.atanLoF_eq]
    have key : ∃ X, 0 ≤ X ∧
        Lo (if leC (zcap : α) p.1 = true then ((zcap : α), p.2) else p) X ∧
        2 * Real.arctan X ≤ H := by
      by_cases hp2 : p.2 = true
      · obtain ⟨hfin, hle⟩ := hz hp2
        split_ifs with hc
        · obtain ⟨hf1, -, hcl⟩ := leC_spec hc
          by_cases hnn : 0 ≤ val (zcap : α)
          · exact ⟨val zcap, hnn, fun _ => ⟨hf1, le_rfl⟩, (two_arctan_mono hcl).trans hle⟩
          · exact ⟨0, le_rfl, fun _ => ⟨hf1, by linarith⟩, by simpa using h0⟩
        · by_cases hnn : 0 ≤ val p.1
          · exact ⟨val p.1, hnn, fun _ => ⟨hfin, le_rfl⟩, hle⟩
          · exact ⟨0, le_rfl, fun _ => ⟨hfin, by linarith⟩, by simpa using h0⟩
      · refine ⟨0, le_rfl, ?_, by simpa using h0⟩
        split_ifs <;> intro h <;> simp_all
    obtain ⟨X, hX0, hXl, hXH⟩ := key
    generalize (if leC (zcap : α) p.1 = true then ((zcap : α), p.2) else p) = zl at hXl ⊢
    have ht := atanLo_sound hXl hX0
    have ha := (lo_add ht ht).mono (show Real.arctan X + Real.arctan X ≤ H by linarith)
    refine lo_max ?_ (lo_zLo h0)
    split_ifs with hc
    · intro hfl
      simp only [Bool.and_eq_true] at hfl
      obtain ⟨hf1, -, hle⟩ := leC_spec hc
      exact ⟨hf1, hle.trans (ha hfl.1).2⟩
    · exact ha

theorem angHiZ_sound {z : ZB α} {H : ℝ} (hz : ZHi z H) (hπ : H ≤ Real.pi) :
    Hi (angHiZ z) H := by
  rcases z with _ | p
  · exact piHi_sound.mono hπ
  · simp only [angHiZ, AF.atanHiF_eq]
    split_ifs with hc
    · exact piHi_sound.mono hπ
    · have hp2 : p.2 = true := by
        cases h : p.2
        · simp [h] at hc
        · rfl
      obtain ⟨hfin, hle⟩ := hz hp2
      have ht := atanHi_sound (z := p) (X := val p.1) (fun _ => ⟨hfin, le_rfl⟩)
      exact hi_min ((hi_add ht ht).mono (by linarith)) (piHi_sound.mono hπ)

theorem angIv_sound {lo hi : α × Bool} {H : ℝ} (hlo : Lo lo H) (hhi : Hi hi H) (h0 : 0 ≤ H)
    (hπ : H ≤ Real.pi) : Encl (angIv lo hi) H := by
  unfold angIv
  apply Encl.mkChk
  intro hok _ _
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  constructor
  · split_ifs with h
    · exact (hlo h).2
    · have hz : (zLo : α × Bool).2 = true := by
        rcases hok.1 with h' | h'
        · exact absurd h' h
        · exact h'
      exact ((lo_zLo (α := α) h0) hz).2
  · split_ifs with h
    · exact (hhi h).2
    · have hz : (piHi : α × Bool).2 = true := by
        rcases hok.2 with h' | h'
        · exact absurd h' h
        · exact h'
      exact ((piHi_sound.mono hπ) hz).2

/-- **`halfAngC` encloses the half-angle** at every point of the box with `ρ, r ≥ 0`. -/
theorem halfAngC_sound {ρl0 ρh rl0 rh Rl Rh : α} {ρ r R : ℝ} (fρh : isFin ρh = true)
    (frh : isFin rh = true) (hρ0 : 0 ≤ ρ) (hr0 : 0 ≤ r) (hρl : isFin ρl0 = true → val ρl0 ≤ ρ)
    (hρh : ρ ≤ val ρh) (hrl : isFin rl0 = true → val rl0 ≤ r) (hrh : r ≤ val rh)
    (hR : R ∈ Icc (val Rl) (val Rh)) :
    Encl (halfAngC ρl0 ρh rl0 rh Rl Rh) (angH ρ r R) := by
  have hH0 := angH_nonneg ρ r R
  have hHπ := angH_le_pi ρ r R
  unfold halfAngC
  dsimp only
  by_cases hz : zeroOK (α := α) = true
  swap
  · rw [if_pos (by simpa using hz)]
    exact angIv_sound (fun h => by simp at h) (fun h => by simp at h) hH0 hHπ
  rw [if_neg (by simpa using hz)]
  obtain ⟨fρl, hρl0, hρl'⟩ := clampLo_spec hz hρl hρ0
  obtain ⟨frl, hrl0, hrl'⟩ := clampLo_spec hz hrl hr0
  by_cases hneg : ltC Rh zeroDn = true
  · rw [if_pos hneg]
    obtain ⟨-, hf0, hlt⟩ := ltC_spec hneg
    have := val_zeroDn_le hf0
    rw [angH_of_empty hρ0 hr0 (by linarith [abs_nonneg (ρ - r), hR.2])]
    exact Encl.zero
  rw [if_neg hneg]
  by_cases hemp : (ltC Rh (subDn (clampLo ρl0) rh) || ltC Rh (subDn (clampLo rl0) ρh)) = true
  · rw [if_pos hemp]
    simp only [Bool.or_eq_true] at hemp
    rw [angH_of_empty hρ0 hr0 ?_]
    · exact Encl.zero
    rcases hemp with h | h
    · obtain ⟨-, hf, hlt⟩ := ltC_spec h
      have := subDn_le _ _ fρl frh hf
      exact lt_of_lt_of_le (by linarith [hR.2, hrh]) (le_abs_self _)
    · obtain ⟨-, hf, hlt⟩ := ltC_spec h
      have := subDn_le _ _ frl fρh hf
      exact lt_of_lt_of_le (show R < -(ρ - r) by linarith [hR.2, hρh]) (neg_le_abs _)
  rw [if_neg hemp]
  by_cases hwhole : leC (addUp ρh rh) Rl = true
  · rw [if_pos hwhole]
    obtain ⟨hf, -, hle⟩ := leC_spec hwhole
    have := le_addUp _ _ fρh frh hf
    rw [angH_of_whole (by linarith [hρh, hrh, hR.1])]
    exact TSPConstant.Lens.piIv_sound
  rw [if_neg hwhole]
  apply angIv_sound _ _ hH0 hHπ
  · split_ifs with hne hzero
    · exact lo_zLo hH0
    all_goals have hne' : (nonneg Rl && leC (subUp ρh (clampLo rl0)) Rl &&
      leC (subUp rh (clampLo ρl0)) Rl) = true := by simpa using hne
    all_goals simp only [Bool.and_eq_true] at hne'
    all_goals obtain ⟨⟨h1, h2⟩, h3⟩ := hne'
    all_goals have hRl0 := (nonneg_spec h1).2
    all_goals obtain ⟨hf2, -, hle2⟩ := leC_spec h2
    all_goals obtain ⟨hf3, -, hle3⟩ := leC_spec h3
    all_goals have hA := le_subUp _ _ fρh frl hf2
    all_goals have hB := le_subUp _ _ frh fρl hf3
    · refine piLo_sound.mono (le_of_eq ?_)
      symm
      simp only [Bool.or_eq_true] at hzero
      rcases hzero with h | h
      · have := (isZ_spec h).2
        have e1 : ρ = 0 := le_antisymm (hρh.trans this) hρ0
        have e2 : val (clampLo ρl0) = 0 := le_antisymm (e1 ▸ hρl') hρl0
        exact angH_of_whole (by linarith [hrh, hR.1])
      · have := (isZ_spec h).2
        have e1 : r = 0 := le_antisymm (hrh.trans this) hr0
        have e2 : val (clampLo rl0) = 0 := le_antisymm (e1 ▸ hrl') hrl0
        exact angH_of_whole (by linarith [hρh, hR.1])
    · exact angLoZ_sound ((zLoBox_sound hρl0 hrl0 ⟨hρl', hρh⟩ ⟨hrl', hrh⟩ hRl0
        (by linarith) (by linarith)).mono (angH_mono_R hρ0 hr0 hR.1)) hH0
  · split_ifs with hw
    · exact piHi_sound.mono hHπ
    · exact angHiZ_sound ((zHiBox_sound hρl0 hrl0 ⟨hρl', hρh⟩ ⟨hrl', hrh⟩).anti
        (angH_mono_R hρ0 hr0 hR.2)) hHπ

/-! ## The `z`-range of a box -/

theorem zLo_some_zLo {H : ℝ} (h0 : 0 ≤ H) : ZLo (some (zLo : α × Bool)) H := by
  intro hp
  have := lo_zLo (α := α) (x := 0) le_rfl hp
  exact ⟨this.1, (two_arctan_nonpos this.2).trans h0⟩

/-- **`zRangeP`** bounds `tan(H/2)` at every point of the box (lower ends `≥ 0`, finite ends). -/
theorem zRangeP_sound {ρl ρh rl rh Rl Rh : α} {ρ r R : ℝ} (fρl : isFin ρl = true)
    (fρh : isFin ρh = true) (frl : isFin rl = true) (frh : isFin rh = true)
    (hρl : 0 ≤ val ρl) (hrl : 0 ≤ val rl) (hρ : ρ ∈ Icc (val ρl) (val ρh))
    (hr : r ∈ Icc (val rl) (val rh)) (hR : R ∈ Icc (val Rl) (val Rh)) :
    ZLo (some (zRangeP ρl ρh rl rh Rl Rh).1) (angH ρ r R) ∧
      ZHi (zRangeP ρl ρh rl rh Rl Rh).2 (angH ρ r R) := by
  have hρ0 : 0 ≤ ρ := hρl.trans hρ.1
  have hr0 : 0 ≤ r := hrl.trans hr.1
  have hH0 := angH_nonneg ρ r R
  unfold zRangeP
  dsimp only
  constructor
  · split_ifs with hne
    · simp only [Bool.and_eq_true] at hne
      obtain ⟨⟨h1, h2⟩, h3⟩ := hne
      have hRl0 := (nonneg_spec h1).2
      obtain ⟨hf2, -, hle2⟩ := leC_spec h2
      obtain ⟨hf3, -, hle3⟩ := leC_spec h3
      have hA := le_subUp _ _ fρh frl hf2
      have hB := le_subUp _ _ frh fρl hf3
      have hb := (zLoBox_sound hρl hrl hρ hr hRl0 (by linarith) (by linarith)).mono
        (angH_mono_R hρ0 hr0 hR.1)
      generalize zLoBox ρl ρh rl rh Rl = zb at hb ⊢
      rcases zb with _ | p
      · exact zLo_some_zLo hH0
      · exact hb
    · exact zLo_some_zLo hH0
  · split_ifs with hw
    · trivial
    · have hb := (zHiBox_sound (R := Rh) hρl hrl hρ hr).anti (angH_mono_R hρ0 hr0 hR.2)
      generalize zHiBox ρl ρh rl rh Rh = zb at hb ⊢
      rcases zb with _ | p
      · trivial
      · dsimp only
        split_ifs
        · trivial
        · exact hb

/-! ## Trigonometric functions from a `z`-range -/

theorem cos_two_arctan (x : ℝ) : Real.cos (2 * Real.arctan x) = 2 / (1 + x ^ 2) - 1 := by
  rw [Real.cos_two_mul, Real.cos_sq_arctan]; ring

theorem sin_two_arctan (x : ℝ) : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h2 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt h1.le
  have h3 : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  field_simp
  rw [Real.sq_sqrt h1.le]

/-- `H = 2 arctan(tan(H/2))` on `[0, π)`. -/
theorem two_arctan_tan_half {H : ℝ} (h0 : 0 ≤ H) (hπ : H < Real.pi) :
    2 * Real.arctan (Real.tan (H / 2)) = H := by
  rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]; ring

theorem le_tan_half_of {x H : ℝ} (h0 : 0 ≤ H) (hπ : H < Real.pi) (h : 2 * Real.arctan x ≤ H) :
    x ≤ Real.tan (H / 2) := by
  rw [← two_arctan_tan_half h0 hπ] at h
  exact Real.arctan_strictMono.le_iff_le.1 (by linarith)

theorem tan_half_le_of {x H : ℝ} (h0 : 0 ≤ H) (hπ : H < Real.pi) (h : H ≤ 2 * Real.arctan x) :
    Real.tan (H / 2) ≤ x := by
  rw [← two_arctan_tan_half h0 hπ] at h
  exact Real.arctan_strictMono.le_iff_le.1 (by linarith)

theorem tan_half_nonneg {H : ℝ} (h0 : 0 ≤ H) (hπ : H < Real.pi) : 0 ≤ Real.tan (H / 2) :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)

/-- The lower bound `max(zl, 0)` of `z`: `cos H ≤ 2/(1 + z₀²) - 1`. -/
theorem cos_le_of_zlo {zl : α × Bool} {H : ℝ} (hl : ZLo (some zl) H) (h0 : 0 ≤ H)
    (hπ : H ≤ Real.pi) : ∃ z0, 0 ≤ z0 ∧ Lo zl z0 ∧ Real.cos H ≤ 2 / (1 + z0 ^ 2) - 1 ∧
      2 * Real.arctan z0 ≤ H := by
  have triv : Real.cos H ≤ 2 / (1 + 0 ^ 2) - 1 := by norm_num [Real.cos_le_one]
  by_cases hp : zl.2 = true
  · obtain ⟨hfin, hle⟩ := hl hp
    by_cases hnn : 0 ≤ val zl.1
    · refine ⟨val zl.1, hnn, fun _ => ⟨hfin, le_rfl⟩, ?_, hle⟩
      rw [← cos_two_arctan]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (two_arctan_nonneg hnn) hπ hle
    · exact ⟨0, le_rfl, fun _ => ⟨hfin, by linarith⟩, triv, by simpa using h0⟩
  · exact ⟨0, le_rfl, fun h => absurd h hp, triv, by simpa using h0⟩

theorem lo_one : Lo (cDn 1 0 : α × Bool) 1 := (lo_cDn 1 0).mono (by norm_num)
theorem hi_one : Hi (cUp 1 0 : α × Bool) 1 := (hi_cUp 1 0).mono (by norm_num)
theorem lo_two : Lo (cDn 2 0 : α × Bool) 2 := (lo_cDn 2 0).mono (by norm_num)
theorem hi_two : Hi (cUp 2 0 : α × Bool) 2 := (hi_cUp 2 0).mono (by norm_num)
theorem lo_mone : Lo (cDn (-1) 0 : α × Bool) (-1) := (lo_cDn (-1) 0).mono (by norm_num)

theorem angFromZ_sound {zl : α × Bool} {zh : ZB α} {H : ℝ} (hl : ZLo (some zl) H)
    (hh : ZHi zh H) (h0 : 0 ≤ H) (hπ : H ≤ Real.pi) : Encl (angFromZ zl zh) H :=
  encl_of_lo_hi (angLoZ_sound hl h0) (angHiZ_sound hh hπ)

/-- **`cosFromZ` encloses `cos H`.** -/
theorem cosFromZ_sound {zl : α × Bool} {zh : ZB α} {H : ℝ} (hl : ZLo (some zl) H)
    (hh : ZHi zh H) (h0 : 0 ≤ H) (hπ : H ≤ Real.pi) : Encl (cosFromZ zl zh) (Real.cos H) := by
  unfold cosFromZ
  apply encl_of_lo_hi
  · rcases zh with _ | p
    · exact lo_mone.mono (Real.neg_one_le_cos H)
    · refine lo_max ?_ (lo_mone.mono (Real.neg_one_le_cos H))
      by_cases hp : p.2 = true
      · obtain ⟨hfin, hle⟩ := hh hp
        have hp0 : 0 ≤ val p.1 := by
          have := h0.trans hle
          have : 0 ≤ Real.arctan (val p.1) := by linarith
          exact Real.arctan_nonneg.1 this
        have hP : Hi p (val p.1) := fun _ => ⟨hfin, le_rfl⟩
        have hq := lo_sub (lo_div lo_two (hi_add hi_one (hi_mul hP hP hp0 hp0)) (by norm_num)
          (by positivity)) hi_one
        refine hq.mono ?_
        rw [show 2 / (1 + val p.1 * val p.1) - 1 = 2 / (1 + val p.1 ^ 2) - 1 by ring,
          ← cos_two_arctan]
        exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (two_arctan_lt_pi _).le hle
      · intro hX
        exfalso
        have hp' : p.2 = false := by simpa using hp
        simp [subLo, addLo, divLo, addHi, mulHi, negB, hp'] at hX
  · obtain ⟨z0, hz0, hzl, hcos, -⟩ := cos_le_of_zlo hl h0 hπ
    refine hi_min ?_ (hi_one.mono (Real.cos_le_one H))
    have hq := hi_sub (hi_div hi_two (lo_add lo_one (lo_mul hzl hzl hz0 hz0)) (by norm_num)) lo_one
    exact hq.mono (by rw [show z0 * z0 = z0 ^ 2 by ring]; exact hcos)

/-- `z + 1/z ≤ max(a + 1/a, b + 1/b)` on `[a, b]`, `a > 0`. -/
theorem add_inv_le_max {a b z : ℝ} (ha : 0 < a) (hz : z ∈ Icc a b) :
    z + 1 / z ≤ a + 1 / a ∨ z + 1 / z ≤ b + 1 / b := by
  have hz0 : 0 < z := ha.trans_le hz.1
  have hb : 0 < b := hz0.trans_le hz.2
  by_cases h : a * z ≤ 1
  · left
    rw [← sub_nonneg]
    have : a + 1 / a - (z + 1 / z) = (z - a) * (1 - a * z) / (a * z) := by field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg (by linarith [hz.1]) (by linarith)) (by positivity)
  · right
    rw [← sub_nonneg]
    have : a * z ≤ b * z := mul_le_mul_of_nonneg_right (hz.1.trans hz.2) hz0.le
    have h' : 1 ≤ b * z := by linarith
    have : b + 1 / b - (z + 1 / z) = (b - z) * (b * z - 1) / (b * z) := by field_simp; ring
    rw [this]
    exact div_nonneg (mul_nonneg (by linarith [hz.2]) (by linarith)) (by positivity)

theorem two_le_add_inv {z : ℝ} (hz : 0 < z) : 2 ≤ z + 1 / z := by
  rw [← sub_nonneg]
  have : z + 1 / z - 2 = (z - 1) ^ 2 / z := by field_simp; ring
  rw [this]; positivity

theorem maxHiC_hi {a b : α × Bool} {x y z : ℝ} (ha : Hi a x) (hb : Hi b y) (h : z ≤ x ∨ z ≤ y) :
    Hi (maxHiC a b) z := by
  unfold maxHiC
  intro hp
  split_ifs at hp ⊢ with h1 h2 h3
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    refine ⟨fb, ?_⟩
    rcases h with h | h
    · exact h.trans (va.trans (le_sound _ _ fa fb h2))
    · exact h.trans vb
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    refine ⟨fa, ?_⟩
    rcases h with h | h
    · exact h.trans va
    · exact h.trans (vb.trans (le_sound _ _ fb fa h3))

theorem minLoC_lo {a b : α × Bool} {x y z : ℝ} (ha : Lo a x) (hb : Lo b y) (h : x ≤ z ∨ y ≤ z) :
    Lo (minLoC a b) z := by
  unfold minLoC
  intro hp
  split_ifs at hp ⊢ with h1 h2 h3
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    refine ⟨fa, ?_⟩
    rcases h with h | h
    · exact va.trans h
    · exact (le_sound _ _ fa fb h2).trans (vb.trans h)
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    refine ⟨fb, ?_⟩
    rcases h with h | h
    · exact (le_sound _ _ fb fa h3).trans (va.trans h)
    · exact vb.trans h

/-- `cscFromZ` encloses `(z + 1/z)/2` for `zl ≤ z ≤ zh`, `zl > 0`. -/
theorem cscFromZ_z {zl zh : α × Bool} {z : ℝ} (fl : isFin zl.1 = true) (fh : isFin zh.1 = true)
    (hpos : 0 < val zl.1) (hz : z ∈ Icc (val zl.1) (val zh.1)) :
    Encl (cscFromZ zl zh) ((z + 1 / z) / 2) := by
  have hz0 : 0 < z := hpos.trans_le hz.1
  have hzh : 0 < val zh.1 := hz0.trans_le hz.2
  have Ll : Lo zl (val zl.1) := fun _ => ⟨fl, le_rfl⟩
  have Hl : Hi zl (val zl.1) := fun _ => ⟨fl, le_rfl⟩
  have Lh : Lo zh (val zh.1) := fun _ => ⟨fh, le_rfl⟩
  have Hh : Hi zh (val zh.1) := fun _ => ⟨fh, le_rfl⟩
  unfold cscFromZ
  dsimp only
  have e : (z + 1 / z) / 2 = ((1 : ℤ) : ℝ) / 2 ^ 1 * (z + 1 / z) := by push_cast; ring
  rw [e]
  refine (Encl.ofDyadic 1 1).mul (encl_of_lo_hi ?_ ?_)
  · split_ifs with c1 c2
    · simp only [Bool.and_eq_true] at c1
      obtain ⟨f1, -, h1⟩ := leC_spec c1.2
      have h1' : 1 ≤ val zl.1 := by
        have := DirArithModel.le_ofDyadicUp (α := α) 1 0 f1
        norm_num at this
        linarith
      refine lo_max ((lo_add Ll (lo_div lo_one Hl (by norm_num) hpos)).mono ?_)
        (lo_two.mono (two_le_add_inv hz0))
      rw [← sub_nonneg]
      have : z + 1 / z - (val zl.1 + 1 / val zl.1) =
          (z - val zl.1) * (z * val zl.1 - 1) / (z * val zl.1) := by field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith [hz.1]) (by nlinarith [hz.1])) (by positivity)
    · simp only [Bool.and_eq_true] at c2
      obtain ⟨-, f1, h1⟩ := leC_spec c2.2
      have h1' : val zh.1 ≤ 1 := by
        have := DirArithModel.ofDyadicDn_le (α := α) 1 0 f1
        norm_num at this
        linarith
      refine lo_max ((lo_add Lh (lo_div lo_one Hh (by norm_num) hzh)).mono ?_)
        (lo_two.mono (two_le_add_inv hz0))
      rw [← sub_nonneg]
      have : z + 1 / z - (val zh.1 + 1 / val zh.1) =
          (val zh.1 - z) * (1 - z * val zh.1) / (z * val zh.1) := by field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith [hz.2]) (by nlinarith [hz.2])) (by positivity)
    · exact lo_two.mono (two_le_add_inv hz0)
  · refine maxHiC_hi (hi_add Hl (hi_div hi_one Ll (by norm_num)))
      (hi_add Hh (hi_div hi_one Lh (by norm_num))) ?_
    rcases add_inv_le_max hpos hz with h | h
    · left; exact h
    · right; exact h

/-- `cotFromZ` encloses `(1/z - z)/2` for `zl ≤ z ≤ zh`, `zl > 0`. -/
theorem cotFromZ_z {zl zh : α × Bool} {z : ℝ} (fl : isFin zl.1 = true) (fh : isFin zh.1 = true)
    (hpos : 0 < val zl.1) (hz : z ∈ Icc (val zl.1) (val zh.1)) :
    Encl (cotFromZ zl zh) ((1 / z - z) / 2) := by
  have hz0 : 0 < z := hpos.trans_le hz.1
  have hzh : 0 < val zh.1 := hz0.trans_le hz.2
  have Ll : Lo zl (val zl.1) := fun _ => ⟨fl, le_rfl⟩
  have Hh : Hi zh (val zh.1) := fun _ => ⟨fh, le_rfl⟩
  unfold cotFromZ
  dsimp only
  have e : (1 / z - z) / 2 = ((1 : ℤ) : ℝ) / 2 ^ 1 * (1 / z - z) := by push_cast; ring
  rw [e]
  refine (Encl.ofDyadic 1 1).mul (encl_of_lo_hi ?_ ?_)
  · refine (lo_sub (lo_div lo_one Hh (by norm_num) hzh) Hh).mono ?_
    have : 1 / val zh.1 ≤ 1 / z := one_div_le_one_div_of_le hz0 hz.2
    linarith [hz.2]
  · refine (hi_sub (hi_div hi_one Ll (by norm_num)) Ll).mono ?_
    have : 1 / z ≤ 1 / val zl.1 := one_div_le_one_div_of_le hpos hz.1
    linarith [hz.1]

/-- The `z`-range of an angle `H` with both ends set: `z = tan(H/2)` lies in it, `0 ≤ H < π`. -/
theorem tan_half_mem {zl zh : α × Bool} {H : ℝ} (hl : ZLo (some zl) H) (hh : ZHi (some zh) H)
    (h0 : 0 ≤ H) (hzl : zl.2 = true) (hzh : zh.2 = true) :
    isFin zl.1 = true ∧ isFin zh.1 = true ∧ H < Real.pi ∧
      Real.tan (H / 2) ∈ Icc (val zl.1) (val zh.1) := by
  obtain ⟨fl, hl'⟩ := hl hzl
  obtain ⟨fh, hh'⟩ := hh hzh
  have hπ : H < Real.pi := hh'.trans_lt (two_arctan_lt_pi _)
  exact ⟨fl, fh, hπ, le_tan_half_of h0 hπ hl', tan_half_le_of h0 hπ hh'⟩

/-- **`cscFromZ` encloses `1/sin H`.** -/
theorem cscFromZ_sound {zl zh : α × Bool} {H : ℝ} (hl : ZLo (some zl) H) (hh : ZHi (some zh) H)
    (h0 : 0 ≤ H) (hzl : zl.2 = true) (hzh : zh.2 = true) (hpos : 0 < val zl.1) :
    Encl (cscFromZ zl zh) (1 / Real.sin H) := by
  obtain ⟨fl, fh, hπ, hz⟩ := tan_half_mem hl hh h0 hzl hzh
  have hz0 : 0 < Real.tan (H / 2) := hpos.trans_le hz.1
  refine (cscFromZ_z fl fh hpos hz).congr ?_
  conv_rhs => rw [← two_arctan_tan_half h0 hπ]
  rw [sin_two_arctan]
  field_simp
  ring

/-- **`cotFromZ` encloses `cos H/sin H`.** -/
theorem cotFromZ_sound {zl zh : α × Bool} {H : ℝ} (hl : ZLo (some zl) H) (hh : ZHi (some zh) H)
    (h0 : 0 ≤ H) (hzl : zl.2 = true) (hzh : zh.2 = true) (hpos : 0 < val zl.1) :
    Encl (cotFromZ zl zh) (Real.cos H / Real.sin H) := by
  obtain ⟨fl, fh, hπ, hz⟩ := tan_half_mem hl hh h0 hzl hzh
  have hz0 : 0 < Real.tan (H / 2) := hpos.trans_le hz.1
  refine (cotFromZ_z fl fh hpos hz).congr ?_
  conv_rhs => rw [← two_arctan_tan_half h0 hπ]
  rw [sin_two_arctan, cos_two_arctan]
  have h1 : (0 : ℝ) < 1 + Real.tan (H / 2) ^ 2 := by positivity
  field_simp
  ring

end Lens

end Gap2

end

end TSPConstantL2
