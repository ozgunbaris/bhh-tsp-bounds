/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensAngSound
import TSPConstantL2.Gap2Cert.LensTri
import TSPCheckL2.Gap2.LensJet

/-!
# Soundness of the lens jets without refinements (`TSPCheckL2/Gap2/LensJet.lean`)

A box is `d ∈ [dl, dh]`, `a ∈ [al, ah]`, `b ∈ [bl, bh]` with finite ends; `lens a b d` is the area of
`B(0, a) ∩ B(z, b)`, `|z| = d`.

* `lensValIv_sound`: the area at every point of the box with `d ≥ 0`;
* `lensReg_sound`: the meaning of the region codes `0, 1, 2, 3`;
* `halfChordIv_sound`: the half chord `√P/(2d)` at every point with `a, b, d > 0`;
* `lensGradBase_sound`: the three clamped partial derivatives of `hasDerivAt_lens_clamp`
  (`-2a √(1 - cos² α)`, `2a α`, `2b β`, with `α = arccos (lensCos a b d)` clamped) at every point
  with `a, b, d > 0`;
* `hessFromAngles_sound`, `lensHessBase_sound`: when the flag `nonsmooth` is `false`, the region is
  `0` (area `0`), `2` (area `πa²`), `3` (area `πb²`) on the whole box, or `1`, in which case every
  point is a crossing point and the six entries `hAA … hBD` of `lensHq` lie in the enclosures.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Lens

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheck.Elem TSPCheckL2.Gap2.LensJ

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Clamped ends -/

theorem clampLo_le {x : α} {y : ℝ} (hf : isFin (clampLo x) = true)
    (hxy : isFin x = true → val x ≤ y) (hy : 0 ≤ y) : val (clampLo x) ≤ y := by
  unfold clampLo at hf ⊢
  split_ifs at hf ⊢ with h
  · exact hxy (isNonneg_sound h).1
  · exact (val_zeroDn_le hf).trans hy

theorem clampHi_of_pos {x : α} {y : ℝ} (hx : isFin x = true → y ≤ val x) (hy : 0 < y)
    (fx : isFin x = true) : clampHi x = x := by
  unfold clampHi
  split_ifs with h
  · have := (isZ_spec h).2
    have := hx fx
    linarith
  · rfl

theorem clampHi_ge {x : α} {y : ℝ} (hf : isFin (clampHi x) = true) (hx : y ≤ val x)
    (hy : 0 ≤ y) : y ≤ val (clampHi x) := by
  unfold clampHi at hf ⊢
  split_ifs at hf ⊢ with h
  · have := (isZ_spec h).2
    have := zero_le_val_zeroUp hf
    linarith
  · exact hx

theorem lo_of_fin {x : α} {y : ℝ} (h : isFin x = true → val x ≤ y) : Lo (chk x) y :=
  fun hf => ⟨hf, h hf⟩

theorem hi_of_le {x : α} {y : ℝ} (h : y ≤ val x) : Hi (chk x) y := fun hf => ⟨hf, h⟩

/-! ## Area -/

/-- **`lensValIv` encloses the lens area** at every point of the box with `d ≥ 0`. -/
theorem lensValIv_sound {dl0 dh0 al ah bl bh : α} {d a b : ℝ} (hd0 : 0 ≤ d)
    (hdl : isFin dl0 = true → val dl0 ≤ d) (hdh : d ≤ val dh0) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) : Encl (lensValIv dl0 dh0 al ah bl bh) (lens a b d) := by
  unfold lensValIv ivOf
  dsimp only
  rw [AF.lensLoF_fun, AF.lensHiF_fun]
  apply encl_of_lo_hi
  · refine lo_max ?_ (lo_zLo (lens_nonneg _ _ _))
    have hH : Hi (chk (clampHi dh0)) d := fun hf => ⟨hf, clampHi_ge hf hdh hd0⟩
    exact (TSPConstant.Lens.lensLo_sound (lo_chk al) (lo_chk bl) hH hd0).mono
      (lens_le_lens ha.1 hb.1 le_rfl)
  · by_cases hf : isFin (clampLo dl0) = true
    · have hle := clampLo_le hf hdl hd0
      have hL : Lo (chk (clampLo dl0)) (max (val (clampLo dl0)) 0) :=
        fun _ => ⟨hf, le_max_left _ _⟩
      refine (TSPConstant.Lens.lensHi_sound (hi_chk ah) (hi_chk bh) hL).mono
        (lens_le_lens ha.2 hb.2 ?_)
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hd0]
      exact max_le hle hd0
    · have hL : Lo (chk (clampLo dl0)) 0 := fun h => absurd h hf
      refine (TSPConstant.Lens.lensHi_sound (hi_chk ah) (hi_chk bh) hL).mono
        (lens_le_lens ha.2 hb.2 (by simp))

/-! ## Regions -/

/-- **The region codes**: `0` gives `a ≤ 0`, `b ≤ 0` or `a + b ≤ d`; `1` gives a crossing point
(and `al, bl > 0`, `dl ≥ 0`); `2` gives `d ≤ b - a`; `3` gives `d ≤ a - b`. -/
theorem lensReg_sound {dl dh al ah bl bh : α} {d a b : ℝ} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hdl : isFin dl = true → val dl ≤ d) (hdh : isFin dh = true → d ≤ val dh)
    (ha : a ∈ Icc (val al) (val ah)) (hb : b ∈ Icc (val bl) (val bh)) :
    (lensReg dl dh al ah bl bh = 0 → a ≤ 0 ∨ b ≤ 0 ∨ a + b ≤ d) ∧
    (lensReg dl dh al ah bl bh = 1 → LensCross a b d ∧ 0 < val al ∧ 0 < val bl ∧
      isFin dl = true ∧ isFin dh = true ∧ 0 ≤ val dl) ∧
    (lensReg dl dh al ah bl bh = 2 → 0 < a ∧ d ≤ b - a) ∧
    (lensReg dl dh al ah bl bh = 3 → 0 < b ∧ d ≤ a - b) := by
  unfold lensReg
  split_ifs with h1 h2 h3 h4 h5 h6
  · refine ⟨fun _ => ?_, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h | h
    · exact Or.inl (ha.2.trans (isZ_spec h).2)
    · exact Or.inr (Or.inl (hb.2.trans (isZ_spec h).2))
  · refine ⟨fun _ => ?_, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
    obtain ⟨hf, hfd, hle⟩ := leC_spec h2
    have := le_addUp _ _ fah fbh hf
    exact Or.inr (Or.inr (by linarith [ha.2, hb.2, hdl hfd]))
  · exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h⟩
  all_goals have h3' : (isPos al && isPos bl) = true := by simpa using h3
  all_goals simp only [Bool.and_eq_true] at h3'
  all_goals have hal := (isPos_sound h3'.1).2
  all_goals have hbl := (isPos_sound h3'.2).2
  · refine ⟨fun h => by simp at h, fun _ => ?_, fun h => by simp at h, fun h => by simp at h⟩
    simp only [Bool.and_eq_true] at h4
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h4
    obtain ⟨fdh, fs, lt1⟩ := ltC_spec c1
    obtain ⟨fs2, fdl, lt2⟩ := ltC_spec c2
    obtain ⟨fs3, -, lt3⟩ := ltC_spec c3
    have := addDn_le _ _ fal fbl fs
    have := le_subUp _ _ fah fbl fs2
    have := le_subUp _ _ fbh fal fs3
    have hdl0 := (isNonneg_sound c4).2
    refine ⟨⟨by linarith [ha.1], by linarith [hb.1], abs_sub_lt_iff.2
      ⟨by linarith [ha.2, hb.1, hdl fdl], by linarith [hb.2, ha.1, hdl fdl]⟩,
      by linarith [hdh fdh, ha.1, hb.1]⟩, hal, hbl, fdl, fdh, hdl0⟩
  · refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ?_, fun h => by simp at h⟩
    obtain ⟨fdh, fs, hle⟩ := leC_spec h5
    have := subDn_le _ _ fbl fah fs
    exact ⟨by linarith [ha.1], by linarith [hdh fdh, hb.1, ha.2]⟩
  · refine ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, fun _ => ?_⟩
    obtain ⟨fdh, fs, hle⟩ := leC_spec h6
    have := subDn_le _ _ fal fbh fs
    exact ⟨by linarith [hb.1], by linarith [hdh fdh, ha.1, hb.2]⟩
  · exact ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h⟩

/-! ## Angles of the triangle and the Hessian -/

theorem lensAng_mem (s t ρ : ℝ) : 0 ≤ lensAng s t ρ ∧ lensAng s t ρ ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- **`lensAngles`** bounds `tan` of half of `α = lensAng a b d`, `β = lensAng b a d` and
`γ = lensAng a d b` at every crossing point of a box with `al, bl, dl ≥ 0`. -/
theorem lensAngles_sound {dl dh al ah bl bh : α} {d a b : ℝ} (fdl : isFin dl = true)
    (fdh : isFin dh = true) (fal : isFin al = true) (fah : isFin ah = true)
    (fbl : isFin bl = true) (fbh : isFin bh = true) (hal : 0 ≤ val al) (hbl : 0 ≤ val bl)
    (hdl : 0 ≤ val dl) (hd : d ∈ Icc (val dl) (val dh)) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) (hc : LensCross a b d) :
    (ZLo (some (lensAngles dl dh al ah bl bh).zal) (lensAng a b d) ∧
      ZHi (lensAngles dl dh al ah bl bh).zah (lensAng a b d)) ∧
    (ZLo (some (lensAngles dl dh al ah bl bh).zbl) (lensAng b a d) ∧
      ZHi (lensAngles dl dh al ah bl bh).zbh (lensAng b a d)) ∧
    (ZLo (some (lensAngles dl dh al ah bl bh).zgl) (lensAng a d b) ∧
      ZHi (lensAngles dl dh al ah bl bh).zgh (lensAng a d b)) := by
  have hd0 := hc.rho_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← angH_eq_lensAng hc.1 hd0 hc.2.1.le]
    exact zRangeP_sound fal fah fdl fdh hal hdl ha hd hb
  · rw [← angH_eq_lensAng hc.2.1 hd0 hc.1.le]
    exact zRangeP_sound fbl fbh fdl fdh hbl hdl hb hd ha
  · rw [← angH_eq_lensAng hc.1 hc.2.1 hd0.le]
    exact zRangeP_sound fal fah fbl fbh hal hbl ha hb hd

/-- The six entries of `lensHq` lie in `H`. -/
def HessEncl (H : LHess α) (a b d : ℝ) : Prop :=
  Encl H.dd (hDD a b d) ∧ Encl H.da (hAD a b d) ∧ Encl H.db (hBD a b d) ∧
    Encl H.aa (hAA a b d) ∧ Encl H.ab (hAB a b d) ∧ Encl H.bb (hBB a b d)

theorem zFin_some {zl : α × Bool} {zh : ZB α} {p : α × Bool} (h : zFin zl zh = some p) :
    zh = some p ∧ zl.2 = true ∧ 0 < val zl.1 ∧ p.2 = true := by
  unfold zFin at h
  rcases zh with _ | q
  · simp at h
  · simp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hc.1.1.1, (pos_spec hc.1.1.2).2, hc.1.2⟩

theorem encl_two : Encl (Ival.ofInt 2 : Ival α) 2 := (Encl.ofInt 2).congr (by norm_num)

theorem encl_mtwo : Encl (Ival.ofInt (-2) : Ival α) (-2) := (Encl.ofInt (-2)).congr (by norm_num)

/-- **`hessFromAngles`**: at a crossing point whose angles are bounded by `Z`, a result `some H`
encloses the six entries of the Hessian. -/
theorem hessFromAngles_sound {Z : ZAng α} {a b d : ℝ} (hc : LensCross a b d)
    (hA : ZLo (some Z.zal) (lensAng a b d) ∧ ZHi Z.zah (lensAng a b d))
    (hB : ZLo (some Z.zbl) (lensAng b a d) ∧ ZHi Z.zbh (lensAng b a d))
    (hG : ZLo (some Z.zgl) (lensAng a d b) ∧ ZHi Z.zgh (lensAng a d b))
    {H : LHess α} (hH : hessFromAngles Z = some H) : HessEncl H a b d := by
  unfold hessFromAngles at hH
  rcases hz : zFin Z.zgl Z.zgh with _ | p
  · rw [hz] at hH; simp at hH
  rw [hz] at hH
  simp only [Option.some.injEq] at hH
  subst hH
  obtain ⟨hzg, hzl2, hzlpos, hp2⟩ := zFin_some hz
  obtain ⟨a0, aπ⟩ := lensAng_mem a b d
  obtain ⟨b0, bπ⟩ := lensAng_mem b a d
  obtain ⟨g0, -⟩ := lensAng_mem a d b
  rw [hzg] at hG
  have hal := angFromZ_sound hA.1 hA.2 a0 aπ
  have hbe := angFromZ_sound hB.1 hB.2 b0 bπ
  have hca := cosFromZ_sound hA.1 hA.2 a0 aπ
  have hcb := cosFromZ_sound hB.1 hB.2 b0 bπ
  have his := cscFromZ_sound hG.1 hG.2 g0 hzl2 hp2 hzlpos
  have hct := cotFromZ_sound hG.1 hG.2 g0 hzl2 hp2 hzlpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (encl_two.mul ((hca.mul hcb).mul his)).congr (hDD_eq hc).symm
  · exact (encl_mtwo.mul (hcb.mul his)).congr (hAD_eq hc).symm
  · exact (encl_mtwo.mul (hca.mul his)).congr (hBD_eq hc).symm
  · exact ((encl_two.mul hal).sub (encl_two.mul hct)).congr (hAA_eq hc).symm
  · exact (encl_two.mul his).congr (hAB_eq hc).symm
  · exact ((encl_two.mul hbe).sub (encl_two.mul hct)).congr (hBB_eq hc).symm

/-- The constant entries of regions `0, 2, 3`. -/
def HessConst (H : LHess α) (caa cbb : ℝ) : Prop :=
  Encl H.dd 0 ∧ Encl H.da 0 ∧ Encl H.db 0 ∧ Encl H.aa caa ∧ Encl H.ab 0 ∧ Encl H.bb cbb

theorem encl_twoPi : Encl (twoPi : Ival α) (2 * Real.pi) :=
  encl_two.mul TSPConstant.Lens.piIv_sound

/-- **`lensHessBase`**: when `nonsmooth = false`, at every point of the box with `d ≥ 0` the region
code is `0` (area `0`), `2` (area `πa²`), `3` (area `πb²`), each with the constant Hessian, or `1`
(a crossing point with the six entries enclosed). -/
theorem lensHessBase_sound {dl0 dh0 al ah bl bh : α} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hfl : (lensHessBase dl0 dh0 al ah bl bh).1 = false) {d a b : ℝ} (hd0 : 0 ≤ d)
    (hdl : isFin dl0 = true → val dl0 ≤ d) (hdh : d ≤ val dh0) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) :
    (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 0 ∧ lens a b d = 0 ∧
        HessConst (lensHessBase dl0 dh0 al ah bl bh).2 0 0) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 2 ∧ lens a b d = Real.pi * a ^ 2 ∧
        HessConst (lensHessBase dl0 dh0 al ah bl bh).2 (2 * Real.pi) 0) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 3 ∧ lens a b d = Real.pi * b ^ 2 ∧
        HessConst (lensHessBase dl0 dh0 al ah bl bh).2 0 (2 * Real.pi)) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 1 ∧ LensCross a b d ∧
        HessEncl (lensHessBase dl0 dh0 al ah bl bh).2 a b d) := by
  have R := lensReg_sound (dl := clampLo dl0) (dh := clampHi dh0) fal fah fbl fbh
    (fun hf => clampLo_le hf hdl hd0) (fun hf => clampHi_ge hf hdh hd0) ha hb
  have z0 : Encl (Ival.zero : Ival α) 0 := Encl.zero
  unfold lensHessBase at hfl ⊢
  dsimp only at hfl ⊢
  split_ifs at hfl ⊢ with h0 h2 h3 h4
  · left
    have h0' : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 0 := by simpa using h0
    refine ⟨h0', ?_, z0, z0, z0, z0, z0, z0⟩
    rcases R.1 h0' with h | h | h
    · exact lens_of_nonpos_left h _ _
    · exact lens_of_nonpos_right h _ _
    · exact lens_of_add_le (by rwa [abs_of_nonneg hd0])
  · right; left
    have h2' : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 2 := by simpa using h2
    refine ⟨h2', ?_, z0, z0, z0, encl_twoPi, z0, z0⟩
    obtain ⟨ha0, hle⟩ := R.2.2.1 h2'
    rw [lens_of_le_abs_sub ha0.le (by linarith) (by
      rw [abs_of_nonneg hd0, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hle),
      min_eq_left (by linarith)]
  · right; right; left
    have h3' : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 3 := by simpa using h3
    refine ⟨h3', ?_, z0, z0, z0, z0, z0, encl_twoPi⟩
    obtain ⟨hb0, hle⟩ := R.2.2.2 h3'
    rw [lens_of_le_abs_sub (by linarith) hb0.le (by
      rw [abs_of_nonneg hd0, abs_of_nonneg (by linarith)]; exact hle),
      min_eq_right (by linarith)]
  · right; right; right
    have h1' : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 1 := by
      have hlt : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh ≤ 4 := by
        unfold lensReg; split_ifs <;> omega
      simp only [beq_iff_eq] at h0 h2 h3 h4
      omega
    obtain ⟨hc, hal, hbl, fdl, fdh, hdl0⟩ := R.2.1 h1'
    have hd : d ∈ Icc (val (clampLo dl0)) (val (clampHi dh0)) :=
      ⟨clampLo_le fdl hdl hd0, clampHi_ge fdh hdh hd0⟩
    obtain ⟨hA, hB, hG⟩ := lensAngles_sound fdl fdh fal fah fbl fbh hal.le hbl.le hdl0 hd ha hb hc
    refine ⟨h1', hc, ?_⟩
    rcases hH : hessFromAngles (lensAngles (clampLo dl0) (clampHi dh0) al ah bl bh) with _ | H
    · rw [hH] at hfl; simp at hfl
    · exact hessFromAngles_sound hc hA hB hG hH

/-! ## Half chord -/

/-- `h² = P/(2d)²`. -/
def hsq (d a b : ℝ) : ℝ := lensP a b d / (2 * d) ^ 2

theorem sqrt_hsq {d a b : ℝ} (hd : 0 < d) : √(hsq d a b) = √(lensP a b d) / (2 * d) := by
  unfold hsq; rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem hsq_comm (d a b : ℝ) : hsq d b a = hsq d a b := by unfold hsq; rw [lensP_comm]

theorem sgnI_spec (I : Ival α) : (sgnI I = 1 → I.certNonneg = true) ∧
    (sgnI I = -1 → I.certNonpos = true) ∧ (sgnI I = 1 ∨ sgnI I = -1 ∨ sgnI I = 0) := by
  unfold sgnI
  split_ifs with h1 h2 <;> simp_all

/-- The real box. -/
def InBoxR (dl dh al ah bl bh d a b : ℝ) : Prop :=
  d ∈ Icc dl dh ∧ a ∈ Icc al ah ∧ b ∈ Icc bl bh

/-- A sign `s` of `f` certified on the box. -/
def SignOn (s : Int) (dl dh al ah bl bh : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (s = 1 → ∀ d a b, InBoxR dl dh al ah bl bh d a b → 0 ≤ f d a b) ∧
    (s = -1 → ∀ d a b, InBoxR dl dh al ah bl bh d a b → f d a b ≤ 0)

theorem sgnI_signOn {I : Ival α} {dl dh al ah bl bh : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ d a b, InBoxR dl dh al ah bl bh d a b → Encl I (f d a b)) :
    SignOn (sgnI I) dl dh al ah bl bh f :=
  ⟨fun hs d a b hp => Encl.nonneg_of_certNonneg (h d a b hp) ((sgnI_spec I).1 hs),
    fun hs d a b hp => Encl.nonpos_of_certNonpos (h d a b hp) ((sgnI_spec I).2.1 hs)⟩

theorem encl_sqDiff (x y : α) : Encl (sqDiff x y) (val x ^ 2 - val y ^ 2) :=
  (((Encl.point x).sub (Encl.point y)).mul ((Encl.point x).add (Encl.point y))).congr (by ring)

/-- **`sSigns`**: the signs of `S₁ = d² + a² - b²` and `S₂ = d² + b² - a²` over the box. -/
theorem sSigns_sound {dl dh al ah bl bh : α} (hdl : 0 ≤ val dl) (hal : 0 ≤ val al)
    (hbl : 0 ≤ val bl) :
    SignOn (sSigns dl dh al ah bl bh).1 (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => d ^ 2 + a ^ 2 - b ^ 2) ∧
    SignOn (sSigns dl dh al ah bl bh).2 (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => d ^ 2 + b ^ 2 - a ^ 2) := by
  unfold sSigns
  dsimp only
  constructor
  all_goals refine sgnI_signOn fun d a b hp => ?_
  all_goals obtain ⟨hd, ha, hb⟩ := hp
  all_goals have hdh : 0 ≤ val dh := hdl.trans (hd.1.trans hd.2)
  all_goals have ha0 : 0 ≤ a := hal.trans ha.1
  all_goals have hb0 : 0 ≤ b := hbl.trans hb.1
  all_goals have hd0 : 0 ≤ d := hdl.trans hd.1
  · refine encl_of_lo_hi ((lo_add (lo_mul (lo_chk dl) (lo_chk dl) hdl hdl)
      (lo_hi_of_encl (encl_sqDiff al bh)).1).mono ?_)
      ((hi_add (hi_mul (hi_chk dh) (hi_chk dh) hdh hdh)
      (lo_hi_of_encl (encl_sqDiff ah bl)).2).mono ?_)
    · nlinarith [hd.1, ha.1, hb.2]
    · nlinarith [hd.2, ha.2, hb.1]
  · refine encl_of_lo_hi ((lo_add (lo_mul (lo_chk dl) (lo_chk dl) hdl hdl)
      (lo_hi_of_encl (encl_sqDiff bl ah)).1).mono ?_)
      ((hi_add (hi_mul (hi_chk dh) (hi_chk dh) hdh hdh)
      (lo_hi_of_encl (encl_sqDiff bh al)).2).mono ?_)
    · nlinarith [hd.1, hb.1, ha.2]
    · nlinarith [hd.2, hb.2, ha.1]

/-! ### Corner rule of the half chord -/

theorem hsq_a_cmp {d a1 a2 b : ℝ} (hd : 0 < d) (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2) :
    (0 ≤ d ^ 2 + b ^ 2 - a1 ^ 2 → 0 ≤ d ^ 2 + b ^ 2 - a2 ^ 2 → hsq d a1 b ≤ hsq d a2 b) ∧
    (d ^ 2 + b ^ 2 - a1 ^ 2 ≤ 0 → d ^ 2 + b ^ 2 - a2 ^ 2 ≤ 0 → hsq d a2 b ≤ hsq d a1 b) :=
  ⟨fun h1 h2 => hsq_mono_a hd ha1 h12 ⟨h1, h2⟩, fun h1 h2 => hsq_anti_a hd ha1 h12 ⟨h1, h2⟩⟩

theorem hsq_b_cmp {d a b1 b2 : ℝ} (hd : 0 < d) (hb1 : 0 ≤ b1) (h12 : b1 ≤ b2) :
    (0 ≤ d ^ 2 + a ^ 2 - b1 ^ 2 → 0 ≤ d ^ 2 + a ^ 2 - b2 ^ 2 → hsq d a b1 ≤ hsq d a b2) ∧
    (d ^ 2 + a ^ 2 - b1 ^ 2 ≤ 0 → d ^ 2 + a ^ 2 - b2 ^ 2 ≤ 0 → hsq d a b2 ≤ hsq d a b1) := by
  rw [← hsq_comm d a b1, ← hsq_comm d a b2]
  exact hsq_a_cmp hd hb1 h12

theorem hsq_d_cmp {d1 d2 a b : ℝ} (hd : 0 < d1) (h12 : d1 ≤ d2) :
    ((0 ≤ d1 ^ 2 + a ^ 2 - b ^ 2 ∧ 0 ≤ d1 ^ 2 + b ^ 2 - a ^ 2 ∨
        d1 ^ 2 + a ^ 2 - b ^ 2 ≤ 0 ∧ d1 ^ 2 + b ^ 2 - a ^ 2 ≤ 0) →
      (0 ≤ d2 ^ 2 + a ^ 2 - b ^ 2 ∧ 0 ≤ d2 ^ 2 + b ^ 2 - a ^ 2 ∨
        d2 ^ 2 + a ^ 2 - b ^ 2 ≤ 0 ∧ d2 ^ 2 + b ^ 2 - a ^ 2 ≤ 0) →
      hsq d2 a b ≤ hsq d1 a b) ∧
    ((0 ≤ d1 ^ 2 + a ^ 2 - b ^ 2 ∧ d1 ^ 2 + b ^ 2 - a ^ 2 ≤ 0 ∨
        d1 ^ 2 + a ^ 2 - b ^ 2 ≤ 0 ∧ 0 ≤ d1 ^ 2 + b ^ 2 - a ^ 2) →
      (0 ≤ d2 ^ 2 + a ^ 2 - b ^ 2 ∧ d2 ^ 2 + b ^ 2 - a ^ 2 ≤ 0 ∨
        d2 ^ 2 + a ^ 2 - b ^ 2 ≤ 0 ∧ 0 ≤ d2 ^ 2 + b ^ 2 - a ^ 2) →
      hsq d1 a b ≤ hsq d2 a b) := by
  have prod : ∀ x : ℝ, (x ^ 2 + a ^ 2 - b ^ 2) * (x ^ 2 + b ^ 2 - a ^ 2) =
      x ^ 4 - (a ^ 2 - b ^ 2) ^ 2 := fun x => by ring
  constructor
  · intro h1 h2
    have k1 : (a ^ 2 - b ^ 2) ^ 2 ≤ d1 ^ 4 := by
      have : 0 ≤ (d1 ^ 2 + a ^ 2 - b ^ 2) * (d1 ^ 2 + b ^ 2 - a ^ 2) := by
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
        · exact mul_nonneg p q
        · exact mul_nonneg_of_nonpos_of_nonpos p q
      rw [prod] at this; linarith
    have k2 : (a ^ 2 - b ^ 2) ^ 2 ≤ d2 ^ 4 := by
      have : 0 ≤ (d2 ^ 2 + a ^ 2 - b ^ 2) * (d2 ^ 2 + b ^ 2 - a ^ 2) := by
        rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
        · exact mul_nonneg p q
        · exact mul_nonneg_of_nonpos_of_nonpos p q
      rw [prod] at this; linarith
    exact hsq_anti_d hd h12 ⟨k1, k2⟩
  · intro h1 h2
    have k1 : d1 ^ 4 ≤ (a ^ 2 - b ^ 2) ^ 2 := by
      have : (d1 ^ 2 + a ^ 2 - b ^ 2) * (d1 ^ 2 + b ^ 2 - a ^ 2) ≤ 0 := by
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
        · exact mul_nonpos_of_nonneg_of_nonpos p q
        · exact mul_nonpos_of_nonpos_of_nonneg p q
      rw [prod] at this; linarith
    have k2 : d2 ^ 4 ≤ (a ^ 2 - b ^ 2) ^ 2 := by
      have : (d2 ^ 2 + a ^ 2 - b ^ 2) * (d2 ^ 2 + b ^ 2 - a ^ 2) ≤ 0 := by
        rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
        · exact mul_nonpos_of_nonneg_of_nonpos p q
        · exact mul_nonpos_of_nonpos_of_nonneg p q
      rw [prod] at this; linarith
    exact hsq_mono_d hd h12 ⟨k1, k2⟩

/-- **Corner rule of `h²`**: with the signs `s₁` of `S₁` and `s₂` of `S₂` certified (`±1`) on a box
with `dl > 0`, `al, bl ≥ 0`, `h²` lies between its values at the two corners chosen by the
Python code. -/
theorem hsq_corner {dl dh al ah bl bh : ℝ} {s1 s2 : Int}
    (h1 : SignOn s1 dl dh al ah bl bh (fun d a b => d ^ 2 + a ^ 2 - b ^ 2))
    (h2 : SignOn s2 dl dh al ah bl bh (fun d a b => d ^ 2 + b ^ 2 - a ^ 2))
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hdl : 0 < dl) (hal : 0 ≤ al)
    (hbl : 0 ≤ bl) {d a b : ℝ} (hp : InBoxR dl dh al ah bl bh d a b) :
    hsq (if s1 * s2 > 0 then dh else dl) (if s2 > 0 then al else ah) (if s1 > 0 then bl else bh) ≤
        hsq d a b ∧
      hsq d a b ≤
        hsq (if s1 * s2 > 0 then dl else dh) (if s2 > 0 then ah else al) (if s1 > 0 then bh else bl) := by
  obtain ⟨hd, ha, hb⟩ := hp
  have hd0 : 0 < d := hdl.trans_le hd.1
  have hdh : 0 < dh := hd0.trans_le hd.2
  have ha0 : 0 ≤ a := hal.trans ha.1
  have hb0 : 0 ≤ b := hbl.trans hb.1
  have mem : ∀ {x y z}, x ∈ Icc dl dh → y ∈ Icc al ah → z ∈ Icc bl bh →
      InBoxR dl dh al ah bl bh x y z := fun hx hy hz => ⟨hx, hy, hz⟩
  have dL : dl ∈ Icc dl dh := ⟨le_rfl, hd.1.trans hd.2⟩
  have dH : dh ∈ Icc dl dh := ⟨hd.1.trans hd.2, le_rfl⟩
  have aL : al ∈ Icc al ah := ⟨le_rfl, ha.1.trans ha.2⟩
  have aH : ah ∈ Icc al ah := ⟨ha.1.trans ha.2, le_rfl⟩
  have bL : bl ∈ Icc bl bh := ⟨le_rfl, hb.1.trans hb.2⟩
  have bH : bh ∈ Icc bl bh := ⟨hb.1.trans hb.2, le_rfl⟩
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
  · -- S₁ ≥ 0, S₂ ≥ 0
    have P1 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h1.1 rfl x y z (mem hx hy hz)
    have P2 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h2.1 rfl x y z (mem hx hy hz)
    simp only at P1 P2
    constructor
    · calc hsq dh al bl ≤ hsq dh al b := (hsq_b_cmp hdh hbl hb.1).1 (P1 _ _ _ dH aL bL)
            (P1 _ _ _ dH aL hb)
        _ ≤ hsq dh a b := (hsq_a_cmp hdh hal ha.1).1 (P2 _ _ _ dH aL hb) (P2 _ _ _ dH ha hb)
        _ ≤ hsq d a b := (hsq_d_cmp hd0 hd.2).1 (Or.inl ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
            (Or.inl ⟨P1 _ _ _ dH ha hb, P2 _ _ _ dH ha hb⟩)
    · calc hsq d a b ≤ hsq dl a b := (hsq_d_cmp hdl hd.1).1
            (Or.inl ⟨P1 _ _ _ dL ha hb, P2 _ _ _ dL ha hb⟩)
            (Or.inl ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
        _ ≤ hsq dl ah b := (hsq_a_cmp hdl ha0 ha.2).1 (P2 _ _ _ dL ha hb) (P2 _ _ _ dL aH hb)
        _ ≤ hsq dl ah bh := (hsq_b_cmp hdl hb0 hb.2).1 (P1 _ _ _ dL aH hb) (P1 _ _ _ dL aH bH)
  · -- S₁ ≥ 0, S₂ ≤ 0
    have P1 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h1.1 rfl x y z (mem hx hy hz)
    have P2 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h2.2 rfl x y z (mem hx hy hz)
    simp only at P1 P2
    constructor
    · calc hsq dl ah bl ≤ hsq dl ah b := (hsq_b_cmp hdl hbl hb.1).1 (P1 _ _ _ dL aH bL)
            (P1 _ _ _ dL aH hb)
        _ ≤ hsq dl a b := (hsq_a_cmp hdl ha0 ha.2).2 (P2 _ _ _ dL ha hb) (P2 _ _ _ dL aH hb)
        _ ≤ hsq d a b := (hsq_d_cmp hdl hd.1).2 (Or.inl ⟨P1 _ _ _ dL ha hb, P2 _ _ _ dL ha hb⟩)
            (Or.inl ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
    · calc hsq d a b ≤ hsq dh a b := (hsq_d_cmp hd0 hd.2).2
            (Or.inl ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
            (Or.inl ⟨P1 _ _ _ dH ha hb, P2 _ _ _ dH ha hb⟩)
        _ ≤ hsq dh al b := (hsq_a_cmp hdh hal ha.1).2 (P2 _ _ _ dH aL hb) (P2 _ _ _ dH ha hb)
        _ ≤ hsq dh al bh := (hsq_b_cmp hdh hb0 hb.2).1 (P1 _ _ _ dH aL hb) (P1 _ _ _ dH aL bH)
  · -- S₁ ≤ 0, S₂ ≥ 0
    have P1 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h1.2 rfl x y z (mem hx hy hz)
    have P2 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h2.1 rfl x y z (mem hx hy hz)
    simp only at P1 P2
    constructor
    · calc hsq dl al bh ≤ hsq dl al b := (hsq_b_cmp hdl hb0 hb.2).2 (P1 _ _ _ dL aL hb)
            (P1 _ _ _ dL aL bH)
        _ ≤ hsq dl a b := (hsq_a_cmp hdl hal ha.1).1 (P2 _ _ _ dL aL hb) (P2 _ _ _ dL ha hb)
        _ ≤ hsq d a b := (hsq_d_cmp hdl hd.1).2 (Or.inr ⟨P1 _ _ _ dL ha hb, P2 _ _ _ dL ha hb⟩)
            (Or.inr ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
    · calc hsq d a b ≤ hsq dh a b := (hsq_d_cmp hd0 hd.2).2
            (Or.inr ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
            (Or.inr ⟨P1 _ _ _ dH ha hb, P2 _ _ _ dH ha hb⟩)
        _ ≤ hsq dh ah b := (hsq_a_cmp hdh ha0 ha.2).1 (P2 _ _ _ dH ha hb) (P2 _ _ _ dH aH hb)
        _ ≤ hsq dh ah bl := (hsq_b_cmp hdh hbl hb.1).2 (P1 _ _ _ dH aH bL) (P1 _ _ _ dH aH hb)
  · -- S₁ ≤ 0, S₂ ≤ 0
    have P1 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h1.2 rfl x y z (mem hx hy hz)
    have P2 := fun x y z (hx : x ∈ Icc dl dh) (hy : y ∈ Icc al ah) (hz : z ∈ Icc bl bh) =>
      h2.2 rfl x y z (mem hx hy hz)
    simp only at P1 P2
    constructor
    · calc hsq dh ah bh ≤ hsq dh ah b := (hsq_b_cmp hdh hb0 hb.2).2 (P1 _ _ _ dH aH hb)
            (P1 _ _ _ dH aH bH)
        _ ≤ hsq dh a b := (hsq_a_cmp hdh ha0 ha.2).2 (P2 _ _ _ dH ha hb) (P2 _ _ _ dH aH hb)
        _ ≤ hsq d a b := (hsq_d_cmp hd0 hd.2).1 (Or.inr ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
            (Or.inr ⟨P1 _ _ _ dH ha hb, P2 _ _ _ dH ha hb⟩)
    · calc hsq d a b ≤ hsq dl a b := (hsq_d_cmp hdl hd.1).1
            (Or.inr ⟨P1 _ _ _ dL ha hb, P2 _ _ _ dL ha hb⟩)
            (Or.inr ⟨P1 _ _ _ hd ha hb, P2 _ _ _ hd ha hb⟩)
        _ ≤ hsq dl al b := (hsq_a_cmp hdl hal ha.1).2 (P2 _ _ _ dL aL hb) (P2 _ _ _ dL ha hb)
        _ ≤ hsq dl al bl := (hsq_b_cmp hdl hbl hb.1).2 (P1 _ _ _ dL aL bL) (P1 _ _ _ dL aL hb)

/-! ### The half chord at a point, `p_a` and `from_p` -/

/-- The four factors of `P`. -/
theorem lensP_factors (a b d : ℝ) :
    lensP a b d = (a + b - d) * (d + a - b) * (d + b - a) * (a + b + d) := by
  unfold lensP; ring

theorem hPtLo_sound {d a b : α} (hd : 0 < val d) (ha : 0 < val a) (hb : 0 < val b) :
    Lo (hPtLo d a b) (√(lensP (val a) (val b) (val d)) / (2 * val d)) := by
  have hf1 : Lo (subLo (addLo (chk a) (chk b)) (chk d)) (val a + val b - val d) :=
    lo_sub (lo_add (lo_chk a) (lo_chk b)) (hi_chk d)
  have hf2 : Lo (subLo (addLo (chk d) (chk a)) (chk b)) (val d + val a - val b) :=
    lo_sub (lo_add (lo_chk d) (lo_chk a)) (hi_chk b)
  have hf3 : Lo (subLo (addLo (chk d) (chk b)) (chk a)) (val d + val b - val a) :=
    lo_sub (lo_add (lo_chk d) (lo_chk b)) (hi_chk a)
  have hf4 : Lo (addLo (addLo (chk a) (chk b)) (chk d)) (val a + val b + val d) :=
    lo_add (lo_add (lo_chk a) (lo_chk b)) (lo_chk d)
  have h0 : 0 ≤ √(lensP (val a) (val b) (val d)) / (2 * val d) := by positivity
  unfold hPtLo
  dsimp only
  split_ifs with hp hK
  · simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, p1⟩, p2⟩, p3⟩ := hp
    have e1 := (lo_le_of hf1 l1).trans' (pos_spec p1).2.le
    have e2 := (lo_le_of hf2 l2).trans' (pos_spec p2).2.le
    have e3 := (lo_le_of hf3 l3).trans' (pos_spec p3).2.le
    have hK' := lo_mul (lo_mul (lo_mul hf1 hf2 e1 e2) hf3 (mul_nonneg e1 e2) e3) hf4
      (mul_nonneg (mul_nonneg e1 e2) e3) (by linarith)
    rw [← lensP_factors] at hK'
    refine lo_max ((lo_div (lo_sqrt hK') (hi_add (hi_chk d) (hi_chk d)) (Real.sqrt_nonneg _)
      (by linarith)).mono (le_of_eq (by ring))) (lo_zLo h0)
  · exact lo_zLo h0
  · exact lo_zLo h0

theorem hPtHi_sound {d a b : α} (hc : LensCross (val a) (val b) (val d)) :
    Hi (hPtHi d a b) (√(lensP (val a) (val b) (val d)) / (2 * val d)) := by
  obtain ⟨ha, hb, h1, h2⟩ := hc
  have hd : 0 < val d := lt_of_le_of_lt (abs_nonneg _) h1
  have h1' := abs_lt.mp h1
  have hf1 : Hi (subHi (addHi (chk a) (chk b)) (chk d)) (val a + val b - val d) :=
    hi_sub (hi_add (hi_chk a) (hi_chk b)) (lo_chk d)
  have hf2 : Hi (subHi (addHi (chk d) (chk a)) (chk b)) (val d + val a - val b) :=
    hi_sub (hi_add (hi_chk d) (hi_chk a)) (lo_chk b)
  have hf3 : Hi (subHi (addHi (chk d) (chk b)) (chk a)) (val d + val b - val a) :=
    hi_sub (hi_add (hi_chk d) (hi_chk b)) (lo_chk a)
  have hf4 : Hi (addHi (addHi (chk a) (chk b)) (chk d)) (val a + val b + val d) :=
    hi_add (hi_add (hi_chk a) (hi_chk b)) (hi_chk d)
  have e1 : 0 < val a + val b - val d := by linarith
  have e2 : 0 < val d + val a - val b := by linarith
  have e3 : 0 < val d + val b - val a := by linarith
  have hK := hi_mul (hi_mul (hi_mul hf1 hf2 e1.le e2.le) hf3 (by positivity) e3.le) hf4
    (by positivity) (by linarith)
  rw [← lensP_factors] at hK
  have hmain := (hi_div (hi_sqrt hK (by rw [lensP_factors]; positivity))
    (lo_add (lo_chk d) (lo_chk d)) (Real.sqrt_nonneg _)).mono
    (show √(lensP (val a) (val b) (val d)) / (2 * val d) ≤
      √(lensP (val a) (val b) (val d)) / (val d + val d) from le_of_eq (by ring))
  unfold hPtHi
  dsimp only
  split_ifs with hneg hle
  · exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hneg
    rcases hneg with (⟨f, n⟩ | ⟨f, n⟩) | ⟨f, n⟩
    · linarith [le_hi_of hf1 f, (nonpos_spec n).2]
    · linarith [le_hi_of hf2 f, (nonpos_spec n).2]
    · linarith [le_hi_of hf3 f, (nonpos_spec n).2]
  · exact hi_min hmain ((hi_chk a).mono (halfChord_le ha hd))
  · exact hi_min hmain ((hi_chk b).mono (by rw [← lensP_comm]; exact halfChord_le hb hd))


theorem paPt_sound {d a b : α} (hd : 0 ≤ val d) :
    Encl (paPt d a b) ((val d ^ 2 + val a ^ 2 - val b ^ 2) / (2 * val d)) := by
  unfold paPt
  dsimp only
  exact ((encl_of_lo_hi (lo_add (lo_mul (lo_chk d) (lo_chk d) hd hd)
    (lo_hi_of_encl (encl_sqDiff a b)).1) (hi_add (hi_mul (hi_chk d) (hi_chk d) hd hd)
    (lo_hi_of_encl (encl_sqDiff a b)).2)).div ((Encl.point d).add (Encl.point d))).congr
    (by ring)

theorem le_mul_of_le_sq {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : c ≤ u ^ 2) (h2 : c ≤ v ^ 2) :
    c ≤ u * v := by
  rcases le_total u v with h | h <;> nlinarith

theorem mul_le_of_sq_le {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : u ^ 2 ≤ c) (h2 : v ^ 2 ≤ c) :
    u * v ≤ c := by
  rcases le_total u v with h | h <;> nlinarith

/-- `p = (d² + x² - y²)/(2d)`. -/
def pfun (d x y : ℝ) : ℝ := (d ^ 2 + x ^ 2 - y ^ 2) / (2 * d)

theorem pfun_x {d x1 x2 y : ℝ} (hd : 0 < d) (hx : 0 ≤ x1) (h : x1 ≤ x2) :
    pfun d x1 y ≤ pfun d x2 y := by
  unfold pfun; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith

theorem pfun_y {d x y1 y2 : ℝ} (hd : 0 < d) (hy : 0 ≤ y1) (h : y1 ≤ y2) :
    pfun d x y2 ≤ pfun d x y1 := by
  unfold pfun; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith

theorem pfun_d {d1 d2 x y : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2) :
    (0 ≤ d1 ^ 2 + y ^ 2 - x ^ 2 → 0 ≤ d2 ^ 2 + y ^ 2 - x ^ 2 → pfun d1 x y ≤ pfun d2 x y) ∧
    (d1 ^ 2 + y ^ 2 - x ^ 2 ≤ 0 → d2 ^ 2 + y ^ 2 - x ^ 2 ≤ 0 → pfun d2 x y ≤ pfun d1 x y) := by
  have h2 : 0 < d2 := h1.trans_le h12
  have e := pa_sub_d (a := x) (b := y) h1 h2
  constructor
  · intro k1 k2
    rw [← sub_nonneg]; unfold pfun; rw [e]
    have := le_mul_of_le_sq h1.le h2.le (show x ^ 2 - y ^ 2 ≤ d1 ^ 2 by linarith)
      (show x ^ 2 - y ^ 2 ≤ d2 ^ 2 by linarith)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · intro k1 k2
    rw [← sub_nonneg]; unfold pfun
    rw [← neg_sub, e, neg_nonneg]
    have := mul_le_of_sq_le h1.le h2.le (show d1 ^ 2 ≤ x ^ 2 - y ^ 2 by linarith)
      (show d2 ^ 2 ≤ x ^ 2 - y ^ 2 by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith)) (by positivity)

theorem SignOn.swap {s : Int} {dl dh al ah bl bh : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (h : SignOn s dl dh al ah bl bh f) : SignOn s dl dh bl bh al ah (fun d x y => f d y x) :=
  ⟨fun hs d x y hp => h.1 hs d y x ⟨hp.1, hp.2.2, hp.2.1⟩,
    fun hs d x y hp => h.2 hs d y x ⟨hp.1, hp.2.2, hp.2.1⟩⟩

/-- **`paBox`** encloses `p = (d² + x² - y²)/(2d)` over the box, with the corner rule in `d` when
the sign `s` of `d² + y² - x²` is certified. -/
theorem paBox_sound {dl dh xl xh yl yh : α} {s : Int} (hs : s = 1 ∨ s = -1 ∨ s = 0)
    (hS : SignOn s (val dl) (val dh) (val xl) (val xh) (val yl) (val yh)
      (fun d x y => d ^ 2 + y ^ 2 - x ^ 2))
    (fdl : isFin dl = true) (fdh : isFin dh = true) (hdl : 0 < val dl) (hxl : 0 ≤ val xl)
    (hyl : 0 ≤ val yl) {d x y : ℝ}
    (hp : InBoxR (val dl) (val dh) (val xl) (val xh) (val yl) (val yh) d x y) :
    Encl (paBox dl dh xl xh yl yh s) (pfun d x y) := by
  obtain ⟨hd, hx, hy⟩ := hp
  have hd0 : 0 < d := hdl.trans_le hd.1
  have hdh : 0 < val dh := hd0.trans_le hd.2
  have hx0 : 0 ≤ x := hxl.trans hx.1
  have hy0 : 0 ≤ y := hyl.trans hy.1
  have dL : val dl ∈ Icc (val dl) (val dh) := ⟨le_rfl, hd.1.trans hd.2⟩
  have dH : val dh ∈ Icc (val dl) (val dh) := ⟨hd.1.trans hd.2, le_rfl⟩
  unfold paBox
  rcases hs with rfl | rfl | rfl
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, gt_iff_lt, zero_lt_one]
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    have S := fun z (hz : z ∈ Icc (val dl) (val dh)) => hS.1 rfl z x y ⟨hz, hx, hy⟩
    simp only at S
    constructor
    · calc val (paPt dl xl yh).lo ≤ pfun (val dl) (val xl) (val yh) :=
            (paPt_sound hdl.le).lo_le hok.1
        _ ≤ pfun (val dl) x (val yh) := pfun_x hdl hxl hx.1
        _ ≤ pfun (val dl) x y := pfun_y hdl hy0 hy.2
        _ ≤ pfun d x y := (pfun_d hdl hd.1).1 (S _ dL) (S _ hd)
    · calc pfun d x y ≤ pfun (val dh) x y := (pfun_d hd0 hd.2).1 (S _ hd) (S _ dH)
        _ ≤ pfun (val dh) (val xh) y := pfun_x hdh hx0 hx.2
        _ ≤ pfun (val dh) (val xh) (val yl) := pfun_y hdh hyl hy.1
        _ ≤ val (paPt dh xh yl).hi := (paPt_sound hdh.le).le_hi hok.2
  · simp only [ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true, ↓reduceIte,
      gt_iff_lt, Left.neg_pos_iff, Int.reduceLT]
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    have S := fun z (hz : z ∈ Icc (val dl) (val dh)) => hS.2 rfl z x y ⟨hz, hx, hy⟩
    simp only at S
    constructor
    · calc val (paPt dh xl yh).lo ≤ pfun (val dh) (val xl) (val yh) :=
            (paPt_sound hdh.le).lo_le hok.1
        _ ≤ pfun (val dh) x (val yh) := pfun_x hdh hxl hx.1
        _ ≤ pfun (val dh) x y := pfun_y hdh hy0 hy.2
        _ ≤ pfun d x y := (pfun_d hd0 hd.2).2 (S _ hd) (S _ dH)
    · calc pfun d x y ≤ pfun (val dl) x y := (pfun_d hdl hd.1).2 (S _ dL) (S _ hd)
        _ ≤ pfun (val dl) (val xh) y := pfun_x hdl hx0 hx.2
        _ ≤ pfun (val dl) (val xh) (val yl) := pfun_y hdl hyl hy.1
        _ ≤ val (paPt dl xh yl).hi := (paPt_sound hdl.le).le_hi hok.2
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hn : Encl (Ival.mkChk (sqDiff xl yh).lo (sqDiff xh yl).hi
        ((sqDiff xl yh).ok && (sqDiff xh yl).ok)) (x ^ 2 - y ^ 2) := by
      apply Encl.mkChk
      intro hok _ _
      simp only [Bool.and_eq_true] at hok
      constructor
      · have := (encl_sqDiff xl yh).lo_le hok.1
        nlinarith [hx.1, hy.2]
      · have := (encl_sqDiff xh yl).le_hi hok.2
        nlinarith [hx.2, hy.1]
    have hden : Encl (Ival.mkChk (dblIv dl).lo (dblIv dh).hi ((dblIv dl).ok && (dblIv dh).ok))
        (2 * d) := by
      apply Encl.mkChk
      intro hok _ _
      simp only [Bool.and_eq_true] at hok
      constructor
      · have := ((Encl.point dl).add (Encl.point dl)).lo_le hok.1
        unfold dblIv; linarith [hd.1]
      · have := ((Encl.point dh).add (Encl.point dh)).le_hi hok.2
        unfold dblIv; linarith [hd.2]
    have hD : Encl (Ival.mkChk dl dh true) d := Encl.mkChk fun _ _ _ => ⟨hd.1, hd.2⟩
    refine (((Encl.ofDyadic 1 1).mul hD).add (hn.div hden)).congr ?_
    unfold pfun
    field_simp
    ring

/-- **`hFromP`**: `h² = x² - p²` with `x ∈ [xl, xh]`, `p` enclosed, narrows the bounds of `h`. -/
theorem hFromP_sound {xl xh : α} {P : Ival α} {cur : (α × Bool) × (α × Bool)} {x px h : ℝ}
    (hxl : 0 ≤ val xl) (hx : x ∈ Icc (val xl) (val xh)) (hP : Encl P px) (hh0 : 0 ≤ h)
    (hh : h ^ 2 = x ^ 2 - px ^ 2) (hlo : Lo cur.1 h) (hhi : Hi cur.2 h) :
    Lo (hFromP xl xh P cur).1 h ∧ Hi (hFromP xl xh P cur).2 h := by
  have hx0 : 0 ≤ x := hxl.trans hx.1
  have hxh : 0 ≤ val xh := hx0.trans hx.2
  have hP2 := lo_hi_of_encl hP.sqr
  have esq : √(h ^ 2) = h := Real.sqrt_sq hh0
  unfold hFromP
  dsimp only
  constructor
  · split_ifs with ht
    · refine lo_max hlo ?_
      have := lo_sqrt ((lo_sub (lo_mul (lo_chk xl) (lo_chk xl) hxl hxl) hP2.2).mono
        (show val xl * val xl - px ^ 2 ≤ h ^ 2 by rw [hh]; nlinarith [hx.1]))
      rwa [esq] at this
    · exact hlo
  · refine hi_min hhi ?_
    have ht2 := (hi_sub (hi_mul (hi_chk xh) (hi_chk xh) hxh hxh) hP2.1).mono
      (show h ^ 2 ≤ val xh * val xh - px ^ 2 by rw [hh]; nlinarith [hx.2])
    have ht2' : Hi (if le (subHi (mulHi (chk xh) (chk xh)) (P.sqr.lo, P.sqr.ok)).1 zeroUp = true then
        ((zeroUp : α), (subHi (mulHi (chk xh) (chk xh)) (P.sqr.lo, P.sqr.ok)).2 &&
          isFin (zeroUp : α))
        else subHi (mulHi (chk xh) (chk xh)) (P.sqr.lo, P.sqr.ok)) (h ^ 2) := by
      split_ifs with hle
      · intro hf
        simp only [Bool.and_eq_true] at hf
        obtain ⟨f1, v1⟩ := ht2 hf.1
        exact ⟨hf.2, v1.trans (le_sound _ _ f1 hf.2 hle)⟩
      · exact ht2
    have := hi_sqrt ht2' (sq_nonneg h)
    rwa [esq] at this

/-! ### The half chord over a box -/

theorem val_ite (c : Prop) [Decidable c] (x y : α) :
    val (if c then x else y) = if c then val x else val y := by
  split_ifs <;> rfl

theorem halfChord_nonneg (a b d : ℝ) (hd : 0 < d) : 0 ≤ √(lensP a b d) / (2 * d) := by
  positivity

theorem hCorner_sound {dl dh al ah bl bh : α} {s1 s2 : Int} (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1)
    (h1 : SignOn s1 (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => d ^ 2 + a ^ 2 - b ^ 2))
    (h2 : SignOn s2 (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => d ^ 2 + b ^ 2 - a ^ 2))
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hdl : 0 < val dl) (hal : 0 < val al) (hbl : 0 < val bl) {d a b : ℝ}
    (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b) :
    Encl (hCorner dl dh al ah bl bh s1 s2) (√(lensP a b d) / (2 * d)) := by
  have hc := hsq_corner h1 h2 hs1 hs2 hdl hal.le hbl.le hp
  obtain ⟨hd, ha, hb⟩ := hp
  have hd0 : 0 < d := hdl.trans_le hd.1
  simp only [← val_ite] at hc
  unfold hCorner
  dsimp only
  have memd : ∀ c : Prop, ∀ [Decidable c], ∀ x y : α, (x = dl ∨ x = dh) → (y = dl ∨ y = dh) →
      val (if c then x else y) ∈ Icc (val dl) (val dh) := by
    intro c _ x y hx hy
    split_ifs
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl, hd.1.trans hd.2⟩
      · exact ⟨hd.1.trans hd.2, le_rfl⟩
    · rcases hy with rfl | rfl
      · exact ⟨le_rfl, hd.1.trans hd.2⟩
      · exact ⟨hd.1.trans hd.2, le_rfl⟩
  have mema : ∀ c : Prop, ∀ [Decidable c], ∀ x y : α, (x = al ∨ x = ah) → (y = al ∨ y = ah) →
      val (if c then x else y) ∈ Icc (val al) (val ah) := by
    intro c _ x y hx hy
    split_ifs
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl, ha.1.trans ha.2⟩
      · exact ⟨ha.1.trans ha.2, le_rfl⟩
    · rcases hy with rfl | rfl
      · exact ⟨le_rfl, ha.1.trans ha.2⟩
      · exact ⟨ha.1.trans ha.2, le_rfl⟩
  have memb : ∀ c : Prop, ∀ [Decidable c], ∀ x y : α, (x = bl ∨ x = bh) → (y = bl ∨ y = bh) →
      val (if c then x else y) ∈ Icc (val bl) (val bh) := by
    intro c _ x y hx hy
    split_ifs
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl, hb.1.trans hb.2⟩
      · exact ⟨hb.1.trans hb.2, le_rfl⟩
    · rcases hy with rfl | rfl
      · exact ⟨le_rfl, hb.1.trans hb.2⟩
      · exact ⟨hb.1.trans hb.2, le_rfl⟩
  have m1 := memd (s1 * s2 > 0) dh dl (Or.inr rfl) (Or.inl rfl)
  have m2 := mema (s2 > 0) al ah (Or.inl rfl) (Or.inr rfl)
  have m3 := memb (s1 > 0) bl bh (Or.inl rfl) (Or.inr rfl)
  have M1 := memd (s1 * s2 > 0) dl dh (Or.inl rfl) (Or.inr rfl)
  have M2 := mema (s2 > 0) ah al (Or.inr rfl) (Or.inl rfl)
  have M3 := memb (s1 > 0) bh bl (Or.inr rfl) (Or.inl rfl)
  apply encl_of_lo_hi
  · refine (hPtLo_sound (hdl.trans_le m1.1) (hal.trans_le m2.1) (hbl.trans_le m3.1)).mono ?_
    rw [← sqrt_hsq (hdl.trans_le m1.1), ← sqrt_hsq hd0]
    exact Real.sqrt_le_sqrt hc.1
  · refine (hPtHi_sound (hbox _ _ _ ⟨M1, M2, M3⟩)).mono ?_
    rw [← sqrt_hsq (hdl.trans_le M1.1), ← sqrt_hsq hd0]
    exact Real.sqrt_le_sqrt hc.2

theorem hLoK_sound {dl dh al ah bl bh : α} {d a b : ℝ} (hc : LensCross a b d)
    (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b) :
    Lo (hLoK dl dh al ah bl bh) (√(lensP a b d) / (2 * d)) := by
  obtain ⟨hd, ha, hb⟩ := hp
  obtain ⟨ha0, hb0, h1, h2⟩ := hc
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg _) h1
  have h1' := abs_lt.mp h1
  have e1 : 0 < a + b - d := by linarith
  have e2 : 0 < d + a - b := by linarith
  have e3 : 0 < d + b - a := by linarith
  have hf1 : Lo (subLo (addLo (chk al) (chk bl)) (chk dh)) (a + b - d) :=
    (lo_sub (lo_add (lo_chk al) (lo_chk bl)) (hi_chk dh)).mono (by linarith [ha.1, hb.1, hd.2])
  have hf2 : Lo (subLo (addLo (chk dl) (chk al)) (chk bh)) (d + a - b) :=
    (lo_sub (lo_add (lo_chk dl) (lo_chk al)) (hi_chk bh)).mono (by linarith [ha.1, hb.2, hd.1])
  have hf3 : Lo (subLo (addLo (chk dl) (chk bl)) (chk ah)) (d + b - a) :=
    (lo_sub (lo_add (lo_chk dl) (lo_chk bl)) (hi_chk ah)).mono (by linarith [ha.2, hb.1, hd.1])
  have hf4 : Lo (addLo (addLo (chk al) (chk bl)) (chk dl)) (a + b + d) :=
    (lo_add (lo_add (lo_chk al) (lo_chk bl)) (lo_chk dl)).mono (by linarith [ha.1, hb.1, hd.1])
  have h0 := halfChord_nonneg a b d hd0
  unfold hLoK
  dsimp only
  split_ifs with hq hK
  · have hK' := lo_mul (lo_mul (lo_mul hf1 hf2 e1.le e2.le) hf3 (by positivity) e3.le) hf4
      (by positivity) (by linarith)
    rw [← lensP_factors] at hK'
    exact (lo_div (lo_sqrt hK') (hi_add (hi_of_le hd.2) (hi_of_le hd.2)) (Real.sqrt_nonneg _)
      (by linarith)).mono (le_of_eq (by ring))
  · exact lo_zLo h0
  · exact lo_zLo h0

theorem hHiK_sound {dl dh al ah bl bh : α} {d a b : ℝ} (hc : LensCross a b d)
    (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b) :
    Hi (hHiK dl dh al ah bl bh) (√(lensP a b d) / (2 * d)) := by
  obtain ⟨hd, ha, hb⟩ := hp
  have hc' := hc
  obtain ⟨ha0, hb0, h1, h2⟩ := hc
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg _) h1
  have h1' := abs_lt.mp h1
  have e1 : 0 < a + b - d := by linarith
  have e2 : 0 < d + a - b := by linarith
  have e3 : 0 < d + b - a := by linarith
  have hf1 : Hi (subHi (addHi (chk ah) (chk bh)) (chk dl)) (a + b - d) :=
    (hi_sub (hi_add (hi_chk ah) (hi_chk bh)) (lo_chk dl)).mono (by linarith [ha.2, hb.2, hd.1])
  have hf2 : Hi (subHi (addHi (chk dh) (chk ah)) (chk bl)) (d + a - b) :=
    (hi_sub (hi_add (hi_chk dh) (hi_chk ah)) (lo_chk bl)).mono (by linarith [ha.2, hb.1, hd.2])
  have hf3 : Hi (subHi (addHi (chk dh) (chk bh)) (chk al)) (d + b - a) :=
    (hi_sub (hi_add (hi_chk dh) (hi_chk bh)) (lo_chk al)).mono (by linarith [ha.1, hb.2, hd.2])
  have hf4 : Hi (addHi (addHi (chk ah) (chk bh)) (chk dh)) (a + b + d) :=
    (hi_add (hi_add (hi_chk ah) (hi_chk bh)) (hi_chk dh)).mono (by linarith [ha.2, hb.2, hd.2])
  have hK := hi_mul (hi_mul (hi_mul hf1 hf2 e1.le e2.le) hf3 (by positivity) e3.le) hf4
    (by positivity) (by linarith)
  rw [← lensP_factors] at hK
  unfold hHiK
  dsimp only
  refine hi_min (hi_min ((hi_div (hi_sqrt hK hc'.lensP_pos.le) (lo_add (lo_of_fin fun _ => hd.1)
    (lo_of_fin fun _ => hd.1)) (Real.sqrt_nonneg _)).mono (le_of_eq (by ring))) ?_) ?_
  · exact hi_of_le ((halfChord_le ha0 hd0).trans ha.2)
  · exact hi_of_le ((by rw [← lensP_comm]; exact halfChord_le hb0 hd0 :
      √(lensP a b d) / (2 * d) ≤ b).trans hb.2)

theorem sSigns_mem (dl dh al ah bl bh : α) :
    ((sSigns dl dh al ah bl bh).1 = 1 ∨ (sSigns dl dh al ah bl bh).1 = -1 ∨
      (sSigns dl dh al ah bl bh).1 = 0) ∧
    ((sSigns dl dh al ah bl bh).2 = 1 ∨ (sSigns dl dh al ah bl bh).2 = -1 ∨
      (sSigns dl dh al ah bl bh).2 = 0) := by
  unfold sSigns
  dsimp only
  exact ⟨(sgnI_spec _).2.2, (sgnI_spec _).2.2⟩

/-- **`hBoxLens`** encloses the half chord over a box of region `1`. -/
theorem hBoxLens_sound {dl dh al ah bl bh : α} (fdl : isFin dl = true) (fdh : isFin dh = true)
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hdl : 0 < val dl) (hal : 0 < val al) (hbl : 0 < val bl) {d a b : ℝ}
    (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b) :
    Encl (hBoxLens dl dh al ah bl bh (sSigns dl dh al ah bl bh).1 (sSigns dl dh al ah bl bh).2)
      (√(lensP a b d) / (2 * d)) := by
  have hc := hbox d a b hp
  have hd0 := hc.rho_pos
  obtain ⟨S1, S2⟩ := sSigns_sound (dl := dl) (dh := dh) (al := al) (ah := ah) (bl := bl)
    (bh := bh) hdl.le hal.le hbl.le
  unfold hBoxLens
  split_ifs with hcr
  · simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hcr
    obtain ⟨m1, m2⟩ := sSigns_mem (α := α) dl dh al ah bl bh
    have r1 : (sSigns dl dh al ah bl bh).1 = 1 ∨ (sSigns dl dh al ah bl bh).1 = -1 := by
      rcases m1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hcr.1
    have r2 : (sSigns dl dh al ah bl bh).2 = 1 ∨ (sSigns dl dh al ah bl bh).2 = -1 := by
      rcases m2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hcr.2
    exact hCorner_sound r1 r2 S1 S2 hbox hdl hal hbl hp
  · dsimp only
    obtain ⟨hd, ha, hb⟩ := hp
    have hh0 := halfChord_nonneg a b d hd0
    have hsq_eq : (√(lensP a b d) / (2 * d)) ^ 2 = lensP a b d / (2 * d) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hc.lensP_pos.le]
    obtain ⟨m1, m2⟩ := sSigns_mem (α := α) dl dh al ah bl bh
    have pa := paBox_sound m2 S2 fdl fdh hdl hal.le hbl.le ⟨hd, ha, hb⟩
    have pb := paBox_sound m1 S1.swap fdl fdh hdl hbl.le hal.le ⟨hd, hb, ha⟩
    have inner := hFromP_sound (cur := (hLoK dl dh al ah bl bh, hHiK dl dh al ah bl bh))
      hal.le ha pa hh0
      (by rw [hsq_eq, lensP_div_eq hd0]; rfl) (hLoK_sound hc ⟨hd, ha, hb⟩)
      (hHiK_sound hc ⟨hd, ha, hb⟩)
    have outer := hFromP_sound hbl.le hb pb hh0
      (by rw [hsq_eq, ← lensP_comm, lensP_div_eq hd0]; rfl) inner.1 inner.2
    exact encl_of_lo_hi (lo_max outer.1 (lo_zLo hh0)) outer.2

theorem hi_self_of_nonneg {p : α × Bool} (h : nonneg p.1 = true) : Hi p (val p.1) :=
  fun _ => ⟨(nonneg_spec h).1, le_rfl⟩

theorem halfChord_le_min {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    √(lensP a b d) / (2 * d) ≤ a ∧ √(lensP a b d) / (2 * d) ≤ b :=
  ⟨halfChord_le ha hd, by rw [← lensP_comm]; exact halfChord_le hb hd⟩

/-- **`hMixed`** encloses the half chord at every point with `a, b, d > 0`. -/
theorem hMixed_sound {dl dh al ah bl bh : α} {d a b : ℝ} (fah : isFin ah = true)
    (fbh : isFin bh = true) (hdl : isFin dl = true → val dl ≤ d) (hdh : d ≤ val dh)
    (ha : a ∈ Icc (val al) (val ah)) (hb : b ∈ Icc (val bl) (val bh)) (ha0 : 0 < a) (hb0 : 0 < b)
    (hd0 : 0 < d) : Encl (hMixed dl dh al ah bl bh) (√(lensP a b d) / (2 * d)) := by
  have eA : clampHi ah = ah := clampHi_of_pos (fun _ => ha.2) ha0 fah
  have eB : clampHi bh = bh := clampHi_of_pos (fun _ => hb.2) hb0 fbh
  have hf1 : Hi (subHi (addHi (chk ah) (chk bh)) (chk dl)) (a + b - d) :=
    hi_sub (hi_add (hi_of_le ha.2) (hi_of_le hb.2)) (lo_of_fin hdl)
  have hf2 : Hi (subHi (addHi (chk dh) (chk ah)) (chk bl)) (d + a - b) :=
    hi_sub (hi_add (hi_of_le hdh) (hi_of_le ha.2)) (lo_of_fin fun _ => hb.1)
  have hf3 : Hi (subHi (addHi (chk dh) (chk bh)) (chk al)) (d + b - a) :=
    hi_sub (hi_add (hi_of_le hdh) (hi_of_le hb.2)) (lo_of_fin fun _ => ha.1)
  have hf4 : Hi (addHi (addHi (chk ah) (chk bh)) (chk dh)) (a + b + d) :=
    hi_add (hi_add (hi_of_le ha.2) (hi_of_le hb.2)) (hi_of_le hdh)
  have h0 := halfChord_nonneg a b d hd0
  have hm := halfChord_le_min ha0 hb0 hd0
  have hh0 : Hi (if le ah bh = true then chk ah else chk bh) (√(lensP a b d) / (2 * d)) := by
    split_ifs
    · exact hi_of_le (hm.1.trans ha.2)
    · exact hi_of_le (hm.2.trans hb.2)
  have den : Lo (addLo (chk dl) (chk dl)) (d + d) := lo_add (lo_of_fin hdl) (lo_of_fin hdl)
  unfold hMixed
  dsimp only
  rw [eA, eB]
  generalize (if le ah bh = true then chk ah else chk bh) = hh at hh0 ⊢
  split_ifs with hneg hnn
  · have hP : lensP a b d ≤ 0 := by
      apply lensP_nonpos_of_factor ha0 hb0 hd0
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hneg
      rcases hneg with (⟨f, n⟩ | ⟨f, n⟩) | ⟨f, n⟩
      · left; linarith [le_hi_of hf1 f, (nonpos_spec n).2]
      · right; left; linarith [le_hi_of hf2 f, (nonpos_spec n).2]
      · right; right; linarith [le_hi_of hf3 f, (nonpos_spec n).2]
    rw [Real.sqrt_eq_zero'.2 hP, zero_div]
    exact Encl.zero
  · refine encl_of_lo_hi (lo_zLo h0) (hi_min ?_ hh0)
    by_cases hall : 0 ≤ a + b - d ∧ 0 ≤ d + a - b ∧ 0 ≤ d + b - a
    · obtain ⟨e1, e2, e3⟩ := hall
      have hK := hi_mul (hi_mul (hi_mul hf1 hf2 e1 e2) hf3 (by positivity) e3) hf4
        (by positivity) (by linarith)
      rw [← lensP_factors] at hK
      exact (hi_div (hi_sqrt hK (by rw [lensP_factors]; positivity)) den
        (Real.sqrt_nonneg _)).mono (le_of_eq (by ring))
    · have hP : lensP a b d ≤ 0 := by
        apply lensP_nonpos_of_factor ha0 hb0 hd0
        by_contra hcon
        push Not at hcon
        exact hall ⟨by linarith [hcon.1], by linarith [hcon.2.1], by linarith [hcon.2.2]⟩
      rw [Real.sqrt_eq_zero'.2 hP, zero_div]
      simp only [Bool.and_eq_true] at hnn
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnn
      have v1 := (nonneg_spec n1).2
      have v2 := (nonneg_spec n2).2
      have v3 := (nonneg_spec n3).2
      have v4 := (nonneg_spec n4).2
      have hK := hi_mul (hi_mul (hi_mul (hi_self_of_nonneg n1) (hi_self_of_nonneg n2) v1 v2)
        (hi_self_of_nonneg n3) (by positivity) v3) (hi_self_of_nonneg n4) (by positivity) v4
      exact (hi_div (hi_sqrt hK (by positivity)) den (Real.sqrt_nonneg _)).mono (by positivity)
  · exact encl_of_lo_hi (lo_zLo h0) hh0

/-- **`halfChordIv` encloses the half chord `√P/(2d)`** at every point of the box with
`a, b, d > 0`. -/
theorem halfChordIv_sound {dl dh al ah bl bh : α} {d a b : ℝ} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hdl : isFin dl = true → val dl ≤ d) (hdh : d ≤ val dh) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) (ha0 : 0 < a) (hb0 : 0 < b) (hd0 : 0 < d) :
    Encl (halfChordIv dl dh al ah bl bh) (√(lensP a b d) / (2 * d)) := by
  have R := lensReg_sound fal fah fbl fbh hdl (fun _ => hdh) ha hb
  have h0 := halfChord_nonneg a b d hd0
  have hm := halfChord_le_min ha0 hb0 hd0
  unfold halfChordIv
  dsimp only
  split_ifs with h023 h1 hpos
  · simp only [Bool.or_eq_true, beq_iff_eq] at h023
    have hP : lensP a b d ≤ 0 := by
      rcases h023 with (h | h) | h
      · rcases R.1 h with h' | h' | h'
        · linarith
        · linarith
        · exact lensP_nonpos_of_add_le ha0.le hb0.le h'
      · exact lensP_nonpos_of_le_sub ha0.le hd0.le (R.2.2.1 h).2
      · exact lensP_nonpos_of_le_sub' hb0.le hd0.le (R.2.2.2 h).2
    rw [Real.sqrt_eq_zero'.2 hP, zero_div]
    exact Encl.zero
  · simp only [beq_iff_eq] at h1
    obtain ⟨hc, hal, hbl, fdl, fdh, -⟩ := R.2.1 h1
    have hbox : ∀ d' a' b', InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d' a' b' →
        LensCross a' b' d' := fun d' a' b' hp =>
      ((lensReg_sound fal fah fbl fbh (fun _ => hp.1.1) (fun _ => hp.1.2) hp.2.1 hp.2.2).2.1
        h1).1
    have hdl0 : 0 < val dl := (hbox _ _ _ ⟨⟨le_rfl, (hdl fdl).trans hdh⟩,
      ⟨le_rfl, ha.1.trans ha.2⟩, ⟨le_rfl, hb.1.trans hb.2⟩⟩).rho_pos
    exact hBoxLens_sound fdl fdh hbox hdl0 hal hbl ⟨⟨hdl fdl, hdh⟩, ha, hb⟩
  · exact hMixed_sound fah fbh hdl hdh ha hb ha0 hb0 hd0
  · rw [clampHi_of_pos (fun _ => ha.2) ha0 fah]
    exact encl_of_lo_hi (lo_zLo h0) (hi_of_le (hm.1.trans ha.2))
  · rw [clampHi_of_pos (fun _ => hb.2) hb0 fbh]
    exact encl_of_lo_hi (lo_zLo h0) (hi_of_le (hm.2.trans hb.2))

/-! ## Gradient -/

/-- **`lensGradBase` encloses the three clamped partial derivatives** of `hasDerivAt_lens_clamp`
(`lensDC a b d x y z = gA x + gB y + gD z`) at every point of the box with `a, b, d > 0`. -/
theorem lensGradBase_sound {dl0 dh0 al ah bl bh : α} {d a b : ℝ} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (fdh : isFin dh0 = true) (hdl : isFin dl0 = true → val dl0 ≤ d) (hdh : d ≤ val dh0)
    (ha : a ∈ Icc (val al) (val ah)) (hb : b ∈ Icc (val bl) (val bh)) (ha0 : 0 < a)
    (hb0 : 0 < b) (hd0 : 0 < d) :
    Encl (lensGradBase dl0 dh0 al ah bl bh).1 (-2 * a * √(1 - lensCos a b d ^ 2)) ∧
      Encl (lensGradBase dl0 dh0 al ah bl bh).2.1 (2 * a * Real.arccos (lensCos a b d)) ∧
      Encl (lensGradBase dl0 dh0 al ah bl bh).2.2 (2 * b * Real.arccos (lensCos b a d)) := by
  have edh : clampHi dh0 = dh0 := clampHi_of_pos (fun _ => hdh) hd0 fdh
  have hdl' : isFin (clampLo dl0) = true → val (clampLo dl0) ≤ d :=
    fun hf => clampLo_le hf hdl hd0.le
  have hdh' : d ≤ val (clampHi dh0) := by rw [edh]; exact hdh
  have R := lensReg_sound fal fah fbl fbh hdl' (fun _ => hdh') ha hb
  have z0 : Encl (Ival.zero : Ival α) 0 := Encl.zero
  have cA : -2 * a * √(1 - lensCos a b d ^ 2) =
      -(√(lensP a b d) / (2 * d) + √(lensP a b d) / (2 * d)) := by
    rw [mul_assoc, halfChord_eq ha0 hd0]; ring
  unfold lensGradBase
  dsimp only
  split_ifs with h0 h2 h3
  · simp only [beq_iff_eq] at h0
    have hab : a + b ≤ d := by
      rcases R.1 h0 with h | h | h
      · linarith
      · linarith
      · exact h
    have c1 : 1 ≤ lensCos a b d := lensCos_ge_one_of_sq ha0 hd0 (by nlinarith)
    have c2 : 1 ≤ lensCos b a d := lensCos_ge_one_of_sq hb0 hd0 (by nlinarith)
    have s1 := sqrt_one_sub_sq_eq_zero (show 1 ≤ |lensCos a b d| from c1.trans (le_abs_self _))
    refine ⟨z0.congr (by rw [s1]; ring), z0.congr (by rw [Real.arccos_of_one_le c1]; ring),
      z0.congr (by rw [Real.arccos_of_one_le c2]; ring)⟩
  · simp only [beq_iff_eq] at h2
    obtain ⟨-, hle⟩ := R.2.2.1 h2
    have c1 : lensCos a b d ≤ -1 := lensCos_le_neg_one_of_sq ha0 hd0 (by nlinarith)
    have c2 : 1 ≤ lensCos b a d := lensCos_ge_one_of_sq hb0 hd0 (by nlinarith)
    have s1 := sqrt_one_sub_sq_eq_zero (show 1 ≤ |lensCos a b d| by
      rw [abs_of_neg (by linarith)]; linarith)
    refine ⟨z0.congr (by rw [s1]; ring), ?_, z0.congr (by rw [Real.arccos_of_one_le c2]; ring)⟩
    rw [Real.arccos_of_le_neg_one c1]
    exact (encl_twoPi.mul (Encl.mkChk fun _ _ _ => ⟨ha.1, ha.2⟩)).congr (by ring)
  · simp only [beq_iff_eq] at h3
    obtain ⟨-, hle⟩ := R.2.2.2 h3
    have c1 : 1 ≤ lensCos a b d := lensCos_ge_one_of_sq ha0 hd0 (by nlinarith)
    have c2 : lensCos b a d ≤ -1 := lensCos_le_neg_one_of_sq hb0 hd0 (by nlinarith)
    have s1 := sqrt_one_sub_sq_eq_zero (show 1 ≤ |lensCos a b d| from c1.trans (le_abs_self _))
    refine ⟨z0.congr (by rw [s1]; ring), z0.congr (by rw [Real.arccos_of_one_le c1]; ring), ?_⟩
    rw [Real.arccos_of_le_neg_one c2]
    exact (encl_twoPi.mul (Encl.mkChk fun _ _ _ => ⟨hb.1, hb.2⟩)).congr (by ring)
  · have eA : clampHi ah = ah := clampHi_of_pos (fun _ => ha.2) ha0 fah
    have eB : clampHi bh = bh := clampHi_of_pos (fun _ => hb.2) hb0 fbh
    have hta := halfAngC_sound (ρl0 := clampLo al) (ρh := clampHi ah) (rl0 := clampLo dl0)
      (rh := clampHi dh0) (Rl := bl) (Rh := bh) (by rw [eA]; exact fah) (by rw [edh]; exact fdh)
      ha0.le hd0.le (fun hf => clampLo_le hf (fun _ => ha.1) ha0.le) (by rw [eA]; exact ha.2)
      hdl' hdh' hb
    have htb := halfAngC_sound (ρl0 := clampLo bl) (ρh := clampHi bh) (rl0 := clampLo dl0)
      (rh := clampHi dh0) (Rl := al) (Rh := ah) (by rw [eB]; exact fbh) (by rw [edh]; exact fdh)
      hb0.le hd0.le (fun hf => clampLo_le hf (fun _ => hb.1) hb0.le) (by rw [eB]; exact hb.2)
      hdl' hdh' ha
    rw [angH_eq_lensAng ha0 hd0 hb0.le] at hta
    rw [angH_eq_lensAng hb0 hd0 ha0.le] at htb
    obtain ⟨θa0, -⟩ := lensAng_mem a b d
    obtain ⟨θb0, -⟩ := lensAng_mem b a d
    have hA := lo_hi_of_encl hta
    have hB := lo_hi_of_encl htb
    refine ⟨?_, ?_, ?_⟩
    · rw [cA]
      have hh := halfChordIv_sound fal fah fbl fbh hdl' hdh' ha hb ha0 hb0 hd0
      exact (hh.add hh).neg
    · refine encl_of_lo_hi (lo_max ?_ (lo_zLo (mul_nonneg (by positivity)
        (Real.arccos_nonneg _)))) ?_
      · have t := lo_mul (lo_of_fin fun hf => clampLo_le hf (fun _ => ha.1) ha0.le) hA.1 ha0.le θa0
        exact (lo_add t t).mono (le_of_eq (by unfold lensAng; ring))
      · have t := hi_mul (hi_of_le (x := clampHi ah) (by rw [eA]; exact ha.2)) hA.2 ha0.le θa0
        exact (hi_add t t).mono (le_of_eq (by unfold lensAng; ring))
    · refine encl_of_lo_hi (lo_max ?_ (lo_zLo (mul_nonneg (by positivity)
        (Real.arccos_nonneg _)))) ?_
      · have t := lo_mul (lo_of_fin fun hf => clampLo_le hf (fun _ => hb.1) hb0.le) hB.1 hb0.le θb0
        exact (lo_add t t).mono (le_of_eq (by unfold lensAng; ring))
      · have t := hi_mul (hi_of_le (x := clampHi bh) (by rw [eB]; exact hb.2)) hB.2 hb0.le θb0
        exact (hi_add t t).mono (le_of_eq (by unfold lensAng; ring))

end Lens

end Gap2

end

end TSPConstantL2
