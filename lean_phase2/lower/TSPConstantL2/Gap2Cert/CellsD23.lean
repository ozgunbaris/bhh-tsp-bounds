/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsFront

/-!
# G12 (v): the value of `d₂₃` over the hull box of a `u`-box

On an aligned cell the hull box of `(r₃, s, φ)` need not satisfy `s_hi ≤ r₃_lo` (`GeomBox`), so the
bounds of `d23sqRangeP` are proved at single points with `0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`, from
`0 ≤ r₃_lo` and `s_hi ≤ r₃_hi` of the box (which `d23U` arranges):

* `d23sqP_lo`: the lower end (no upper bound on `φ` needed);
* `d23sqP_pt`: the enclosure when also `φ ≤ φ_hi ≤ π`;
* **`d23sqU_sound`**: the enclosure of `d₂₃²` by `d23sqU` (with the widening of `trigR` at `π`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd QF sigF sigF_nonneg sigF_le_one sigF_mono band_ok
  lowcut cut0_encl sigRangeP_sound quad_max SCEncl)
open TSPCheckL2.Gap2.MainCell (Box SC2 sigRangeP d23sqRangeP twoI sc2)
open TSPConstantL2.Gap2.MainCell (sc2_lo sc2_hi)
open TSPCheckL2.Gap2.Cells (trigR d23sqU)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The point facts used for `d₂₃²`: the point lies in the box in `r₃` (lower end), `s`, `φ`
(lower end) and satisfies `0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`. -/
structure D23Pt (B : Box α) (q : MainCell.P3) : Prop where
  r0 : 0 ≤ val B.r3lo
  a0 : val B.r3lo ≤ crd q 0
  a1 : val B.slo ≤ crd q 1
  b1 : crd q 1 ≤ val B.shi
  s0 : 0 ≤ crd q 1
  sr : crd q 1 ≤ crd q 0
  p0 : 0 ≤ val B.phlo
  a2 : val B.phlo ≤ crd q 2
  ppi : crd q 2 ≤ Real.pi

theorem QF_eq (q : MainCell.P3) :
    QF q = crd q 1 ^ 2 + 4 * (sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1))) := by
  unfold QF; ring

theorem QF_nonneg' {q : MainCell.P3} (h0 : 0 ≤ crd q 1) (h1 : crd q 1 ≤ crd q 0) : 0 ≤ QF q := by
  rw [QF_eq]
  have := sigF_nonneg (crd q 2)
  have : 0 ≤ crd q 0 * (crd q 0 - crd q 1) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- `r₃_lo (r₃_lo - s) ≤ r₃ (r₃ - s)` for `0 ≤ r₃_lo ≤ r₃`, `s ≤ r₃`. -/
theorem lo_prod_le {a x s : ℝ} (h0 : 0 ≤ a) (hax : a ≤ x) (hs : s ≤ x) :
    a * (a - s) ≤ x * (x - s) := by
  rcases le_total s a with h | h
  · exact mul_le_mul hax (by linarith) (by linarith) (by linarith)
  · have : a * (a - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
    have : 0 ≤ x * (x - s) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- **The lower end of `d23sqRangeP`** at a point. -/
theorem d23sqP_lo {B : Box α} {T : SC2 α} (hl : SCEncl T.lo (val B.phlo)) {q : MainCell.P3}
    (h : D23Pt B q) (hok : (d23sqRangeP B T).ok = true)
    (flo : isFin (d23sqRangeP B T).lo = true) : val (d23sqRangeP B T).lo ≤ QF q := by
  have hσ0 : sigF (val B.phlo) ≤ sigF (crd q 2) := sigF_mono h.p0 h.a2 h.ppi
  have sg0 : Encl (sigRangeP B.phlo B.phlo ⟨T.lo, T.lo⟩) (sigF (val B.phlo)) :=
    sigRangeP_sound (T := ⟨T.lo, T.lo⟩) hl hl le_rfl le_rfl h.p0 (h.a2.trans h.ppi)
  have hsv : Encl (Ival.mkChk B.slo B.shi true) (crd q 1) :=
    Encl.mkChk fun _ _ _ => ⟨h.a1, h.b1⟩
  have h2I : Encl (twoI : Ival α) 2 := (Encl.ofInt (α := α) 2).congr (by norm_num)
  have hu := hsv.sub ((h2I.mul (Encl.point B.r3lo)).mul sg0)
  have hqq := hu.sqr
  have hom := cut0_encl (Encl.one.sub sg0) (sub_nonneg.2 (sigF_le_one _))
  have he := ((Encl.ofInt (α := α) 4).mul (Encl.point B.r3lo).sqr).mul (sg0.mul hom)
  have hlo0 := (Encl.point (α := α) (Ival.sqr ((Ival.mkChk B.slo B.shi true).sub
    ((twoI.mul (Ival.point B.r3lo)).mul (sigRangeP B.phlo B.phlo ⟨T.lo, T.lo⟩)))).lo).add he
  unfold d23sqRangeP at hok flo ⊢
  dsimp only [Ival.mkChk] at hok flo ⊢
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hq_ok, hl0_ok⟩ := band_ok hok
  have hQ0 := QF_nonneg' h.s0 h.sr
  refine lowcut hlo0 hl0_ok ?_ hQ0 flo
  obtain ⟨-, -, k2, -⟩ := hqq hq_ok
  have m1 := lo_prod_le h.r0 h.a0 h.sr
  have m2 : sigF (val B.phlo) * (val B.r3lo * (val B.r3lo - crd q 1)) ≤
      sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) := by
    rcases le_total 0 (val B.r3lo * (val B.r3lo - crd q 1)) with hp | hp
    · exact mul_le_mul hσ0 m1 hp (sigF_nonneg _)
    · have : sigF (val B.phlo) * (val B.r3lo * (val B.r3lo - crd q 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sigF_nonneg _) hp
      have : 0 ≤ sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) :=
        mul_nonneg (sigF_nonneg _) (mul_nonneg (by linarith [h.r0, h.a0]) (by linarith [h.sr]))
      linarith
  have e1 : (crd q 1 - 2 * val B.r3lo * sigF (val B.phlo)) ^ 2 =
      crd q 1 ^ 2 - 4 * crd q 1 * val B.r3lo * sigF (val B.phlo) +
        4 * val B.r3lo ^ 2 * sigF (val B.phlo) ^ 2 := by ring
  rw [e1] at k2
  rw [QF_eq]
  push_cast
  nlinarith

/-- The upper end of the convex quadratic `s² + 4 r₃_hi σ_hi (r₃_hi - s)` at an end `s'` with
`s' ≤ r₃_hi`. -/
theorem hiAt_encl {r3hi s' : α} {σ : ℝ} {sh : Ival α} (hsh : Encl sh σ) (hσ : 0 ≤ σ)
    (hs : val s' ≤ val r3hi) :
    Encl ((Ival.point s').sqr.add
        (((if ((Ival.point r3hi).sub (Ival.point s')).ok &&
              le ((Ival.point r3hi).sub (Ival.point s')).lo zeroDn then
            Ival.mkChk zeroDn ((Ival.point r3hi).sub (Ival.point s')).hi
              ((Ival.point r3hi).sub (Ival.point s')).ok
          else (Ival.point r3hi).sub (Ival.point s')).mul
          ((Ival.ofInt 4).mul (Ival.point r3hi))).mul sh))
      (val s' ^ 2 + (-(4 * val r3hi * σ)) * val s' + 4 * val r3hi ^ 2 * σ) := by
  have ha := cut0_encl ((Encl.point r3hi).sub (Encl.point s')) (by linarith : 0 ≤ val r3hi - val s')
  refine ((Encl.point s').sqr.add ((ha.mul ((Encl.ofInt (α := α) 4).mul
    (Encl.point r3hi))).mul hsh)).congr ?_
  push_cast; ring

/-- **`d23sqRangeP` at a point** with `φ ≤ φ_hi ≤ π` and `s_hi ≤ r₃_hi`. -/
theorem d23sqP_pt {B : Box α} {T : SC2 α} (hl : SCEncl T.lo (val B.phlo))
    (hh : SCEncl T.hi (val B.phhi)) {q : MainCell.P3} (h : D23Pt B q)
    (b0 : crd q 0 ≤ val B.r3hi) (b2 : crd q 2 ≤ val B.phhi) (hpi : val B.phhi ≤ Real.pi)
    (shr : val B.shi ≤ val B.r3hi) :
    Encl (d23sqRangeP B T) (QF q) := by
  intro hok
  have flo : isFin (d23sqRangeP B T).lo = true := by
    unfold d23sqRangeP at hok ⊢; dsimp only [Ival.mkChk] at hok ⊢
    exact (band_ok (band_ok hok).1).2
  have fhi : isFin (d23sqRangeP B T).hi = true := by
    unfold d23sqRangeP at hok ⊢; dsimp only [Ival.mkChk] at hok ⊢
    exact (band_ok hok).2
  refine ⟨flo, fhi, d23sqP_lo hl h hok flo, ?_⟩
  have hσ1 : sigF (crd q 2) ≤ sigF (val B.phhi) := sigF_mono (h.p0.trans h.a2) b2 hpi
  have sg1 : Encl (sigRangeP B.phhi B.phhi ⟨T.hi, T.hi⟩) (sigF (val B.phhi)) :=
    sigRangeP_sound (T := ⟨T.hi, T.hi⟩) hh hh le_rfl le_rfl (h.p0.trans (h.a2.trans b2)) hpi
  have hσ0 := sigF_nonneg (val B.phhi)
  unfold d23sqRangeP at hok ⊢
  dsimp only [Ival.mkChk] at hok ⊢
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, hi2⟩ := band_ok hok
  obtain ⟨hok, h1ok⟩ := band_ok hok
  obtain ⟨-, h0ok⟩ := band_ok hok
  obtain ⟨-, -, -, hmax⟩ := maxChk_spec hi2
  rw [hmax]
  obtain ⟨-, -, -, u0⟩ := hiAt_encl sg1 hσ0 (by linarith [h.a1, h.b1, shr] : val B.slo ≤ val B.r3hi)
    h0ok
  obtain ⟨-, -, -, u1⟩ := hiAt_encl sg1 hσ0 shr h1ok
  have m1 : crd q 0 * (crd q 0 - crd q 1) ≤ val B.r3hi * (val B.r3hi - crd q 1) :=
    mul_le_mul b0 (by linarith) (by linarith [h.sr]) (by linarith [h.r0, h.a0])
  have m2 : sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) ≤
      sigF (val B.phhi) * (val B.r3hi * (val B.r3hi - crd q 1)) :=
    mul_le_mul hσ1 m1 (mul_nonneg (by linarith [h.r0, h.a0]) (by linarith [h.sr]))
      (sigF_nonneg _)
  have := quad_max (s := crd q 1) h.a1 h.b1 u0 u1
  have key : QF q ≤ crd q 1 ^ 2 + -(4 * val B.r3hi * sigF (val B.phhi)) * crd q 1 +
      4 * val B.r3hi ^ 2 * sigF (val B.phhi) := by
    rw [QF_eq]; nlinarith
  exact key.trans this

/-- The fields of `trigR` read by `d23sqU`. -/
theorem trigR_fields (lo hi : α) :
    (trigR lo hi).T = sc2 lo (trigR lo hi).hi1 ∧
    ((trigR lo hi).top = false → (trigR lo hi).hi1 = hi ∧
      (le hi (piLo : α × Bool).1 && (piLo : α × Bool).2) = true) := by
  unfold trigR
  by_cases htop : (le hi (piLo : α × Bool).1 && (piLo : α × Bool).2) = true
  · simp only [htop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩
  · have htop' : (le hi (piLo : α × Bool).1 && (piLo : α × Bool).2) = false :=
      Bool.eq_false_iff.2 htop
    simp only [htop', Bool.not_false, ↓reduceIte]
    exact ⟨rfl, fun h => by simp at h⟩

/-- `s'² + 4 r₃_hi (r₃_hi - s')` at an end `s' ≤ r₃_hi` (the widened `hiAt` of `d23sqU`). -/
theorem hiAt1_encl {r3hi s' : α} (hs : val s' ≤ val r3hi) :
    Encl ((Ival.point s').sqr.add
        ((if ((Ival.point r3hi).sub (Ival.point s')).ok &&
              le ((Ival.point r3hi).sub (Ival.point s')).lo zeroDn then
            Ival.mkChk zeroDn ((Ival.point r3hi).sub (Ival.point s')).hi
              ((Ival.point r3hi).sub (Ival.point s')).ok
          else (Ival.point r3hi).sub (Ival.point s')).mul
          ((Ival.ofInt 4).mul (Ival.point r3hi))))
      (val s' ^ 2 + (-(4 * val r3hi)) * val s' + 4 * val r3hi ^ 2) := by
  have ha := cut0_encl ((Encl.point r3hi).sub (Encl.point s')) (by linarith : 0 ≤ val r3hi - val s')
  refine ((Encl.point s').sqr.add (ha.mul ((Encl.ofInt (α := α) 4).mul
    (Encl.point r3hi)))).congr ?_
  push_cast; ring

/-- **`d₂₃²` over the hull box** (`d23sqU`), at a point with `0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`, for a box
with `0 ≤ r₃_lo`, `s_hi ≤ r₃_hi`. -/
theorem d23sqU_sound {B : Box α} {q : MainCell.P3} (h : D23Pt B q) (b0 : crd q 0 ≤ val B.r3hi)
    (b2 : crd q 2 ≤ val B.phhi) (shr : val B.shi ≤ val B.r3hi) (fhi : isFin B.phhi = true) :
    Encl (d23sqU B (trigR B.phlo B.phhi)) (QF q) := by
  obtain ⟨hT, hnt⟩ := trigR_fields B.phlo B.phhi
  unfold d23sqU
  dsimp only
  cases e : (trigR B.phlo B.phhi).top
  · obtain ⟨e1, e2⟩ := hnt e
    obtain ⟨hle, p2⟩ := band_ok e2
    obtain ⟨fp, vp⟩ := TSPConstant.Elem.piLo_sound (α := α) p2
    have hpi : val B.phhi ≤ Real.pi := (le_sound _ _ fhi fp hle).trans vp
    simp only [Bool.not_false, ↓reduceIte]
    rw [hT, e1]
    exact d23sqP_pt (sc2_lo _ _) (sc2_hi _ _) h b0 b2 hpi shr
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Encl.mkChk
    intro hok flo _
    obtain ⟨hok, m2⟩ := band_ok hok
    obtain ⟨hok, h1ok⟩ := band_ok hok
    obtain ⟨d0ok, h0ok⟩ := band_ok hok
    refine ⟨?_, ?_⟩
    · rw [hT] at d0ok flo ⊢
      exact d23sqP_lo (B := { B with phhi := (trigR B.phlo B.phhi).hi1 }) (sc2_lo _ _)
        ⟨h.r0, h.a0, h.a1, h.b1, h.s0, h.sr, h.p0, h.a2, h.ppi⟩ d0ok flo
    · obtain ⟨-, -, -, hmax⟩ := maxChk_spec m2
      rw [hmax]
      obtain ⟨-, -, -, u0⟩ := hiAt1_encl (r3hi := B.r3hi) (s' := B.slo)
        (by linarith [h.a1, h.b1, shr]) h0ok
      obtain ⟨-, -, -, u1⟩ := hiAt1_encl (r3hi := B.r3hi) (s' := B.shi) shr h1ok
      have := quad_max (s := crd q 1) h.a1 h.b1 u0 u1
      have r3n : 0 ≤ crd q 0 := le_trans h.r0 h.a0
      have m1 : crd q 0 * (crd q 0 - crd q 1) ≤ val B.r3hi * (val B.r3hi - crd q 1) :=
        mul_le_mul b0 (by linarith) (by linarith [h.sr]) (by linarith)
      have m0 : 0 ≤ crd q 0 * (crd q 0 - crd q 1) := mul_nonneg r3n (by linarith [h.sr])
      have m2' : sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) ≤
          crd q 0 * (crd q 0 - crd q 1) := by
        have := sigF_le_one (crd q 2); nlinarith
      have key : QF q ≤ crd q 1 ^ 2 + -(4 * val B.r3hi) * crd q 1 + 4 * val B.r3hi ^ 2 := by
        rw [QF_eq]; nlinarith
      exact key.trans this

end Cells

end

end Gap2

end TSPConstantL2
