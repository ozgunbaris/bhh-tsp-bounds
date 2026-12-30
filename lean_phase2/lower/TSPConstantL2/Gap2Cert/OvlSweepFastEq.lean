/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlSweepFast
import TSPCheckL2.Gap2.OvlFast
import Mathlib.Tactic.SplitIfs

/-!
# `sweepK = sweep`

For every `DirArith` instance and every input, the sweep `Ovl.Fast.sweepK` of
`TSPCheckL2/Gap2/OvlSweepFast.lean` returns the same `SweepRes` as `Ovl.sweep`
(**`sweepK_eq`**, function form `sweepK_fun`).

Method: each function in continuation form applies its continuation to the fields of the result of
the direct function (`lo0K_eq`, …, `spPossK_eq`; case analysis on the tests, then `rfl`);
`lowsK_eq` and `upsK_eq` give the eleven fields of `sweepSector`; `sweepLoop_eq` (induction on the
number of sectors) shows that the loop is the fold of `sweepStepF` over `List.range' q n`, which is
the loop of `sweep` for `q = 0` (`sweepStepF_fun`).
-/

namespace TSPConstantL2

namespace Gap2

namespace OvlSweepFastEq

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPCheckL2.Gap2 TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α]

/-! ## Bounds with flags -/

theorem lo0K_eq {β : Type} (v : α) (f : Bool) (k : α → Bool → β) :
    Fast.lo0K v f k = k (lo0 (v, f)).1 (lo0 (v, f)).2 := by
  simp only [Fast.lo0K, lo0]; split_ifs <;> rfl

theorem mulLoK_eq {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) :
    Fast.mulLoK av af bv bf k = k (mulLo (av, af) (bv, bf)).1 (mulLo (av, af) (bv, bf)).2 := by
  simp only [Fast.mulLoK, mulLo]; split_ifs <;> rfl

theorem sqrtLoK_eq {β : Type} (v : α) (f : Bool) (k : α → Bool → β) :
    Fast.sqrtLoK v f k = k (sqrtLo (v, f)).1 (sqrtLo (v, f)).2 := by
  simp only [Fast.sqrtLoK, sqrtLo]; split_ifs <;> rfl

theorem divHiK_eq {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) :
    Fast.divHiK av af bv bf k = k (divHi (av, af) (bv, bf)).1 (divHi (av, af) (bv, bf)).2 := by
  simp only [Fast.divHiK, divHi]; split_ifs <;> rfl

theorem maxUBK_eq {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) :
    Fast.maxUBK av af bv bf k = k (maxUB (av, af) (bv, bf)).1 (maxUB (av, af) (bv, bf)).2 := by
  simp only [Fast.maxUBK, maxUB, maxChk]; split_ifs <;> rfl

theorem minLBK_eq {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) :
    Fast.minLBK av af bv bf k = k (minLB (av, af) (bv, bf)).1 (minLB (av, af) (bv, bf)).2 := by
  simp only [Fast.minLBK, minLB, minChk]; split_ifs <;> rfl

/-! ## Ring integrals and `meas` -/

theorem ringLoK_eq {β : Type} (a b : α) (k : α → Bool → β) :
    Fast.ringLoK a b k = k (ringLo a b).1 (ringLo a b).2 := by
  simp only [Fast.ringLoK, lo0K_eq, mulLoK_eq]; rfl

theorem ringLK_eq {β : Type} (xv : α) (xf : Bool) (yv : α) (yf : Bool) (k : α → Bool → β) :
    Fast.ringLK xv xf yv yf k = k (ringL (xv, xf) (yv, yf)).1 (ringL (xv, xf) (yv, yf)).2 := by
  simp only [Fast.ringLK, maxUBK_eq, ringLoK_eq]
  simp only [ringL, clamp0]
  split_ifs <;> (try simp only [*, ↓reduceIte, Bool.false_eq_true]) <;> rfl

theorem ringUK_eq {β : Type} (xv : α) (xf : Bool) (yv : α) (yf : Bool) (k : α → Bool → β) :
    Fast.ringUK xv xf yv yf k = k (ringU (xv, xf) (yv, yf)).1 (ringU (xv, xf) (yv, yf)).2 := by
  simp only [Fast.ringUK, maxUBK_eq]
  simp only [ringU, clamp0]
  split_ifs <;> (try simp only [*, ↓reduceIte, Bool.false_eq_true]) <;> rfl

theorem measL0K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (k : α → Bool → β) :
    Fast.measL0K lv lf hv hf k =
      k (meas (lv, lf) (hv, hf) [] false).1 (meas (lv, lf) (hv, hf) [] false).2 := by
  simp only [Fast.measL0K, ringLK_eq, lo0K_eq]; rfl

theorem measL1K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (k : α → Bool → β) :
    Fast.measL1K lv lf hv hf i1l i1h i1o k =
      k (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] false).1
        (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] false).2 := by
  simp only [Fast.measL1K, maxUBK_eq, minLBK_eq, ringLK_eq, ringUK_eq, lo0K_eq]; rfl

theorem measL2K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (i2l i2h : α) (i2o : Bool) (k : α → Bool → β) :
    Fast.measL2K lv lf hv hf i1l i1h i1o i2l i2h i2o k =
      k (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] false).1
        (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] false).2 := by
  simp only [Fast.measL2K, maxUBK_eq, minLBK_eq, ringLK_eq, ringUK_eq, lo0K_eq]; rfl

theorem measU0K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (k : α → Bool → β) :
    Fast.measU0K lv lf hv hf k =
      k (meas (lv, lf) (hv, hf) [] true).1 (meas (lv, lf) (hv, hf) [] true).2 := by
  simp only [Fast.measU0K, ringUK_eq]; rfl

theorem measU1K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (k : α → Bool → β) :
    Fast.measU1K lv lf hv hf i1l i1h i1o k =
      k (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] true).1
        (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] true).2 := by
  simp only [Fast.measU1K, maxUBK_eq, minLBK_eq, ringLK_eq, ringUK_eq]; rfl

theorem measU2K_eq {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (i2l i2h : α) (i2o : Bool) (k : α → Bool → β) :
    Fast.measU2K lv lf hv hf i1l i1h i1o i2l i2h i2o k =
      k (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] true).1
        (meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] true).2 := by
  simp only [Fast.measU2K, maxUBK_eq, minLBK_eq, ringLK_eq, ringUK_eq]; rfl

theorem measL0F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) :
    Fast.measL0F lv lf hv hf = meas (lv, lf) (hv, hf) [] false := by
  unfold Fast.measL0F; exact measL0K_eq lv lf hv hf Prod.mk

theorem measL1F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) :
    Fast.measL1F lv lf hv hf i1l i1h i1o = meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] false := by
  unfold Fast.measL1F; exact measL1K_eq lv lf hv hf i1l i1h i1o Prod.mk

theorem measL2F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool)
    (i2l i2h : α) (i2o : Bool) :
    Fast.measL2F lv lf hv hf i1l i1h i1o i2l i2h i2o =
      meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] false := by
  unfold Fast.measL2F; exact measL2K_eq lv lf hv hf i1l i1h i1o i2l i2h i2o Prod.mk

theorem measU0F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) :
    Fast.measU0F lv lf hv hf = meas (lv, lf) (hv, hf) [] true := by
  unfold Fast.measU0F; exact measU0K_eq lv lf hv hf Prod.mk

theorem measU1F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) :
    Fast.measU1F lv lf hv hf i1l i1h i1o = meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩] true := by
  unfold Fast.measU1F; exact measU1K_eq lv lf hv hf i1l i1h i1o Prod.mk

theorem measU2F_eq (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool)
    (i2l i2h : α) (i2o : Bool) :
    Fast.measU2F lv lf hv hf i1l i1h i1o i2l i2h i2o =
      meas (lv, lf) (hv, hf) [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] true := by
  unfold Fast.measU2F; exact measU2K_eq lv lf hv hf i1l i1h i1o i2l i2h i2o Prod.mk

/-! ## Radial sets -/

theorem sureIvK_eq {β : Type} (bv : α) (bf : Bool) (pv : α) (pf : Bool)
    (k : α → α → Bool → β) :
    Fast.sureIvK bv bf pv pf k = k (sureIv (bv, bf) (pv, pf)).lo (sureIv (bv, bf) (pv, pf)).hi
      (sureIv (bv, bf) (pv, pf)).ok := by
  simp only [Fast.sureIvK, Fast.empK, lo0K_eq, mulLoK_eq, sqrtLoK_eq, divHiK_eq, Prod.eta]
  simp only [sureIv, addLo, chk]
  split_ifs <;> (try simp only [*, ↓reduceIte, Bool.false_eq_true]) <;> rfl

theorem possIvK_eq {β : Type} (bv : α) (bf : Bool) (pv : α) (pf : Bool)
    (k : α → α → Bool → β) :
    Fast.possIvK bv bf pv pf k = k (possIv (bv, bf) (pv, pf)).lo (possIv (bv, bf) (pv, pf)).hi
      (possIv (bv, bf) (pv, pf)).ok := by
  simp only [Fast.possIvK, Fast.empK, lo0K_eq, maxUBK_eq]
  simp only [possIv]
  split_ifs <;> (try simp only [*, ↓reduceIte, Bool.false_eq_true]) <;> rfl

theorem sbMinK_eq {β : Type} (BE : Array (Ival α × Ival α)) (q : Nat) (nv : α) (nf : Bool)
    (k : α → Bool → β) :
    Fast.sbMinK BE q nv nf k =
      k (sectorB BE q (nv, nf)).1.1 (sectorB BE q (nv, nf)).1.2 := by
  unfold Fast.sbMinK sectorB
  split
  · rw [Array.getElem_eq_getD (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩),
      Array.getElem_eq_getD (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)]
    simp only [minLBK_eq]; split_ifs <;> rfl
  · simp only [minLBK_eq]; split_ifs <;> rfl

theorem sbMaxK_eq {β : Type} (BE : Array (Ival α × Ival α)) (q : Nat) (nv : α) (nf : Bool)
    (k : α → Bool → β) :
    Fast.sbMaxK BE q nv nf k =
      k (sectorB BE q (nv, nf)).2.1 (sectorB BE q (nv, nf)).2.2 := by
  unfold Fast.sbMaxK sectorB
  split
  · rw [Array.getElem_eq_getD (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩),
      Array.getElem_eq_getD (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)]
    simp only [maxUBK_eq]; split_ifs <;> rfl
  · simp only [maxUBK_eq]; split_ifs <;> rfl

theorem spSureK_eq {β : Type} (rel : RelD α) (q : Nat) (k : α → α → Bool → β) :
    Fast.spSureK rel q k =
      k (Fast.spSure rel q).lo (Fast.spSure rel q).hi (Fast.spSure rel q).ok := by
  rcases rel with _ | ⟨R, BE⟩
  · rfl
  · simp only [Fast.spSureK, sbMinK_eq, sureIvK_eq]; rfl

theorem spPossK_eq {β : Type} (rel : RelD α) (q : Nat) (k : α → α → Bool → β) :
    Fast.spPossK rel q k =
      k (Fast.spPoss rel q).lo (Fast.spPoss rel q).hi (Fast.spPoss rel q).ok := by
  rcases rel with _ | ⟨R, BE⟩
  · rfl
  · simp only [Fast.spPossK, sbMaxK_eq, possIvK_eq]; rfl

theorem spSureF_eq (rel : RelD α) (q : Nat) : Fast.spSureF rel q = Fast.spSure rel q := by
  unfold Fast.spSureF; exact spSureK_eq rel q RIv.mk

theorem spPossF_eq (rel : RelD α) (q : Nat) : Fast.spPossF rel q = Fast.spPoss rel q := by
  unfold Fast.spPossF; exact spPossK_eq rel q RIv.mk

/-! ## Sector ends without the array of `bEnds` -/

theorem ivMulK_eq {β : Type} (al ah : α) (ao : Bool) (bl bh : α) (bo : Bool)
    (k : α → α → Bool → β) :
    Fast.ivMulK al ah ao bl bh bo k =
      k (Ival.mul (⟨al, ah, ao⟩ : Ival α) ⟨bl, bh, bo⟩).lo
        (Ival.mul (⟨al, ah, ao⟩ : Ival α) ⟨bl, bh, bo⟩).hi
        (Ival.mul (⟨al, ah, ao⟩ : Ival α) ⟨bl, bh, bo⟩).ok := by
  unfold Fast.ivMulK Ival.mul
  cases Ival.sgn (⟨al, ah, ao⟩ : Ival α) <;> cases Ival.sgn (⟨bl, bh, bo⟩ : Ival α) <;>
    (try simp only [minLBK_eq, maxUBK_eq]) <;> rfl

theorem bEndK_eq {β : Type} (R : DiscRel α) (cs : Ival α × Ival α)
    (k : α → α → Bool → α → α → Bool → β) :
    Fast.bEndK R cs k =
      k ((R.dx.mul cs.1).add (R.dy.mul cs.2)).lo ((R.dx.mul cs.1).add (R.dy.mul cs.2)).hi
        ((R.dx.mul cs.1).add (R.dy.mul cs.2)).ok ((R.dy.mul cs.1).sub (R.dx.mul cs.2)).lo
        ((R.dy.mul cs.1).sub (R.dx.mul cs.2)).hi ((R.dy.mul cs.1).sub (R.dx.mul cs.2)).ok := by
  simp only [Fast.bEndK, ivMulK_eq]; rfl

theorem sbMinR_eq {β : Type} (R : DiscRel α) (CS : Array (Ival α × Ival α)) (q : Nat) (nv : α)
    (nf : Bool) (k : α → Bool → β) :
    Fast.sbMinR R CS q nv nf k = Fast.sbMinK (bEnds R CS) q nv nf k := by
  unfold Fast.sbMinR
  split
  · rename_i h
    simp only [Fast.sbMinK, bEnds, Array.size_map, h, ↓reduceDIte, Array.getElem_map, bEndK_eq]
  · rfl

theorem sbMaxR_eq {β : Type} (R : DiscRel α) (CS : Array (Ival α × Ival α)) (q : Nat) (nv : α)
    (nf : Bool) (k : α → Bool → β) :
    Fast.sbMaxR R CS q nv nf k = Fast.sbMaxK (bEnds R CS) q nv nf k := by
  unfold Fast.sbMaxR
  split
  · rename_i h
    simp only [Fast.sbMaxK, bEnds, Array.size_map, h, ↓reduceDIte, Array.getElem_map, bEndK_eq]
  · rfl

/-- The relation data of `sweep`: `relOf` is `relR` with the arrays of `bEnds`. -/
def relD (d : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) : RelD α :=
  d.map fun R => (R, bEnds R CS)

theorem relOf_eq (x0 y0 : α) (CS : Array (Ival α × Ival α)) (d : Disc α) :
    relOf x0 y0 CS d = relD (Fast.relR x0 y0 d) CS := by
  unfold relOf Fast.relR relD; split <;> rfl

theorem spSureR_eq (d : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) (q : Nat) :
    Fast.spSureR d CS q = Fast.spSure (relD d CS) q := by
  rcases d with _ | R
  · rfl
  · simp only [Fast.spSureR, relD, Option.map_some, sbMinR_eq]
    rw [← spSureF_eq]; rfl

theorem spPossR_eq (d : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) (q : Nat) :
    Fast.spPossR d CS q = Fast.spPoss (relD d CS) q := by
  rcases d with _ | R
  · rfl
  · simp only [Fast.spPossR, relD, Option.map_some, sbMaxR_eq]
    rw [← spPossF_eq]; rfl

/-! ## One sector -/

theorem lowAddK_eq {β : Type} (wv : α) (wf : Bool) (vv : α) (vf : Bool) (m : α) (mf : Bool)
    (k : α → Bool → β) :
    Fast.lowAddK wv wf vv vf m mf k =
      k (addL (vv, vf) (mulL (wv, wf) (m, mf))).1 (addL (vv, vf) (mulL (wv, wf) (m, mf))).2 := by
  simp only [Fast.lowAddK, mulLoK_eq, lo0K_eq]; rfl

theorem upAddK_eq {β : Type} (upOK : Bool) (wv : α) (wf : Bool) (vv : α) (vf : Bool) (m : α)
    (mf : Bool) (k : α → Bool → β) :
    Fast.upAddK upOK wv wf vv vf m mf k =
      k (if upOK then addHi (vv, vf) (mulHi (wv, wf) (m, mf))
          else ((addHi (vv, vf) (mulHi (wv, wf) (m, mf))).1, false)).1
        (if upOK then addHi (vv, vf) (mulHi (wv, wf) (m, mf))
          else ((addHi (vv, vf) (mulHi (wv, wf) (m, mf))).1, false)).2 := by
  cases upOK <;> rfl

/-- The seven lower sums of `lowsK` are those of `sweepSector`. -/
theorem lowsK_eq {β : Type} (gsPos : Bool) (gs ge : α × Bool) (wv : α) (wf : Bool) (wu : α × Bool)
    (b2iL b2iH : α) (b2iO : Bool) (b2oL b2oH : α) (b2oO : Bool) (b3iL b3iH : α) (b3iO : Bool)
    (b3oL b3oH : α) (b3oO : Bool) (ooL ooH : α) (ooO : Bool) (p1iL p1iH : α) (p1iO : Bool)
    (P1O : RIv α) (A : Acc α)
    (k : α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → β) :
    Fast.lowsK (gsPos && ooO && b2oO && b3oO) wv wf gs.1 b2iL b2iH b2iO b2oL b2oH b2oO b3iL b3iH
        b3iO b3oL b3oH b3oO ooL ooH ooO p1iL p1iH p1iO A.s23.1 A.s23.2 A.s2.1 A.s2.2 A.s3.1
        A.s3.2 A.l00.1 A.l00.2 A.l10.1 A.l10.2 A.l01.1 A.l01.2 A.l11.1 A.l11.2 k =
      (let A' := sweepSector gsPos gs ge (wv, wf) wu
          ⟨⟨b2iL, b2iH, b2iO⟩, ⟨b2oL, b2oH, b2oO⟩, ⟨b3iL, b3iH, b3iO⟩, ⟨b3oL, b3oH, b3oO⟩,
            ⟨ooL, ooH, ooO⟩, ⟨p1iL, p1iH, p1iO⟩, P1O⟩ A;
        k A'.s23.1 A'.s23.2 A'.s2.1 A'.s2.2 A'.s3.1 A'.s3.2 A'.l00.1 A'.l00.2 A'.l10.1 A'.l10.2
          A'.l01.1 A'.l01.2 A'.l11.1 A'.l11.2) := by
  simp only [sweepSector]
  cases h : (gsPos && ooO && b2oO && b3oO) <;>
    simp only [Fast.lowsK, maxUBK_eq, minLBK_eq, measL0F_eq, measL1F_eq, measL2F_eq,
      lowAddK_eq, ↓reduceIte, Bool.false_eq_true]

/-- The four upper sums of `upsK` are those of `sweepSector`. -/
theorem upsK_eq {β : Type} (gsPos : Bool) (gs ge : α × Bool) (wl : α × Bool) (wu : α)
    (b2iL b2iH : α) (b2iO : Bool) (b2oL b2oH : α) (b2oO : Bool) (b3iL b3iH : α) (b3iO : Bool)
    (b3oL b3oH : α) (b3oO : Bool) (OO P1I : RIv α) (p1oL p1oH : α) (p1oO : Bool) (A : Acc α)
    (k : α → Bool → α → Bool → α → Bool → α → Bool → β) :
    Fast.upsK (ge.2 && p1oO && b2oO && b3oO) wu (isFin wu) ge.1 b2iL b2iH b2iO b2oL b2oH b2oO
        b3iL b3iH b3iO b3oL b3oH b3oO p1oL p1oH p1oO A.u00.1 A.u00.2 A.u10.1 A.u10.2 A.u01.1
        A.u01.2 A.u11.1 A.u11.2 k =
      (let A' := sweepSector gsPos gs ge wl (wu, isFin wu)
          ⟨⟨b2iL, b2iH, b2iO⟩, ⟨b2oL, b2oH, b2oO⟩, ⟨b3iL, b3iH, b3iO⟩, ⟨b3oL, b3oH, b3oO⟩,
            OO, P1I, ⟨p1oL, p1oH, p1oO⟩⟩ A;
        k A'.u00.1 A'.u00.2 A'.u10.1 A'.u10.2 A'.u01.1 A'.u01.2 A'.u11.1 A'.u11.2) := by
  simp only [Fast.upsK, maxUBK_eq, minLBK_eq, measU0F_eq, measU1F_eq, measU2F_eq, upAddK_eq,
    sweepSector]

/-! ## The loop -/

/-- `sweepLoop` is the fold of `sweepStepF` over the sectors `q, …, q + n - 1`. -/
theorem sweepLoop_eq (gsPos : Bool) (gs ge : α × Bool) (ang : Array α)
    (d0 d1 d2 d3 d4 d5 d6 : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) (n q : Nat)
    (A : Acc α) :
    Fast.sweepLoop gsPos gs ge ang d0 d1 d2 d3 d4 d5 d6 CS n q A.s23.1 A.s23.2 A.s2.1 A.s2.2
        A.s3.1 A.s3.2 A.l00.1 A.l00.2 A.l10.1 A.l10.2 A.l01.1 A.l01.2 A.l11.1 A.l11.2 A.u00.1
        A.u00.2 A.u10.1 A.u10.2 A.u01.1 A.u01.2 A.u11.1 A.u11.2 =
      (List.range' q n).foldl (Fast.sweepStepF gsPos gs ge ang (relD d0 CS) (relD d1 CS)
        (relD d2 CS) (relD d3 CS) (relD d4 CS) (relD d5 CS) (relD d6 CS)) A := by
  induction n generalizing q A with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, ← ih (q + 1)]
    simp only [Fast.sweepLoop, lo0K_eq, spSureR_eq, spPossR_eq]
    rw [lowsK_eq gsPos gs ge _ _ (chk (subUp (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn)))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fast.spPoss (relD d6 CS) q) A]
    rw [upsK_eq gsPos gs ge (lo0 (chk (subDn (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))))]
    rfl

theorem spSure_eq (rel : RelD α) (q : Nat) : Fast.spSure rel q = (spOf rel q).sure := by
  rcases rel with _ | ⟨R, BE⟩ <;> rfl

theorem spPoss_eq (rel : RelD α) (q : Nat) : Fast.spPoss rel q = (spOf rel q).poss := by
  rcases rel with _ | ⟨R, BE⟩ <;> rfl

theorem sweepStepF_fun :
    (Fast.sweepStepF : Bool → α × Bool → α × Bool → Array α → RelD α → RelD α → RelD α →
      RelD α → RelD α → RelD α → RelD α → Acc α → Nat → Acc α) = sweepStep := by
  funext gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6 A q
  unfold Fast.sweepStepF sweepStep
  simp only [spSure_eq, spPoss_eq]

/-- **`sweepK = sweep`** for every instance and every input. -/
theorem sweepK_eq (x0 y0 : α) (gs ge : α × Bool) (D : BoxDiscs α) (ang : Array α)
    (CS : Array (Ival α × Ival α)) :
    Fast.sweepK x0 y0 gs ge D ang CS = sweep x0 y0 gs ge D ang CS := by
  simp only [Fast.sweepK, sweep, relOf_eq]
  rw [sweepLoop_eq, List.range_eq_range', sweepStepF_fun]

theorem sweepK_fun :
    (Fast.sweepK : α → α → α × Bool → α × Bool → BoxDiscs α → Array α →
      Array (Ival α × Ival α) → SweepRes α) = sweep := by
  funext x0 y0 gs ge D ang CS
  exact sweepK_eq x0 y0 gs ge D ang CS

end OvlSweepFastEq

end Gap2

end TSPConstantL2
