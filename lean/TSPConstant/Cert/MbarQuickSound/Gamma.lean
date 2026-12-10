/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Gamma
import TSPConstant.Cert.MbarQuickSound.Area

/-!
# The size-integral copies of WP-N8c equal the originals

Helper module of WP-N8c: every function of `TSPCheck/Lower/MbarQuick/Gamma.lean` equals the
function of WP-N2a or WP-N2b that it copies, for every instance of `DirArith`, so the bins of the
size integrals of Proposition 8.32 are those of `Gamma.ipBinSeqOptLo` and `Gamma.ipBinSeqOptHi`
(`ipBinSeqOptLoQ_eq`, `ipBinSeqOptHiQ_eq`).
-/

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Elem TSPCheck.Gamma DirArith

variable {α : Type} [DirArith α]

theorem pow2Up_eq (k : Nat) : pow2Up (α := α) k = ofDyadicUp ((2 : Int) ^ k) 0 := by
  unfold pow2Up pow2UpTab
  split
  · next h => exact getD_map_range powTabSize _ k h _
  · rfl

theorem pow2Dn_eq (k : Nat) : pow2Dn (α := α) k = ofDyadicDn ((2 : Int) ^ k) 0 := by
  unfold pow2Dn pow2DnTab
  split
  · next h => exact getD_map_range powTabSize _ k h _
  · rfl

theorem scDownLoQ_fun : @scDownLoQ α _ = @scDownLo α _ := by
  funext a k
  simp only [scDownLoQ, scDownLo, pow2Up_eq, cUp]

theorem scDownHiQ_fun : @scDownHiQ α _ = @scDownHi α _ := by
  funext a k
  simp only [scDownHiQ, scDownHi, pow2Dn_eq, cDn]

theorem combLoQ_fun : @combLoQ α _ = @combLo α _ := by
  funext p0 big e v w g s
  simp only [combLoQ, combLo, scDownLoQ_fun]

theorem combHiQ_fun : @combHiQ α _ = @combHi α _ := by
  funext p0 big e v w g s
  simp only [combHiQ, combHi, scDownHiQ_fun]

theorem seqLoQ_eq (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    ∀ (n q : Nat) (s : St α), seqLoQ p0 big e v r2 w g n q s = seqLo p0 big e v r2 w g n q s
  | 0, _, _ => by simp only [seqLoQ, seqLo, combLoQ_fun]
  | n + 1, q, s => by simp only [seqLoQ, seqLo, combLoQ_fun, seqLoQ_eq p0 big e v r2 w g n]

theorem seqHiQ_eq (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    ∀ (n q : Nat) (s : St α), seqHiQ p0 big e v r2 w g n q s = seqHi p0 big e v r2 w g n q s
  | 0, _, _ => by simp only [seqHiQ, seqHi, combHiQ_fun]
  | n + 1, q, s => by simp only [seqHiQ, seqHi, combHiQ_fun, seqHiQ_eq p0 big e v r2 w g n]

theorem expSmallQ_fun : @expSmallQ α _ = @expSmall α _ := rfl

theorem erfSmallQ_fun : @erfSmallQ α _ = @erfSmall α _ := rfl

theorem expPosHiLoopQ_eq (p : α) :
    ∀ (f n : Nat) (t s : α × Bool), expPosHiLoopQ p f n t s = expPosHiLoop p f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [expPosHiLoopQ, expPosHiLoop, expSmallQ_fun, expPosHiLoopQ_eq p f]

theorem expPosLoLoopQ_eq (p : α) :
    ∀ (f n : Nat) (t s : α × Bool), expPosLoLoopQ p f n t s = expPosLoLoop p f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [expPosLoLoopQ, expPosLoLoop, expSmallQ_fun, expPosLoLoopQ_eq p f]

theorem log2UpQ_eq (s : α) : ∀ (f k : Nat), log2UpQ s f k = log2Up s f k
  | 0, _ => rfl
  | f + 1, k => by simp only [log2UpQ, log2Up, pow2Dn_eq, log2UpQ_eq s f]

theorem expNegPrecLoQ_fun : @expNegPrecLoQ α _ = @expNegPrecLo α _ := by
  funext x
  simp only [expNegPrecLoQ, expNegPrecLo, expPosHiLoopQ_eq, log2UpQ_eq, pow2Dn_eq, cDn]

theorem expNegPrecHiQ_fun : @expNegPrecHiQ α _ = @expNegPrecHi α _ := by
  funext x
  simp only [expNegPrecHiQ, expNegPrecHi, expPosLoLoopQ_eq, log2UpQ_eq, pow2Up_eq, cUp]

theorem erfSumLoLoopQ_eq (w : α × Bool) :
    ∀ (f n : Nat) (t s : α × Bool), erfSumLoLoopQ w f n t s = erfSumLoLoop w f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [erfSumLoLoopQ, erfSumLoLoop, erfSmallQ_fun, erfSumLoLoopQ_eq w f]

theorem erfSumHiLoopQ_eq (w w4 : α × Bool) :
    ∀ (f n : Nat) (t s : α × Bool), erfSumHiLoopQ w w4 f n t s = erfSumHiLoop w w4 f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [erfSumHiLoopQ, erfSumHiLoop, erfSmallQ_fun, erfSumHiLoopQ_eq w w4 f]

theorem erfIntPrecLoAtQ_fun : @erfIntPrecLoAtQ α _ = @erfIntPrecLoAt α _ := by
  funext p
  simp only [erfIntPrecLoAtQ, erfIntPrecLoAt, expNegPrecLoQ_fun, erfSumLoLoopQ_eq, scDownLoQ_fun]

theorem erfIntPrecHiAtQ_fun : @erfIntPrecHiAtQ α _ = @erfIntPrecHiAt α _ := by
  funext p
  simp only [erfIntPrecHiAtQ, erfIntPrecHiAt, expNegPrecHiQ_fun, erfSumHiLoopQ_eq, scDownHiQ_fun]

theorem gaussTailPrecLoQ_fun : @gaussTailPrecLoQ α _ = @gaussTailPrecLo α _ := by
  funext y
  simp only [gaussTailPrecLoQ, gaussTailPrecLo, expNegPrecLoQ_fun, erfIntPrecHiAtQ_fun,
    scDownLoQ_fun]

theorem gaussTailPrecHiQ_fun : @gaussTailPrecHiQ α _ = @gaussTailPrecHi α _ := by
  funext y
  simp only [gaussTailPrecHiQ, gaussTailPrecHi, expNegPrecHiQ_fun, erfIntPrecLoAtQ_fun,
    scDownHiQ_fun]

theorem ipSeqLoAtQ_fun : @ipSeqLoAtQ α _ = @ipSeqLoAt α _ := by
  funext p n u r
  simp only [ipSeqLoAtQ, ipSeqLoAt, expNegPrecLoQ_fun, gaussTailPrecLoQ_fun, seqLoQ_eq]

theorem ipSeqHiAtQ_fun : @ipSeqHiAtQ α _ = @ipSeqHiAt α _ := by
  funext p n u r
  simp only [ipSeqHiAtQ, ipSeqHiAt, expNegPrecHiQ_fun, gaussTailPrecHiQ_fun, seqHiQ_eq]

theorem ipSeqLoQ_fun : @ipSeqLoQ α _ = @ipSeqLo α _ := by
  funext p n u r
  simp only [ipSeqLoQ, ipSeqLo, ipSeqLoAtQ_fun]

theorem ipSeqHiQ_fun : @ipSeqHiQ α _ = @ipSeqHi α _ := by
  funext p n u r
  simp only [ipSeqHiQ, ipSeqHi, ipSeqHiAtQ_fun]

/-- **The lower bins equal `Gamma.ipBinSeqOptLo`.** -/
theorem ipBinSeqOptLoQ_eq (p n : Nat) (u dlo : α × Bool) (dhi : Option (α × Bool)) :
    ipBinSeqOptLoQ p n u dlo dhi = ipBinSeqOptLo p n u dlo dhi := by
  cases dhi <;> simp only [ipBinSeqOptLoQ, ipBinSeqOptLo, ipBinSeqLo, ipSeqLoQ_fun, ipSeqHiQ_fun]

/-- **The upper bins equal `Gamma.ipBinSeqOptHi`.** -/
theorem ipBinSeqOptHiQ_eq (p n : Nat) (u dlo : α × Bool) (dhi : Option (α × Bool)) :
    ipBinSeqOptHiQ p n u dlo dhi = ipBinSeqOptHi p n u dlo dhi := by
  cases dhi <;> simp only [ipBinSeqOptHiQ, ipBinSeqOptHi, ipBinSeqHi, ipSeqLoQ_fun, ipSeqHiQ_fun]

end WP_N8c

end TSPConstant
