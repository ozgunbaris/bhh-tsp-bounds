/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.MonoGamma
import TSPConstant.Cert.MbarQuickSound.Mono
import TSPConstant.Cert.MbarQuickSound.Gamma

/-!
# The monomorphic size integrals equal the generic copies at `instFast`

Helper module of WP-N8c: every function of `TSPCheck/Lower/MbarQuick/MonoGamma.lean` returns the
bounds of the function of `TSPCheck/Lower/MbarQuick/Gamma.lean` (or of WP-N2a's
`TSPCheck/Elem/Exp.lean`) that it copies, at `FloatDir.instFast`; so `gLoQuick` and `gHiQuick`
are WP-N2b's `Gamma.ipBinSeqOptLo 7 6` and `Gamma.ipBinSeqOptHi 7 6` (`gLoQuick_eq`,
`gHiQuick_eq`).
-/

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c

local notation "IF" => FloatDir.instFast

theorem toS_a (s : StF) : s.toS.1 = s.a.toP := rfl
theorem toS_b (s : StF) : s.toS.2.1 = s.b.toP := rfl
theorem toS_p (s : StF) : s.toS.2.2 = s.p.toP := rfl
theorem toS_mk (a b p : FB) : ((a.toP, b.toP, p.toP) : Gamma.St Float) = StF.toS ⟨a, b, p⟩ := rfl

theorem ofDyadicDnF_P (m : Int) (k : Nat) :
    @DirArith.ofDyadicDn Float IF m k = FloatDir.ofDyadicDnF m k := rfl
theorem ofDyadicUpF_P (m : Int) (k : Nat) :
    @DirArith.ofDyadicUp Float IF m k = FloatDir.ofDyadicUpF m k := rfl
theorem pow2Up_P (k : Nat) : @pow2Up Float IF k = pow2UpF k := rfl
theorem pow2Dn_P (k : Nat) : @pow2Dn Float IF k = pow2DnF k := rfl
theorem twoPow66_P : @twoPow66Up Float IF = twoPow66UpF := rfl
theorem twoPow72_P : @twoPow72Up Float IF = twoPow72UpF := rfl
theorem sqrtPiHalfLo_P : @Elem.sqrtPiHalfLo Float IF = sqrtPiHalfLoF.toP := rfl
theorem sqrtPiHalfHi_P : @Elem.sqrtPiHalfHi Float IF = sqrtPiHalfHiF.toP := rfl
theorem pair_P (a : FB) : ((a.v, a.ok) : Float × Bool) = a.toP := rfl
theorem mk_P (v : Float) (o : Bool) : ((v, o) : Float × Bool) = (FB.mk v o).toP := rfl

attribute [wpn8c_fb] chk_P withFlag_P cDn_P cUp_P zLo_P zHi_P nonneg_P nonpos_P pos_P leC_P
  addLo_P addHi_P subLo_P subHi_P mulLo_P mulHi_P divLo_P divHi_P divNatLo_P divNatHi_P sqrtLo_P
  sqrtHi_P toP_fst toP_snd le_F isFin_F addUp_F mulUp_F ofDyadicDnF_P ofDyadicUpF_P pow2Up_P
  pow2Dn_P twoPow66_P twoPow72_P sqrtPiHalfLo_P sqrtPiHalfHi_P

/-- The rewriting of the bounds at `instFast` into the monomorphic ones. -/
macro "fb_simp" : tactic => `(tactic| simp only [wpn8c_fb])

/-! ## Scaled exponentials -/

theorem expHalveF_P : ∀ (f m : Nat) (y : FB),
    @Elem.expHalve Float IF f m y.toP = ((expHalveF f m y).1.toP, (expHalveF f m y).2)
  | 0, _, _ => rfl
  | f + 1, m, y => by
    simp only [Elem.expHalve, expHalveF]
    fb_simp
    simp only [expHalveF_P f]
    mono_close

theorem expHornerF_P (yl yh : FB) : ∀ (j : Nat) (lower : Bool) (b : FB),
    @Elem.expHorner Float IF yl.toP yh.toP j lower b.toP = (expHornerF yl yh j lower b).toP
  | 0, _, _ => rfl
  | j + 1, lower, b => by
    simp only [Elem.expHorner, expHornerF]
    cases lower <;> fb_simp <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, 
      expHornerF_P yl yh j]

theorem expSqLoF_P : ∀ (i : Nat) (a : FB) (k : Nat),
    @Elem.expSqLo Float IF i a.toP k = ((expSqLoF i a k).1.toP, (expSqLoF i a k).2)
  | 0, _, _ => rfl
  | i + 1, a, k => by
    simp only [Elem.expSqLo, expSqLoF]
    fb_simp
    simp only [expSqLoF_P i]
    mono_close

theorem expSqHiF_P : ∀ (i : Nat) (a : FB) (k : Nat),
    @Elem.expSqHi Float IF i a.toP k = ((expSqHiF i a k).1.toP, (expSqHiF i a k).2)
  | 0, _, _ => rfl
  | i + 1, a, k => by
    simp only [Elem.expSqHi, expSqHiF]
    fb_simp
    simp only [expSqHiF_P i]
    mono_close

theorem expScLoAtF_P (p : Float) :
    @Elem.expScLoAt Float IF p = ((expScLoAtF p).1.toP, (expScLoAtF p).2) := by
  unfold Elem.expScLoAt expScLoAtF
  fb_simp
  simp only [expHalveF_P, expHornerF_P, expSqLoF_P, subLo_P, withFlag_P, toP_fst, toP_snd]
  mono_close

theorem expScHiAtF_P (p : Float) :
    @Elem.expScHiAt Float IF p = ((expScHiAtF p).1.toP, (expScHiAtF p).2) := by
  unfold Elem.expScHiAt expScHiAtF
  fb_simp
  simp only [expHalveF_P, expHornerF_P, expSqHiF_P, addHi_P, withFlag_P, toP_fst, toP_snd]
  mono_close

theorem expNegScLoF_P (x : FB) :
    @Elem.expNegScLo Float IF x.toP = ((expNegScLoF x).1.toP, (expNegScLoF x).2) := by
  unfold Elem.expNegScLo expNegScLoF
  fb_simp
  simp only [expScLoAtF_P, withFlag_P]
  mono_close

theorem expNegScHiF_P (x : FB) :
    @Elem.expNegScHi Float IF x.toP = ((expNegScHiF x).1.toP, (expNegScHiF x).2) := by
  unfold Elem.expNegScHi expNegScHiF
  fb_simp
  simp only [expScHiAtF_P, withFlag_P]
  mono_close

/-! ## The coefficients and the series -/

theorem coefLoF_P (v r2 : FB) : ∀ (n q : Nat) (s : StF),
    @Gamma.coefLo Float IF v.toP r2.toP n q s.toS = (coefLoF v r2 n q s).toS
  | 0, _, _ => rfl
  | n + 1, q, s => by
    simp only [Gamma.coefLo, coefLoF, toS_a, toS_b, toS_p]
    fb_simp
    rw [toS_mk, coefLoF_P v r2 n (q + 2)]

theorem coefHiF_P (v r2 : FB) : ∀ (n q : Nat) (s : StF),
    @Gamma.coefHi Float IF v.toP r2.toP n q s.toS = (coefHiF v r2 n q s).toS
  | 0, _, _ => rfl
  | n + 1, q, s => by
    simp only [Gamma.coefHi, coefHiF, toS_a, toS_b, toS_p]
    fb_simp
    rw [toS_mk, coefHiF_P v r2 n (q + 2)]

theorem combLoF_P (p0 : Nat) (big : Bool) (e : FB × Nat) (v w g : FB) (s : StF) :
    @combLoQ Float IF p0 big (e.1.toP, e.2) v.toP w.toP g.toP s.toS =
      (combLoF p0 big e v w g s).toP := by
  unfold combLoQ combLoF scDownLoQ scDownLoF
  simp only [toS_a, toS_b]
  fb_simp
  mono_close

theorem combHiF_P (p0 : Nat) (big : Bool) (e : FB × Nat) (v w g : FB) (s : StF) :
    @combHiQ Float IF p0 big (e.1.toP, e.2) v.toP w.toP g.toP s.toS =
      (combHiF p0 big e v w g s).toP := by
  unfold combHiQ combHiF scDownHiQ scDownHiF
  simp only [toS_a, toS_b]
  fb_simp
  mono_close

theorem seqLoF_P (p0 : Nat) (big : Bool) (e : FB × Nat) (v r2 w g : FB) :
    ∀ (n q : Nat) (s : StF), @seqLoQ Float IF p0 big (e.1.toP, e.2) v.toP r2.toP w.toP g.toP n q
      s.toS = (seqLoF p0 big e v r2 w g n q s).map FB.toP
  | 0, _, _ => by simp only [seqLoQ, seqLoF, combLoF_P, List.map_cons, List.map_nil]
  | n + 1, q, s => by
    simp only [seqLoQ, seqLoF, combLoF_P, List.map_cons, coefLoF_P, seqLoF_P p0 big e v r2 w g n]

theorem seqHiF_P (p0 : Nat) (big : Bool) (e : FB × Nat) (v r2 w g : FB) :
    ∀ (n q : Nat) (s : StF), @seqHiQ Float IF p0 big (e.1.toP, e.2) v.toP r2.toP w.toP g.toP n q
      s.toS = (seqHiF p0 big e v r2 w g n q s).map FB.toP
  | 0, _, _ => by simp only [seqHiQ, seqHiF, combHiF_P, List.map_cons, List.map_nil]
  | n + 1, q, s => by
    simp only [seqHiQ, seqHiF, combHiF_P, List.map_cons, coefHiF_P, seqHiF_P p0 big e v r2 w g n]

theorem expPosHiLoopF_P (p : Float) : ∀ (f n : Nat) (t s : FB),
    @expPosHiLoopQ Float IF p f n t.toP s.toP = (expPosHiLoopF p f n t s).toP
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [expPosHiLoopQ, expPosHiLoopF, expSmallQ]
    fb_simp
    simp only [expPosHiLoopF_P p f]
    mono_close

theorem expPosLoLoopF_P (p : Float) : ∀ (f n : Nat) (t s : FB),
    @expPosLoLoopQ Float IF p f n t.toP s.toP = (expPosLoLoopF p f n t s).toP
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [expPosLoLoopQ, expPosLoLoopF, expSmallQ]
    fb_simp
    simp only [expPosLoLoopF_P p f]
    mono_close

theorem log2UpF_eq (s : Float) : ∀ (f k : Nat), @log2UpQ Float IF s f k = log2UpF s f k
  | 0, _ => rfl
  | f + 1, k => by
    simp only [log2UpQ, log2UpF, le_F, pow2Dn_P, log2UpF_eq s f]

theorem expNegPrecLoF_P (x : FB) :
    @expNegPrecLoQ Float IF x.toP = ((expNegPrecLoF x).1.toP, (expNegPrecLoF x).2) := by
  unfold expNegPrecLoQ expNegPrecLoF
  fb_simp
  simp only [expPosHiLoopF_P, log2UpF_eq, expNegScLoF_P, divLo_P, withFlag_P]
  mono_close

theorem expNegPrecHiF_P (x : FB) :
    @expNegPrecHiQ Float IF x.toP = ((expNegPrecHiF x).1.toP, (expNegPrecHiF x).2) := by
  unfold expNegPrecHiQ expNegPrecHiF
  fb_simp
  simp only [expPosLoLoopF_P, log2UpF_eq, expNegScHiF_P, divHi_P, withFlag_P]
  mono_close

theorem erfSumLoLoopF_P (w : FB) : ∀ (f n : Nat) (t s : FB),
    @erfSumLoLoopQ Float IF w.toP f n t.toP s.toP = (erfSumLoLoopF w f n t s).toP
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [erfSumLoLoopQ, erfSumLoLoopF, erfSmallQ]
    fb_simp
    simp only [erfSumLoLoopF_P w f]
    mono_close

theorem erfSumHiLoopF_P (w w4 : FB) : ∀ (f n : Nat) (t s : FB),
    @erfSumHiLoopQ Float IF w.toP w4.toP f n t.toP s.toP = (erfSumHiLoopF w w4 f n t s).toP
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [erfSumHiLoopQ, erfSumHiLoopF, erfSmallQ]
    fb_simp
    simp only [erfSumHiLoopF_P w w4 f]
    mono_close

theorem erfIntPrecLoAtF_P (p : Float) :
    @erfIntPrecLoAtQ Float IF p = (erfIntPrecLoAtF p).toP := by
  unfold erfIntPrecLoAtQ erfIntPrecLoAtF scDownLoQ scDownLoF
  fb_simp
  simp only [expNegPrecLoF_P, erfSumLoLoopF_P, mulLo_P, divLo_P]

theorem erfIntPrecHiAtF_P (p : Float) :
    @erfIntPrecHiAtQ Float IF p = (erfIntPrecHiAtF p).toP := by
  unfold erfIntPrecHiAtQ erfIntPrecHiAtF scDownHiQ scDownHiF
  fb_simp
  simp only [expNegPrecHiF_P, erfSumHiLoopF_P, mulHi_P, divHi_P]

theorem gaussTailPrecLoF_P (y : FB) :
    @gaussTailPrecLoQ Float IF y.toP = (gaussTailPrecLoF y).toP := by
  unfold gaussTailPrecLoQ gaussTailPrecLoF scDownLoQ scDownLoF
  fb_simp
  simp only [expNegPrecLoF_P, erfIntPrecHiAtF_P, mulLo_P, divLo_P, subLo_P, withFlag_P]
  mono_close

theorem gaussTailPrecHiF_P (y : FB) :
    @gaussTailPrecHiQ Float IF y.toP = (gaussTailPrecHiF y).toP := by
  unfold gaussTailPrecHiQ gaussTailPrecHiF scDownHiQ scDownHiF
  fb_simp
  simp only [expNegPrecHiF_P, erfIntPrecLoAtF_P, mulHi_P, divHi_P, subHi_P, withFlag_P]
  mono_close


/-! ## The size integrals and their bins -/

theorem rep_P (k : Nat) (a : FB) :
    List.replicate k a.toP = (List.replicate k a).map FB.toP := by
  rw [List.map_replicate]

theorem withFlag_comp (b : Bool) :
    @Elem.withFlag Float b ∘ FB.toP = FB.toP ∘ FB.withFlag b := funext fun a => withFlag_P b a

theorem ipSeqLoAtF_P (p n : Nat) (u r : Float) :
    @ipSeqLoAtQ Float IF p n u r = (ipSeqLoAtF p n u r).map FB.toP := by
  unfold ipSeqLoAtQ ipSeqLoAtF
  fb_simp
  simp only [← apply_ite FB.toP, toS_mk, coefLoF_P, expNegPrecLoF_P, gaussTailPrecLoF_P,
    mulLo_P, seqLoF_P]

theorem ipSeqHiAtF_P (p n : Nat) (u r : Float) :
    @ipSeqHiAtQ Float IF p n u r = (ipSeqHiAtF p n u r).map FB.toP := by
  unfold ipSeqHiAtQ ipSeqHiAtF
  fb_simp
  simp only [← apply_ite FB.toP, toS_mk, coefHiF_P, expNegPrecHiF_P, gaussTailPrecHiF_P,
    mulHi_P, seqHiF_P, mk_P, rep_P, ← apply_ite (List.map FB.toP)]

theorem ipSeqLoF_P (p n : Nat) (u r : FB) :
    @ipSeqLoQ Float IF p n u.toP r.toP = (ipSeqLoF p n u r).map FB.toP := by
  unfold ipSeqLoQ ipSeqLoF
  fb_simp
  simp only [ipSeqLoAtF_P, rep_P]
  split_ifs <;> simp only [List.map_map, withFlag_comp]

theorem ipSeqHiF_P (p n : Nat) (u r : FB) :
    @ipSeqHiQ Float IF p n u.toP r.toP = (ipSeqHiF p n u r).map FB.toP := by
  unfold ipSeqHiQ ipSeqHiF
  simp only [toP_fst, toP_snd, ipSeqHiAtF_P, List.map_map, withFlag_comp]

theorem zipWith_P (f : Float × Bool → Float × Bool → Float × Bool) (g : FB → FB → FB)
    (hfg : ∀ a b, f a.toP b.toP = (g a b).toP) :
    ∀ l1 l2 : List FB, List.zipWith f (l1.map FB.toP) (l2.map FB.toP) =
      (List.zipWith g l1 l2).map FB.toP
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l1, b :: l2 => by
    simp only [List.map_cons, List.zipWith_cons_cons, hfg, zipWith_P f g hfg l1 l2]

theorem ipBinSeqOptLoF_P (p n : Nat) (u dlo : FB) (dhi : Option FB) :
    @ipBinSeqOptLoQ Float IF p n u.toP dlo.toP (dhi.map FB.toP) =
      (ipBinSeqOptLoF p n u dlo dhi).map FB.toP := by
  cases dhi with
  | none => exact ipSeqLoF_P p n u dlo
  | some d =>
    simp only [Option.map_some, ipBinSeqOptLoQ, ipBinSeqOptLoF, ipSeqLoF_P, ipSeqHiF_P]
    exact zipWith_P _ _ subLo_P _ _

theorem ipBinSeqOptHiF_P (p n : Nat) (u dlo : FB) (dhi : Option FB) :
    @ipBinSeqOptHiQ Float IF p n u.toP dlo.toP (dhi.map FB.toP) =
      (ipBinSeqOptHiF p n u dlo dhi).map FB.toP := by
  cases dhi with
  | none => exact ipSeqHiF_P p n u dlo
  | some d =>
    simp only [Option.map_some, ipBinSeqOptHiQ, ipBinSeqOptHiF, ipSeqLoF_P, ipSeqHiF_P]
    exact zipWith_P _ _ subHi_P _ _

theorem optP (dhi : Option (Float × Bool)) :
    dhi = (dhi.map fun d => (⟨d.1, d.2⟩ : FB)).map FB.toP := by
  cases dhi <;> rfl

/-- **The monomorphic lower bins are WP-N2b's** `Gamma.ipBinSeqOptLo 7 6` at `instFast`. -/
theorem gLoQuick_eq (u dlo : Float × Bool) (dhi : Option (Float × Bool)) :
    gLoQuick u dlo dhi = @Gamma.ipBinSeqOptLo Float IF 7 6 u dlo dhi := by
  rw [← @ipBinSeqOptLoQ_eq Float IF]
  unfold gLoQuick
  rw [← ipBinSeqOptLoF_P, ← optP]
  rfl

/-- **The monomorphic upper bins are WP-N2b's** `Gamma.ipBinSeqOptHi 7 6` at `instFast`. -/
theorem gHiQuick_eq (u dlo : Float × Bool) (dhi : Option (Float × Bool)) :
    gHiQuick u dlo dhi = @Gamma.ipBinSeqOptHi Float IF 7 6 u dlo dhi := by
  rw [← @ipBinSeqOptHiQ_eq Float IF]
  unfold gHiQuick
  rw [← ipBinSeqOptHiF_P, ← optP]
  rfl

end WP_N8c

end TSPConstant
