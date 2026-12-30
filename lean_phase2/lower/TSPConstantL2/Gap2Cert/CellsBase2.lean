/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsBase

/-!
# G12 (v): `φ`, `cos φ`, `sin φ`, `p₂`, `ρ · Jac` as `u`-jets

* `fn1Glob_sem`: `fn1` of a jet with an outer function that is twice differentiable everywhere,
  with first-derivative enclosures between values of the inner function and second-derivative
  enclosures at its values (`cos`, `sin`, `e^{-π x²}`);
* `pwU`, `phU`, `rhoU`: the face difference, the angle `φ(u)` and `ρ(x(u)) · Jac(u)`;
* the jets `pwJ`, `phJ`, `trigJ`, `rhoUJ` of `baseJetsU` and their semantics.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd JVal JSem1 JDerH CentreOK boxLo boxHi jAdd_sem jSub_sem
  jMul_sem jScale_sem jAdd_derH jSub_derH jMul_derH jScale_derH derH_of_rows raise0_encl gaussF
  hasDerivAt_gauss hasDerivAt_gauss1 piI_encl fourPi2_encl rhoF sigF)
open TSPCheckL2.Gap2 (LevelC expNegIv)
open TSPCheckL2.Gap2.MainCell (Box Jet jSub jAdd jMul jScale raise0 twoI piI fourPi2)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts trigR fn1 isectV zeroPi St)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## One-variable functions differentiable everywhere -/

/-- **`fn1` with an outer function `Φ` with `Φ' = D₁`, `D₁' = D₂` everywhere.** -/
theorem fn1Glob_sem {J : Jet α} {f : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ} (hS : JSem1 J f a b)
    (hD : JDerH J f a b) {Φ D1 D2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt Φ (D1 x) x)
    (h2 : ∀ x, HasDerivAt D1 (D2 x) x) {V G H : Ival α}
    (hV : ∀ u ∈ cbox a b, Encl V (Φ (f u)))
    (hG : ∀ q ∈ cbox a b, ∀ q' ∈ cbox a b, ∀ x, min (f q) (f q') ≤ x → x ≤ max (f q) (f q') →
      Encl G (D1 x))
    (hH : ∀ q ∈ cbox a b, Encl H (D2 (f q))) :
    JSem1 (fn1 J V G H) (fun u => Φ (f u)) a b ∧ JDerH (fn1 J V G H) (fun u => Φ (f u)) a b := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨?_, ?_⟩
  · refine jCompose_sem_rng 2 1 (X := fun _ => J) (Fs := fun _ => f) (fun _ => hS)
      (Φ := fun y => Φ (y 0)) hV ?_
    intro q hq q' hq'
    show ∃ θ : Fin 1 → ℝ, _ ∧ Φ (f q') - Φ (f q) = _
    simp only [Fin.sum_univ_one]
    rcases lt_trichotomy (f q) (f q') with h | h | h
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Φ D1 h hc.continuousOn
        (fun x _ => h1 x)
      refine ⟨fun _ => D1 ξ, fun _ => hG q hq q' hq' ξ ((min_le_left _ _).trans hξ.1.le)
        (hξ.2.le.trans (le_max_right _ _)), ?_⟩
      show _ = D1 ξ * _
      rw [he]; field_simp [sub_ne_zero.2 h.ne']
    · refine ⟨fun _ => D1 (f q), fun _ => hG q hq q' hq' (f q) (min_le_left _ _)
        (le_max_left _ _), ?_⟩
      rw [h]; ring
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Φ D1 h hc.continuousOn
        (fun x _ => h1 x)
      refine ⟨fun _ => D1 ξ, fun _ => hG q hq q' hq' ξ ((min_le_right _ _).trans hξ.1.le)
        (hξ.2.le.trans (le_max_left _ _)), ?_⟩
      show _ = D1 ξ * _
      rw [he]; field_simp [sub_ne_zero.2 h.ne]; ring
  · refine jCompose_derH_rng 2 1 (X := fun _ => J) (Fs := fun _ => f) (fun _ => hD)
      (Φ := fun y => Φ (y 0)) ?_
    intro cv vv w τ hc' hv hw
    obtain ⟨p, hpb, ep⟩ := hc'.self_of_nhds
    have ex : cv τ 0 = f p := by rw [ep]
    have gE : Encl G (D1 (cv τ 0)) := by
      rw [ex]; exact hG p hpb p hpb (f p) (min_le_left _ _) (le_max_left _ _)
    refine ⟨fun _ => D1 (cv τ 0), fun _ => D1 (cv τ 0), fun _ _ => D2 (cv τ 0), fun _ => gE,
      fun _ => gE, fun _ _ => by rw [ex]; exact hH p hpb, fun _ _ => rfl, ?_, ?_⟩
    · simp only [Fin.sum_univ_one]
      exact HasDerivAt.comp τ (h₂ := Φ) (h := fun r => cv r 0) (h1 _) ((hv.self_of_nhds) 0)
    · simp only [Fin.sum_univ_one]
      have hd : HasDerivAt (fun r => D1 (cv r 0) * vv r 0)
          (D1 (cv τ 0) * w 0 + D2 (cv τ 0) * vv τ 0 * vv τ 0) τ := by
        have := (HasDerivAt.comp τ (h₂ := D1) (h := fun r => cv r 0) (h2 _)
          ((hv.self_of_nhds) 0)).mul (hw 0)
        exact this.congr_deriv (by simp only [Function.comp]; ring)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hv] with r hd'
      exact (HasDerivAt.comp r (h₂ := Φ) (h := fun r => cv r 0) (h1 _) (hd' 0)).deriv

/-! ## Functions of `u` -/

/-- The face difference `pw(u)`. -/
def pwU (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ :=
  faceU κ c t X X.hi u - faceU κ c t X X.lo u

/-- The angle `φ(u)`. -/
def phU (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ :=
  faceU κ c t X X.lo u + fU X u * pwU κ c t X u

/-- `ρ(x(u)) · Jac(u)` with the polynomial `ρ`. -/
def rhoU (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ :=
  rhoF ((alignedMap κ c t X).map u) * (alignedMap κ c t X).jac u

theorem phU_eq (κ c t : ℝ) (X : CellR) (u : MainCell.P3) :
    phU κ c t X u = ((alignedMap κ c t X).map u).2.2 := rfl

/-! ## The jets -/

/-- The face difference jet of `baseJetsU` before the tightening. -/
def pw0J (FL FH : Jet α) : Jet α :=
  ⟨raise0 (jSub FH FL).v, (jSub FH FL).g, (jSub FH FL).h⟩

/-- `cos φ` and `sin φ` of `baseJetsU`. -/
def coJ (ph : Jet α) : Jet α :=
  fn1 ph (trigR ph.v.lo ph.v.hi).C (trigR ph.v.lo ph.v.hi).S.neg (trigR ph.v.lo ph.v.hi).C.neg

def siJ (ph : Jet α) : Jet α :=
  fn1 ph (trigR ph.v.lo ph.v.hi).S (trigR ph.v.lo ph.v.hi).C (trigR ph.v.lo ph.v.hi).S.neg

/-- `e^{-π r₃²}` of `baseJetsU`. -/
def gaussJ (r3 : Jet α) : Jet α :=
  fn1 r3 (expNegIv (piI.mul r3.v.sqr))
    (((twoI.mul piI).mul r3.v).mul (expNegIv (piI.mul r3.v.sqr))).neg
    (((((Ival.ofInt 4).mul piI).mul (piI.mul r3.v.sqr)).sub (twoI.mul piI)).mul
      (expNegIv (piI.mul r3.v.sqr)))

/-- `ρ = 4π² r₂³ r₃ e^{-π r₃²}` of `baseJetsU`. -/
def rhoPJ (r2 r3 : Jet α) : Jet α :=
  jScale fourPi2 (jMul 2 (jMul 2 (jMul 2 (jMul 2 r2 r2) r2) r3) (gaussJ r3))

/-- The Jacobian jet of `baseJetsU`. -/
def jacJ (K : CK α) (U : Box α) (PW : Jet α) : Jet α :=
  ⟨raise0 (jScale (K.h1.mul K.df) (jMul 2 (swJ K U) PW)).v,
    (jScale (K.h1.mul K.df) (jMul 2 (swJ K U) PW)).g,
    (jScale (K.h1.mul K.df) (jMul 2 (swJ K U) PW)).h⟩

/-- `ρ · Jac` of `baseJetsU`. -/
def rhoJacJ (K : CK α) (U : Box α) (r2 r3 PW : Jet α) : Jet α :=
  ⟨raise0 (jMul 2 (rhoPJ r2 r3) (jacJ K U PW)).v, (jMul 2 (rhoPJ r2 r3) (jacJ K U PW)).g,
    (jMul 2 (rhoPJ r2 r3) (jacJ K U PW)).h⟩

/-! ## Semantics -/

section Sem

variable {a b : Fin 3 → ℝ}

theorem raise0J_sem {J : Jet α} {F : MainCell.P3 → ℝ} (hS : JSem1 J F a b) (hD : JDerH J F a b)
    (h0 : ∀ u ∈ cbox a b, 0 ≤ F u) :
    JSem1 (⟨raise0 J.v, J.g, J.h⟩ : Jet α) F a b ∧ JDerH (⟨raise0 J.v, J.g, J.h⟩ : Jet α) F a b :=
  ⟨JSem1.revalue hS (fun u hu => raise0_encl (hS.1 u hu) (h0 u hu)) rfl, derH_of_rows hD rfl rfl⟩

/-- An interval enclosing two values of `f` encloses the numbers between them. -/
theorem between_encl {I : Ival α} {f : MainCell.P3 → ℝ} (hI : ∀ u ∈ cbox a b, Encl I (f u))
    {q q' : MainCell.P3} (hq : q ∈ cbox a b) (hq' : q' ∈ cbox a b) {x : ℝ}
    (h1 : min (f q) (f q') ≤ x) (h2 : x ≤ max (f q) (f q')) : Encl I x :=
  encl_between (hI q hq) (hI q' hq') h1 h2

/-- **`cos φ`, `sin φ`** for an angle jet with a valid value row and values in `[0, π]`. -/
theorem trigJ_sem (hu : UnitOK α) {ph : Jet α} {f : MainCell.P3 → ℝ} (hS : JSem1 ph f a b)
    (hD : JDerH ph f a b) (hok : ph.v.ok = true)
    (hr : ∀ u ∈ cbox a b, 0 ≤ f u ∧ f u ≤ Real.pi) :
    (JSem1 (coJ ph) (fun u => Real.cos (f u)) a b ∧ JDerH (coJ ph) (fun u => Real.cos (f u)) a b) ∧
      (JSem1 (siJ ph) (fun u => Real.sin (f u)) a b ∧
        JDerH (siJ ph) (fun u => Real.sin (f u)) a b) := by
  have T : ∀ q ∈ cbox a b, ∀ q' ∈ cbox a b, ∀ x, min (f q) (f q') ≤ x → x ≤ max (f q) (f q') →
      Encl (trigR ph.v.lo ph.v.hi).C (Real.cos x) ∧ Encl (trigR ph.v.lo ph.v.hi).S (Real.sin x) := by
    intro q hq q' hq' x l u
    have E := between_encl hS.1 hq hq' l u hok
    have r0 : 0 ≤ x := le_trans (le_min (hr q hq).1 (hr q' hq').1) l
    have r1 : x ≤ Real.pi := u.trans (max_le (hr q hq).2 (hr q' hq').2)
    obtain ⟨a1, a2, -, -⟩ := trigR_sound hu E.2.2.1 E.2.2.2 r0 r1
    exact ⟨a1, a2⟩
  have T1 : ∀ q ∈ cbox a b, Encl (trigR ph.v.lo ph.v.hi).C (Real.cos (f q)) ∧
      Encl (trigR ph.v.lo ph.v.hi).S (Real.sin (f q)) := fun q hq =>
    T q hq q hq (f q) (min_le_left _ _) (le_max_left _ _)
  refine ⟨fn1Glob_sem hS hD Real.hasDerivAt_cos (fun x => (Real.hasDerivAt_sin x).neg)
    (fun u hu => (T1 u hu).1) (fun q hq q' hq' x l u => (T q hq q' hq' x l u).2.neg)
    (fun q hq => (T1 q hq).1.neg), ?_⟩
  exact fn1Glob_sem hS hD Real.hasDerivAt_sin (fun x => Real.hasDerivAt_cos x)
    (fun u hu => (T1 u hu).2) (fun q hq q' hq' x l u => (T q hq q' hq' x l u).1)
    (fun q hq => (T1 q hq).2.neg)

/-- **`e^{-π r₃²}`.** -/
theorem gaussJ_sem {r3 : Jet α} {f : MainCell.P3 → ℝ} (hS : JSem1 r3 f a b)
    (hD : JDerH r3 f a b) :
    JSem1 (gaussJ r3) (fun u => gaussF (f u)) a b ∧ JDerH (gaussJ r3) (fun u => gaussF (f u)) a b := by
  have hX : ∀ x, Encl r3.v x → Encl (piI.mul r3.v.sqr) (Real.pi * x ^ 2) :=
    fun x hx => piI_encl.mul hx.sqr
  have hE : ∀ x, Encl r3.v x → Encl (expNegIv (piI.mul r3.v.sqr)) (gaussF x) :=
    fun x hx => expNegIv_encl (hX x hx) (by positivity)
  refine fn1Glob_sem hS hD hasDerivAt_gauss hasDerivAt_gauss1 (fun u hu => hE _ (hS.1 u hu))
    (fun q hq q' hq' x l u => ?_) (fun q hq => ?_)
  · have hx := between_encl hS.1 hq hq' l u
    exact ((((Encl.ofInt (α := α) 2).mul piI_encl).mul hx).mul (hE x hx)).neg.congr
      (by push_cast; ring)
  · have hx := hS.1 q hq
    exact (((((Encl.ofInt (α := α) 4).mul piI_encl).mul (hX _ hx)).sub
      ((Encl.ofInt (α := α) 2).mul piI_encl)).mul (hE _ hx)).congr (by push_cast; ring)

end Sem

end Cells

end

end Gap2

end TSPConstantL2
