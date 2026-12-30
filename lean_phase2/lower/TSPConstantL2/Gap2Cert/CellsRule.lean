/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainDer

/-!
# G12 (v): the chain rule with derivative enclosures on the range of the inner functions

`MainCell.jCompose_sem` and `jCompose_derH` need the slopes (first and second derivatives) of
the outer function on the whole box of the input value rows. The `arccos` rule of the curve faces
(`Cells.curveJet`) encloses the derivative `-1/√(1 - cc²)` only at values of `cc` that occur at
points of the box (the factors `1 ∓ cc` are enclosed by the corner products `a`, `b`, not by
`1 ∓ CC.v`). These variants ask for the outer rule only along the range of the inner functions:

* `jCompose_sem_rng`: slopes of `Φ` between values `F(q)`, `F(q')` at points of the box;
* `jCompose_derH_rng`: first and second derivatives of `Φ ∘ c` along curves `c` that stay in the
  range of `F` on the box (`OuterD2R`).
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell
open TSPCheckL2.Gap2.MainCell (Jet jCompose gSum hSum T3)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- Slopes of `Φ` between values of the inner functions at points of the box. -/
def RangeSlopes {n : Nat} (Fs : Fin n → MainCell.P3 → ℝ) (a b : Fin 3 → ℝ) (g : Fin n → Ival α)
    (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ q ∈ cbox a b, ∀ q' ∈ cbox a b, ∃ θ : Fin n → ℝ, (∀ k, Encl (g k) (θ k)) ∧
    (Φ fun k => Fs k q') - (Φ fun k => Fs k q) = ∑ k, θ k * (Fs k q' - Fs k q)

/-- **Chain rule, first order, slopes on the range.** -/
theorem jCompose_sem_rng (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → MainCell.P3 → ℝ}
    {a b : Fin 3 → ℝ} (hX : ∀ k, JSem1 (X k) (Fs k) a b) {val : Ival α} {g : Fin n → Ival α}
    {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (hval : ∀ q ∈ cbox a b, Encl val (Φ fun k => Fs k q)) (hΦ : RangeSlopes Fs a b g Φ) :
    JSem1 (jCompose o n X val g H) (fun q => Φ fun k => Fs k q) a b := by
  refine ⟨fun q hq => by rw [jCompose_v]; exact hval q hq, ?_⟩
  by_cases ho : o < 1
  · exact JSlopes.of_bad3 _ a b (by unfold jCompose; simp [ho])
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hΦ q hq _ hv
  have hφ : ∀ k, ∃ φ, Encl ((X k).g.get i) φ ∧
      Fs k (upd q i v) - Fs k q = φ * (v - crd q i) := fun k => (hX k).2 q hq i v hv
  choose φ hφe hφd using hφ
  refine ⟨∑ k, θ k * φ k, ?_, ?_⟩
  · have hg : (jCompose o n X val g H).g.get i = gSum n X g i := by
      unfold jCompose; split_ifs <;> exact T3.get_ofFn _ i
    rw [hg]; exact gSum_encl X g i hθ hφe
  · show (Φ fun k => Fs k (upd q i v)) - (Φ fun k => Fs k q) = _
    rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hφd k]; ring

/-- First and second derivatives of `Φ` along curves in the range of the inner functions. -/
def OuterD2R {n : Nat} (Fs : Fin n → MainCell.P3 → ℝ) (a b : Fin 3 → ℝ) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (c v : ℝ → Fin n → ℝ) (w : Fin n → ℝ) (τ : ℝ),
    (∀ᶠ s in 𝓝 τ, ∃ q ∈ cbox a b, c s = fun k => Fs k q) →
    (∀ᶠ s in 𝓝 τ, ∀ k, HasDerivAt (fun r => c r k) (v s k) s) →
    (∀ k, HasDerivAt (fun r => v r k) (w k) τ) →
    ∃ (θ θ2 : Fin n → ℝ) (η : Fin n → Fin n → ℝ),
      (∀ k, Encl (g k) (θ k)) ∧ (∀ k, Encl (g k) (θ2 k)) ∧ (∀ k m, Encl (H k m) (η k m)) ∧
      (∀ k m, η k m = η m k) ∧
      HasDerivAt (fun r => Φ (c r)) (∑ k, θ k * v τ k) τ ∧
      HasDerivAt (fun r => deriv (fun s => Φ (c s)) r)
        (∑ k, θ2 k * w k + ∑ k, ∑ m, η k m * v τ k * v τ m) τ

/-- **Chain rule, second order, derivatives on the range.** -/
theorem jCompose_derH_rng (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → MainCell.P3 → ℝ}
    {a b : Fin 3 → ℝ} (hX : ∀ k, JDerH (X k) (Fs k) a b) {val : Ival α} {g : Fin n → Ival α}
    {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ} (hΦ : OuterD2R Fs a b g H Φ) :
    JDerH (jCompose o n X val g H) (fun q => Φ fun k => Fs k q) a b := by
  by_cases ho : o < 2
  · exact JDerH.of_bad3 _ a b (jCompose_h_lt o n X val g H ho)
  intro i hi q hq
  rw [jCompose_h_ge o n X val g H ho] at hi
  have hk := hSum_ok hi
  choose D1 D2 hD using fun k => hX k i (hk k) q hq
  set L : ℝ → ℝ := fun t => Φ fun k => Fs k (upd q i t) with hL
  refine ⟨deriv L, deriv (deriv L), fun t ht => ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo (a i) (b i) := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨θ, θ2, η, eθ, eθ2, eη, eS, d1, d2⟩ := hΦ (fun s k => Fs k (upd q i s))
    (fun s k => D1 k s) (fun k => D2 k t) t
    (hev.mono fun s hs => ⟨_, upd_mem_cbox hq (Ioo_subset_Icc_self hs), rfl⟩)
    (hev.mono fun s hs k => (hD k s hs).1) (fun k => (hD k t ht).2.1)
  have e1 : deriv L t = ∑ k, θ k * D1 k t := d1.deriv
  have e2 : deriv (deriv L) t = ∑ k, θ2 k * D2 k t + ∑ k, ∑ m, η k m * D1 k t * D1 m t :=
    d2.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact d1
  · rw [e2]; exact d2
  · rw [jCompose_g_ge o n X val g H (by omega), e1]
    exact gSum_encl X g i eθ (fun k => (hD k t ht).2.2.1)
  · rw [jCompose_h_ge o n X val g H ho, e2]
    exact hSum_encl X g H i eθ2 eη eS (fun k => (hD k t ht).2.2.1) (fun k => (hD k t ht).2.2.2)

end Cells

end

end Gap2

end TSPConstantL2
