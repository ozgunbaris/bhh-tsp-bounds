/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsD23
import TSPConstantL2.Gap2Cert.CellsRule

/-!
# G12 (v): `d₂₃` along curves, and its composed jet

`d₂₃ = √Q` (`MainCell.d23F`) along a curve `c : ℝ → ℝ³` (coordinates `r₃, s, φ`):

* `QF_curve`, `numG_curve`, `d23_curve`: first derivatives (`Q' = 2 Σ numG_k c_k'`, the gradient
  of `d₂₃` is `gR = numG/d₂₃`);
* `d23_curve2`: the second derivative of `d₂₃ ∘ c` from `c''` and the Hessian
  `etaR = (DhR - gR gRᵀ)/d₂₃`, `DhR` the Jacobian of `numG`;
* **`d23Comp_sem`**: a jet `jCompose 2 3 Y d g H` of `d₂₃ ∘ (Y₀, Y₁, Y₂)` has first-order semantics
  and valid second-derivative rows when `d`, `g`, `H` enclose `d₂₃`, `gR`, `etaR` at every point
  of a set that contains the image points and the segments between them, on which `d₂₃ > 0`
  (first order by the mean value theorem on segments, second order along curves in the range).
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd QF d23F sigF numG hasDerivAt_sigF continuous_d23F JSem1
  JDerH)
open TSPCheckL2.Gap2.MainCell (Jet jCompose)

/-! ## Real functions -/

/-- The point with coordinates `y`. -/
def ptF (y : Fin 3 → ℝ) : MainCell.P3 := (y 0, y 1, y 2)

/-- The coordinate functions `f₀, f₁, f₂`. -/
def fsel (f0 f1 f2 : MainCell.P3 → ℝ) : Fin 3 → MainCell.P3 → ℝ
  | 0 => f0
  | 1 => f1
  | 2 => f2

/-- The Jacobian of `numG` (the Hessian of `Q/2`). -/
def DhR (p : MainCell.P3) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 4 * sigF (crd p 2)
  | 1, 1 => 1
  | 2, 2 => (crd p 0 - crd p 1) * crd p 0 * Real.cos (crd p 2)
  | 0, 1 => -(2 * sigF (crd p 2))
  | 1, 0 => -(2 * sigF (crd p 2))
  | 0, 2 => ((crd p 0 - crd p 1) + crd p 0) * Real.sin (crd p 2)
  | 2, 0 => ((crd p 0 - crd p 1) + crd p 0) * Real.sin (crd p 2)
  | 1, 2 => -(crd p 0 * Real.sin (crd p 2))
  | 2, 1 => -(crd p 0 * Real.sin (crd p 2))

theorem DhR_symm (p : MainCell.P3) (k m : Fin 3) : DhR p k m = DhR p m k := by
  fin_cases k <;> fin_cases m <;> rfl

/-- The gradient of `d₂₃`. -/
def gR (k : Fin 3) (p : MainCell.P3) : ℝ := numG k p / d23F p

/-- The Hessian of `d₂₃`. -/
def etaR (p : MainCell.P3) (k m : Fin 3) : ℝ := (DhR p k m - gR k p * gR m p) / d23F p

theorem etaR_symm (p : MainCell.P3) (k m : Fin 3) : etaR p k m = etaR p m k := by
  unfold etaR; rw [DhR_symm, mul_comm (gR k p)]

section Curves

variable {c : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {s : ℝ}

theorem sig_curve (h2 : HasDerivAt (fun r => c r 2) (v 2) s) :
    HasDerivAt (fun r => sigF (c r 2)) (Real.sin (c s 2) / 2 * v 2) s := by
  have := (hasDerivAt_sigF (c s 2)).comp s h2
  exact this

theorem sin_curve (h2 : HasDerivAt (fun r => c r 2) (v 2) s) :
    HasDerivAt (fun r => Real.sin (c r 2)) (Real.cos (c s 2) * v 2) s := by
  have := (Real.hasDerivAt_sin (c s 2)).comp s h2
  exact this

theorem QF_curve (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) :
    HasDerivAt (fun r => QF (ptF (c r))) (2 * ∑ k, numG k (ptF (c s)) * v k) s := by
  have h0 := hc 0
  have h1 := hc 1
  have hσ := sig_curve (hc 2)
  have := (h1.pow 2).add ((((h0.sub h1).const_mul 4).mul h0).mul hσ)
  convert this using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, QF, ptF, crd]
  · rw [Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, numG, ptF, crd]
    push_cast
    ring

theorem numG_curve0 (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) :
    HasDerivAt (fun r => numG 0 (ptF (c r))) (∑ m, DhR (ptF (c s)) 0 m * v m) s := by
  have h0 := hc 0
  have h1 := hc 1
  have hσ := sig_curve (hc 2)
  have := (((h0.sub h1).add h0).const_mul 2).mul hσ
  convert this using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, numG, ptF, crd]
  · rw [Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, DhR, ptF, crd]
    ring

theorem numG_curve1 (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) :
    HasDerivAt (fun r => numG 1 (ptF (c r))) (∑ m, DhR (ptF (c s)) 1 m * v m) s := by
  have h0 := hc 0
  have h1 := hc 1
  have hσ := sig_curve (hc 2)
  have := h1.sub ((h0.const_mul 2).mul hσ)
  convert this using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, numG, ptF, crd]
  · rw [Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, DhR, ptF, crd]
    ring

theorem numG_curve2 (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) :
    HasDerivAt (fun r => numG 2 (ptF (c r))) (∑ m, DhR (ptF (c s)) 2 m * v m) s := by
  have h0 := hc 0
  have h1 := hc 1
  have hsn := sin_curve (hc 2)
  have := ((h0.sub h1).mul h0).mul hsn
  convert this using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, numG, ptF, crd]
  · rw [Fin.sum_univ_three]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, DhR, ptF, crd]
    ring

theorem numG_curve (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) (k : Fin 3) :
    HasDerivAt (fun r => numG k (ptF (c r))) (∑ m, DhR (ptF (c s)) k m * v m) s := by
  fin_cases k
  · exact numG_curve0 hc
  · exact numG_curve1 hc
  · exact numG_curve2 hc

theorem d23_curve (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) s) (hQ : 0 < QF (ptF (c s))) :
    HasDerivAt (fun r => d23F (ptF (c r))) (∑ k, gR k (ptF (c s)) * v k) s := by
  have h := (QF_curve hc).sqrt hQ.ne'
  have hS : Real.sqrt (QF (ptF (c s))) ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  refine h.congr_deriv ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [gR, d23F]
  field_simp

theorem d23_curve2 {c v : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {τ : ℝ}
    (hQ : ∀ᶠ r in 𝓝 τ, 0 < QF (ptF (c r)))
    (hc : ∀ᶠ r in 𝓝 τ, ∀ k, HasDerivAt (fun x => c x k) (v r k) r)
    (hv : ∀ k, HasDerivAt (fun r => v r k) (w k) τ) :
    HasDerivAt (fun r => deriv (fun x => d23F (ptF (c x))) r)
      (∑ k, gR k (ptF (c τ)) * w k + ∑ k, ∑ m, etaR (ptF (c τ)) k m * v τ k * v τ m) τ := by
  have hQ0 := hQ.self_of_nhds
  have hc0 := hc.self_of_nhds
  have e : (fun r => deriv (fun x => d23F (ptF (c x))) r) =ᶠ[𝓝 τ]
      fun r => ∑ k, gR k (ptF (c r)) * v r k := by
    filter_upwards [hQ, hc] with r h1 h2 using (d23_curve h2 h1).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have hd := d23_curve hc0 hQ0
  have hD : d23F (ptF (c τ)) ≠ 0 := (Real.sqrt_pos.2 hQ0).ne'
  have hs := HasDerivAt.sum (u := Finset.univ) fun k _ =>
    ((numG_curve hc0 k).div hd hD).mul (hv k)
  convert hs using 1
  · funext r
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, gR]
  · simp only [Fin.sum_univ_three, Pi.div_apply, etaR, gR, DhR]
    field_simp
    ring

end Curves

/-! ## Segments -/

theorem seg_lo {a b x lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ a + lam * (b - a) := by nlinarith

theorem seg_hi {a b x lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ha : a ≤ x) (hb : b ≤ x) :
    a + lam * (b - a) ≤ x := by nlinarith

theorem seg_between {a b lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min a b ≤ a + lam * (b - a) ∧ a + lam * (b - a) ≤ max a b :=
  ⟨seg_lo h0 h1 (min_le_left _ _) (min_le_right _ _),
    seg_hi h0 h1 (le_max_left _ _) (le_max_right _ _)⟩

/-- The segment from `y` to `y'`. -/
def segF (y y' : Fin 3 → ℝ) (lam : ℝ) : Fin 3 → ℝ := fun k => y k + lam * (y' k - y k)

theorem segF_zero (y y' : Fin 3 → ℝ) : segF y y' 0 = y := by funext k; simp [segF]

theorem segF_one (y y' : Fin 3 → ℝ) : segF y y' 1 = y' := by funext k; simp [segF]

theorem segF_deriv (y y' : Fin 3 → ℝ) (lam : ℝ) (k : Fin 3) :
    HasDerivAt (fun r => segF y y' r k) (y' k - y k) lam := by
  have := ((hasDerivAt_id lam).mul_const (y' k - y k)).const_add (y k)
  simpa [segF] using this

/-! ## The composed jet -/

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **The jet of `d₂₃ ∘ Y`.** -/
theorem d23Comp_sem {Y : Fin 3 → Jet α} {Fs : Fin 3 → MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (hY : ∀ k, USem (Y k) (Fs k) a b) {d : Ival α} {g : Fin 3 → Ival α}
    {H : Fin 3 → Fin 3 → Ival α} (Pt : MainCell.P3 → Prop)
    (himg : ∀ q ∈ cbox a b, Pt (ptF fun k => Fs k q))
    (hseg : ∀ y y', Pt (ptF y) → Pt (ptF y') → ∀ lam ∈ Icc (0 : ℝ) 1, Pt (ptF (segF y y' lam)))
    (hdv : ∀ p, Pt p → Encl d (d23F p)) (hpos : ∀ p, Pt p → 0 < d23F p)
    (hg : ∀ p, Pt p → ∀ k, Encl (g k) (gR k p))
    (hH : ∀ p, Pt p → ∀ k m, Encl (H k m) (etaR p k m)) :
    USem (jCompose 2 3 Y d g H) (fun q => d23F (ptF fun k => Fs k q)) a b := by
  have hQ : ∀ p, Pt p → 0 < QF p := fun p hp => Real.sqrt_pos.1 (hpos p hp)
  refine ⟨jCompose_sem_rng 2 3 (fun k => (hY k).1) (Φ := fun y => d23F (ptF y))
    (fun q hq => hdv _ (himg q hq)) ?_, jCompose_derH_rng 2 3 (fun k => (hY k).2)
    (Φ := fun y => d23F (ptF y)) ?_⟩
  · -- slopes: the mean value theorem on the segment between two image points
    intro q hq q' hq'
    set y : Fin 3 → ℝ := fun k => Fs k q
    set y' : Fin 3 → ℝ := fun k => Fs k q'
    have hP : ∀ lam ∈ Icc (0 : ℝ) 1, Pt (ptF (segF y y' lam)) :=
      hseg y y' (himg q hq) (himg q' hq')
    have hder : ∀ lam ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => d23F (ptF (segF y y' r)))
        (∑ k, gR k (ptF (segF y y' lam)) * (y' k - y k)) lam := fun lam hl =>
      d23_curve (c := segF y y') (fun k => segF_deriv y y' lam k) (hQ _ (hP lam hl))
    obtain ⟨l0, hl0, he⟩ := exists_hasDerivAt_eq_slope (fun r => d23F (ptF (segF y y' r)))
      (fun lam => ∑ k, gR k (ptF (segF y y' lam)) * (y' k - y k)) zero_lt_one
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => hder x (Ioo_subset_Icc_self hx))
    refine ⟨fun k => gR k (ptF (segF y y' l0)), fun k => hg _ (hP l0 (Ioo_subset_Icc_self hl0)) k,
      ?_⟩
    simp only [segF_one, segF_zero, sub_zero, div_one] at he
    exact he.symm
  · intro c v w τ hc hv hw
    have hP : ∀ᶠ r in 𝓝 τ, Pt (ptF (c r)) :=
      hc.mono fun r ⟨q, hq, e⟩ => by rw [e]; exact himg q hq
    have hQe : ∀ᶠ r in 𝓝 τ, 0 < QF (ptF (c r)) := hP.mono fun r h => hQ _ h
    have hP0 := hP.self_of_nhds
    refine ⟨fun k => gR k (ptF (c τ)), fun k => gR k (ptF (c τ)), etaR (ptF (c τ)),
      hg _ hP0, hg _ hP0, hH _ hP0, etaR_symm _, d23_curve hv.self_of_nhds hQe.self_of_nhds,
      d23_curve2 hQe hv hw⟩

end Cells

end

end Gap2

end TSPConstantL2
