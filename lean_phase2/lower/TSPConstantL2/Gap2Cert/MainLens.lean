/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBase
import TSPConstantL2.Gap2Cert.LensRefSound
import TSPConstantL2.Gap2Cert.FcDeriv

/-!
# G12 (iv): the lens jets (`lensJet` of `TSPCheckL2/Gap2/MainGeom.lean`), first order

`Λ(y) = lens (y₁) (y₂) (y₀)` (radii `a = y₁`, `b = y₂`, distance `d = y₀`).

* `step_slope`: a function continuous on `[lo, hi]` and differentiable off a finite set with the
  derivative in a row has a slope in the row between any two points.
* `lens_d_step`, `lens_a_step`, `lens_b_step`: the three coordinates of `Λ` (tangencies excluded).
* `lens_boxSlopes`: `BoxSlopes` of `Λ` on the box of certified positive input rows, with the rows of
  `lensGradIv`; `boxSlopes3_of_bad`: `BoxSlopes` for invalid rows.
* `lensJet_sem1`: `JSem1` of the lens jet from `JSem1` of the three input jets.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jCompose lensJet lensPos raise0)
open TSPCheckL2.Gap2 (badIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## One coordinate -/

/-- **A slope in the row** between two points of `[lo, hi]`. -/
theorem step_slope {g g' : ℝ → ℝ} {lo hi : ℝ} (S : Finset ℝ) (hc : ContinuousOn g (Icc lo hi))
    (hd : ∀ x ∈ Ioo lo hi, x ∉ S → HasDerivAt g (g' x) x) {I : Ival α}
    (hI : ∀ x ∈ Icc lo hi, Encl I (g' x)) {x1 x2 : ℝ} (h1 : x1 ∈ Icc lo hi)
    (h2 : x2 ∈ Icc lo hi) : ∃ θ, Encl I θ ∧ g x2 - g x1 = θ * (x2 - x1) := by
  by_cases hok : I.ok = true
  · have hb : ∀ x ∈ Icc lo hi, g' x ∈ Icc (val I.lo) (val I.hi) := fun x hx =>
      ⟨(hI x hx hok).2.2.1, (hI x hx hok).2.2.2⟩
    obtain ⟨fl, fh, -, -⟩ := hI x1 h1 hok
    rcases lt_trichotomy x1 x2 with h | h | h
    · obtain ⟨l, u⟩ := slope_bounds_off S hc hd hb h1 h2 h.le
      have hp := sub_pos.2 h
      refine ⟨(g x2 - g x1) / (x2 - x1), fun _ => ⟨fl, fh, ?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hp]; exact l
      · rw [div_le_iff₀ hp]; exact u
      · exact (div_mul_cancel₀ _ hp.ne').symm
    · subst h; exact ⟨g' x1, hI x1 h1, by ring⟩
    · obtain ⟨l, u⟩ := slope_bounds_off S hc hd hb h2 h1 h.le
      have hp := sub_pos.2 h
      refine ⟨(g x1 - g x2) / (x1 - x2), fun _ => ⟨fl, fh, ?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hp]; exact l
      · rw [div_le_iff₀ hp]; exact u
      · rw [show x2 - x1 = -(x1 - x2) by ring, mul_neg, div_mul_cancel₀ _ hp.ne']; ring
  · have hn : I.ok = false := by simpa using hok
    by_cases h : x1 = x2
    · subst h; exact ⟨0, Encl.of_not_ok hn, by ring⟩
    · refine ⟨(g x2 - g x1) / (x2 - x1), Encl.of_not_ok hn, ?_⟩
      exact (div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm h))).symm

/-! ## The three coordinates of the lens area -/

theorem lens_d_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {lo hi : ℝ} (hlo : 0 < lo) {I : Ival α}
    (hI : ∀ x ∈ Icc lo hi, Encl I (-2 * a * √(1 - lensCos a b x ^ 2))) {x1 x2 : ℝ}
    (h1 : x1 ∈ Icc lo hi) (h2 : x2 ∈ Icc lo hi) :
    ∃ θ, Encl I θ ∧ lens a b x2 - lens a b x1 = θ * (x2 - x1) := by
  refine step_slope (g := fun x => lens a b x) {a + b, a - b, b - a}
    (continuousOn_lens_comp continuousOn_const continuousOn_const continuousOn_id
      fun y hy => ⟨ha, hb, hlo.trans_le hy.1⟩) (fun x hx hxS => ?_) hI h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
  obtain ⟨n1, n2, n3⟩ := hxS
  have h := hasDerivAt_lens_clamp (hasDerivAt_const x a) (hasDerivAt_const x b) (hasDerivAt_id x)
    ha hb (hlo.trans hx.1) n1 n2 n3
  convert h using 1
  · rfl
  · unfold lensDC; simp

theorem lens_a_step {b d : ℝ} (hb : 0 < b) (hd : 0 < d) {lo hi : ℝ} (hlo : 0 < lo) {I : Ival α}
    (hI : ∀ x ∈ Icc lo hi, Encl I (2 * x * Real.arccos (lensCos x b d))) {x1 x2 : ℝ}
    (h1 : x1 ∈ Icc lo hi) (h2 : x2 ∈ Icc lo hi) :
    ∃ θ, Encl I θ ∧ lens x2 b d - lens x1 b d = θ * (x2 - x1) := by
  refine step_slope (g := fun x => lens x b d) {d - b, d + b, b - d}
    (continuousOn_lens_comp continuousOn_id continuousOn_const continuousOn_const
      fun y hy => ⟨hlo.trans_le hy.1, hb, hd⟩) (fun x hx hxS => ?_) hI h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
  obtain ⟨n1, n2, n3⟩ := hxS
  have h := hasDerivAt_lens_clamp (hasDerivAt_id x) (hasDerivAt_const x b) (hasDerivAt_const x d)
    (hlo.trans hx.1) hb hd (by intro e; apply n1; simp only [id] at e; linarith)
    (by intro e; apply n2; simp only [id] at e; linarith)
    (by intro e; apply n3; simp only [id] at e; linarith)
  convert h using 1
  · rfl
  · unfold lensDC; simp

theorem lens_b_step {a d : ℝ} (ha : 0 < a) (hd : 0 < d) {lo hi : ℝ} (hlo : 0 < lo) {I : Ival α}
    (hI : ∀ x ∈ Icc lo hi, Encl I (2 * x * Real.arccos (lensCos x a d))) {x1 x2 : ℝ}
    (h1 : x1 ∈ Icc lo hi) (h2 : x2 ∈ Icc lo hi) :
    ∃ θ, Encl I θ ∧ lens a x2 d - lens a x1 d = θ * (x2 - x1) := by
  refine step_slope (g := fun x => lens a x d) {d - a, a - d, d + a}
    (continuousOn_lens_comp continuousOn_const continuousOn_id continuousOn_const
      fun y hy => ⟨ha, hlo.trans_le hy.1, hd⟩) (fun x hx hxS => ?_) hI h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
  obtain ⟨n1, n2, n3⟩ := hxS
  have h := hasDerivAt_lens_clamp (hasDerivAt_const x a) (hasDerivAt_id x) (hasDerivAt_const x d)
    ha (hlo.trans hx.1) hd (by intro e; apply n1; simp only [id] at e; linarith)
    (by intro e; apply n2; simp only [id] at e; linarith)
    (by intro e; apply n3; simp only [id] at e; linarith)
  convert h using 1
  · rfl
  · unfold lensDC; simp

/-! ## Paths through three coordinates -/

/-- `Φ y' - Φ y` as the sum of three coordinate steps. -/
theorem path3 (Φ : (Fin 3 → ℝ) → ℝ) (y y' : Fin 3 → ℝ) (θ : Fin 3 → ℝ)
    (h0 : Φ ![y' 0, y 1, y 2] - Φ ![y 0, y 1, y 2] = θ 0 * (y' 0 - y 0))
    (h1 : Φ ![y' 0, y' 1, y 2] - Φ ![y' 0, y 1, y 2] = θ 1 * (y' 1 - y 1))
    (h2 : Φ ![y' 0, y' 1, y' 2] - Φ ![y' 0, y' 1, y 2] = θ 2 * (y' 2 - y 2)) :
    Φ y' - Φ y = ∑ k, θ k * (y' k - y k) := by
  have e : ∀ z : Fin 3 → ℝ, ![z 0, z 1, z 2] = z := fun z => by
    funext i; fin_cases i <;> rfl
  rw [e y, e y'] at *
  rw [Fin.sum_univ_three]
  linarith

/-- `BoxSlopes` with invalid rows (any function of three inputs). -/
theorem boxSlopes3_of_bad {V g : Fin 3 → Ival α} (Φ : (Fin 3 → ℝ) → ℝ)
    (hg : ∀ k, (g k).ok = false) : BoxSlopes V g Φ := by
  intro y y' _ _
  have st : ∀ (k : Fin 3) (P Q : Fin 3 → ℝ), (y' k = y k → Q = P) →
      ∃ θ, Encl (g k) θ ∧ Φ Q - Φ P = θ * (y' k - y k) := by
    intro k P Q hPQ
    by_cases h : y' k = y k
    · exact ⟨0, Encl.of_not_ok (hg k), by rw [hPQ h]; simp [h]⟩
    · exact ⟨(Φ Q - Φ P) / (y' k - y k), Encl.of_not_ok (hg k),
        (div_mul_cancel₀ _ (sub_ne_zero.2 h)).symm⟩
  obtain ⟨t0, e0, h0⟩ := st 0 ![y 0, y 1, y 2] ![y' 0, y 1, y 2] fun h => by rw [h]
  obtain ⟨t1, e1, h1⟩ := st 1 ![y' 0, y 1, y 2] ![y' 0, y' 1, y 2] fun h => by rw [h]
  obtain ⟨t2, e2, h2⟩ := st 2 ![y' 0, y' 1, y 2] ![y' 0, y' 1, y' 2] fun h => by rw [h]
  refine ⟨![t0, t1, t2], fun k => ?_, path3 Φ y y' _ h0 h1 h2⟩
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-! ## The lens area on a box of positive inputs -/

/-- The lens area as a function of `(d, a, b)`. -/
def lensΦ (y : Fin 3 → ℝ) : ℝ := lens (y 1) (y 2) (y 0)

/-- The three input jets of a lens. -/
def lensX (d a b : Jet α) : Fin 3 → Jet α := fun k => match k with | 0 => d | 1 => a | 2 => b

/-- The gradient rows of a lens. -/
def lensG (d a b : Jet α) : Fin 3 → Ival α :=
  let gr := TSPCheckL2.Gap2.LensJ.lensGradIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi
  fun k => match k with | 0 => gr.1 | 1 => gr.2.1 | 2 => gr.2.2

theorem lensPos_spec {d a b : Jet α} (hp : lensPos d a b = true) :
    ∀ k, (lensX d a b k).v.ok = true ∧ isFin (lensX d a b k).v.lo = true ∧
      0 < val (lensX d a b k).v.lo := by
  unfold lensPos at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, p0⟩, p1⟩, p2⟩ := hp
  intro k
  fin_cases k
  · exact ⟨o0, isPos_sound p0⟩
  · exact ⟨o1, isPos_sound p1⟩
  · exact ⟨o2, isPos_sound p2⟩

/-- **`BoxSlopes` of the lens area** on the box of certified positive input rows. -/
theorem lens_boxSlopes {d a b : Jet α} (hp : lensPos d a b = true) :
    BoxSlopes (fun k => (lensX d a b k).v) (lensG d a b) lensΦ := by
  have P := lensPos_spec hp
  intro y y' hy hy'
  have box : ∀ k (z : Fin 3 → ℝ), (∀ k, Encl (lensX d a b k).v (z k)) →
      isFin (lensX d a b k).v.lo = true ∧ isFin (lensX d a b k).v.hi = true ∧
        z k ∈ Icc (val (lensX d a b k).v.lo) (val (lensX d a b k).v.hi) ∧ 0 < z k := by
    intro k z hz
    obtain ⟨f1, f2, l, u⟩ := hz k (P k).1
    exact ⟨f1, f2, ⟨l, u⟩, (P k).2.2.trans_le l⟩
  obtain ⟨fd0, fd1, md, pd⟩ := box 0 y hy
  obtain ⟨fa0, fa1, ma, pa⟩ := box 1 y hy
  obtain ⟨fb0, fb1, mb, pb⟩ := box 2 y hy
  obtain ⟨-, -, md', pd'⟩ := box 0 y' hy'
  obtain ⟨-, -, ma', pa'⟩ := box 1 y' hy'
  obtain ⟨-, -, mb', pb'⟩ := box 2 y' hy'
  have pos0 : ∀ k, 0 < val (lensX d a b k).v.lo := fun k => (P k).2.2
  -- the gradient enclosures at every point of the box
  have G : ∀ x u v : ℝ, x ∈ Icc (val d.v.lo) (val d.v.hi) → u ∈ Icc (val a.v.lo) (val a.v.hi) →
      v ∈ Icc (val b.v.lo) (val b.v.hi) →
      Encl (lensG d a b 0) (-2 * u * √(1 - lensCos u v x ^ 2)) ∧
        Encl (lensG d a b 1) (2 * u * Real.arccos (lensCos u v x)) ∧
        Encl (lensG d a b 2) (2 * v * Real.arccos (lensCos v u x)) := by
    intro x u v hx hu hv
    exact Lens.lensGradIv_sound fa0 fa1 fb0 fb1 fd1 (fun _ => hx.1) hx.2 hu hv
      ((pos0 1).trans_le hu.1) ((pos0 2).trans_le hv.1) ((pos0 0).trans_le hx.1)
  obtain ⟨t0, e0, h0⟩ := lens_d_step (I := lensG d a b 0) pa pb (pos0 0)
    (fun x hx => (G x _ _ hx ma mb).1) md md'
  obtain ⟨t1, e1, h1⟩ := lens_a_step (I := lensG d a b 1) pb pd' (pos0 1)
    (fun x hx => (G _ x _ md' hx mb).2.1) ma ma'
  obtain ⟨t2, e2, h2⟩ := lens_b_step (I := lensG d a b 2) pa' pd' (pos0 2)
    (fun x hx => (G _ _ x md' ma' hx).2.2) mb mb'
  refine ⟨![t0, t1, t2], fun k => ?_, path3 lensΦ y y' _ ?_ ?_ ?_⟩
  · fin_cases k
    · exact e0
    · exact e1
    · exact e2
  · simpa [lensΦ] using h0
  · simpa [lensΦ] using h1
  · simpa [lensΦ] using h2

/-- The input functions of a lens. -/
def lensF (D A Bf : P3 → ℝ) : Fin 3 → P3 → ℝ := fun k => match k with | 0 => D | 1 => A | 2 => Bf

/-- **First-order semantics of the lens jet**, for a distance `D ≥ 0`. -/
theorem lensJet_sem1 (order : Nat) {d a b : Jet α} {D A Bf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (hd : JSem1 d D lo hi) (ha : JSem1 a A lo hi) (hb : JSem1 b Bf lo hi)
    (hD0 : ∀ q ∈ cbox lo hi, 0 ≤ D q) :
    JSem1 (lensJet order d a b).1 (fun q => lens (A q) (Bf q) (D q)) lo hi := by
  have hX : ∀ k, JSem1 (lensX d a b k) (lensF D A Bf k) lo hi := by
    intro k; fin_cases k
    · exact hd
    · exact ha
    · exact hb
  have hv : ∀ q ∈ cbox lo hi, Encl (if d.v.ok && a.v.ok && b.v.ok then
      raise0 (TSPCheckL2.Gap2.LensJ.lensValIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi)
      else badIv) (lensΦ fun k => lensF D A Bf k q) := by
    intro q hq
    split_ifs with hok
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨o0, o1⟩, o2⟩ := hok
      obtain ⟨-, -, l0, u0⟩ := hd.1 q hq o0
      obtain ⟨-, -, l1, u1⟩ := ha.1 q hq o1
      obtain ⟨-, -, l2, u2⟩ := hb.1 q hq o2
      exact raise0_encl (Lens.lensValIv_sound (hD0 q hq) (fun _ => l0) u0 ⟨l1, u1⟩ ⟨l2, u2⟩)
        (lens_nonneg _ _ _)
    · exact Encl.of_not_ok rfl
  have bad := boxSlopes3_of_bad (V := fun k => (lensX d a b k).v) (g := fun _ => (badIv : Ival α))
    lensΦ fun _ => rfl
  show JSem1 _ (fun q => lensΦ fun k => lensF D A Bf k q) lo hi
  unfold lensJet
  dsimp only
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    exact jCompose_sem _ _ hX hv bad
  simp only [h1, ↓reduceIte]
  by_cases h2 : lensPos d a b = true
  · have h2' : (!lensPos d a b) = false := by simp [h2]
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : order < 2
    · simp only [h3, ↓reduceIte]
      exact jCompose_sem _ _ hX hv (lens_boxSlopes h2)
    · simp only [h3, ↓reduceIte]
      split
      · exact jCompose_sem _ _ hX hv (lens_boxSlopes h2)
      · exact jCompose_sem _ _ hX hv (lens_boxSlopes h2)
  · have h2' : (!lensPos d a b) = true := by simpa using h2
    simp only [h2', ↓reduceIte]
    exact jCompose_sem _ _ hX hv bad

end MainCell

end

end Gap2

end TSPConstantL2
