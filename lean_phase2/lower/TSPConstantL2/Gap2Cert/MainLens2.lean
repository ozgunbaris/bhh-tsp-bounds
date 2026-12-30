/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainDer
import TSPConstantL2.Gap2Cert.MainLens
import TSPConstantL2.Gap2Cert.LensHessLeaf
import TSPConstantL2.Gap2.LensHess

/-!
# G12 (iv): the lens jets, second order

On a box of certified positive inputs with a certified lens Hessian (`lensHessIv … .1 = false`)
the region code of the box is `0` (area `0`), `2` (`πa²`), `3` (`πb²`) or `1` (crossing discs at every
point; `lensHessIv_sound`). `lens_outerD2` gives `OuterD2` of `lensΦ` with the rows of `lensGradIv`
and `lensHessIv`: gradient and Hessian per region (`lensGradIv_reg` for the regions `0, 2, 3`,
`lensGradIv_sound` and the entries `hDD … hBB` for region `1`), and the chain rule along curves
from `hasDerivAt_lens_comp_two` (region `1`) or the closed forms (regions `0, 2, 3`).
`lensJet_derH`: `JDerH` of the lens jet.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jCompose lensJet lensPos raise0)
open TSPCheckL2.Gap2 (badIv)
open TSPCheckL2.Gap2.LensJ (lensGradIv lensGradBase lensHessIv lensReg twoPi)
open TSPCheckL2.Gap2.LensJ (clampLo clampHi)
open Lens (hDD hAD hBD hAA hAB hBB HessConst HessEncl)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Rows by region -/

omit [DirArithModel α] in
theorem lensGradIv_reg0 {dl0 dh0 al ah bl bh : α}
    (h : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 0) :
    lensGradIv dl0 dh0 al ah bl bh = (Ival.zero, Ival.zero, Ival.zero) := by
  unfold lensGradIv lensGradBase; simp [h]

omit [DirArithModel α] in
theorem lensGradIv_reg2 {dl0 dh0 al ah bl bh : α}
    (h : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 2) :
    lensGradIv dl0 dh0 al ah bl bh = (Ival.zero, twoPi.mul (Ival.mkChk al ah true), Ival.zero) := by
  unfold lensGradIv lensGradBase; simp [h]

omit [DirArithModel α] in
theorem lensGradIv_reg3 {dl0 dh0 al ah bl bh : α}
    (h : lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 3) :
    lensGradIv dl0 dh0 al ah bl bh = (Ival.zero, Ival.zero, twoPi.mul (Ival.mkChk bl bh true)) := by
  unfold lensGradIv lensGradBase; simp [h]

/-- The Hessian rows of a lens (`lensJet`). -/
def lensH (d a b : Jet α) : Fin 3 → Fin 3 → Ival α :=
  let Hm := (lensHessIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi).2
  fun k m =>
    match k, m with
    | 0, 0 => Hm.dd
    | 0, 1 => Hm.da
    | 1, 0 => Hm.da
    | 0, 2 => Hm.db
    | 2, 0 => Hm.db
    | 1, 1 => Hm.aa
    | 1, 2 => Hm.ab
    | 2, 1 => Hm.ab
    | 2, 2 => Hm.bb

/-- The gradient of the lens area at a crossing point (index `0 = d`, `1 = a`, `2 = b`). -/
def gradL (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(√(lensP (x 1) (x 2) (x 0)) / x 0), 2 * x 1 * lensAng (x 1) (x 2) (x 0),
    2 * x 2 * lensAng (x 2) (x 1) (x 0)]

/-- The Hessian of the lens area at a crossing point. -/
def hessL (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun k m =>
  let a := x 1
  let b := x 2
  let d := x 0
  match k, m with
  | 0, 0 => hDD a b d
  | 0, 1 => hAD a b d
  | 1, 0 => hAD a b d
  | 0, 2 => hBD a b d
  | 2, 0 => hBD a b d
  | 1, 1 => hAA a b d
  | 1, 2 => hAB a b d
  | 2, 1 => hAB a b d
  | 2, 2 => hBB a b d

/-- A constant diagonal Hessian with `c` at `(j, j)`. -/
def diagC (j : Fin 3) (c : ℝ) : Fin 3 → Fin 3 → ℝ := fun k m => if k = j ∧ m = j then c else 0

theorem diagC_symm (j : Fin 3) (c : ℝ) (k m : Fin 3) : diagC j c k m = diagC j c m k := by
  unfold diagC
  by_cases h1 : k = j <;> by_cases h2 : m = j <;> simp [h1, h2]

theorem lensD1_eq (x v : Fin 3 → ℝ) :
    lensD1 (x 1) (x 2) (x 0) (v 1) (v 2) (v 0) = ∑ k, gradL x k * v k := by
  rw [Fin.sum_univ_three]; simp only [gradL, lensD1]
  simp; ring

theorem lensHq_eq' (x v : Fin 3 → ℝ) :
    lensHq (x 1) (x 2) (x 0) (v 1) (v 2) (v 0) = ∑ k, ∑ m, hessL x k m * v k * v m := by
  rw [Lens.lensHq_eq]
  simp only [Fin.sum_univ_three, hessL]
  ring

theorem diagC_quad (j : Fin 3) (c : ℝ) (v : Fin 3 → ℝ) :
    ∑ k, ∑ m, diagC j c k m * v k * v m = c * v j ^ 2 := by
  simp only [diagC, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

/-! ## The outer function -/

/-- **`OuterFun` of the lens area** on a box of certified positive inputs with a certified lens
Hessian. -/
theorem lens_outerFun {d a b : Jet α} (hp : lensPos d a b = true)
    (hsm : (lensHessIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi).1 = false) :
    OuterFun (fun k => (lensX d a b k).v) (lensG d a b) (lensH d a b) lensΦ := by
  have P := lensPos_spec hp
  set r := lensReg (clampLo d.v.lo) (clampHi d.v.hi) a.v.lo a.v.hi b.v.lo b.v.hi with hr
  set Hm := (lensHessIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi).2 with hHm
  -- the box facts
  have box : ∀ x : Fin 3 → ℝ, (∀ k, Encl (lensX d a b k).v (x k)) →
      isFin a.v.lo = true ∧ isFin a.v.hi = true ∧ isFin b.v.lo = true ∧ isFin b.v.hi = true ∧
      isFin d.v.hi = true ∧ x 0 ∈ Icc (val d.v.lo) (val d.v.hi) ∧
      x 1 ∈ Icc (val a.v.lo) (val a.v.hi) ∧ x 2 ∈ Icc (val b.v.lo) (val b.v.hi) ∧
      0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
    intro x hx
    obtain ⟨f0, f0', l0, u0⟩ := hx 0 (P 0).1
    obtain ⟨f1, f1', l1, u1⟩ := hx 1 (P 1).1
    obtain ⟨f2, f2', l2, u2⟩ := hx 2 (P 2).1
    exact ⟨f1, f1', f2, f2', f0', ⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, (P 0).2.2.trans_le l0,
      (P 1).2.2.trans_le l1, (P 2).2.2.trans_le l2⟩
  have reg : ∀ x : Fin 3 → ℝ, (∀ k, Encl (lensX d a b k).v (x k)) →
      (r = 0 ∧ lensΦ x = 0 ∧ HessConst Hm 0 0) ∨
      (r = 2 ∧ lensΦ x = Real.pi * x 1 ^ 2 ∧ HessConst Hm (2 * Real.pi) 0) ∨
      (r = 3 ∧ lensΦ x = Real.pi * x 2 ^ 2 ∧ HessConst Hm 0 (2 * Real.pi)) ∨
      (r = 1 ∧ LensCross (x 1) (x 2) (x 0) ∧ HessEncl Hm (x 1) (x 2) (x 0)) := by
    intro x hx
    obtain ⟨fa, fa', fb, fb', fd', md, ma, mb, pd, -, -⟩ := box x hx
    exact Lens.lensHessIv_sound fa fa' fb fb' hsm pd.le (fun _ => md.1) md.2 ma mb
  let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x =>
    if r = 0 then ![0, 0, 0] else if r = 2 then ![0, 2 * Real.pi * x 1, 0]
    else if r = 3 then ![0, 0, 2 * Real.pi * x 2] else gradL x
  let Hf : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun x =>
    if r = 0 then diagC 0 0 else if r = 2 then diagC 1 (2 * Real.pi)
    else if r = 3 then diagC 2 (2 * Real.pi) else hessL x
  have Gsum : ∀ x v : Fin 3 → ℝ, ∑ k, G x k * v k =
      if r = 0 then 0 else if r = 2 then 2 * Real.pi * x 1 * v 1
      else if r = 3 then 2 * Real.pi * x 2 * v 2 else ∑ k, gradL x k * v k := by
    intro x v
    simp only [G]
    split_ifs <;> simp [Fin.sum_univ_three]
  refine ⟨G, Hf, fun x hx => ?_, fun c v w τ hc hv hw => ?_⟩
  · obtain ⟨fa, fa', fb, fb', fd', md, ma, mb, pd, pa, pb⟩ := box x hx
    rcases reg x hx with ⟨h0, -, hc⟩ | ⟨h2, -, hc⟩ | ⟨h3, -, hc⟩ | ⟨h1, hx1, he⟩
    · have hg := lensGradIv_reg0 (α := α) (dl0 := d.v.lo) (dh0 := d.v.hi) (al := a.v.lo)
        (ah := a.v.hi) (bl := b.v.lo) (bh := b.v.hi) h0
      refine ⟨fun k => ?_, fun k m => ?_, fun k m => ?_⟩
      · simp only [G, h0, ↓reduceIte]
        fin_cases k <;> simp [lensG, hg] <;> exact Encl.zero
      · simp only [Hf, h0, ↓reduceIte]
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hc
        fin_cases k <;> fin_cases m <;> simp [lensH, diagC, ← hHm] <;> assumption
      · simp only [Hf, h0, ↓reduceIte]; exact diagC_symm _ _ _ _
    · have hg := lensGradIv_reg2 (α := α) (dl0 := d.v.lo) (dh0 := d.v.hi) (al := a.v.lo)
        (ah := a.v.hi) (bl := b.v.lo) (bh := b.v.hi) h2
      have hr0 : r ≠ 0 := by omega
      refine ⟨fun k => ?_, fun k m => ?_, fun k m => ?_⟩
      · simp only [G, h2, ↓reduceIte]
        fin_cases k
        · simp [lensG, hg]; exact Encl.zero
        · simp [lensG, hg]
          exact (Lens.encl_twoPi.mul (Encl.mkChk fun _ _ _ => ⟨ma.1, ma.2⟩)).congr (by ring)
        · simp [lensG, hg]; exact Encl.zero
      · simp only [Hf, h2, ↓reduceIte]
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hc
        fin_cases k <;> fin_cases m <;> simp [lensH, diagC, ← hHm] <;> assumption
      · simp only [Hf, h2, ↓reduceIte]; exact diagC_symm _ _ _ _
    · have hg := lensGradIv_reg3 (α := α) (dl0 := d.v.lo) (dh0 := d.v.hi) (al := a.v.lo)
        (ah := a.v.hi) (bl := b.v.lo) (bh := b.v.hi) h3
      have hr0 : r ≠ 0 := by omega
      have hr2 : r ≠ 2 := by omega
      refine ⟨fun k => ?_, fun k m => ?_, fun k m => ?_⟩
      · simp only [G, h3, ↓reduceIte]
        fin_cases k
        · simp [lensG, hg]; exact Encl.zero
        · simp [lensG, hg]; exact Encl.zero
        · simp [lensG, hg]
          exact (Lens.encl_twoPi.mul (Encl.mkChk fun _ _ _ => ⟨mb.1, mb.2⟩)).congr (by ring)
      · simp only [Hf, h3, ↓reduceIte]
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hc
        fin_cases k <;> fin_cases m <;> simp [lensH, diagC, ← hHm] <;> assumption
      · simp only [Hf, h3, ↓reduceIte]; exact diagC_symm _ _ _ _
    · have hr0 : r ≠ 0 := by omega
      have hr2 : r ≠ 2 := by omega
      have hr3 : r ≠ 3 := by omega
      obtain ⟨g0, g1, g2⟩ := Lens.lensGradIv_sound fa fa' fb fb' fd' (fun _ => md.1) md.2 ma mb
        pa pb pd
      have e0 : gradL x 0 = -2 * x 1 * √(1 - lensCos (x 1) (x 2) (x 0) ^ 2) := by
        simp only [gradL, Matrix.cons_val_zero]
        rw [one_sub_lensCos_sq pa pd, Real.sqrt_div' _ (sq_nonneg _),
          Real.sqrt_sq (by positivity)]
        field_simp
      have e1 : gradL x 1 = 2 * x 1 * Real.arccos (lensCos (x 1) (x 2) (x 0)) := by
        simp [gradL, lensAng]
      have e2 : gradL x 2 = 2 * x 2 * Real.arccos (lensCos (x 2) (x 1) (x 0)) := by
        simp [gradL, lensAng]
      refine ⟨fun k => ?_, fun k m => ?_, fun k m => ?_⟩
      · simp only [G, hr0, hr2, hr3, ↓reduceIte]
        fin_cases k
        · exact g0.congr e0.symm
        · exact g1.congr e1.symm
        · exact g2.congr e2.symm
      · simp only [Hf, hr0, hr2, hr3, ↓reduceIte]
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := he
        fin_cases k <;> fin_cases m <;> simp [lensH, hessL, ← hHm] <;> assumption
      · simp only [Hf, hr0, hr2, hr3, ↓reduceIte]
        fin_cases k <;> fin_cases m <;> rfl
  · -- the chain rule along a curve in the box
    have hcτ := hc.self_of_nhds
    have hv1 : ∀ k, HasDerivAt (fun r => c r k) (v τ k) τ := fun k => hv.self_of_nhds k
    rcases reg (c τ) hcτ with ⟨h0, -, -⟩ | ⟨h2, -, -⟩ | ⟨h3, -, -⟩ | ⟨h1, hx1, -⟩
    · -- area 0 on the box
      have ev : (fun r => lensΦ (c r)) =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [hc] with s hs
        rcases reg (c s) hs with ⟨-, e, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact e
        all_goals omega
      have e1 : ∀ x w : Fin 3 → ℝ, ∑ k, G x k * w k = 0 := fun x w => by simp only [Gsum, h0, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · filter_upwards [ev.eventually_nhds] with s hs
        rw [e1]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hs
      · have : (fun r => ∑ k, G (c r) k * v r k) = fun _ => 0 := funext fun r => e1 _ _
        rw [this, e1]
        simp only [Hf, h0, ↓reduceIte, diagC_quad]
        simpa using hasDerivAt_const τ (0 : ℝ)
    · have hr0 : r ≠ 0 := by omega
      have ev : (fun r => lensΦ (c r)) =ᶠ[𝓝 τ] fun r => Real.pi * c r 1 ^ 2 := by
        filter_upwards [hc] with s hs
        rcases reg (c s) hs with ⟨h, -⟩ | ⟨-, e, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · omega
        · exact e
        all_goals omega
      have e1 : ∀ x w : Fin 3 → ℝ, ∑ k, G x k * w k = 2 * Real.pi * x 1 * w 1 := fun x w => by
        simp only [Gsum, hr0, eq_true h2, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · filter_upwards [ev.eventually_nhds, hv] with s hs hvs
        rw [e1]
        have := ((hvs 1).pow 2).const_mul Real.pi
        refine (this.congr_deriv ?_).congr_of_eventuallyEq hs
        simp; ring
      · have : (fun r => ∑ k, G (c r) k * v r k) = fun r => 2 * Real.pi * c r 1 * v r 1 :=
          funext fun r => e1 _ _
        rw [this, e1]
        simp only [Hf, hr0, eq_true h2, ↓reduceIte, diagC_quad]
        have := ((hv1 1).const_mul (2 * Real.pi)).mul (hw 1)
        convert this using 1; ring
    · have hr0 : r ≠ 0 := by omega
      have hr2 : r ≠ 2 := by omega
      have ev : (fun r => lensΦ (c r)) =ᶠ[𝓝 τ] fun r => Real.pi * c r 2 ^ 2 := by
        filter_upwards [hc] with s hs
        rcases reg (c s) hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e, -⟩ | ⟨h, -⟩
        · omega
        · omega
        · exact e
        · omega
      have e1 : ∀ x w : Fin 3 → ℝ, ∑ k, G x k * w k = 2 * Real.pi * x 2 * w 2 := fun x w => by
        simp only [Gsum, hr0, hr2, eq_true h3, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · filter_upwards [ev.eventually_nhds, hv] with s hs hvs
        rw [e1]
        have := ((hvs 2).pow 2).const_mul Real.pi
        refine (this.congr_deriv ?_).congr_of_eventuallyEq hs
        simp; ring
      · have : (fun r => ∑ k, G (c r) k * v r k) = fun r => 2 * Real.pi * c r 2 * v r 2 :=
          funext fun r => e1 _ _
        rw [this, e1]
        simp only [Hf, hr0, hr2, eq_true h3, ↓reduceIte, diagC_quad]
        have := ((hv1 2).const_mul (2 * Real.pi)).mul (hw 2)
        convert this using 1; ring
    · have hr0 : r ≠ 0 := by omega
      have hr2 : r ≠ 2 := by omega
      have hr3 : r ≠ 3 := by omega
      have e1 : ∀ x w : Fin 3 → ℝ, ∑ k, G x k * w k = ∑ k, gradL x k * w k := fun x w => by
        simp only [Gsum, hr0, hr2, hr3, ↓reduceIte]
      obtain ⟨t1, t2⟩ := hasDerivAt_lens_comp_two (s := fun r => c r 1) (t := fun r => c r 2)
        (ρ := fun r => c r 0) (s1 := fun r => v r 1) (t1 := fun r => v r 2) (ρ1 := fun r => v r 0)
        (hv.mono fun s hs => hs 1) (hv.mono fun s hs => hs 2) (hv.mono fun s hs => hs 0)
        (hw 1) (hw 2) (hw 0) hx1
      refine ⟨?_, ?_⟩
      · filter_upwards [t1] with s hs
        rw [e1, ← lensD1_eq]
        exact hs
      · have : (fun r => ∑ k, G (c r) k * v r k) =
            fun r => lensD1 (c r 1) (c r 2) (c r 0) (v r 1) (v r 2) (v r 0) :=
          funext fun r => by rw [e1, lensD1_eq]
        rw [this, e1]
        simp only [Hf, hr0, hr2, hr3, ↓reduceIte]
        refine t2.congr_deriv ?_
        rw [lensHq_eq' (c τ) (v τ), lensD1_eq (c τ) w]
        ring

/-! ## The lens jet -/

/-- **Second-order semantics of the lens jet**, for a distance `D ≥ 0`. -/
theorem lensJet_derH (order : Nat) {d a b : Jet α} {D A Bf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (vd : JVal d D lo hi) (va : JVal a A lo hi) (vb : JVal b Bf lo hi)
    (hd : JDerH d D lo hi) (ha : JDerH a A lo hi) (hb : JDerH b Bf lo hi) :
    JDerH (lensJet order d a b).1 (fun q => lens (A q) (Bf q) (D q)) lo hi := by
  have vX : ∀ k, JVal (lensX d a b k) (lensF D A Bf k) lo hi := by
    intro k; fin_cases k
    · exact vd
    · exact va
    · exact vb
  have hX : ∀ k, JDerH (lensX d a b k) (lensF D A Bf k) lo hi := by
    intro k; fin_cases k
    · exact hd
    · exact ha
    · exact hb
  show JDerH _ (fun q => lensΦ fun k => lensF D A Bf k q) lo hi
  unfold lensJet
  dsimp only
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by omega))
  simp only [h1, ↓reduceIte]
  by_cases h2 : lensPos d a b = true
  · have h2' : (!lensPos d a b) = false := by simp [h2]
    simp only [h2', Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : order < 2
    · simp only [h3, ↓reduceIte]
      exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ h3)
    · simp only [h3, ↓reduceIte]
      split
      · exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by omega))
      · rename_i hsm
        exact jCompose_derH _ _ vX hX (lens_outerFun h2 (by simpa using hsm)).d2
  · have h2' : (!lensPos d a b) = true := by simpa using h2
    simp only [h2', ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by norm_num))

end MainCell

end

end Gap2

end TSPConstantL2
