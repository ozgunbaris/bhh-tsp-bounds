/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriArrSound

/-!
# G12 (iii): the derivative of the three-disc area on a certified box

* `tri3_rotR1`, `tri3_rotRQ`: the three-disc area is invariant under the quarter turn
  `(x, y) ↦ (-y, x)` of the centres (measure preservation of `(x, y) ↦ (y, -x)`);
* `hasDerivAt_dirArg`: the direction from a fixed point of a differentiable point, where it lies
  off the cut, is differentiable;
* `hasDerivAt_crossOf`: the crossing point of a crossing pair is differentiable along a
  differentiable curve on which the pair keeps crossing;
* **`hasDerivAt_tri3_of_cert`**: along a differentiable curve of configurations that stays in a box
  with `arrCert B = some D`, the area `|D₀ ∩ D₁ ∩ D₂|` has the derivative of
  `hasDerivAt_tri3_of_arrangement`, written for the configuration turned by `D.q` quarter turns,
  with the fixed point `z = (D.zx, D.zy)` and the breakpoints `brkFun`.
-/

open Set Filter Topology MeasureTheory

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt euclidDist)
open TSPCheckL2.Gap2.Tri (V9 ArrData arrCert arrCertQ rotQ crPair crSign)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Quarter turns -/

/-- `(x, y) ↦ (-y, x)`. -/
def qturn (p : Pt) : Pt := (-p.2, p.1)

/-- `(x, y) ↦ (y, -x)`, the inverse quarter turn. -/
def qturnInv (p : Pt) : Pt := (p.2, -p.1)

theorem measurePreserving_qturnInv : MeasurePreserving qturnInv volume volume := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have := h2.comp h1
  convert this using 1
  funext p
  rfl

theorem cdisk_qturn (p : Pt) (r : ℝ) : cdisk (qturn p) r = qturnInv ⁻¹' cdisk p r := by
  ext q
  simp only [cdisk, mem_ofPred_eq, mem_preimage, euclidDist, BHHBounds.sqDist, qturn, qturnInv]
  constructor <;> intro h <;> convert h using 2 <;> ring

theorem tri3_qturn (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    tri3 (qturn p1) (qturn p2) (qturn p3) r1 r2 r3 = tri3 p1 p2 p3 r1 r2 r3 := by
  unfold tri3 area
  rw [cdisk_qturn, cdisk_qturn, cdisk_qturn, ← preimage_inter, ← preimage_inter]
  rw [measurePreserving_qturnInv.measure_preimage
    (((measurableSet_cdisk' p1 r1).inter (measurableSet_cdisk' p2 r2)).inter
      (measurableSet_cdisk' p3 r3)).nullMeasurableSet]

theorem csOf_rotR1 (x : V9 ℝ) (i : Fin 3) : csOf (rotR1 x) i = qturn (csOf x i) := by
  fin_cases i <;> rfl

theorem rr_rotR1 (x : V9 ℝ) (i : Fin 3) : (rotR1 x).rr i = x.rr i := by
  fin_cases i <;> rfl

/-- The area of a configuration: `|D₀ ∩ D₁ ∩ D₂|`. -/
def triArea (x : V9 ℝ) : ℝ :=
  tri3 (csOf x 0) (csOf x 1) (csOf x 2) (x.rr 0) (x.rr 1) (x.rr 2)

theorem triArea_rotRQ (x : V9 ℝ) : ∀ q, triArea (rotRQ q x) = triArea x
  | 0 => rfl
  | q + 1 => by
    show triArea (rotR1 (rotRQ q x)) = triArea x
    unfold triArea at *
    rw [csOf_rotR1, csOf_rotR1, csOf_rotR1, rr_rotR1, rr_rotR1, rr_rotR1, tri3_qturn]
    exact triArea_rotRQ x q

/-! ## Derivatives of the breakpoints -/

/-- The direction from `z` of a differentiable point, off the cut, is differentiable. -/
theorem differentiableAt_dirArg {P : ℝ → Pt} {z : Pt} {τ : ℝ}
    (h1 : DifferentiableAt ℝ (fun y => (P y).1) τ) (h2 : DifferentiableAt ℝ (fun y => (P y).2) τ)
    (hs : (⟨(P τ).1 - z.1, (P τ).2 - z.2⟩ : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (fun y => dirArg z (P y)) τ := by
  have a1 := ((h1.hasDerivAt).sub_const z.1).ofReal_comp
  have a2 := ((h2.hasDerivAt).sub_const z.2).ofReal_comp
  have hw := a1.add (a2.mul_const Complex.I)
  have heq : ((fun y => (((P y).1 - z.1 : ℝ) : ℂ)) + fun y => (((P y).2 - z.2 : ℝ) : ℂ) * Complex.I) =
      fun y => (⟨(P y).1 - z.1, (P y).2 - z.2⟩ : ℂ) := by
    funext y; apply Complex.ext <;> simp
  rw [heq] at hw
  have hl := hw.clog_real hs
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt τ hl
  have : (fun y => dirArg z (P y)) = (Complex.imCLM ∘ fun t => Complex.log ⟨(P t).1 - z.1, (P t).2 - z.2⟩) := by
    funext y; simp [dirArg, Complex.log_im]
  rw [this]
  exact him.differentiableAt

/-- The crossing point is differentiable along a curve on which the pair keeps crossing. -/
theorem differentiableAt_crossOf {f : ℝ → V9 ℝ} {τ : ℝ}
    (hd : ∀ i c, DifferentiableAt ℝ (fun y => (f y).ent i c) τ) (c : Fin 6)
    (hcr : ∀ᶠ y in 𝓝 τ, Cross (pdist (csOf (f y) (crPair c).1) (csOf (f y) (crPair c).2))
      ((f y).rr (crPair c).1) ((f y).rr (crPair c).2)) :
    DifferentiableAt ℝ (fun y => (crossOf (f y) c).1) τ ∧
      DifferentiableAt ℝ (fun y => (crossOf (f y) c).2) τ := by
  set a := (crPair c).1
  set b := (crPair c).2
  have hc0 := hcr.self_of_nhds
  -- the distance
  set S : ℝ → ℝ := fun y => ((f y).ent b 0 - (f y).ent a 0) ^ 2 + ((f y).ent b 1 - (f y).ent a 1) ^ 2
  have hS : DifferentiableAt ℝ S τ :=
    ((((hd b 0).sub (hd a 0)).pow 2).add (((hd b 1).sub (hd a 1)).pow 2))
  have hDpos : 0 < √(S τ) := hc0.1
  have hS0 : S τ ≠ 0 := by
    intro h0; rw [h0, Real.sqrt_zero] at hDpos; exact lt_irrefl 0 hDpos
  have hD : DifferentiableAt ℝ (fun y => √(S y)) τ := hS.sqrt hS0
  have hri := hd a 2
  have hrj := hd b 2
  -- `a`, `h` in closed form near `τ`
  have hA : DifferentiableAt ℝ (fun y => trA (√(S y)) ((f y).ent a 2) ((f y).ent b 2)) τ := by
    unfold trA
    exact (((hD.pow 2).add (hri.pow 2)).sub (hrj.pow 2)).div (hD.const_mul 2)
      (by positivity)
  have hQ : DifferentiableAt ℝ (fun y => trQ (√(S y)) ((f y).ent a 2) ((f y).ent b 2)) τ := by
    unfold trQ
    exact (((hD.pow 2).const_mul 4).mul (hri.pow 2)).sub
      ((((hD.pow 2).add (hri.pow 2)).sub (hrj.pow 2)).pow 2)
  have hQ0 : trQ (√(S τ)) ((f τ).ent a 2) ((f τ).ent b 2) ≠ 0 := by
    have := trK_pos hc0
    rw [trK_eq hc0] at this
    exact this.ne'
  have hH : DifferentiableAt ℝ (fun y => √(trQ (√(S y)) ((f y).ent a 2) ((f y).ent b 2)) /
      (2 * √(S y))) τ := (hQ.sqrt hQ0).div (hD.const_mul 2) (by positivity)
  have hHeq : (fun y => trH (pdist (csOf (f y) a) (csOf (f y) b)) ((f y).rr a) ((f y).rr b)) =ᶠ[𝓝 τ]
      fun y => √(trQ (√(S y)) ((f y).ent a 2) ((f y).ent b 2)) / (2 * √(S y)) :=
    hcr.mono fun y hy => trH_eq_sqrt hy
  have hux : DifferentiableAt ℝ (fun y => ((f y).ent b 0 - (f y).ent a 0) / √(S y)) τ :=
    ((hd b 0).sub (hd a 0)).div hD hDpos.ne'
  have huy : DifferentiableAt ℝ (fun y => ((f y).ent b 1 - (f y).ent a 1) / √(S y)) τ :=
    ((hd b 1).sub (hd a 1)).div hD hDpos.ne'
  have hH' : DifferentiableAt ℝ
      (fun y => trH (pdist (csOf (f y) a) (csOf (f y) b)) ((f y).rr a) ((f y).rr b)) τ :=
    hHeq.differentiableAt_iff.mpr hH
  constructor
  · exact (((hd a 0).add (hA.mul hux)).sub ((hH'.const_mul (sgnOf c)).mul huy))
  · exact (((hd a 1).add (hA.mul huy)).add ((hH'.const_mul (sgnOf c)).mul hux))

/-! ## The derivative on a certified box -/

theorem ent_rotR1_0 (x : V9 ℝ) (i : Fin 3) : (rotR1 x).ent i 0 = -x.ent i 1 := by
  fin_cases i <;> rfl
theorem ent_rotR1_1 (x : V9 ℝ) (i : Fin 3) : (rotR1 x).ent i 1 = x.ent i 0 := by
  fin_cases i <;> rfl
theorem ent_rotR1_2 (x : V9 ℝ) (i : Fin 3) : (rotR1 x).ent i 2 = x.ent i 2 := by
  fin_cases i <;> rfl

theorem hasDerivAt_rotRQ {cfg : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ}
    (hd : ∀ i c, HasDerivAt (fun y => (cfg y).ent i c) (v.ent i c) τ) :
    ∀ q i c, HasDerivAt (fun y => (rotRQ q (cfg y)).ent i c) ((rotRQ q v).ent i c) τ
  | 0 => hd
  | q + 1 => fun i c => by
    have ih := hasDerivAt_rotRQ hd q i
    show HasDerivAt (fun y => (rotR1 (rotRQ q (cfg y))).ent i c) ((rotR1 (rotRQ q v)).ent i c) τ
    fin_cases c
    · simp only [Fin.zero_eta, ent_rotR1_0]; exact (ih 1).neg
    · simp only [Fin.mk_one, ent_rotR1_1]; exact ih 0
    · simp only [Fin.reduceFinMk, ent_rotR1_2]; exact ih 2

/-- **The derivative of the three-disc area on a certified box.** Along a curve of
configurations that stays in the box near `τ`, with velocity `v` at `τ`, the area has the
derivative of `hasDerivAt_tri3_of_arrangement` for the configuration turned by `D.q` quarter
turns (`X`, velocity `V`), the fixed point `z = (D.zx, D.zy)` (velocity `0`), the `D.brk.length + 1`
pieces with the breakpoints `brkFun X z D.brk` and the discs `D.idx`. -/
theorem hasDerivAt_tri3_of_cert {B : V9 (Ival α)} {D : ArrData α} (hD : arrCert B = some D)
    {cfg : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ} (hbox : ∀ᶠ y in 𝓝 τ, InBox B (cfg y))
    (hd : ∀ i c, HasDerivAt (fun y => (cfg y).ent i c) (v.ent i c) τ) :
    HasDerivAt (fun y => triArea (cfg y))
      (∑ k ∈ Finset.range (D.brk.length + 1),
        (dsecG0 (val D.zx - (rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 0)
            (val D.zy - (rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 1)
            ((rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 2)
            (brkFun (rotRQ D.q (cfg τ)) (val D.zx, val D.zy) D.brk (k + 1))
            (0 - (rotRQ D.q v).ent (D.idx.getD k 0) 0) (0 - (rotRQ D.q v).ent (D.idx.getD k 0) 1)
            ((rotRQ D.q v).ent (D.idx.getD k 0) 2) -
          dsecG0 (val D.zx - (rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 0)
            (val D.zy - (rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 1)
            ((rotRQ D.q (cfg τ)).ent (D.idx.getD k 0) 2)
            (brkFun (rotRQ D.q (cfg τ)) (val D.zx, val D.zy) D.brk k)
            (0 - (rotRQ D.q v).ent (D.idx.getD k 0) 0) (0 - (rotRQ D.q v).ent (D.idx.getD k 0) 1)
            ((rotRQ D.q v).ent (D.idx.getD k 0) 2))) τ := by
  set q := D.q with hq
  set z : Pt := (val D.zx, val D.zy) with hz
  have hT : (fun y => triArea (cfg y)) = fun y => triArea (rotRQ q (cfg y)) :=
    funext fun y => (triArea_rotRQ _ q).symm
  rw [hT]
  have hdq := hasDerivAt_rotRQ hd q
  have hdiff : ∀ i c, DifferentiableAt ℝ (fun y => (rotRQ q (cfg y)).ent i c) τ :=
    fun i c => (hdq i c).differentiableAt
  have harr : ∀ᶠ y in 𝓝 τ, Arrangement (csOf (rotRQ q (cfg y))) (fun i => (rotRQ q (cfg y)).rr i)
      z (D.brk.length + 1) (fun j => brkFun (rotRQ q (cfg y)) z D.brk j)
      (fun k => D.idx.getD k 0) :=
    hbox.mono fun y hy => arrCert_sound hD hy
  have hfacts := hbox.mono fun y hy => arrCert_facts hD hy
  have hτ := hbox.self_of_nhds
  -- the breakpoints are differentiable
  have hΦ : ∀ j ≤ D.brk.length + 1,
      DifferentiableAt ℝ (fun y => brkFun (rotRQ q (cfg y)) z D.brk j) τ := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp only [brkFun, if_true]; exact differentiableAt_const _
    by_cases h1 : j ≤ D.brk.length
    · have e : (fun y => brkFun (rotRQ q (cfg y)) z D.brk j) =
          fun y => dirArg z (crossOf (rotRQ q (cfg y)) (D.brk.getD (j - 1) 0)) := by
        funext y; unfold brkFun; rw [if_neg h0, if_pos h1]
      rw [e]
      set c := D.brk.getD (j - 1) 0 with hc
      have hcm : c ∈ D.brk := getD_mem (by omega)
      have hcr : ∀ᶠ y in 𝓝 τ, Cross (pdist (csOf (rotRQ q (cfg y)) (crPair c).1)
          (csOf (rotRQ q (cfg y)) (crPair c).2)) ((rotRQ q (cfg y)).rr (crPair c).1)
          ((rotRQ q (cfg y)).rr (crPair c).2) :=
        hfacts.mono fun y hy => hy.1 _ _ (crPair_lt c)
      obtain ⟨d1, d2⟩ := differentiableAt_crossOf hdiff c hcr
      refine differentiableAt_dirArg d1 d2 ?_
      rw [Complex.mem_slitPlane_iff_arg]
      obtain ⟨-, hlt⟩ := (arrCert_facts hD hτ).2 c hcm
      refine ⟨hlt.ne, fun h0' => ?_⟩
      -- the crossing point is on circle `a`, while `z` is strictly inside disc `a`
      have hs2 : sgnOf c ^ 2 = 1 := by
        rcases sgnOf_cases c with e | e <;> rw [e] <;> norm_num
      have hon := (crossPt_on_circles ((arrCert_facts hD hτ).1 _ _ (crPair_lt c)) hs2).1
      have hin := (arrCert_sound hD hτ).2.1 (crPair c).1
      have e1 : (crossOf (rotRQ q (cfg τ)) c).1 = z.1 := by
        have := congrArg Complex.re h0'; simp at this; linarith
      have e2 : (crossOf (rotRQ q (cfg τ)) c).2 = z.2 := by
        have := congrArg Complex.im h0'; simp at this; linarith
      unfold crossOf at e1 e2
      rw [e1, e2] at hon
      have : (z.1 - (csOf (rotRQ q (cfg τ)) (crPair c).1).1) ^ 2 +
          (z.2 - (csOf (rotRQ q (cfg τ)) (crPair c).1).2) ^ 2 =
          (rotRQ q (cfg τ)).rr (crPair c).1 ^ 2 := by
        rw [← hon]
      simp only at hin
      linarith
    · have e : (fun y => brkFun (rotRQ q (cfg y)) z D.brk j) = fun _ => Real.pi := by
        funext y; unfold brkFun; rw [if_neg h0, if_neg h1]
      rw [e]; exact differentiableAt_const _
  have key := hasDerivAt_tri3_of_arrangement (cs := fun y => csOf (rotRQ q (cfg y)))
    (rs := fun y i => (rotRQ q (cfg y)).rr i) (z := fun _ => z) (n := D.brk.length + 1)
    (Φ := fun j y => brkFun (rotRQ q (cfg y)) z D.brk j) (idx := fun k => D.idx.getD k 0)
    (z1' := 0) (z2' := 0) (c1' := fun i => (rotRQ q v).ent i 0)
    (c2' := fun i => (rotRQ q v).ent i 1) (r' := fun i => (rotRQ q v).ent i 2)
    (Φ' := fun j => deriv (fun y => brkFun (rotRQ q (cfg y)) z D.brk j) τ) (Nat.succ_pos _) harr
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) (fun i => hdq i 0) (fun i => hdq i 1)
    (fun i => hdq i 2) (fun j hj => (hΦ j hj).hasDerivAt)
  exact key

/-! ## The arc form of the derivative -/

/-- `dsecG0` in arc form: with `ρ = radR w r φ` (so `z + ρ (cos φ, sin φ)` is the exit point and
`w + ρ (cos φ, sin φ)` the exit point seen from the centre), the angle term is `r r' θ` with
`θ = φ - arcsin (rayS w φ / r)`, the velocity terms are a cross product with the exit point, and the
rest `(w₁' w₂ - w₂' w₁) / 2` does not depend on `φ`. -/
theorem dsecG0_eq (w1 w2 r φ w1' w2' r' : ℝ) :
    dsecG0 w1 w2 r φ w1' w2' r' =
      r * r' * (φ - Real.arcsin (rayS (w1, w2) φ / r)) -
        w1' * (w2 + radR (w1, w2) r φ * Real.sin φ) + w2' * (w1 + radR (w1, w2) r φ * Real.cos φ) +
        (w1' * w2 - w2' * w1) / 2 := by
  unfold dsecG0 radR rayP rayS
  dsimp only
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (-(w1' * w2 - w2' * w1) / 2) * h

/-- The difference of `dsecG0` between two directions, for one disc: the angle difference times
`r r'` and a cross product of the velocity with the chord between the two exit points. -/
theorem dsecG0_sub_eq (w1 w2 r φa φb w1' w2' r' : ℝ) :
    dsecG0 w1 w2 r φb w1' w2' r' - dsecG0 w1 w2 r φa w1' w2' r' =
      r * r' * ((φb - Real.arcsin (rayS (w1, w2) φb / r)) -
          (φa - Real.arcsin (rayS (w1, w2) φa / r))) -
        w1' * (radR (w1, w2) r φb * Real.sin φb - radR (w1, w2) r φa * Real.sin φa) +
        w2' * (radR (w1, w2) r φb * Real.cos φb - radR (w1, w2) r φa * Real.cos φa) := by
  rw [dsecG0_eq, dsecG0_eq]
  ring

/-- The exit point seen from the centre has polar angle `θ = φ - arcsin (rayS w φ / r)` and
length `r`. -/
theorem exit_polar {w : Pt} {r φ : ℝ} (hr : 0 < r) (hS : |rayS w φ| ≤ r) :
    w.1 + radR w r φ * Real.cos φ = r * Real.cos (φ - Real.arcsin (rayS w φ / r)) ∧
      w.2 + radR w r φ * Real.sin φ = r * Real.sin (φ - Real.arcsin (rayS w φ / r)) := by
  have hq : |rayS w φ / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hS
  have hr0 : r ≠ 0 := hr.ne'
  have hc : Real.cos (Real.arcsin (rayS w φ / r)) = √(r ^ 2 - rayS w φ ^ 2) / r := by
    have e : 1 - (rayS w φ / r) ^ 2 = (r ^ 2 - rayS w φ ^ 2) / r ^ 2 := by field_simp
    rw [Real.cos_arcsin, e, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  have hs : Real.sin (Real.arcsin (rayS w φ / r)) = rayS w φ / r :=
    Real.sin_arcsin (abs_le.mp hq).1 (abs_le.mp hq).2
  have h := Real.sin_sq_add_cos_sq φ
  rw [Real.cos_sub, Real.sin_sub, hc, hs]
  constructor
  · have e : r * (Real.cos φ * (√(r ^ 2 - rayS w φ ^ 2) / r) + Real.sin φ * (rayS w φ / r)) =
        Real.cos φ * √(r ^ 2 - rayS w φ ^ 2) + Real.sin φ * rayS w φ := by field_simp
    rw [e]; unfold radR rayP rayS
    linear_combination (-w.1) * h
  · have e : r * (Real.sin φ * (√(r ^ 2 - rayS w φ ^ 2) / r) - Real.cos φ * (rayS w φ / r)) =
        Real.sin φ * √(r ^ 2 - rayS w φ ^ 2) - Real.cos φ * rayS w φ := by field_simp
    rw [e]; unfold radR rayP rayS
    linear_combination (-w.2) * h

end T3

end Gap2

end

end TSPConstantL2
