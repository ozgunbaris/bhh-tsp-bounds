/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Limit.Gap2

/-!
# Definitions of stage S1 of the gap term (labels G6 to G10)

Objects of Section 3.2 of `paper/proof_note_lower_06690_v2.md` (DESIGN Section 2) that
`Limit/Gap2.lean` does not define, for a fixed configuration `(p₂, p₃)` and level `t`, with
`r₃ = |p₃|`, `r₂ = |p₂|`, `O = B(o, r₃)` (closed) and `D₁ = {|q| < r₂}` (the law of `p₁`):

* `gdisk κ c t r₃ p = B(p, (|p| - c - t)/κ - r₃)`: the disc `B_i` of `p = p_i` and the far disc `X`
  of a far point `p = x` (the radius is `wR` of `Limit/Gap2.lean` in both cases);
* `regR κ p = {x : |x - p| ≤ (|x| - |p|)/κ}`: the propagation region `R_i` of `p = p_i`;
* `bit B p = 1{p ∈ B}` as a count (`known [p] B`); `patSet`, `patInd`: the pattern sets
  `{a → p ∈ B₂, b → p ∈ B₃}` (`D₁`, `B₂`, `B₃`, `B₂ ∩ B₃` for `ab = 00, 10, 01, 11`);
* `Qf k A = P(Poisson(A) + k ≤ 2)` (`Q(k, A)`), `dQf k A = Qf k A - Qf (k+1) A`,
  `Sf k A = P(Poisson(A) + k ≥ 3)`;
* `mob J n₂ n₃ a b`: the Möbius coefficients of `J` on `{0,1}²` (`v_ab` and `Δ_X`);
* `Jg κ c t p₂ p₃ n₂ n₃ = P(#(B₂ \ O) + n₂ ≥ 3, #(B₃ \ O) + n₃ ≥ 3)`, the two-set Poisson
  probability of `E₂E₃` with known counts `n₂, n₃` (`J(e, i) = Jg (k₂' + e₂ + i₂) (k₃' + e₃ + i₃)`);
* `k2c = k₂' = #({o, p₃} ∩ B₂)`, `k3c = k₃' = #({o, p₂} ∩ B₃)`;
* `vab … i₂ i₃ a b = v_ab(i)`, `Dlt … a b = v_ab(00) = Δ_X`, `Ev … a b = Ē v_ab`,
  `Gmain = Ē J(00, ·) = G`;
* far point `x`: `Ax = |X \ O|`, `k0x = #({o, p₂, p₃} ∩ X)`, `fcx = |D₁ ∩ X|/(π r₂²)`;
  `cls … a b` (class `ab`: `|x| > r₃`, `x ∉ R₂ ∪ R₃`, `a → x ∈ B₂`, `b → x ∈ B₃`), `IQ … a b`,
  `Kc … a b` (`IQ_ab`, `K_ab`);
* `PE1 … p₁ = P(E₁ | F)` in closed form and `Psi … a b = Ψ_X`.

`ray v ρ = ρ v` is a point on the ray of the direction `v`.

These definitions do not use `cellVal`; `pE23`, `pE123`, `pBad23`, `farTerm`, `p1Avg`, `atomProb`,
`known`, `wR`, `nrm` are those of `Limit/Gap2.lean`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Discs, regions, rays -/

/-- `B(p, (|p| - c - t)/κ - r₃)`: the disc `B_i` of `p = p_i` and the far disc `X` of `p = x`. -/
def gdisk (κ c t r3 : ℝ) (p : Pt) : Set Pt := cdisk p (wR κ c t (nrm p) r3)

/-- The propagation region `R = {x : |x - p| ≤ (|x| - |p|)/κ}` of `p` (`R_i` for `p = p_i`). -/
def regR (κ : ℝ) (p : Pt) : Set Pt := {x | euclidDist x p ≤ (nrm x - nrm p) / κ}

/-- `1{p ∈ B}` as a count. -/
def bit (B : Set Pt) (p : Pt) : ℕ := known [p] B

/-- The pattern set `{a → p ∈ B₂} ∩ {b → p ∈ B₃}`: the whole plane, `B₂`, `B₃` or `B₂ ∩ B₃`. -/
def patSet (B2 B3 : Set Pt) (a b : Bool) : Set Pt :=
  (if a then B2 else univ) ∩ (if b then B3 else univ)

/-- The indicator of `patSet`. -/
def patInd (B2 B3 : Set Pt) (a b : Bool) : Pt → ℝ := (patSet B2 B3 a b).indicator 1

/-- The point `ρ v` of the ray of direction `v`. -/
def ray (v : Pt) (ρ : ℝ) : Pt := (ρ * v.1, ρ * v.2)

/-- The half-angle `arccos ((ρ² + r² - R²)/(2ρr))` of the arc of the circle `|x| = ρ` inside a disc
of radius `R` whose centre has norm `r`. -/
def halfAng (ρ r R : ℝ) : ℝ := Real.arccos ((ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r))

/-! ## Poisson probabilities -/

/-- `Q(k, A) = P(Poisson(A) + k ≤ 2)` (`0` for `k ≥ 3`). -/
def Qf (k : ℕ) (A : ℝ) : ℝ :=
  (ProbabilityTheory.poissonMeasure A.toNNReal {n | n + k ≤ 2}).toReal

/-- `dQ_k(A) = Q(k, A) - Q(k + 1, A)`. -/
def dQf (k : ℕ) (A : ℝ) : ℝ := Qf k A - Qf (k + 1) A

/-- `P(Poisson(A) + k ≥ 3)`. -/
def Sf (k : ℕ) (A : ℝ) : ℝ :=
  (ProbabilityTheory.poissonMeasure A.toNNReal {n | 3 ≤ n + k}).toReal

/-- The Möbius coefficients of `J` at `(n₂, n₃)` on `{0,1}²`:
`J(n₂ + e₂, n₃ + e₃) = ∑_{ab ≤ e} mob J n₂ n₃ a b` (`eq_sum_mob`). -/
def mob (J : ℕ → ℕ → ℝ) (n2 n3 : ℕ) : Bool → Bool → ℝ
  | false, false => J n2 n3
  | true, false => J (n2 + 1) n3 - J n2 n3
  | false, true => J n2 (n3 + 1) - J n2 n3
  | true, true => J (n2 + 1) (n3 + 1) - J (n2 + 1) n3 - J n2 (n3 + 1) + J n2 n3

/-! ## Objects of a configuration `(p₂, p₃)` at the level `t` -/

/-- The closed disc `O = B(o, r₃)`. -/
def Od (p3 : Pt) : Set Pt := cdisk (0, 0) (nrm p3)

/-- The open disc `D₁ = {|q| < r₂}` of the law of `p₁`. -/
def D1d (p2 : Pt) : Set Pt := {q | nrm q < nrm p2}

/-- The far region `{|x| > r₃}`. -/
def farSet (p3 : Pt) : Set Pt := {x | nrm p3 < nrm x}

/-- `J(n₂, n₃) = P(#(B₂ \ O) + n₂ ≥ 3, #(B₃ \ O) + n₃ ≥ 3)` for independent Poisson counts of the
atoms of `(B₂, B₃)` outside `O`. -/
def Jg (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) : ℝ :=
  atomProb ![gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
    fun N => 3 ≤ N 0 + n2 ∧ 3 ≤ N 1 + n3

/-- `k₂' = #({o, p₃} ∩ B₂)`. -/
def k2c (κ c t : ℝ) (p2 p3 : Pt) : ℕ := known [(0, 0), p3] (gdisk κ c t (nrm p3) p2)

/-- `k₃' = #({o, p₂} ∩ B₃)`. -/
def k3c (κ c t : ℝ) (p2 p3 : Pt) : ℕ := known [(0, 0), p2] (gdisk κ c t (nrm p3) p3)

/-- `v_ab(i)` for the pattern `i = (i₂, i₃)` of `p₁`. -/
def vab (κ c t : ℝ) (p2 p3 : Pt) (i2 i3 : ℕ) (a b : Bool) : ℝ :=
  mob (Jg κ c t p2 p3) (k2c κ c t p2 p3 + i2) (k3c κ c t p2 p3 + i3) a b

/-- `v_ab(00)`, which is `Δ_X` (`X = B(o, r₂), B₂, B₃, B₂ ∩ B₃` for `ab = 00, 10, 01, 11`). -/
def Dlt (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : ℝ := vab κ c t p2 p3 0 0 a b

/-- `Ē v_ab`: the mean of `v_ab(i(p₁))` over `p₁` uniform on `D₁`. -/
def Ev (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : ℝ :=
  p1Avg (nrm p2) fun p1 =>
    vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b

/-- `G = Ē J(00, ·) = P(E₂E₃ | p₂, p₃)`, the main-term integrand. -/
def Gmain (κ c t : ℝ) (p2 p3 : Pt) : ℝ :=
  p1Avg (nrm p2) fun p1 =>
    Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
      (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1)

/-- `A_x = |X \ O|`. -/
def Ax (κ c t : ℝ) (p3 x : Pt) : ℝ := area (gdisk κ c t (nrm p3) x \ Od p3)

/-- `k₀ = #({o, p₂, p₃} ∩ X)`. -/
def k0x (κ c t : ℝ) (p2 p3 x : Pt) : ℕ := known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) x)

/-- `fc = |D₁ ∩ X|/(π r₂²) = P(p₁ ∈ X)`. -/
def fcx (κ c t : ℝ) (p2 p3 x : Pt) : ℝ :=
  (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2 ∩ gdisk κ c t (nrm p3) x)

/-- Class `ab` of far points: `|x| > r₃`, `x ∉ R₂ ∪ R₃`, `x ∈ B₂` if `a`, `x ∈ B₃` if `b`. -/
def cls (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : Set Pt :=
  {x | nrm p3 < nrm x ∧ x ∉ regR κ p2 ∧ x ∉ regR κ p3 ∧
    (a = true → x ∈ gdisk κ c t (nrm p3) p2) ∧ (b = true → x ∈ gdisk κ c t (nrm p3) p3)}

/-- `IQ_ab = ∫_{class ab} Q(k₀, A_x) dx`. -/
def IQ (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : ℝ :=
  ∫ x in cls κ c t p2 p3 a b, Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)

/-- `K_ab = ∫_{class ab} fc dQ_{k₀}(A_x) dx`. -/
def Kc (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : ℝ :=
  ∫ x in cls κ c t p2 p3 a b, fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)

/-- `P(E₁ | F) = P(Poisson(A₁) + k₁ ≥ 3)` with `A₁ = |B₁ \ O|`, `k₁ = #({o, p₂, p₃} ∩ B₁)`. -/
def PE1 (κ c t : ℝ) (p1 p2 p3 : Pt) : ℝ :=
  Sf (known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) p1)) (Ax κ c t p3 p1)

/-- `Ψ_X = (π r₂²)⁻¹ ∫_{D₁} P(E₁ | F) 1{p₁ ∈ X} dp₁` for the pattern set `X` of `ab`. -/
def Psi (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : ℝ :=
  p1Avg (nrm p2) fun p1 =>
    PE1 κ c t p1 p2 p3 * patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b p1

end Gap2

end

end TSPConstantL2
