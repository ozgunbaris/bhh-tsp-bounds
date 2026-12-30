/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriRadial

/-!
# G12, three discs: first derivative of the arc sum

* `hasDerivAt_secG_comp`: the derivative of `secG (w₁, w₂) r φ` along a curve of all four arguments,
  `dsecG = dsecG0 + φ' R²/2` with `dsecG0 = (P_w' S + P S_w')/2 + r r' (φ - arcsin(S/r)) - S_w' Q`
  (`P = rayP`, `S = rayS`, `Q = √(r² - S²)`, `P_w' = w₁' cos φ + w₂' sin φ`,
  `S_w' = w₁' sin φ - w₂' cos φ`).
* `hasDerivAt_arcSum`: the derivative of `Σₖ (secG_k(φₖ₊₁) - secG_k(φₖ))` along a curve.
* `sum_range_sub_of_match`, `hasDerivAt_arcSum_of_match`: when consecutive arcs have the same exit
  distance at the shared breakpoint and the end breakpoints are fixed, the `φ'` terms cancel and
  the derivative is `Σₖ (dsecG0_k(φₖ₊₁) - dsecG0_k(φₖ))`.
* `hasDerivAt_tri3_of_arrangement`: the three-disc area has this derivative at `τ` when, for all `y`
  near `τ`, `tri3_eq_sum_secG` applies with the same arc order.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The part of the derivative of `secG` that does not involve `φ'`. -/
def dsecG0 (w1 w2 r φ w1' w2' r' : ℝ) : ℝ :=
  ((w1' * Real.cos φ + w2' * Real.sin φ) * rayS (w1, w2) φ +
      rayP (w1, w2) φ * (w1' * Real.sin φ - w2' * Real.cos φ)) / 2 +
    r * r' * (φ - Real.arcsin (rayS (w1, w2) φ / r)) -
    (w1' * Real.sin φ - w2' * Real.cos φ) * √(r ^ 2 - rayS (w1, w2) φ ^ 2)

/-- The derivative of `secG` along a curve. -/
def dsecG (w1 w2 r φ w1' w2' r' φ' : ℝ) : ℝ :=
  dsecG0 w1 w2 r φ w1' w2' r' + φ' * (radR (w1, w2) r φ ^ 2 / 2)

theorem hasDerivAt_rayP_comp {w1 w2 φ : ℝ → ℝ} {w1' w2' φ' τ : ℝ} (hw1 : HasDerivAt w1 w1' τ)
    (hw2 : HasDerivAt w2 w2' τ) (hφ : HasDerivAt φ φ' τ) :
    HasDerivAt (fun y => rayP (w1 y, w2 y) (φ y))
      (w1' * Real.cos (φ τ) + w2' * Real.sin (φ τ) - φ' * rayS (w1 τ, w2 τ) (φ τ)) τ := by
  have h : HasDerivAt (fun y => w1 y * Real.cos (φ y) + w2 y * Real.sin (φ y)) _ τ :=
    (hw1.mul hφ.cos).add (hw2.mul hφ.sin)
  unfold rayP rayS
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_rayS_comp {w1 w2 φ : ℝ → ℝ} {w1' w2' φ' τ : ℝ} (hw1 : HasDerivAt w1 w1' τ)
    (hw2 : HasDerivAt w2 w2' τ) (hφ : HasDerivAt φ φ' τ) :
    HasDerivAt (fun y => rayS (w1 y, w2 y) (φ y))
      (w1' * Real.sin (φ τ) - w2' * Real.cos (φ τ) + φ' * rayP (w1 τ, w2 τ) (φ τ)) τ := by
  have h : HasDerivAt (fun y => w1 y * Real.sin (φ y) - w2 y * Real.cos (φ y)) _ τ :=
    (hw1.mul hφ.sin).sub (hw2.mul hφ.cos)
  unfold rayP rayS
  refine h.congr_deriv ?_
  ring

/-- **The derivative of `secG` along a curve of its four arguments.** -/
theorem hasDerivAt_secG_comp {w1 w2 r φ : ℝ → ℝ} {w1' w2' r' φ' τ : ℝ}
    (hw1 : HasDerivAt w1 w1' τ) (hw2 : HasDerivAt w2 w2' τ) (hr : HasDerivAt r r' τ)
    (hφ : HasDerivAt φ φ' τ) (hr0 : 0 < r τ) (hin : w1 τ ^ 2 + w2 τ ^ 2 < r τ ^ 2) :
    HasDerivAt (fun y => secG (w1 y, w2 y) (r y) (φ y))
      (dsecG (w1 τ) (w2 τ) (r τ) (φ τ) w1' w2' r' φ') τ := by
  set S := rayS (w1 τ, w2 τ) (φ τ) with hSdef
  set P := rayP (w1 τ, w2 τ) (φ τ) with hPdef
  have hsr : S ^ 2 < r τ ^ 2 := rayS_sq_lt (w := (w1 τ, w2 τ)) hin (φ τ)
  have hq : 0 < r τ ^ 2 - S ^ 2 := by linarith
  have hP := hasDerivAt_rayP_comp hw1 hw2 hφ
  have hS := hasDerivAt_rayS_comp hw1 hw2 hφ
  have hroot : HasDerivAt (fun y => √(r y ^ 2 - rayS (w1 y, w2 y) (φ y) ^ 2)) _ τ :=
    ((hr.pow 2).sub (hS.pow 2)).sqrt hq.ne'
  have hx : |S / r τ| < 1 := by
    rw [abs_div, abs_of_pos hr0, div_lt_one hr0, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsr
  have hx' := abs_lt.mp hx
  have hasin := HasDerivAt.comp (h₂ := Real.arcsin) (h := fun y => rayS (w1 y, w2 y) (φ y) / r y) τ
    (Real.hasDerivAt_arcsin (ne_of_gt hx'.1) (ne_of_lt hx'.2)) (hS.div hr hr0.ne')
  have h : HasDerivAt (fun y => secG (w1 y, w2 y) (r y) (φ y)) _ τ :=
    ((((hP.mul hS).div_const 2).add (((hr.pow 2).mul hφ).div_const 2)).sub
      (((hS.mul hroot).add ((hr.pow 2).mul hasin)).div_const 2))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Function.comp_apply]
  rw [← hSdef, ← hPdef]
  have h1 : √(1 - (S / r τ) ^ 2) = √(r τ ^ 2 - S ^ 2) / r τ := by
    rw [show 1 - (S / r τ) ^ 2 = (r τ ^ 2 - S ^ 2) / r τ ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr0.le]
  rw [h1]
  have hrt : 0 < √(r τ ^ 2 - S ^ 2) := Real.sqrt_pos.mpr hq
  have hsq := Real.sq_sqrt hq.le
  unfold dsecG dsecG0 radR
  rw [← hSdef, ← hPdef]
  generalize √(r τ ^ 2 - S ^ 2) = Q at hrt hsq ⊢
  generalize Real.arcsin (S / r τ) = As
  have hr0' := hr0.ne'
  have hQ := hrt.ne'
  field_simp
  norm_num
  linear_combination 2 * (P * φ' - Q * φ' - Real.cos (φ τ) * w2' + Real.sin (φ τ) * w1') * hsq

/-! ## The arc sum -/

/-- `Σ_{k<n} (secG_k(φₖ₊₁) - secG_k(φₖ))` with arc data `(W1 k, W2 k) = z - c`, `Rr k = r`. -/
def arcSum (n : ℕ) (W1 W2 Rr Φ : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (secG (W1 k y, W2 k y) (Rr k y) (Φ (k + 1) y) -
    secG (W1 k y, W2 k y) (Rr k y) (Φ k y))

/-- **The derivative of the arc sum along a curve.** -/
theorem hasDerivAt_arcSum {n : ℕ} {W1 W2 Rr Φ : ℕ → ℝ → ℝ} {W1' W2' Rr' Φ' : ℕ → ℝ} {τ : ℝ}
    (hW1 : ∀ k < n, HasDerivAt (W1 k) (W1' k) τ) (hW2 : ∀ k < n, HasDerivAt (W2 k) (W2' k) τ)
    (hR : ∀ k < n, HasDerivAt (Rr k) (Rr' k) τ) (hΦ : ∀ j ≤ n, HasDerivAt (Φ j) (Φ' j) τ)
    (hR0 : ∀ k < n, 0 < Rr k τ) (hin : ∀ k < n, W1 k τ ^ 2 + W2 k τ ^ 2 < Rr k τ ^ 2) :
    HasDerivAt (arcSum n W1 W2 Rr Φ)
      (∑ k ∈ Finset.range n,
        (dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (W1' k) (W2' k) (Rr' k) (Φ' (k + 1)) -
          dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (W1' k) (W2' k) (Rr' k) (Φ' k))) τ := by
  have hk : ∀ k ∈ Finset.range n, HasDerivAt
      (fun y => secG (W1 k y, W2 k y) (Rr k y) (Φ (k + 1) y) -
        secG (W1 k y, W2 k y) (Rr k y) (Φ k y))
      (dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (W1' k) (W2' k) (Rr' k) (Φ' (k + 1)) -
        dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (W1' k) (W2' k) (Rr' k) (Φ' k)) τ := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact (hasDerivAt_secG_comp (hW1 k hk') (hW2 k hk') (hR k hk') (hΦ (k + 1) hk')
      (hR0 k hk') (hin k hk')).sub (hasDerivAt_secG_comp (hW1 k hk') (hW2 k hk') (hR k hk')
      (hΦ k hk'.le) (hR0 k hk') (hin k hk'))
  exact HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k y => secG (W1 k y, W2 k y) (Rr k y) (Φ (k + 1) y) -
      secG (W1 k y, W2 k y) (Rr k y) (Φ k y)) hk

/-- A telescoping sum whose consecutive terms match. -/
theorem sum_range_sub_of_match {A B : ℕ → ℝ} : ∀ {n : ℕ}, 0 < n →
    (∀ k, k + 1 < n → B k = A (k + 1)) → ∑ k ∈ Finset.range n, (B k - A k) = B (n - 1) - A 0
  | 0, h, _ => absurd h (lt_irrefl 0)
  | 1, _, _ => by simp
  | n + 2, _, h => by
    rw [Finset.sum_range_succ, sum_range_sub_of_match (n := n + 1) (Nat.succ_pos n)
      (fun k hk => h k (by omega))]
    rw [show n + 1 - 1 = n from rfl, show n + 2 - 1 = n + 1 from rfl, h n (by omega)]
    ring

/-- **The first derivative of the arc sum after cancellation of the `φ'` terms**: consecutive arcs
have the same exit distance at the shared breakpoint, and the end breakpoints have derivative `0`. -/
theorem hasDerivAt_arcSum_of_match {n : ℕ} {W1 W2 Rr Φ : ℕ → ℝ → ℝ} {W1' W2' Rr' Φ' : ℕ → ℝ}
    {τ : ℝ} (hn : 0 < n)
    (hW1 : ∀ k < n, HasDerivAt (W1 k) (W1' k) τ) (hW2 : ∀ k < n, HasDerivAt (W2 k) (W2' k) τ)
    (hR : ∀ k < n, HasDerivAt (Rr k) (Rr' k) τ) (hΦ : ∀ j ≤ n, HasDerivAt (Φ j) (Φ' j) τ)
    (hR0 : ∀ k < n, 0 < Rr k τ) (hin : ∀ k < n, W1 k τ ^ 2 + W2 k τ ^ 2 < Rr k τ ^ 2)
    (hmatch : ∀ k, k + 1 < n → radR (W1 k τ, W2 k τ) (Rr k τ) (Φ (k + 1) τ) =
      radR (W1 (k + 1) τ, W2 (k + 1) τ) (Rr (k + 1) τ) (Φ (k + 1) τ))
    (h0 : Φ' 0 = 0) (hnd : Φ' n = 0) :
    HasDerivAt (arcSum n W1 W2 Rr Φ)
      (∑ k ∈ Finset.range n,
        (dsecG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (W1' k) (W2' k) (Rr' k) -
          dsecG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (W1' k) (W2' k) (Rr' k))) τ := by
  refine (hasDerivAt_arcSum hW1 hW2 hR hΦ hR0 hin).congr_deriv ?_
  set A : ℕ → ℝ := fun k => Φ' k * (radR (W1 k τ, W2 k τ) (Rr k τ) (Φ k τ) ^ 2 / 2) with hA
  set B : ℕ → ℝ := fun k => Φ' (k + 1) *
    (radR (W1 k τ, W2 k τ) (Rr k τ) (Φ (k + 1) τ) ^ 2 / 2) with hB
  have hsplit : ∀ k ∈ Finset.range n,
      dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (W1' k) (W2' k) (Rr' k) (Φ' (k + 1)) -
        dsecG (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (W1' k) (W2' k) (Rr' k) (Φ' k) =
      (dsecG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (W1' k) (W2' k) (Rr' k) -
        dsecG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (W1' k) (W2' k) (Rr' k)) + (B k - A k) := by
    intro k _
    simp only [dsecG, hA, hB]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_range_sub_of_match (A := A) (B := B) hn fun k hk => by
      simp only [hA, hB]; rw [hmatch k hk]]
  simp only [hA, hB, Nat.sub_add_cancel hn, hnd, h0]
  ring

/-! ## The three-disc area along a curve with a fixed arc order -/

/-- The hypotheses of `tri3_eq_sum_secG`: `z` strictly inside the three discs, breakpoints from `-π`
to `π`, and on each `[φₖ, φₖ₊₁]` the exit distance of disc `idx k` is the minimum. -/
def Arrangement (cs : Fin 3 → Pt) (rs : Fin 3 → ℝ) (z : Pt) (n : ℕ) (φ : ℕ → ℝ)
    (idx : ℕ → Fin 3) : Prop :=
  (∀ i, 0 < rs i) ∧ (∀ i, (z.1 - (cs i).1) ^ 2 + (z.2 - (cs i).2) ^ 2 < rs i ^ 2) ∧
    φ 0 = -Real.pi ∧ φ n = Real.pi ∧ (∀ k < n, φ k ≤ φ (k + 1)) ∧
    ∀ k < n, ∀ ψ ∈ Icc (φ k) (φ (k + 1)),
      min (min (radOf z (cs 0) (rs 0) ψ) (radOf z (cs 1) (rs 1) ψ)) (radOf z (cs 2) (rs 2) ψ) =
        radOf z (cs (idx k)) (rs (idx k)) ψ

/-- **The first derivative of the three-disc area** along a curve of centres, radii, interior
point and breakpoints, when the arc order `idx` is the same for all parameters near `τ`. -/
theorem hasDerivAt_tri3_of_arrangement {cs : ℝ → Fin 3 → Pt} {rs : ℝ → Fin 3 → ℝ} {z : ℝ → Pt}
    {n : ℕ} {Φ : ℕ → ℝ → ℝ} {idx : ℕ → Fin 3} {τ z1' z2' : ℝ} {c1' c2' r' : Fin 3 → ℝ}
    {Φ' : ℕ → ℝ} (hn : 0 < n)
    (harr : ∀ᶠ y in 𝓝 τ, Arrangement (cs y) (rs y) (z y) n (fun j => Φ j y) idx)
    (hz1 : HasDerivAt (fun y => (z y).1) z1' τ) (hz2 : HasDerivAt (fun y => (z y).2) z2' τ)
    (hc1 : ∀ i, HasDerivAt (fun y => (cs y i).1) (c1' i) τ)
    (hc2 : ∀ i, HasDerivAt (fun y => (cs y i).2) (c2' i) τ)
    (hr : ∀ i, HasDerivAt (fun y => rs y i) (r' i) τ) (hΦ : ∀ j ≤ n, HasDerivAt (Φ j) (Φ' j) τ) :
    HasDerivAt (fun y => tri3 (cs y 0) (cs y 1) (cs y 2) (rs y 0) (rs y 1) (rs y 2))
      (∑ k ∈ Finset.range n,
        (dsecG0 ((z τ).1 - (cs τ (idx k)).1) ((z τ).2 - (cs τ (idx k)).2) (rs τ (idx k))
            (Φ (k + 1) τ) (z1' - c1' (idx k)) (z2' - c2' (idx k)) (r' (idx k)) -
          dsecG0 ((z τ).1 - (cs τ (idx k)).1) ((z τ).2 - (cs τ (idx k)).2) (rs τ (idx k))
            (Φ k τ) (z1' - c1' (idx k)) (z2' - c2' (idx k)) (r' (idx k)))) τ := by
  set W1 : ℕ → ℝ → ℝ := fun k y => (z y).1 - (cs y (idx k)).1 with hW1
  set W2 : ℕ → ℝ → ℝ := fun k y => (z y).2 - (cs y (idx k)).2 with hW2
  set Rr : ℕ → ℝ → ℝ := fun k y => rs y (idx k) with hRr
  have hA := harr.self_of_nhds
  obtain ⟨hpos, hin, h0, hnπ, hmono, hidx⟩ := hA
  -- the end breakpoints are constant near `τ`
  have hd0 : Φ' 0 = 0 := by
    have hc : HasDerivAt (Φ 0) 0 τ := (hasDerivAt_const τ (-Real.pi)).congr_of_eventuallyEq
      (harr.mono fun y hy => hy.2.2.1)
    exact (hΦ 0 (Nat.zero_le n)).unique hc
  have hdn : Φ' n = 0 := by
    have hc : HasDerivAt (Φ n) 0 τ := (hasDerivAt_const τ Real.pi).congr_of_eventuallyEq
      (harr.mono fun y hy => hy.2.2.2.1)
    exact (hΦ n le_rfl).unique hc
  -- the arcs match at the shared breakpoints
  have hmatch : ∀ k, k + 1 < n → radR (W1 k τ, W2 k τ) (Rr k τ) (Φ (k + 1) τ) =
      radR (W1 (k + 1) τ, W2 (k + 1) τ) (Rr (k + 1) τ) (Φ (k + 1) τ) := by
    intro k hk
    have e1 := hidx k (by omega) (Φ (k + 1) τ) ⟨hmono k (by omega), le_rfl⟩
    have e2 := hidx (k + 1) hk (Φ (k + 1) τ) ⟨le_rfl, hmono (k + 1) hk⟩
    simp only [radOf] at e1 e2
    exact e1.symm.trans e2
  have hD := hasDerivAt_arcSum_of_match (W1 := W1) (W2 := W2) (Rr := Rr) (Φ := Φ)
    (W1' := fun k => z1' - c1' (idx k)) (W2' := fun k => z2' - c2' (idx k))
    (Rr' := fun k => r' (idx k)) hn (fun k _ => hz1.sub (hc1 (idx k)))
    (fun k _ => hz2.sub (hc2 (idx k))) (fun k _ => hr (idx k)) hΦ (fun k _ => hpos (idx k))
    (fun k _ => hin (idx k)) hmatch hd0 hdn
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [harr] with y hy
  obtain ⟨hp, hi, e0, en, hm, hx⟩ := hy
  exact tri3_eq_sum_secG (cs := cs y) (rs := rs y) (z := z y) hp hi e0 en hm idx hx

/-! ## Second derivative: the derivative of `dsecG0` along a curve -/

/-- The derivative of `dsecG0 w₁ w₂ r φ u₁ u₂ ρ` along a curve, with `(w₁, w₂, r, φ)` moving at
`(v₁, v₂, ṙ, φ̇)` and the velocity arguments `(u₁, u₂, ρ)` moving at `(a₁, a₂, ρ̇)`. -/
def d2secG0 (w1 w2 r φ u1 u2 ru v1 v2 rv φv a1 a2 ra : ℝ) : ℝ :=
  let P := rayP (w1, w2) φ
  let S := rayS (w1, w2) φ
  let Q := √(r ^ 2 - S ^ 2)
  let Pu := u1 * Real.cos φ + u2 * Real.sin φ
  let Su := u1 * Real.sin φ - u2 * Real.cos φ
  let Pa := a1 * Real.cos φ + a2 * Real.sin φ
  let Sa := a1 * Real.sin φ - a2 * Real.cos φ
  let Pv := v1 * Real.cos φ + v2 * Real.sin φ
  let Sv := v1 * Real.sin φ - v2 * Real.cos φ
  let S' := Sv + φv * P
  ((Pa - φv * Su) * S + Pu * S' + (Pv - φv * S) * Su + P * (Sa + φv * Pu)) / 2 +
    (rv * ru + r * ra) * (φ - Real.arcsin (S / r)) + r * ru * (φv - (S' * r - S * rv) / (r * Q)) -
    (Sa + φv * Pu) * Q - Su * (r * rv - S * S') / Q

/-- **The derivative of `dsecG0` along a curve** (the second derivative of an arc term). -/
theorem hasDerivAt_dsecG0_comp {w1 w2 r φ u1 u2 ru : ℝ → ℝ} {v1 v2 rv φv a1 a2 ra τ : ℝ}
    (hw1 : HasDerivAt w1 v1 τ) (hw2 : HasDerivAt w2 v2 τ) (hr : HasDerivAt r rv τ)
    (hφ : HasDerivAt φ φv τ) (hu1 : HasDerivAt u1 a1 τ) (hu2 : HasDerivAt u2 a2 τ)
    (hru : HasDerivAt ru ra τ) (hr0 : 0 < r τ) (hin : w1 τ ^ 2 + w2 τ ^ 2 < r τ ^ 2) :
    HasDerivAt (fun y => dsecG0 (w1 y) (w2 y) (r y) (φ y) (u1 y) (u2 y) (ru y))
      (d2secG0 (w1 τ) (w2 τ) (r τ) (φ τ) (u1 τ) (u2 τ) (ru τ) v1 v2 rv φv a1 a2 ra) τ := by
  set S := rayS (w1 τ, w2 τ) (φ τ) with hSdef
  set P := rayP (w1 τ, w2 τ) (φ τ) with hPdef
  have hsr : S ^ 2 < r τ ^ 2 := rayS_sq_lt (w := (w1 τ, w2 τ)) hin (φ τ)
  have hq : 0 < r τ ^ 2 - S ^ 2 := by linarith
  have hP := hasDerivAt_rayP_comp hw1 hw2 hφ
  have hS := hasDerivAt_rayS_comp hw1 hw2 hφ
  have hPu : HasDerivAt (fun y => u1 y * Real.cos (φ y) + u2 y * Real.sin (φ y)) _ τ :=
    (hu1.mul hφ.cos).add (hu2.mul hφ.sin)
  have hSu : HasDerivAt (fun y => u1 y * Real.sin (φ y) - u2 y * Real.cos (φ y)) _ τ :=
    (hu1.mul hφ.sin).sub (hu2.mul hφ.cos)
  have hroot : HasDerivAt (fun y => √(r y ^ 2 - rayS (w1 y, w2 y) (φ y) ^ 2)) _ τ :=
    ((hr.pow 2).sub (hS.pow 2)).sqrt hq.ne'
  have hx : |S / r τ| < 1 := by
    rw [abs_div, abs_of_pos hr0, div_lt_one hr0, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsr
  have hx' := abs_lt.mp hx
  have hasin := HasDerivAt.comp (h₂ := Real.arcsin) (h := fun y => rayS (w1 y, w2 y) (φ y) / r y) τ
    (Real.hasDerivAt_arcsin (ne_of_gt hx'.1) (ne_of_lt hx'.2)) (hS.div hr hr0.ne')
  have h : HasDerivAt (fun y => dsecG0 (w1 y) (w2 y) (r y) (φ y) (u1 y) (u2 y) (ru y)) _ τ :=
    (((hPu.mul hS).add (hP.mul hSu)).div_const 2 |>.add
      ((hr.mul hru).mul (hφ.sub hasin))).sub (hSu.mul hroot)
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  rw [← hSdef]
  have h1 : √(1 - (S / r τ) ^ 2) = √(r τ ^ 2 - S ^ 2) / r τ := by
    rw [show 1 - (S / r τ) ^ 2 = (r τ ^ 2 - S ^ 2) / r τ ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr0.le]
  rw [h1]
  have hrt : 0 < √(r τ ^ 2 - S ^ 2) := Real.sqrt_pos.mpr hq
  have hsq := Real.sq_sqrt hq.le
  unfold d2secG0
  simp only []
  rw [← hSdef, ← hPdef]
  generalize √(r τ ^ 2 - S ^ 2) = Q at hrt hsq ⊢
  generalize Real.arcsin (S / r τ) = As
  have hr0' := hr0.ne'
  have hQ := hrt.ne'
  field_simp
  norm_num
  ring_nf

/-- `Σₖ (dsecG0_k(φₖ₊₁) - dsecG0_k(φₖ))`, the first derivative of the arc sum after cancellation,
with velocity arguments `(U1 k, U2 k, Ru k)`. -/
def arcSum0 (n : ℕ) (W1 W2 Rr Φ U1 U2 Ru : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ (k + 1) y) (U1 k y) (U2 k y) (Ru k y) -
      dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ k y) (U1 k y) (U2 k y) (Ru k y))

/-- **The second derivative of the arc sum**: the derivative of `arcSum0` along a curve. -/
theorem hasDerivAt_arcSum0 {n : ℕ} {W1 W2 Rr Φ U1 U2 Ru : ℕ → ℝ → ℝ}
    {W1' W2' Rr' Φ' U1' U2' Ru' : ℕ → ℝ} {τ : ℝ}
    (hW1 : ∀ k < n, HasDerivAt (W1 k) (W1' k) τ) (hW2 : ∀ k < n, HasDerivAt (W2 k) (W2' k) τ)
    (hR : ∀ k < n, HasDerivAt (Rr k) (Rr' k) τ) (hΦ : ∀ j ≤ n, HasDerivAt (Φ j) (Φ' j) τ)
    (hU1 : ∀ k < n, HasDerivAt (U1 k) (U1' k) τ) (hU2 : ∀ k < n, HasDerivAt (U2 k) (U2' k) τ)
    (hRu : ∀ k < n, HasDerivAt (Ru k) (Ru' k) τ)
    (hR0 : ∀ k < n, 0 < Rr k τ) (hin : ∀ k < n, W1 k τ ^ 2 + W2 k τ ^ 2 < Rr k τ ^ 2) :
    HasDerivAt (arcSum0 n W1 W2 Rr Φ U1 U2 Ru)
      (∑ k ∈ Finset.range n,
        (d2secG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (U1 k τ) (U2 k τ) (Ru k τ)
            (W1' k) (W2' k) (Rr' k) (Φ' (k + 1)) (U1' k) (U2' k) (Ru' k) -
          d2secG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (U1 k τ) (U2 k τ) (Ru k τ)
            (W1' k) (W2' k) (Rr' k) (Φ' k) (U1' k) (U2' k) (Ru' k))) τ := by
  have hk : ∀ k ∈ Finset.range n, HasDerivAt
      (fun y => dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ (k + 1) y) (U1 k y) (U2 k y) (Ru k y) -
        dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ k y) (U1 k y) (U2 k y) (Ru k y))
      (d2secG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ (k + 1) τ) (U1 k τ) (U2 k τ) (Ru k τ)
          (W1' k) (W2' k) (Rr' k) (Φ' (k + 1)) (U1' k) (U2' k) (Ru' k) -
        d2secG0 (W1 k τ) (W2 k τ) (Rr k τ) (Φ k τ) (U1 k τ) (U2 k τ) (Ru k τ)
          (W1' k) (W2' k) (Rr' k) (Φ' k) (U1' k) (U2' k) (Ru' k)) τ := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact (hasDerivAt_dsecG0_comp (hW1 k hk') (hW2 k hk') (hR k hk') (hΦ (k + 1) hk')
      (hU1 k hk') (hU2 k hk') (hRu k hk') (hR0 k hk') (hin k hk')).sub
      (hasDerivAt_dsecG0_comp (hW1 k hk') (hW2 k hk') (hR k hk') (hΦ k hk'.le)
      (hU1 k hk') (hU2 k hk') (hRu k hk') (hR0 k hk') (hin k hk'))
  exact HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k y => dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ (k + 1) y) (U1 k y) (U2 k y) (Ru k y) -
      dsecG0 (W1 k y) (W2 k y) (Rr k y) (Φ k y) (U1 k y) (U2 k y) (Ru k y)) hk

end Gap2

end

end TSPConstantL2
