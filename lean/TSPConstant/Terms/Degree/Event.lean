/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Degree.Basic
import TSPConstant.Prob.Poisson.GapDeg

/-!
# The event `E'` of a cell inside the level event

Helper module of `Terms/Degree` (package WP-T7), for the step "the event `E'` implies the event
of the point" of the proof of Proposition 8.32 (`prop:Mcells`), with Lemma 8.27(b)
(`lem:Mlevels`) and Lemma 8.28 (`lem:counts`):

* `pair_ineq`: the inequality of Lemma 8.27(b) for one ordered pair, in the non-strict form
  (`σ_i D ≤ d₃(x_i)`, `d₃(x_j) ≤ σ̄_j D` give `w(o, x_i) - w(x_i, x_j) ≥ 2κDη`);
* `eventually_subset_degEv`: for fixed `ξ₁, ξ₂` in the open unit disk, a level `η ≥ 0`, a size
  `D > 0`, an angle `ω` and disk data that satisfy `MDisks.Admissible` at `(ξ₁, ξ₂, η, D)`, the
  event of `tendsto_torPi_MDisks` (no free point in `B(o, D)`, the lower and upper counts) lies in
  the event `{2M(o) ≥ 2κDη} ∩ E(x₁, x₂, x₃)` of the marked sample `x_j = D R_ω ξ_j`, `ξ₃ = (1, 0)`,
  for all large samples;
* `probE_le_degLam`: hence the probability (8.22) of `E'` is at most the lower limit `degLam`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T7

/-- The unscaled positions `ξ₁, ξ₂, ξ₃ = (1, 0)`. -/
abbrev xPt (ξ1 ξ2 : Pt) : Fin 3 → Pt := ![ξ1, ξ2, (1, 0)]

/-- The marked plane points `x_j = D R_ω ξ_j`. -/
abbrev vPt (D ω : ℝ) (ξ1 ξ2 : Pt) : Fin 3 → Pt := ![D • rot ω ξ1, D • rot ω ξ2, D • rot ω (1, 0)]

theorem vPt_apply (D ω : ℝ) (ξ1 ξ2 : Pt) (i : Fin 3) :
    vPt D ω ξ1 ξ2 i = D • rot ω (xPt ξ1 ξ2 i) := by
  fin_cases i <;> rfl

theorem cons_vPt (D ω : ℝ) (ξ1 ξ2 : Pt) (p : Fin 4) :
    (Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) p =
      D • rot ω ((Fin.cons ((0 : ℝ), (0 : ℝ)) (xPt ξ1 ξ2) : Fin 4 → Pt) p) := by
  refine Fin.cases ?_ (fun i => ?_) p
  · simp only [Fin.cons_zero]
    rw [rot_zero, WP_P7a.smul_zero_pt]
  · simp only [Fin.cons_succ]
    exact vPt_apply D ω ξ1 ξ2 i

/-- A disk inclusion survives the map `q ↦ D R_ω q`. -/
theorem cdisk_rotScale_subset {D : ℝ} (hD : 0 < D) (ω : ℝ) {p q : Pt} {r r' : ℝ}
    (h : cdisk p r ⊆ cdisk q r') :
    cdisk (D • rot ω p) (D * r) ⊆ cdisk (D • rot ω q) (D * r') := by
  intro w hw
  set w' : Pt := rot (-ω) (D⁻¹ • w) with hw'
  have hrot : rot ω (rot (-ω) (D⁻¹ • w)) = D⁻¹ • w := by
    have hs := Real.sin_sq_add_cos_sq ω
    simp only [rot, Real.cos_neg, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (D⁻¹ • w).1 * hs
    · simp only
      linear_combination (D⁻¹ • w).2 * hs
  have hweq : D • rot ω w' = w := by
    rw [hw', hrot, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  have hmem : w' ∈ cdisk p r := by
    rw [← preimage_rotScale_cdisk ω hD p r, mem_preimage, hweq]
    exact hw
  have h2 := h hmem
  rw [← preimage_rotScale_cdisk ω hD q r', mem_preimage, hweq] at h2
  exact h2

/-- The marked points other than `j` in the order of `MDisks.Admissible`. -/
theorem card_erase_filter (j : Fin 3) (P : Pt → Prop) [DecidablePred P] (x : Fin 3 → Pt) :
    ((Finset.univ.erase j.succ).filter fun p : Fin 4 =>
        P ((Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) p)).card =
      (Finset.univ.filter fun i : Fin 3 =>
        P ((![(0, 0), x (j + 1), x (j + 2)] : Fin 3 → Pt) i)).card := by
  have h : ((Finset.univ.erase j.succ).filter fun p : Fin 4 =>
      P ((Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) p)) = Finset.univ.filter fun p : Fin 4 =>
        p ≠ j.succ ∧ P ((Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) p) := by
    ext p
    simp
  rw [h, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have c1 : (Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) 1 = x 0 := rfl
  have c2 : (Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) 2 = x 1 := rfl
  have c3 : (Fin.cons ((0 : ℝ), (0 : ℝ)) x : Fin 4 → Pt) 3 = x 2 := rfl
  fin_cases j <;>
    by_cases hA : P (0, 0) <;> by_cases hB : P (x 0) <;> by_cases hC : P (x 1) <;>
    by_cases hD : P (x 2) <;> simp [hA, hB, hC, hD, c1, c2, c3]

/-- The count of `MDisks.Admissible` at the scaled points: `n_j(r)` of Lemma 8.28. -/
theorem card_filter_vPt (j : Fin 3) {D : ℝ} (hD : 0 < D) (ω r : ℝ) (ξ1 ξ2 : Pt) :
    ((Finset.univ.erase j.succ).filter fun p : Fin 4 =>
        euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) j.succ)
          ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) p) ≤ D * r).card =
      (Finset.univ.filter fun i : Fin 3 =>
        euclidDist ((![(0, 0), xPt ξ1 ξ2 (j + 1), xPt ξ1 ξ2 (j + 2)] : Fin 3 → Pt) i)
          (xPt ξ1 ξ2 j) ≤ r).card := by
  rw [← card_erase_filter j (fun q => euclidDist q (xPt ξ1 ξ2 j) ≤ r) (xPt ξ1 ξ2)]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [cons_vPt, cons_vPt, euclidDist_rotScale hD.le, mul_le_mul_iff_right₀ hD, Fin.cons_succ,
    BHHBounds.euclidDist_symm]

/-- **Lemma 8.27(b) for one ordered pair** in the non-strict form: with `s = 2κDη`,
`σ_i D ≤ d₃(x_i)`, `d₃(x_j) ≤ σ̄_j D` and `θ_j ≤ λ_{ij} - ρ_i` give
`w(o, x_i) - w(x_i, x_j) ≥ s`, where `d₃(o) = D`. -/
theorem pair_ineq {κ c D η Ti Tj ρi lij θj : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hη : 0 ≤ η)
    (hTi : D * (2 * η + ρi / κ - 1 - c / (κ * D)) ≤ Ti) (hTj : Tj ≤ D * (1 + θj / κ - 2 * η))
    (hθ : θj ≤ lij - ρi) :
    2 * κ * D * η ≤ max (κ * D + c / 2 + (κ * Ti + c / 2) - D * ρi) 0 -
      max (κ * Ti + c / 2 + (κ * Tj + c / 2) - D * lij) 0 := by
  have e1 : κ * (D * (2 * η + ρi / κ - 1 - c / (κ * D))) =
      2 * κ * D * η + D * ρi - κ * D - c := by
    field_simp
  have e2 : κ * (D * (1 + θj / κ - 2 * η)) = κ * D + D * θj - 2 * κ * D * η := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hTi hκ.le
  have h2 := mul_le_mul_of_nonneg_left hTj hκ.le
  have h3 := mul_le_mul_of_nonneg_left hθ hD.le
  have hs0 : 0 ≤ 2 * κ * D * η := by positivity
  have hφ : 2 * κ * D * η ≤ κ * D + c / 2 + (κ * Ti + c / 2) - D * ρi := by nlinarith
  have hψ : κ * Ti + c / 2 + (κ * Tj + c / 2) - D * lij ≤
      κ * D + c / 2 + (κ * Ti + c / 2) - D * ρi - 2 * κ * D * η := by nlinarith
  rw [max_eq_left (hs0.trans hφ)]
  have := max_le hψ (by linarith : (0 : ℝ) ≤ κ * D + c / 2 + (κ * Ti + c / 2) - D * ρi -
    2 * κ * D * η)
  linarith

theorem fin3_ne_cases {a b : Fin 3} (h : a ≠ b) : b = a + 1 ∨ b = a + 2 := by
  revert a b
  decide

/-- The rescaled distances among the marked points are their plane distances for large `m`. -/
theorem eventually_Dn_marked (v : Fin 3 → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ (z : Fin m → Tor) (a b : Fin 4),
      Dn (marked (3 + m + 1) v z) (stdTuple 3 m a) (stdTuple 3 m b) =
        euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin 4 → Pt) a)
          ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin 4 → Pt) b) := by
  set y : Fin 4 → Pt := Fin.cons ((0 : ℝ), (0 : ℝ)) v with hy
  set C : ℝ := ∑ p, (|(y p).1| + |(y p).2|) with hC
  have hyC : ∀ p, |(y p).1| ≤ C ∧ |(y p).2| ≤ C := by
    intro p
    have h := Finset.single_le_sum (f := fun p => |(y p).1| + |(y p).2|)
      (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)
    have h1 := abs_nonneg (y p).1
    have h2 := abs_nonneg (y p).2
    constructor <;> linarith
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((3 + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (WP_P5c.tendsto_size 3))
  filter_upwards [hlim.eventually_gt_atTop (4 * C)] with m hm z a b
  rw [Dn_apply, WP_P6.marked_stdTuple, WP_P6.marked_stdTuple]
  change Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist (WP_P5c.markedPts (3 + m + 1) v a)
    (WP_P5c.markedPts (3 + m + 1) v b) = _
  rw [WP_P5c.markedPts_eq, WP_P5c.markedPts_eq]
  obtain ⟨ha1, ha2⟩ := hyC a
  obtain ⟨hb1, hb2⟩ := hyC b
  refine torDist_iota_eq ?_ ?_
  · calc |(y a).1 - (y b).1| ≤ |(y a).1| + |(y b).1| := abs_sub _ _
      _ ≤ Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by linarith
  · calc |(y a).2 - (y b).2| ≤ |(y a).2| + |(y b).2| := abs_sub _ _
      _ ≤ Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by linarith

/-- Every index outside the marked quadruple is a free point. -/
theorem exists_freeIdx {m : ℕ} {q : Fin (3 + m + 1)}
    (hq : q ∉ Finset.univ.map (stdTuple 3 m)) : ∃ i, q = WP_P6.freeIdx 3 m i := by
  have h4 : 4 ≤ q.val := by
    by_contra h
    exact hq (Finset.mem_map.mpr ⟨⟨q.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  refine ⟨⟨q.val - 4, by omega⟩, Fin.ext ?_⟩
  simp only [WP_P6.freeIdx, Fin.val_succ, Fin.val_natAdd]
  omega

/-- The event `E'` of the proof of Proposition 8.32 at the marked sample (the event of
`tendsto_torPi_MDisks` with `k = 3`). -/
def eventE (m : ℕ) (Dm : MDisks) (D ω : ℝ) : Set (Fin m → Tor) :=
  {z | (∀ i, D < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist 0 (z i)) ∧
    (∀ j, countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
      torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rLow j} ≤ Dm.kLow j) ∧
    (∀ j, Dm.kUp j < (countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
      torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rUp j} : ℤ))}

/-- **The event `E'` implies the event of the point** (proof of Proposition 8.32 with
Lemmas 8.27(b) and 8.28): for large samples, on `E'` the marked quadruple satisfies `E` and
`2M(o) ≥ 2κDη`. -/
theorem eventually_subset_degEv {κ c : ℝ} (hκ : 0 < κ) {Dm : MDisks} {ξ1 ξ2 : Pt} {η D : ℝ}
    (hD : 0 < D) (hη : 0 ≤ η) (h1 : euclidDist ξ1 (0, 0) < 1) (h2 : euclidDist ξ2 (0, 0) < 1)
    (hadm : Dm.Admissible κ c ξ1 ξ2 η D) (ω : ℝ) :
    ∀ᶠ m : ℕ in atTop, eventE m Dm D ω ⊆ {z | (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z,
      2 * κ * D * η) ∈ degEv κ c (3 + m + 1) (stdTuple 3 m)} := by
  set v := vPt D ω ξ1 ξ2 with hv
  set x := xPt ξ1 ξ2 with hx
  set σ : Fin 3 → ℝ := fun j => 2 * η + euclidDist (x j) (0, 0) / κ - 1 - c / (κ * D) with hσ
  set θ : Fin 3 → ℝ := fun j => min (euclidDist (x (j + 1)) (x j) - euclidDist (x (j + 1)) (0, 0))
    (euclidDist (x (j + 2)) (x j) - euclidDist (x (j + 2)) (0, 0)) with hθ
  set σb : Fin 3 → ℝ := fun j => 1 + θ j / κ - 2 * η with hσb
  filter_upwards [eventually_Dn_marked v,
    eventually_all.mpr fun j => eventually_lt_kth_marked_iff 3 3 (by norm_num) v j.succ (D * σ j),
    eventually_all.mpr fun j => eventually_lt_kth_marked_iff 3 3 (by norm_num) v j.succ
      (D * σb j),
    eventually_all.mpr fun j => WP_P5c.eventually_torBall_eq 3 (D • rot ω (Dm.a j))
      (D * Dm.rLow j),
    eventually_all.mpr fun j => WP_P5c.eventually_torBall_eq 3 (D • rot ω (Dm.a j))
      (D * Dm.rUp j)] with m hDn hlo hup hbl hbu z hz
  obtain ⟨hfree, hcl, hcu⟩ := hz
  set d := Dn (marked (3 + m + 1) v z) with hd
  set t := stdTuple 3 m with ht
  have hyv : ∀ i : Fin 3, (Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin 4 → Pt) i.succ = D • rot ω (x i) :=
    fun i => by rw [Fin.cons_succ]; exact vPt_apply D ω ξ1 ξ2 i
  have hd0 : ∀ i : Fin 3, d (t 0) (t i.succ) = D * euclidDist (x i) (0, 0) := by
    intro i
    rw [hd, ht, hDn z 0 i.succ, Fin.cons_zero, hyv, BHHBounds.euclidDist_symm,
      euclidDist_rotScale_zero hD.le]
  have hdij : ∀ i j : Fin 3, d (t i.succ) (t j.succ) = D * euclidDist (x i) (x j) := by
    intro i j
    rw [hd, ht, hDn z i.succ j.succ, hyv, hyv, euclidDist_rotScale hD.le]
  have hx2 : euclidDist (x 2) (0, 0) = 1 := euclidDist_one_zero
  have hdeg : DegE d t := by
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hd0, hx2]
      exact (mul_lt_mul_iff_right₀ hD).mpr (by exact h1)
    · rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hd0, hx2]
      exact (mul_lt_mul_iff_right₀ hD).mpr (by exact h2)
    · obtain ⟨i, rfl⟩ := exists_freeIdx hq
      rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hx2, mul_one, hd, ht, Dn_apply,
        WP_P6.marked_freeIdx, WP_P3.marked_stdTuple_zero]
      exact hfree i
  have hthird0 : third d (t 0) = D := by
    rw [third_eq_of_degE hdeg, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hx2, mul_one]
  -- the lower bounds `σ_j D ≤ d₃(x_j)`
  have hlow : ∀ j : Fin 3, D * σ j ≤ third d (t j.succ) := by
    intro j
    have hiff := hlo j z
    have hadmj := hadm.low_ok j
    simp only at hadmj
    obtain ⟨hA, hB⟩ := hadmj
    rcases le_or_gt (Dm.rLow j) 0 with hr | hr
    · have hs := (hA hr).1
      exact (mul_nonpos_of_nonneg_of_nonpos hD.le hs).trans (third_Dn_nonneg _ _)
    · obtain ⟨hsub, hcnt⟩ := hB hr
      refine (hiff.mpr ?_).le
      rw [card_filter_vPt j hD ω (σ j) ξ1 ξ2, hyv]
      have hc : countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (x j)) (D * σ j)) ≤
          Dm.kLow j := by
        calc countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (x j)) (D * σ j))
            ≤ countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (Dm.a j)) (D * Dm.rLow j)) :=
              WP_P5c.countIn_le_of_subset z (preimage_mono (cdisk_rotScale_subset hD ω hsub))
          _ = _ := by rw [← hbl j]
          _ ≤ Dm.kLow j := hcl j
      have hcnt' : (Finset.univ.filter fun i : Fin 3 =>
          euclidDist ((![(0, 0), xPt ξ1 ξ2 (j + 1), xPt ξ1 ξ2 (j + 2)] : Fin 3 → Pt) i)
            (xPt ξ1 ξ2 j) ≤ σ j).card + Dm.kLow j ≤ 2 := hcnt
      omega
  -- the upper bounds `d₃(x_j) ≤ σ̄_j D`
  have hupb : ∀ j : Fin 3, third d (t j.succ) ≤ D * σb j := by
    intro j
    have hiff := hup j z
    have hadmj := hadm.up_ok j
    simp only at hadmj
    obtain ⟨hsub, hcnt⟩ := hadmj
    by_contra hlt
    have h3 := hiff.mp (not_le.mp hlt)
    rw [card_filter_vPt j hD ω (σb j) ξ1 ξ2, hyv] at h3
    have hc : (Dm.kUp j : ℤ) <
        countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (x j)) (D * σb j)) := by
      calc (Dm.kUp j : ℤ)
          < countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
              torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rUp j} := hcu j
        _ = countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (Dm.a j)) (D * Dm.rUp j)) := by
            rw [hbu j]
        _ ≤ countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (x j)) (D * σb j)) := by
            exact_mod_cast
              WP_P5c.countIn_le_of_subset z (preimage_mono (cdisk_rotScale_subset hD ω hsub))
    have hcnt' : 2 ≤ ((Finset.univ.filter fun i : Fin 3 =>
        euclidDist ((![(0, 0), xPt ξ1 ξ2 (j + 1), xPt ξ1 ξ2 (j + 2)] : Fin 3 → Pt) i)
          (xPt ξ1 ξ2 j) ≤ σb j).card : ℤ) + Dm.kUp j := hcnt
    omega
  refine ⟨hdeg, le_two_mul_degV _ _ fun i j hij => ?_⟩
  simp only [pairDiff, wPair, excess, pot]
  rw [← hd, hthird0, hd0, hdij]
  have hθij : θ j ≤ euclidDist (x i) (x j) - euclidDist (x i) (0, 0) := by
    rcases fin3_ne_cases (Ne.symm hij) with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  exact pair_ineq hκ hD hη (hlow i) (hupb j) hθij

/-- The probability (8.22) of the event `E'` is at most the lower limit of the conditional
probabilities of `{2M(o) ≥ 2κDη} ∩ E`. -/
theorem probE_le_degLam {κ c : ℝ} (hκ : 0 < κ) {Dm : MDisks} {ξ1 ξ2 : Pt} {η D : ℝ}
    (hD : 0 < D) (hη : 0 ≤ η) (h1 : euclidDist ξ1 (0, 0) < 1) (h2 : euclidDist ξ2 (0, 0) < 1)
    (hadm : Dm.Admissible κ c ξ1 ξ2 η D) (ω : ℝ) :
    ENNReal.ofReal (Dm.probE D) ≤ degLam κ c (vPt D ω ξ1 ξ2) (2 * κ * D * η) := by
  obtain ⟨hr, hk, hk2⟩ := hadm.limits
  have hlim := tendsto_torPi_MDisks 3 Dm hD ω hr hk hk2
  rw [← hlim.liminf_eq]
  unfold degLam
  exact liminf_le_liminf ((eventually_subset_degEv hκ hD hη h1 h2 hadm ω).mono
    fun m hm => measure_mono hm)

end WP_T7

end

end TSPConstant
