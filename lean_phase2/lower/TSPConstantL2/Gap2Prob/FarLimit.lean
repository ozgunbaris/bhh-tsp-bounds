/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Main
import TSPConstantL2.Gap2Prob.CountLimit
import TSPConstantL2.Gap2Prob.FarPalm

/-!
# G4: the pointwise upper limit of the far part

For the plane positions `v = (p₁, p₂, p₃, x)` of four marked points, the conditional expectation
of `QF` (`1{(p₁, p₂, p₃) selected} 1{x bad}`, `Tuples.lean`) over the free points of the sample
`marked (4 + m + 1) v z` has upper limit at most `farF v` (`limsup_condInt_le`, `FarPalm.lean`).

For all large samples (`eventually_Q4val_imp`): if `QF ≠ 0`, then `|p₁| < |p₂| < |p₃| < |x|`,
`coordP p₂ p₃ ∈ C` (`sTrip`, `sCoord`), no free point lies in `O = B(o, r₃)`, and the counts of the
free points in `X \ O`, `B₂ \ O`, `B₃ \ O` satisfy the event of `pBad23`:
`d₃(o) = r₃` under `sTrip` (`le_kth_of_sTrip`, `kth_le_of_sTrip`), so `p_i` good gives
`d₃(p_i) ≤ w_i` (`kth_le_of_sGood`) and at least three points in `B_i`, and `x` bad gives
`d₃(x) > g` (`lt_kth_of_bad`) and at most two points other than `x` in `X`. The probability of this
void event tends to `e^{-π r₃²} pBad23` (`tendsto_torPi_voidEv`, no truncation).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## The third nearest distance of the nearest triple -/

variable {n : ℕ}

/-- `d₃ ≤ r` at `x` when three different points other than `x` lie within `r` of it. -/
theorem kth_le_of_three {d : Fin n → Fin n → ℝ} (hn : 3 < n) {x a b e : Fin n} {r : ℝ}
    (hax : a ≠ x) (hbx : b ≠ x) (hex : e ≠ x) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (ha : d x a ≤ r) (hb : d x b ≤ r) (he : d x e ≤ r) : kth d 3 x ≤ r := by
  classical
  rw [kth_le_iff (by norm_num) hn]
  have hsub : ({a, b, e} : Finset (Fin n)) ⊆
      (Finset.univ.erase x).filter fun p => d x p ≤ r := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩, hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hex, Finset.mem_univ _⟩, he⟩
  have hcard : ({a, b, e} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hae]),
      Finset.card_insert_of_notMem (by simp [hbe]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- Under `sTrip`, `d₃(τ 0) ≤ d(τ 0, τ 3)`. -/
theorem kth_le_of_sTrip {d : Fin n → Fin n → ℝ} {τ : Tuple 3 n} (h : sTrip d τ) (hn : 3 < n) :
    kth d 3 (τ 0) ≤ d (τ 0) (τ 3) :=
  kth_le_of_three hn (τ.injective.ne (by decide : (1 : Fin 4) ≠ 0))
    (τ.injective.ne (by decide : (2 : Fin 4) ≠ 0)) (τ.injective.ne (by decide : (3 : Fin 4) ≠ 0))
    (τ.injective.ne (by decide : (1 : Fin 4) ≠ 2)) (τ.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (τ.injective.ne (by decide : (2 : Fin 4) ≠ 3)) (h.1.trans h.2.1).le h.2.1.le le_rfl

/-- Under `sTrip`, `d(τ 0, τ 3) ≤ d₃(τ 0)`: only `τ 1`, `τ 2` lie closer to `τ 0` than `τ 3`. -/
theorem le_kth_of_sTrip {d : Fin n → Fin n → ℝ} {τ : Tuple 3 n} (h : sTrip d τ) (hn : 3 < n) :
    d (τ 0) (τ 3) ≤ kth d 3 (τ 0) := by
  classical
  refine le_of_forall_lt fun r hr => ?_
  by_contra hle
  rw [not_lt, kth_le_iff (by norm_num) hn] at hle
  have hsub : ((Finset.univ.erase (τ 0)).filter fun p => d (τ 0) p ≤ r) ⊆ {τ 1, τ 2} := by
    intro p hp
    obtain ⟨hp0, hpr⟩ := Finset.mem_filter.mp hp
    have hp0' := (Finset.mem_erase.mp hp0).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    have hp3 : p ≠ τ 3 := by
      rintro rfl
      exact absurd hpr (not_le.mpr hr)
    have := sTrip_min3 h p hp0' hne.1 hne.2 hp3
    linarith
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := τ 1) (b := τ 2))
  omega

/-- A good point lies within `w` of its third nearest point: `t ≤ gap` with `t > 0` and
`r₃ ≤ d₃(u)` give `d₃(p) ≤ wR κ c t a r₃`. -/
theorem kth_le_of_sGood {κ c t : ℝ} (hκ : 0 < κ) (ht : 0 < t) {d : Fin n → Fin n → ℝ}
    {u p : Fin n} {a r3 : ℝ} (hd : d u p = a) (hu : r3 ≤ kth d 3 u)
    (hg : sGood κ c t d u p) : kth d 3 p ≤ wR κ c t a r3 := by
  unfold sGood gap pot at hg
  rw [kth_three] at hu ⊢
  rw [le_max_iff] at hg
  rcases hg with hg | hg
  · rw [hd] at hg
    have h1 : κ * r3 ≤ κ * third d u := mul_le_mul_of_nonneg_left hu hκ.le
    have h3 : κ * wR κ c t a r3 = a - c - t - κ * r3 := by
      unfold wR
      field_simp
    have h4 : κ * third d p ≤ κ * wR κ c t a r3 := by linarith
    exact le_of_mul_le_mul_left h4 hκ
  · exact absurd hg (not_le.mpr ht)

/-- A bad point has its third nearest point beyond `g`: `gap < t` and `d₃(u) ≤ r₃` give
`wR κ c t a r₃ < d₃(p)`. -/
theorem lt_kth_of_bad {κ c t : ℝ} (hκ : 0 < κ) {d : Fin n → Fin n → ℝ} {u p : Fin n}
    {a r3 : ℝ} (hd : d u p = a) (hu : kth d 3 u ≤ r3) (hb : gap d (pot κ c d) u p < t) :
    wR κ c t a r3 < kth d 3 p := by
  unfold gap pot at hb
  rw [kth_three] at hu ⊢
  have hb' := (le_max_left _ _).trans_lt hb
  rw [hd] at hb'
  have h1 : κ * third d u ≤ κ * r3 := mul_le_mul_of_nonneg_left hu hκ.le
  have h3 : κ * wR κ c t a r3 = a - c - t - κ * r3 := by
    unfold wR
    field_simp
  have h4 : κ * wR κ c t a r3 < κ * third d p := by linarith
  exact lt_of_mul_lt_mul_left h4 hκ.le

/-! ## Known points of four marked points -/

theorem card_filter_four {a b c e : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (P : Fin 5 → Prop) [DecidablePred P] :
    (({a, b, c, e} : Finset (Fin 5)).filter P).card = (if P a then 1 else 0) +
      (if P b then 1 else 0) + (if P c then 1 else 0) + (if P e then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac, hae]),
    Finset.sum_insert (by simp [hbc, hbe]), Finset.sum_insert (by simp [hce]),
    Finset.sum_singleton]
  ring

open Classical in
theorem known_four_ite (a b c e : Pt) (A : Set Pt) :
    known [a, b, c, e] A = (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
      (if c ∈ A then 1 else 0) + (if e ∈ A then 1 else 0) := by
  rw [known_cons a, known_cons b, known_cons c, known_singleton, known_singleton, known_singleton,
    known_singleton]
  ring

theorem markedCount_eq_known4 (v : Fin 4 → Pt) {i a b c e : Fin 5}
    (he : Finset.univ.erase i = {a, b, c, e}) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (w : ℝ) :
    markedCount v i w = known [markedPos v a, markedPos v b, markedPos v c, markedPos v e]
      (cdisk (markedPos v i) w) := by
  classical
  have hP : ∀ q, (euclidDist (markedPos v i) (markedPos v q) ≤ w) ↔
      (markedPos v q ∈ cdisk (markedPos v i) w) := by
    intro q
    rw [BHHBounds.euclidDist_symm]
    rfl
  unfold markedCount
  rw [he, card_filter_four hab hac hae hbc hbe hce, known_four_ite, if_congr (hP a) rfl rfl,
    if_congr (hP b) rfl rfl, if_congr (hP c) rfl rfl, if_congr (hP e) rfl rfl]

theorem markedCount4_two (v : Fin 4 → Pt) (w : ℝ) :
    markedCount v 2 w = known [(0, 0), v 0, v 2, v 3] (cdisk (v 1) w) := by
  have he : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known4 v (i := 2) (a := 0) (b := 1) (c := 3) (e := 4) he (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

theorem markedCount4_three (v : Fin 4 → Pt) (w : ℝ) :
    markedCount v 3 w = known [(0, 0), v 0, v 1, v 3] (cdisk (v 2) w) := by
  have he : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known4 v (i := 3) (a := 0) (b := 1) (c := 2) (e := 4) he (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

theorem markedCount4_four (v : Fin 4 → Pt) (w : ℝ) :
    markedCount v 4 w = known [(0, 0), v 0, v 1, v 2] (cdisk (v 3) w) := by
  have he : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known4 v (i := 4) (a := 0) (b := 1) (c := 2) (e := 3) he (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) w

/-! ## The void event of `pBad23` -/

/-- The sets `X`, `B₂`, `B₃` of `pBad23` at the plane positions `v = (p₁, p₂, p₃, x)`. -/
def badS (κ c t : ℝ) (v : Fin 4 → Pt) : Fin 3 → Set Pt :=
  ![cdisk (v 3) (wR κ c t (nrm (v 3)) (nrm (v 2))), cdisk (v 1) (wR κ c t (nrm (v 1)) (nrm (v 2))),
    cdisk (v 2) (wR κ c t (nrm (v 2)) (nrm (v 2)))]

/-- The event of `pBad23`: `x` bad, `p₂` and `p₃` good. -/
def badE (κ c t : ℝ) (v : Fin 4 → Pt) (N : Fin 3 → ℕ) : Prop :=
  N 0 + known [(0, 0), v 0, v 1, v 2] (badS κ c t v 0) ≤ 2 ∧
    3 ≤ N 1 + known [(0, 0), v 0, v 2, v 3] (badS κ c t v 1) ∧
    3 ≤ N 2 + known [(0, 0), v 0, v 1, v 3] (badS κ c t v 2)

theorem pBad23_eq_badE (κ c t : ℝ) (v : Fin 4 → Pt) :
    pBad23 κ c t (v 0) (v 1) (v 2) (v 3) =
      atomProb (badS κ c t v) (cdisk (0, 0) (nrm (v 2))) (badE κ c t v) := rfl

/-- The void event of the free points: none in `O = B(o, |p₃|)`, counts in `badE`. -/
def badEv (κ c t : ℝ) (v : Fin 4 → Pt) (m : ℕ) : Set (Fin m → Tor) :=
  cntSet 4 (voidAtoms (badS κ c t v) (cdisk (0, 0) (nrm (v 2))))
    (voidSet {k | badE κ c t v (setCount k)}) m

theorem measurableSet_badS (κ c t : ℝ) (v : Fin 4 → Pt) (j : Fin 3) :
    MeasurableSet (badS κ c t v j) := by
  fin_cases j <;> exact measurableSet_cdisk' _ _

theorem isBounded_badS (κ c t : ℝ) (v : Fin 4 → Pt) (j : Fin 3) :
    Bornology.IsBounded (badS κ c t v j) := by
  fin_cases j <;> exact WP_P5c.isBounded_cdisk _ _

/-- The conditions on the plane positions: `|p₁| < |p₂| < |p₃| < |x|` and `coordP p₂ p₃ ∈ C`. -/
def cond4 (C : Set (ℝ × ℝ × ℝ)) (v : Fin 4 → Pt) : Prop :=
  nrm (v 0) < nrm (v 1) ∧ nrm (v 1) < nrm (v 2) ∧ coordP (v 1) (v 2) ∈ C ∧ nrm (v 2) < nrm (v 3)

/-- `countIn` of a set equals `countIn` of the set without `O` when no point lies in `O`. -/
theorem countIn_sdiff_of_zero {m : ℕ} (z : Fin m → Tor) (S T : Set Tor) (h0 : countIn z T = 0) :
    countIn z S = countIn z (S \ T) := by
  have h := WP_P5c.countIn_inter_add_sdiff z S T
  have h1 := WP_P5c.countIn_le_of_subset z (inter_subset_right (s := S) (t := T))
  omega

/-- **The selected far configurations lie in the void event** for all large samples. -/
theorem eventually_Q4val_imp {κ c t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (C : Set (ℝ × ℝ × ℝ))
    (v : Fin 4 → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      sSel κ c t C (Dn (marked (4 + m + 1) v z)) (Fin.castSuccEmb.trans (stdTuple 4 m)) →
      gap (Dn (marked (4 + m + 1) v z)) (pot κ c (Dn (marked (4 + m + 1) v z)))
        (stdTuple 4 m 0) (stdTuple 4 m 4) < t →
      cond4 C v ∧ z ∈ badEv κ c t v m := by
  set r3 := nrm (v 2) with hr3
  set O : Set Pt := cdisk (0, 0) r3 with hO
  set w2 := wR κ c t (nrm (v 1)) r3 with hw2
  set w3 := wR κ c t (nrm (v 2)) r3 with hw3
  set g := wR κ c t (nrm (v 3)) r3 with hg
  filter_upwards [eventually_Dn_marked 4 v, eventually_lt_kth_marked_iff 4 3 (by norm_num) v 2 w2,
    eventually_lt_kth_marked_iff 4 3 (by norm_num) v 3 w3,
    eventually_lt_kth_marked_iff 4 3 (by norm_num) v 4 g] with m hD hk2 hk3 hk4 z hsel hbad
  set d := Dn (marked (4 + m + 1) v z) with hd
  set σ : Tuple 3 (4 + m + 1) := Fin.castSuccEmb.trans (stdTuple 4 m) with hσ
  have e : ∀ l : Fin 4, d (stdTuple 4 m 0) (stdTuple 4 m l.succ) = nrm (v l) := by
    intro l
    rw [hd, hD z 0 l.succ, euclidDist_markedPos_zero]
  have e1 : d (σ 0) (σ 1) = nrm (v 0) := e 0
  have e2 : d (σ 0) (σ 2) = nrm (v 1) := e 1
  have e3 : d (σ 0) (σ 3) = nrm (v 2) := e 2
  have e4 : d (stdTuple 4 m 0) (stdTuple 4 m 4) = nrm (v 3) := e 3
  have e23 : d (σ 2) (σ 3) = euclidDist (v 1) (v 2) := hD z 2 3
  obtain ⟨htrip, hcoord, hg2, hg3⟩ := hsel
  have hn : 3 < 4 + m + 1 := by omega
  -- the order of the norms and the void set
  have h01 : nrm (v 0) < nrm (v 1) := by
    calc nrm (v 0) = d (σ 0) (σ 1) := e1.symm
      _ < d (σ 0) (σ 2) := htrip.1
      _ = nrm (v 1) := e2
  have h12 : nrm (v 1) < nrm (v 2) := by
    calc nrm (v 1) = d (σ 0) (σ 2) := e2.symm
      _ < d (σ 0) (σ 3) := htrip.2.1
      _ = nrm (v 2) := e3
  have h23 : nrm (v 2) < nrm (v 3) := by
    have hx := htrip.2.2 (stdTuple 4 m 4) fun i h =>
      (Fin.castSucc_lt_last i).ne ((stdTuple 4 m).injective h)
    calc nrm (v 2) = d (σ 0) (σ 3) := e3.symm
      _ < d (σ 0) (stdTuple 4 m 4) := hx
      _ = nrm (v 3) := e4
  have h0 : countIn z (torLift (4 + m + 1) ⁻¹' O) = 0 := by
    refine (countIn_eq_zero_iff z _).mpr fun j hj => ?_
    have hj' := htrip.2.2 (WP_P6.freeIdx 4 m j) fun i h =>
      WP_P6.freeIdx_ne_stdTuple 4 m j (Fin.castSucc i) h.symm
    have hfree : d (σ 0) (WP_P6.freeIdx 4 m j) =
        euclidDist (torLift (4 + m + 1) (z j)) (0, 0) := Dn_marked_free v z j
    rw [e3, hfree] at hj'
    exact absurd hj (not_le.mpr hj')
  -- the coordinates
  have hcoordP : coordP (v 1) (v 2) ∈ C := by
    have hsc : sCoord d σ = coordP (v 1) (v 2) := by
      unfold sCoord coordP
      rw [e2, e3, e23]
    rw [← hsc]
    exact hcoord
  -- `d₃(o) = r₃`
  have hle_o : r3 ≤ kth d 3 (σ 0) := by
    have h := le_kth_of_sTrip htrip hn
    rw [e3] at h
    exact h
  have hge_o : kth d 3 (σ 0) ≤ r3 := by
    have h := kth_le_of_sTrip htrip hn
    rw [e3] at h
    exact h
  -- `p₂`, `p₃` good and `x` bad as counts
  have hc2 : 3 ≤ countIn z (torLift (4 + m + 1) ⁻¹' (badS κ c t v 1 \ O)) +
      known [(0, 0), v 0, v 2, v 3] (badS κ c t v 1) := by
    have hk : kth d 3 (stdTuple 4 m 2) ≤ w2 := kth_le_of_sGood hκ ht e2 hle_o hg2
    have h : 3 ≤ markedCount v 2 w2 + countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 1) w2) :=
      not_lt.mp fun hlt => absurd ((hk2 z).mpr hlt) (not_lt.mpr hk)
    rw [markedCount4_two] at h
    have hs := countIn_sdiff_of_zero z (torLift (4 + m + 1) ⁻¹' cdisk (v 1) w2)
      (torLift (4 + m + 1) ⁻¹' O) h0
    change 3 ≤ countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 1) w2 \ torLift (4 + m + 1) ⁻¹' O) +
      known [(0, 0), v 0, v 2, v 3] (cdisk (v 1) w2)
    have h' : 3 ≤ known [(0, 0), v 0, v 2, v 3] (cdisk (v 1) w2) +
        countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 1) w2) := h
    omega
  have hc3 : 3 ≤ countIn z (torLift (4 + m + 1) ⁻¹' (badS κ c t v 2 \ O)) +
      known [(0, 0), v 0, v 1, v 3] (badS κ c t v 2) := by
    have hk : kth d 3 (stdTuple 4 m 3) ≤ w3 := kth_le_of_sGood hκ ht e3 hle_o hg3
    have h : 3 ≤ markedCount v 3 w3 + countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 2) w3) :=
      not_lt.mp fun hlt => absurd ((hk3 z).mpr hlt) (not_lt.mpr hk)
    rw [markedCount4_three] at h
    have hs := countIn_sdiff_of_zero z (torLift (4 + m + 1) ⁻¹' cdisk (v 2) w3)
      (torLift (4 + m + 1) ⁻¹' O) h0
    change 3 ≤ countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 2) w3 \ torLift (4 + m + 1) ⁻¹' O) +
      known [(0, 0), v 0, v 1, v 3] (cdisk (v 2) w3)
    have h' : 3 ≤ known [(0, 0), v 0, v 1, v 3] (cdisk (v 2) w3) +
        countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 2) w3) := h
    omega
  have hcX : countIn z (torLift (4 + m + 1) ⁻¹' (badS κ c t v 0 \ O)) +
      known [(0, 0), v 0, v 1, v 2] (badS κ c t v 0) ≤ 2 := by
    have hk' : g < kth d 3 (stdTuple 4 m 4) := lt_kth_of_bad hκ e4 hge_o hbad
    have hk : markedCount v 4 g + countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 3) g) < 3 :=
      (hk4 z).mp hk'
    rw [markedCount4_four] at hk
    have hs := WP_P5c.countIn_le_of_subset z
      (sdiff_subset (s := torLift (4 + m + 1) ⁻¹' cdisk (v 3) g) (t := torLift (4 + m + 1) ⁻¹' O))
    change countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 3) g \ torLift (4 + m + 1) ⁻¹' O) +
      known [(0, 0), v 0, v 1, v 2] (cdisk (v 3) g) ≤ 2
    have h' : known [(0, 0), v 0, v 1, v 2] (cdisk (v 3) g) +
        countIn z (torLift (4 + m + 1) ⁻¹' cdisk (v 3) g) < 3 := hk
    omega
  exact ⟨⟨h01, h12, hcoordP, h23⟩, mem_cntSet_voidSet h0 ⟨hcX, hc2, hc3⟩⟩

/-! ## The upper limit -/

/-- The value of `farF` under the conditions: `e^{-|O|}` times the `atomLaw` probability. -/
theorem farF_eq_of_cond {κ c t : ℝ} {C : Set (ℝ × ℝ × ℝ)} {v : Fin 4 → Pt} (hc : cond4 C v) :
    farF κ c t C v = ENNReal.ofReal (Real.exp (-area (cdisk (0, 0) (nrm (v 2))))) *
      atomLaw (badS κ c t v) (cdisk (0, 0) (nrm (v 2))) {k | badE κ c t v (setCount k)} := by
  obtain ⟨h01, h12, hC, h23⟩ := hc
  unfold farF
  rw [if_pos ⟨h01, h12, hC⟩, if_pos h23, pBad23_eq_badE, area_cdisk _ (nrm_nonneg _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **The pointwise upper limit of G4**: the conditional expectation of `QF` has upper limit at
most `farF v`. -/
theorem limsup_condInt_le {κ c t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (C : Set (ℝ × ℝ × ℝ))
    (v : Fin 4 → Pt) :
    limsup (fun m : ℕ =>
      ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m) atTop ≤
      farF κ c t C v := by
  classical
  have hQ : ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ≤
        (badEv κ c t v m).indicator 1 z ∧
      (¬ cond4 C v → QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) = 0) := by
    filter_upwards [eventually_Q4val_imp (c := c) hκ ht C v] with m hm z
    unfold QF Q4val
    by_cases hs : sSel κ c t C (Dn (marked (4 + m + 1) v z))
        (Fin.castSuccEmb.trans (stdTuple 4 m)) ∧
        gap (Dn (marked (4 + m + 1) v z)) (pot κ c (Dn (marked (4 + m + 1) v z)))
          ((Fin.castSuccEmb.trans (stdTuple 4 m)) 0) (stdTuple 4 m (Fin.last 4)) < t
    · obtain ⟨hcv, hz⟩ := hm z hs.1 hs.2
      rw [if_pos hs, ENNReal.ofReal_one, indicator_of_mem hz]
      exact ⟨le_rfl, fun hn => absurd hcv hn⟩
    · rw [if_neg hs, ENNReal.ofReal_zero]
      exact ⟨zero_le, fun _ => rfl⟩
  by_cases hc : cond4 C v
  · have hmeas : ∀ m, MeasurableSet (badEv κ c t v m) := fun m =>
      measurableSet_cntSet 4 (measurableSet_voidAtoms (measurableSet_badS κ c t v)
        (measurableSet_cdisk' _ _)) _ m
    have hlim := tendsto_torPi_voidEv 4 (measurableSet_badS κ c t v) (isBounded_badS κ c t v)
      (measurableSet_cdisk' (0, 0) (nrm (v 2))) (WP_P5c.isBounded_cdisk _ _) (badE κ c t v)
    rw [farF_eq_of_cond hc, ← hlim.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [hQ] with m hm
    calc ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m
        ≤ ∫⁻ z, (badEv κ c t v m).indicator 1 z ∂torPi m := lintegral_mono fun z => (hm z).1
      _ = torPi m (badEv κ c t v m) := lintegral_indicator_one (hmeas m)
  · have h0 : ∀ᶠ m : ℕ in atTop,
        ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m ≤ 0 := by
      filter_upwards [hQ] with m hm
      rw [lintegral_congr fun z => (hm z).2 hc, lintegral_zero]
    calc limsup (fun m : ℕ =>
          ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m) atTop
        ≤ limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop := limsup_le_limsup h0
      _ = 0 := limsup_const 0
      _ ≤ farF κ c t C v := zero_le

end Gap2

end

end TSPConstantL2
