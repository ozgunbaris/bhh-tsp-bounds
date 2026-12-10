/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.DecSum
import TSPConstant.Upper.Spur.StripSpur.Dec
import TSPConstant.Upper.Spur.Class.Void

/-!
# The law of the spur classes

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Lemma 9.13(a) `ub:lem:spurclass`). Under the
decoupled law of a neighbour (independent Poisson families in the windows of the pieces, file
`Compact`), the spur classes `decJ` of the designated vertices are independent, and the spur
class of a vertex with the row `ρ` has the law `spurW ρ` (`R_j - R_{j-1}`).

* `winMean_void`: a Poisson family in a window misses a set `C` with probability
  `exp(-area(C ∩ window))`;
* `volume_cset`: the area of the qualifying points of a piece is `pieceArea`;
* `prod_blk_noQ`, `prod_blk_winMean`: the event "no point of the pieces of `u` qualifies at the
  level `i`" is a product over the windows of the pieces, with probability `1 - R_i`;
* `decSum_law`: the law of the spur classes of the vertices of one direction;
* `decSum_two_law`: the law of the spur classes read in the two neighbours (`rowWAt`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt)
open BHHBounds.Upper (poissonProb)

noncomputable section

/-! ## The void probability of a window -/

theorem winLaw_toReal (G : StripGrid) {c : ℝ} (hc : 0 < c) {C : Set Pt} (hC : MeasurableSet C) :
    G.h * c * (winLaw G c C).toReal = (volume (C ∩ Ioc 0 c ×ˢ Ico 0 G.h)).toReal := by
  unfold winLaw StripGrid.heightLaw ProbabilityTheory.cond
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply hC, Real.volume_Ioc, Real.volume_Ico, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal G.h_pos.le]
  have := G.h_pos
  field_simp

open Classical in
/-- **The void probability of a window** (Lemma 9.13(a)): a Poisson family of mean `h c` of
points with the law `winLaw G c` misses the set `C` with probability
`exp(-area(C ∩ (0, c] × [0, h)))`. -/
theorem winMean_void (G : StripGrid) {c : ℝ} (hc : 0 ≤ c) {C : Set Pt} (hC : MeasurableSet C) :
    winMean G c (fun n (yv : Fin n → Pt) => if ∀ l, yv l ∉ C then 1 else 0) =
      ENNReal.ofReal (Real.exp (-(volume (C ∩ Ioc 0 c ×ˢ Ico 0 G.h)).toReal)) := by
  classical
  have hind : ∀ n, (fun yv : Fin n → Pt => if ∀ l, yv l ∉ C then (1 : ℝ≥0∞) else 0) =
      (Set.pi Set.univ fun _ => Cᶜ).indicator 1 := by
    intro n
    funext yv
    simp only [Set.indicator, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_compl_iff,
      Pi.one_apply]
  unfold winMean
  simp_rw [hind, lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hC.compl)]
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    have hE : (Ioc (0 : ℝ) 0 ×ˢ Ico 0 G.h) = ∅ := by simp
    rw [hE, Set.inter_empty, measure_empty, ENNReal.toReal_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, tsum_eq_single 0]
    · simp [poissonProb]
    · intro n hn
      simp [poissonProb, hn]
  · have hne : (volume : Measure ℝ) (Ioc 0 c) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have htop : (volume : Measure ℝ) (Ioc 0 c) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have := cond_isProbabilityMeasure_of_finite hne htop
    have := WP_U1.isProbabilityMeasure_heightLaw G
    have : IsProbabilityMeasure (winLaw G c) := by
      unfold winLaw
      infer_instance
    rw [WP_U6a.tsum_poissonProb_void (winLaw G c) hC (mul_pos G.h_pos hpos),
      winLaw_toReal G hpos hC]

theorem winMean_zero (G : StripGrid) (c : ℝ) :
    winMean G c (fun (n : ℕ) (_ : Fin n → Pt) => (0 : ℝ≥0∞)) = 0 := by
  unfold winMean
  simp

variable (Q : SpurProblem)

/-- The area of the points of a window that qualify for a piece is the area of the piece set:
the reflection `y ↦ h - y` below the strip preserves the area, and the lines `y = 0`, `y = h`
have no area. -/
theorem volume_lam_inter (ρ : Row Q.G) (p : Fin (ρ.e + 1)) (θ : ℝ) (up : Bool) :
    volume ((fun z : Pt => (z.1, lamOf Q.G up z.2)) ⁻¹' pieceSet Q ρ p θ ∩
      Ioc 0 (Q.G.q (ρ.gaps p)) ×ˢ Ico 0 Q.G.h) = volume (pieceSet Q ρ p θ) := by
  have hsub : ∀ z ∈ pieceSet Q ρ p θ, z.1 ∈ Ioc 0 (Q.G.q (ρ.gaps p)) ∧ z.2 ∈ Icc 0 Q.G.h :=
    fun z hz => ⟨hz.1, hz.2.1⟩
  have hnull : ∀ a : ℝ, volume ((univ : Set ℝ) ×ˢ ({a} : Set ℝ)) = 0 := by
    intro a
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  cases up
  · have hmp : MeasurePreserving (Prod.map id (fun y : ℝ => Q.G.h - y))
        (volume : Measure Pt) volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume Q.G.h)
    have hset : (fun z : Pt => (z.1, lamOf Q.G false z.2)) ⁻¹' pieceSet Q ρ p θ ∩
        Ioc 0 (Q.G.q (ρ.gaps p)) ×ˢ Ico 0 Q.G.h =
        Prod.map id (fun y : ℝ => Q.G.h - y) ⁻¹'
          (pieceSet Q ρ p θ \ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))) := by
      ext z
      simp only [lamOf, Bool.false_eq_true, ite_false, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_Ioc, Set.mem_Ico, Prod.map, id]
      constructor
      · rintro ⟨hz, -, h1, h2⟩
        exact ⟨hz, by linarith⟩
      · rintro ⟨hz, hne⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsub _ hz
        refine ⟨hz, ⟨h1, h2⟩, by linarith, ?_⟩
        rcases lt_or_eq_of_le (show z.2 ≤ Q.G.h by linarith) with h | h
        · exact h
        · exact absurd (by rw [h]; ring) hne
    rw [hset, hmp.measure_preimage ((measurableSet_pieceSet Q ρ p θ).diff
      (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet,
      measure_sdiff_null (hnull 0)]
  · have hset : (fun z : Pt => (z.1, lamOf Q.G true z.2)) ⁻¹' pieceSet Q ρ p θ ∩
        Ioc 0 (Q.G.q (ρ.gaps p)) ×ˢ Ico 0 Q.G.h =
        pieceSet Q ρ p θ \ ((univ : Set ℝ) ×ˢ ({Q.G.h} : Set ℝ)) := by
      ext z
      simp only [lamOf, ite_true, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_Ioc, Set.mem_Ico]
      constructor
      · rintro ⟨hz, -, -, h2⟩
        exact ⟨hz, h2.ne⟩
      · rintro ⟨hz, hne⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsub _ hz
        exact ⟨hz, ⟨h1, h2⟩, h3, lt_of_le_of_ne h4 hne⟩
    rw [hset, measure_sdiff_null (hnull _)]

theorem volume_cset {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u : ℕ} {ρ : Row Q.G}
    (hr : rowAt Q gs ys u = some ρ) {p : ℕ} (hp : p < ρ.e + 1) (j : ℕ) :
    volume (cset Q gs ys u j p ∩ Ioc 0 (Q.G.q (ρ.gaps ⟨p, hp⟩)) ×ˢ Ico 0 Q.G.h) =
      volume (pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j)) := by
  have hc : cset Q gs ys u j p =
      (fun z : Pt => (z.1, lamOf Q.G (upOf Q ρ) z.2)) ⁻¹' pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j) := by
    ext z
    unfold cset
    rw [hr]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
  rw [hc]
  exact volume_lam_inter Q ρ ⟨p, hp⟩ _ _

/-! ## No qualifying point at a level -/

open Classical in
/-- The indicator that no point of a family of the window of the piece `p` of `u` qualifies at
the level `i` (`1` at the level `0`, `0` above `N_θ`). -/
def noQ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u i p n : ℕ) (yv : Fin n → Pt) : ℝ≥0∞ :=
  if 1 ≤ i ∧ i ≤ Q.P.Nθ then (if ∀ l, yv l ∉ cset Q gs ys u i p then 1 else 0)
  else if i = 0 then 1 else 0

theorem noQ_le_one (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u i p n : ℕ)
    (yv : Fin n → Pt) : noQ Q gs ys u i p n yv ≤ 1 := by
  unfold noQ
  split_ifs <;> simp

theorem measurable_noQ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u i p n : ℕ) :
    Measurable (noQ Q gs ys u i p n) := by
  classical
  unfold noQ
  split_ifs
  · refine Measurable.ite ?_ measurable_const measurable_const
    have : {yv : Fin n → Pt | ∀ l, yv l ∉ cset Q gs ys u i p} =
        Set.pi Set.univ fun _ => (cset Q gs ys u i p)ᶜ := by
      ext yv
      simp
    rw [this]
    exact MeasurableSet.univ_pi fun _ => (measurableSet_cset Q gs ys u i p).compl
  · exact measurable_const
  · exact measurable_const

theorem cset_mono (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u p : ℕ) {i i' : ℕ}
    (hi : 1 ≤ i) (hii : i ≤ i') (hi' : i' ≤ Q.P.Nθ) :
    cset Q gs ys u i p ⊆ cset Q gs ys u i' p := by
  have hθ : Q.P.θ i ≤ Q.P.θ i' :=
    Q.P.θ_strictMono.monotoneOn ⟨hi, by omega⟩ ⟨by omega, hi'⟩ hii
  unfold cset
  rcases rowAt Q gs ys u with _ | ρ
  · exact fun _ h => h
  · rintro z ⟨hp, h1, h2, h3⟩
    exact ⟨hp, h1, h2, h3.trans hθ⟩

theorem noQ_anti (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u J p n : ℕ)
    (yv : Fin n → Pt) : noQ Q gs ys u J p n yv ≤ noQ Q gs ys u (J - 1) p n yv := by
  classical
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact le_rfl
  by_cases hJN : J ≤ Q.P.Nθ
  · by_cases hJ1 : J - 1 = 0
    · have h1 : noQ Q gs ys u (J - 1) p n yv = 1 := by
        unfold noQ
        rw [hJ1]
        simp
      rw [h1]
      exact noQ_le_one Q gs ys u J p n yv
    · unfold noQ
      rw [ite_eq_left (show 1 ≤ J ∧ J ≤ Q.P.Nθ from ⟨hJ, hJN⟩),
        ite_eq_left (show 1 ≤ J - 1 ∧ J - 1 ≤ Q.P.Nθ from ⟨by omega, by omega⟩)]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        push Not at h2
        obtain ⟨l, hl⟩ := h2
        exact h1 l (cset_mono Q gs ys u p (by omega) (by omega) hJN hl)
      · exact zero_le
      · exact le_rfl
  · have h0 : noQ Q gs ys u J p n yv = 0 := by
      unfold noQ
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h0]
    exact zero_le

/-! ## The blocks of the pieces -/

variable {K : ℕ}

/-- The windows of the pieces `u, ..., u + e` of a vertex `u` with extension `e`. -/
def blk (u e : ℕ) : Finset (Fin K) := Finset.univ.filter fun v => u ≤ v.val ∧ v.val ≤ u + e

theorem prod_blk {M : Type*} [CommMonoid M] {u e : ℕ} (h : u + e < K) (F : Fin K → M) :
    ∏ v ∈ blk (K := K) u e, F v = ∏ p : Fin (e + 1), F ⟨u + p.val, by omega⟩ := by
  refine Finset.prod_bij' (fun v hv => (⟨v.val - u, by
      have := (Finset.mem_filter.mp hv).2
      omega⟩ : Fin (e + 1)))
    (fun p _ => (⟨u + p.val, by omega⟩ : Fin K)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_univ _
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Nat.le_add_right _ _
    · have := p.isLt
      dsimp only
      omega
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    exact Fin.ext (by dsimp only; omega)
  · intro p _
    exact Fin.ext (by dsimp only; omega)
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    congr 1
    exact Fin.ext (by dsimp only; omega)

theorem decJ_pos (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : 1 ≤ decJ Q gs ys k y u := by
  unfold decJ
  by_cases hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty
  · exact (natFindD_spec hex).1.1
  · rw [natFindD_of_not hex]
    omega

theorem decJ_le (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : decJ Q gs ys k y u ≤ Q.P.Nθ + 1 := by
  unfold decJ
  by_cases hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty
  · have := (natFindD_spec (c := Q.P.Nθ + 1) hex).1.2
    omega
  · rw [natFindD_of_not hex]

/-- A qualifying point at a level `i ≤ N_θ` exists exactly when the spur class is at most `i`. -/
theorem exists_relQual_iff (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ Q.P.Nθ) :
    (∃ p, (relQual Q gs ys k y u i p).Nonempty) ↔ decJ Q gs ys k y u ≤ i := by
  constructor
  · intro h
    exact natFindD_le ⟨⟨hi, hiN⟩, h⟩
  · intro h
    have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty := by
      by_contra hno
      have : decJ Q gs ys k y u = Q.P.Nθ + 1 := natFindD_of_not hno
      omega
    have hspec : (1 ≤ decJ Q gs ys k y u ∧ decJ Q gs ys k y u ≤ Q.P.Nθ) ∧
        ∃ p, (relQual Q gs ys k y u (decJ Q gs ys k y u) p).Nonempty := natFindD_spec hex
    obtain ⟨⟨h1, -⟩, p, z, hz1, hz2⟩ := hspec
    exact ⟨p, z, hz1, cset_mono Q gs ys u p h1 h hiN hz2⟩

/-- The product over the windows of the pieces of `u` of the indicators `noQ` at the level `i`
is the indicator that the spur class of `u` exceeds `i`. -/
theorem prod_blk_noQ {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u : ℕ} {ρ : Row Q.G}
    (hr : rowAt Q gs ys u = some ρ) (huK : u + ρ.e < K) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (i : ℕ) :
    ∏ v ∈ blk (K := K) u ρ.e, noQ Q gs ys u i (v.val - u) (k v) (y v) =
      if i < decJ Q gs ys k y u then 1 else 0 := by
  classical
  have hD1 := decJ_pos Q gs ys k y u
  have hDN := decJ_le Q gs ys k y u
  have hmem : (⟨u, by omega⟩ : Fin K) ∈ blk (K := K) u ρ.e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.le_add_right _ _⟩
  by_cases hi : 1 ≤ i ∧ i ≤ Q.P.Nθ
  · have h1 : ∀ v : Fin K, noQ Q gs ys u i (v.val - u) (k v) (y v) =
        if ∀ l, y v l ∉ cset Q gs ys u i (v.val - u) then 1 else 0 := by
      intro v
      unfold noQ
      rw [ite_eq_left hi]
    simp_rw [h1]
    rw [Finset.prod_boole]
    have hiff : (∀ v ∈ blk (K := K) u ρ.e, ∀ l, y v l ∉ cset Q gs ys u i (v.val - u)) ↔
        i < decJ Q gs ys k y u := by
      rw [← not_le, ← exists_relQual_iff Q gs ys k y u hi.1 hi.2]
      constructor
      · rintro h ⟨p, z, ⟨hK, l, rfl⟩, hc⟩
        have hp : p < ρ.e + 1 := by
          unfold cset at hc
          rw [hr] at hc
          exact hc.1
        have hv : (⟨u + p, hK⟩ : Fin K) ∈ blk (K := K) u ρ.e :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
            show u + p ≤ u + ρ.e by omega⟩
        have h' := h _ hv l
        simp only [Nat.add_sub_cancel_left] at h'
        exact h' hc
      · intro hno v hv l hl
        have hv' := (Finset.mem_filter.mp hv).2
        apply hno
        refine ⟨v.val - u, y v l, ?_, hl⟩
        have h1 : u + (v.val - u) = v.val := by omega
        rw [h1]
        exact ⟨v.isLt, l, rfl⟩
    by_cases hc : i < decJ Q gs ys k y u
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
  · by_cases hi0 : i = 0
    · have h1 : ∀ v : Fin K, noQ Q gs ys u i (v.val - u) (k v) (y v) = 1 := by
        intro v
        unfold noQ
        rw [ite_eq_right hi, ite_eq_left hi0]
      simp_rw [h1]
      rw [Finset.prod_const_one, ite_eq_left (by omega)]
    · have h1 : noQ Q gs ys u i ((⟨u, by omega⟩ : Fin K).val - u) (k ⟨u, by omega⟩)
          (y ⟨u, by omega⟩) = 0 := by
        unfold noQ
        rw [ite_eq_right hi, ite_eq_right hi0]
      rw [Finset.prod_eq_zero hmem h1, ite_eq_right (by omega)]

/-- `1 - R_i` at the levels `i ≤ N_θ` (`1` at the level `0`), and `0` above. -/
def MQ (ρ : Row Q.G) (i : ℕ) : ℝ := if i ≤ Q.P.Nθ then 1 - Q.P.RJ ρ i else 0

theorem MQ_nonneg (ρ : Row Q.G) (i : ℕ) : 0 ≤ MQ Q ρ i := by
  unfold MQ
  split_ifs
  · linarith [WP_U6a.RJ_le_one Q.P ρ i]
  · exact le_rfl

theorem ofReal_MQ_sub (ρ : Row Q.G) (J : ℕ) :
    ENNReal.ofReal (MQ Q ρ (J - 1)) - ENNReal.ofReal (MQ Q ρ J) =
      ENNReal.ofReal (WP_U6a.spurW Q.P ρ J) := by
  rw [← ENNReal.ofReal_sub _ (MQ_nonneg Q ρ J)]
  congr 1
  unfold MQ WP_U6a.spurW
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  by_cases hJN : J ≤ Q.P.Nθ
  · rw [ite_eq_left (by omega), ite_eq_left hJN, ite_eq_left hJN]
    ring
  · rw [ite_eq_right hJN, ite_eq_right hJN, sub_zero]
    by_cases hJ1 : J = Q.P.Nθ + 1
    · rw [ite_eq_left (by omega), ite_eq_left hJ1, hJ1, Nat.add_sub_cancel]
    · rw [ite_eq_right (by omega), ite_eq_right hJ1]

/-- The probability that no point of the pieces of `u` qualifies at the level `i` is
`1 - R_i(ρ)` (Lemma 9.13(a)). -/
theorem prod_blk_winMean (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) {m n : ℕ}
    (hn : n < m) {ρ : Row Q.G} (hr : rowAt Q gs ys (Q.w + n - Q.P.d) = some ρ)
    (hup : upOf Q ρ = up) (i : ℕ) :
    ∏ v ∈ blk (K := Q.w - 1 + m) (Q.w + n - Q.P.d) ρ.e,
      winMean Q.G (winCl Q gs ys up m v.val)
        (fun n' yv => 1 * noQ Q gs ys (Q.w + n - Q.P.d) i (v.val - (Q.w + n - Q.P.d)) n' yv) =
      ENNReal.ofReal (MQ Q ρ i) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨u, hu⟩ : ∃ u, u = Q.w + n - Q.P.d := ⟨_, rfl⟩
  rw [← hu] at hr ⊢
  obtain ⟨-, hgaps, hE, -, -⟩ := rowAt_spec Q hr
  have huK : u + ρ.e < Q.w - 1 + m := by omega
  simp_rw [one_mul]
  rw [prod_blk huK]
  simp only [Nat.add_sub_cancel_left]
  have hcl : ∀ p : Fin (ρ.e + 1), winCl Q gs ys up m (u + p.val) = Q.G.q (ρ.gaps p) := by
    intro p
    have hown : Owns Q gs ys up m (u + p.val) :=
      ⟨n, hn, ρ, hu ▸ hr, hup, by omega, by have := p.isLt; omega⟩
    unfold winCl
    rw [ite_eq_left hown, hgaps p]
  simp_rw [hcl]
  by_cases hi : 1 ≤ i ∧ i ≤ Q.P.Nθ
  · classical
    have h1 : ∀ p : Fin (ρ.e + 1), winMean Q.G (Q.G.q (ρ.gaps p)) (noQ Q gs ys u i p.val) =
        ENNReal.ofReal (Real.exp (-Q.P.pieceArea ρ p (Q.P.θ i))) := by
      intro p
      have hfun : noQ Q gs ys u i p.val = fun n (yv : Fin n → Pt) =>
          if ∀ l, yv l ∉ cset Q gs ys u i p.val then 1 else 0 := by
        funext n yv
        unfold noQ
        rw [ite_eq_left hi]
      rw [hfun, winMean_void Q.G (q_nonneg Q.G _) (measurableSet_cset Q gs ys u i p.val),
        volume_cset Q hr p.isLt, pieceArea_eq]
    simp_rw [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg fun p _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    unfold MQ
    rw [ite_eq_left hi.2, WP_U6a.RJ_of_pos Q.P ρ (by omega), sub_sub_cancel]
  · by_cases hi0 : i = 0
    · have h1 : ∀ p : Fin (ρ.e + 1), noQ Q gs ys u i p.val = fun _ _ => 1 := by
        intro p
        funext n yv
        unfold noQ
        rw [ite_eq_right hi, ite_eq_left hi0]
      simp_rw [h1, winMean_one Q.G (q_nonneg Q.G _), Finset.prod_const_one]
      unfold MQ
      rw [hi0, ite_eq_left (Nat.zero_le _), WP_U6a.RJ_zero, sub_zero, ENNReal.ofReal_one]
    · have h1 : ∀ p : Fin (ρ.e + 1), noQ Q gs ys u i p.val = fun _ _ => 0 := by
        intro p
        funext n yv
        unfold noQ
        rw [ite_eq_right hi, ite_eq_right hi0]
      simp_rw [h1, winMean_zero]
      unfold MQ
      rw [ite_eq_right (by omega), ENNReal.ofReal_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) rfl

/-! ## The law of the spur classes of one direction -/

/-- The weight of the spur class `j` of the designated vertex of the step `n`: `spurW ρ j` for
its row `ρ`, and the point mass at `N_θ + 1` without a row (`WP_U6a.rowW` of the state). -/
def rowWAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (n j : ℕ) : ℝ :=
  match rowAt Q gs ys (Q.w + n - Q.P.d) with
  | some ρ => WP_U6a.spurW Q.P ρ j
  | none => if j = Q.P.Nθ + 1 then 1 else 0

theorem rowWAt_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (n j : ℕ) :
    0 ≤ rowWAt Q gs ys n j := by
  unfold rowWAt
  rcases rowAt Q gs ys (Q.w + n - Q.P.d) with _ | ρ
  · dsimp only
    split_ifs <;> norm_num
  · exact WP_U6a.spurW_nonneg Q.P ρ j

/-- The extension of the row of a vertex (`0` without a row). -/
def rowE (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u : ℕ) : ℕ :=
  match rowAt Q gs ys u with
  | some ρ => ρ.e
  | none => 0

theorem dir_cases (b : Fin Q.G.Ny) : Q.P.dir b = -1 ∨ Q.P.dir b = 0 ∨ Q.P.dir b = 1 := by
  unfold SpurParams.dir
  split_ifs <;> simp

/-- Two designated vertices of the same direction have disjoint blocks of pieces: the
extension vertices of a row have the other direction. -/
theorem lt_of_same_dir {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u u' : ℕ} (hlt : u < u')
    {ρ ρ' : Row Q.G} (hr : rowAt Q gs ys u = some ρ) (hr' : rowAt Q gs ys u' = some ρ')
    (hup : upOf Q ρ = upOf Q ρ') : u + ρ.e < u' := by
  obtain ⟨hb, -, -, hd0, hext⟩ := rowAt_spec Q hr
  obtain ⟨hb', -, -, hd0', -⟩ := rowAt_spec Q hr'
  by_contra hle
  have h1 := hext (u' - u) (by omega) (by omega)
  rw [show u + (u' - u) = u' by omega, ← hb', ← hb] at h1
  unfold upOf at hup
  rcases dir_cases Q ρ.b with h | h | h <;> rcases dir_cases Q ρ'.b with h' | h' | h' <;>
    simp_all

/-- **The law of the spur classes of one direction** (Lemma 9.13(a)): under the decoupled law
of the neighbour of direction `up`, the spur classes of the designated vertices of this
direction are independent with the laws `rowWAt`. -/
theorem decSum_law (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) (m : ℕ)
    (Jv : Fin m → ℕ) :
    decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys up m v.val)
      (fun k y => ∏ n ∈ Finset.univ.filter
          (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = up),
        if decJ Q gs ys k y (Q.w + n.val - Q.P.d) = Jv n then 1 else 0) =
      ∏ n ∈ Finset.univ.filter (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = up),
        ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n)) := by
  classical
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), S = Finset.univ.filter
      (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = up) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨pr, hpr⟩ : ∃ pr : Fin m → Prop, pr = fun n : Fin m =>
      (rowAt Q gs ys (Q.w + n.val - Q.P.d)).isSome = true := ⟨_, rfl⟩
  -- the steps without a row
  have hnone : ∀ n ∈ S.filter (fun n => ¬pr n), ∀ (k : Fin (Q.w - 1 + m) → ℕ)
      (y : (v : Fin (Q.w - 1 + m)) → Fin (k v) → Pt),
      (if decJ Q gs ys k y (Q.w + n.val - Q.P.d) = Jv n then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n)) := by
    intro n hn k y
    have hn' := (Finset.mem_filter.mp hn).2
    rw [hpr] at hn'
    have hr : rowAt Q gs ys (Q.w + n.val - Q.P.d) = none := by
      simpa using hn'
    rw [decJ_of_none Q hr]
    unfold rowWAt
    rw [hr]
    dsimp only
    by_cases h : Q.P.Nθ + 1 = Jv n
    · rw [ite_eq_left h, ite_eq_left h.symm, ENNReal.ofReal_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ENNReal.ofReal_zero]
  have hsplit : ∀ (k : Fin (Q.w - 1 + m) → ℕ) (y : (v : Fin (Q.w - 1 + m)) → Fin (k v) → Pt),
      ∏ n ∈ S, (if decJ Q gs ys k y (Q.w + n.val - Q.P.d) = Jv n then (1 : ℝ≥0∞) else 0) =
        (∏ n ∈ S.filter (fun n => ¬pr n), ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n))) *
          ∏ n ∈ S.filter pr,
            (if decJ Q gs ys k y (Q.w + n.val - Q.P.d) = Jv n then (1 : ℝ≥0∞) else 0) := by
    intro k y
    rw [← Finset.prod_filter_mul_prod_filter_not S pr, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun n hn => hnone n hn k y
  simp_rw [hsplit]
  rw [decSum_const_mul _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
    ← Finset.prod_filter_mul_prod_filter_not S pr, mul_comm]
  congr 1
  -- the steps with a row: inclusion-exclusion over the blocks of the pieces
  obtain ⟨N, hN⟩ : ∃ N, N = S.filter pr := ⟨_, rfl⟩
  rw [← hN]
  have hrowN : ∀ n ∈ N, ∃ ρ, rowAt Q gs ys (Q.w + n.val - Q.P.d) = some ρ ∧ upOf Q ρ = up := by
    intro n hn
    rw [hN] at hn
    obtain ⟨hnS, hnr⟩ := Finset.mem_filter.mp hn
    rw [hS] at hnS
    have hup := (Finset.mem_filter.mp hnS).2
    rw [hpr] at hnr
    obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp hnr
    refine ⟨ρ, hρ, ?_⟩
    unfold upAt at hup
    rw [hρ] at hup
    exact hup
  obtain ⟨bk, hbk⟩ : ∃ bk : Fin m → Finset (Fin (Q.w - 1 + m)), bk = fun n =>
      blk (Q.w + n.val - Q.P.d) (rowE Q gs ys (Q.w + n.val - Q.P.d)) := ⟨_, rfl⟩
  have hbkρ : ∀ n : Fin m, ∀ ρ, rowAt Q gs ys (Q.w + n.val - Q.P.d) = some ρ →
      bk n = blk (Q.w + n.val - Q.P.d) ρ.e := by
    intro n ρ hρ
    rw [hbk]
    dsimp only
    unfold rowE
    rw [hρ]
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Fin (Q.w - 1 + m) → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞,
      a = fun n v => noQ Q gs ys (Q.w + n.val - Q.P.d) (Jv n - 1)
        (v.val - (Q.w + n.val - Q.P.d)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin m → Fin (Q.w - 1 + m) → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞,
      b = fun n v => noQ Q gs ys (Q.w + n.val - Q.P.d) (Jv n)
        (v.val - (Q.w + n.val - Q.P.d)) := ⟨_, rfl⟩
  have hpt : ∀ (k : Fin (Q.w - 1 + m) → ℕ) (y : (v : Fin (Q.w - 1 + m)) → Fin (k v) → Pt),
      ∏ n ∈ N, (if decJ Q gs ys k y (Q.w + n.val - Q.P.d) = Jv n then (1 : ℝ≥0∞) else 0) =
        (∏ v, (fun (_ : Fin (Q.w - 1 + m)) (n : ℕ) (_ : Fin n → Pt) => (1 : ℝ≥0∞)) v (k v)
          (y v)) * ∏ n ∈ N, ((fun _ => (1 : ℝ≥0∞)) n * ∏ v ∈ bk n, a n v (k v) (y v) -
            (fun _ => (1 : ℝ≥0∞)) n * ∏ v ∈ bk n, b n v (k v) (y v)) := by
    intro k y
    rw [Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun n hn => ?_
    obtain ⟨ρ, hρ, -⟩ := hrowN n hn
    obtain ⟨-, -, hE, -, -⟩ := rowAt_spec Q hρ
    have huK : Q.w + n.val - Q.P.d + ρ.e < Q.w - 1 + m := by have := n.isLt; omega
    rw [hbkρ n ρ hρ, ha, hb]
    dsimp only
    rw [prod_blk_noQ Q hρ huK, prod_blk_noQ Q hρ huK, one_mul, one_mul]
    have hD := decJ_pos Q gs ys k y (Q.w + n.val - Q.P.d)
    split_ifs <;> simp <;> omega
  simp_rw [hpt]
  have hcl : ∀ v : Fin (Q.w - 1 + m), 0 ≤ winCl Q gs ys up m v.val := fun v =>
    winCl_nonneg Q gs ys up m v.val
  have hdis : ∀ n ∈ N, ∀ n' ∈ N, n ≠ n' → Disjoint (bk n) (bk n') := by
    intro n hn n' hn' hne
    obtain ⟨ρ, hρ, hup⟩ := hrowN n hn
    obtain ⟨ρ', hρ', hup'⟩ := hrowN n' hn'
    rw [hbkρ n ρ hρ, hbkρ n' ρ' hρ']
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := (Finset.mem_filter.mp hv').2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := lt_of_same_dir Q (u := Q.w + n.val - Q.P.d) (u' := Q.w + n'.val - Q.P.d)
        (by omega) hρ hρ' (hup.trans hup'.symm)
      omega
    · have := lt_of_same_dir Q (u := Q.w + n'.val - Q.P.d) (u' := Q.w + n.val - Q.P.d)
        (by omega) hρ' hρ (hup'.trans hup.symm)
      omega
  rw [decSum_incl_excl (G := Q.G) _ hcl bk (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => le_rfl) a b
    (fun n v n' yv => by rw [ha]; exact noQ_le_one Q gs ys _ _ _ n' yv)
    (fun n v n' yv => by rw [ha, hb]; exact noQ_anti Q gs ys _ _ _ n' yv)
    (fun n v n' => by rw [ha]; exact measurable_noQ Q gs ys _ _ _ n')
    (fun n v n' => by rw [hb]; exact measurable_noQ Q gs ys _ _ _ n')
    N hdis _ (fun _ _ _ => le_rfl) (fun _ _ => measurable_const)]
  rw [Finset.prod_eq_one fun v _ => winMean_one Q.G (hcl v), one_mul]
  refine Finset.prod_congr rfl fun n hn => ?_
  obtain ⟨ρ, hρ, hup⟩ := hrowN n hn
  rw [hbkρ n ρ hρ, ha, hb]
  dsimp only
  rw [one_mul, one_mul, prod_blk_winMean Q gs ys up n.isLt hρ hup,
    prod_blk_winMean Q gs ys up n.isLt hρ hup, ofReal_MQ_sub]
  unfold rowWAt
  rw [hρ]

/-! ## The law of the spur classes read in the two neighbours -/

/-- The spur classes read in the two neighbours: the class of a vertex is read in the
neighbour of its direction (`combJ` of the two sides `decSide`). -/
def jsDec (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (km : Fin K → ℕ)
    (ym : (v : Fin K) → Fin (km v) → Pt) (kp : Fin K → ℕ) (yp : (v : Fin K) → Fin (kp v) → Pt)
    (u : ℕ) : ℕ :=
  if upAt Q gs ys u then decJ Q gs ys kp yp u else decJ Q gs ys km ym u

theorem combJ_decSide (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (km : Fin K → ℕ) (ym : (v : Fin K) → Fin (km v) → Pt) (kp : Fin K → ℕ)
    (yp : (v : Fin K) → Fin (kp v) → Pt) :
    combJ Q gs ys (decSide Q gs ys pt km ym) (decSide Q gs ys pt kp yp) =
      jsDec Q gs ys km ym kp yp := rfl

/-- A word of spur classes of the steps as spur classes of the vertices: the designated vertex
of the step `n` is `w + n - d`. -/
def vJ (m : ℕ) (Jv : Fin m → Fin (Q.P.Nθ + 2)) (u : ℕ) : ℕ :=
  if h : u + Q.P.d - Q.w < m then (Jv ⟨u + Q.P.d - Q.w, h⟩).val else 0

theorem vJ_at {m : ℕ} (Jv : Fin m → Fin (Q.P.Nθ + 2)) (n : Fin m) :
    vJ Q m Jv (Q.w + n.val - Q.P.d) = (Jv n).val := by
  have hdw := Q.P.d_le
  have h : Q.w + n.val - Q.P.d + Q.P.d - Q.w = n.val := by omega
  unfold vJ
  rw [dite_eq_left (by rw [h]; exact n.isLt)]
  congr 2
  exact Fin.ext h

theorem measurable_ind_decJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (u j : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt =>
      if decJ Q gs ys k y u = j then (1 : ℝ≥0∞) else 0 := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurable_decJ Q gs ys k u (measurableSet_singleton j)

/-- **The law of the spur classes** (Lemma 9.13(a)) read in the two neighbours: under the
decoupled laws of the neighbour above (outer) and below (inner), the mean of a function `F` of
the spur classes of the designated vertices of the first `m` steps is the mean of `F` over the
words of spur classes with the independent weights `rowWAt`. -/
theorem decSum_two_law (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (m : ℕ)
    (F : (ℕ → ℕ) → ℝ≥0∞) (hF : ∀ js, F js ≠ ⊤)
    (hFc : ∀ js js', (∀ n < m, js (Q.w + n - Q.P.d) = js' (Q.w + n - Q.P.d)) → F js = F js') :
    decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys true m v.val) (fun kp yp =>
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
        F (jsDec Q gs ys km ym kp yp))) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
        (∏ n, ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n).val)) * F (vJ Q m Jv) := by
  classical
  -- a function of the spur classes as a sum over the words
  have hdecomp : ∀ js : ℕ → ℕ, (∀ n : Fin m, js (Q.w + n.val - Q.P.d) ≤ Q.P.Nθ + 1) →
      F js = ∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
        (∏ n, if js (Q.w + n.val - Q.P.d) = (Jv n).val then (1 : ℝ≥0∞) else 0) *
          F (vJ Q m Jv) := by
    intro js hjs
    obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Fin m → Fin (Q.P.Nθ + 2),
        J₀ = fun n => ⟨js (Q.w + n.val - Q.P.d), by have := hjs n; omega⟩ := ⟨_, rfl⟩
    rw [Finset.sum_eq_single J₀]
    · rw [Finset.prod_eq_one fun n _ => ite_eq_left (by rw [hJ₀]), one_mul]
      refine hFc _ _ fun n hn => ?_
      rw [vJ_at Q J₀ ⟨n, hn⟩, hJ₀]
    · intro Jv _ hne
      obtain ⟨n, hn⟩ : ∃ n, Jv n ≠ J₀ n := by
        by_contra h
        push Not at h
        exact hne (funext h)
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ n) ?_) _
      refine ite_eq_right fun h => hn (Fin.ext ?_)
      rw [hJ₀]
      exact h.symm
    · intro h
      exact absurd (Finset.mem_univ J₀) h
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin m),
      U = Finset.univ.filter (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = true) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin m),
      D = Finset.univ.filter (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = false) :=
    ⟨_, rfl⟩
  have hUD : ∀ g : Fin m → ℝ≥0∞, (∏ n ∈ U, g n) * ∏ n ∈ D, g n = ∏ n, g n := by
    intro g
    rw [hU, hD, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun n : Fin m => upAt Q gs ys (Q.w + n.val - Q.P.d) = true)]
    congr 1
  -- the indicators of the two neighbours
  obtain ⟨Ap, hAp⟩ : ∃ Ap : (Fin m → Fin (Q.P.Nθ + 2)) → (kp : Fin (Q.w - 1 + m) → ℕ) →
      ((v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt) → ℝ≥0∞, Ap = fun Jv kp yp =>
        ∏ n ∈ U, if decJ Q gs ys kp yp (Q.w + n.val - Q.P.d) = (Jv n).val then 1 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am : (Fin m → Fin (Q.P.Nθ + 2)) → (km : Fin (Q.w - 1 + m) → ℕ) →
      ((v : Fin (Q.w - 1 + m)) → Fin (km v) → Pt) → ℝ≥0∞, Am = fun Jv km ym =>
        ∏ n ∈ D, if decJ Q gs ys km ym (Q.w + n.val - Q.P.d) = (Jv n).val then 1 else 0 :=
    ⟨_, rfl⟩
  have hAp1 : ∀ Jv kp yp, Ap Jv kp yp ≠ ⊤ := by
    intro Jv kp yp
    rw [hAp]
    exact ENNReal.prod_ne_top fun n _ => by split_ifs <;> simp
  have hAmm : ∀ Jv km, Measurable (Am Jv km) := by
    intro Jv km
    rw [hAm]
    exact Finset.measurable_prod _ fun n _ => measurable_ind_decJ Q gs ys km _ _
  have hApm : ∀ Jv kp, Measurable (Ap Jv kp) := by
    intro Jv kp
    rw [hAp]
    exact Finset.measurable_prod _ fun n _ => measurable_ind_decJ Q gs ys kp _ _
  have hpt : ∀ kp yp km ym, F (jsDec Q gs ys km ym kp yp) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (Ap Jv kp yp * F (vJ Q m Jv)) * Am Jv km ym := by
    intro kp yp km ym
    rw [hdecomp _ fun n => by
      unfold jsDec
      split_ifs
      · exact decJ_le Q gs ys kp yp _
      · exact decJ_le Q gs ys km ym _]
    refine Finset.sum_congr rfl fun Jv _ => ?_
    rw [← hUD, hAp, hAm]
    dsimp only
    have h1 : ∏ n ∈ U, (if jsDec Q gs ys km ym kp yp (Q.w + n.val - Q.P.d) = (Jv n).val
        then (1 : ℝ≥0∞) else 0) = ∏ n ∈ U, if decJ Q gs ys kp yp (Q.w + n.val - Q.P.d) =
          (Jv n).val then 1 else 0 := by
      refine Finset.prod_congr rfl fun n hn => ?_
      rw [hU] at hn
      unfold jsDec
      rw [ite_eq_left (Finset.mem_filter.mp hn).2]
    have h2 : ∏ n ∈ D, (if jsDec Q gs ys km ym kp yp (Q.w + n.val - Q.P.d) = (Jv n).val
        then (1 : ℝ≥0∞) else 0) = ∏ n ∈ D, if decJ Q gs ys km ym (Q.w + n.val - Q.P.d) =
          (Jv n).val then 1 else 0 := by
      refine Finset.prod_congr rfl fun n hn => ?_
      rw [hD] at hn
      unfold jsDec
      rw [ite_eq_right (show ¬(upAt Q gs ys (Q.w + n.val - Q.P.d) = true) by
        rw [(Finset.mem_filter.mp hn).2]; simp)]
    rw [h1, h2]
    ring
  simp_rw [hpt]
  have hinner : ∀ (kp : Fin (Q.w - 1 + m) → ℕ) (yp : (v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt),
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
        ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (Ap Jv kp yp * F (vJ Q m Jv)) * Am Jv km ym) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), Ap Jv kp yp * (F (vJ Q m Jv) *
        ∏ n ∈ D, ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n).val)) := by
    intro kp yp
    rw [decSum_finset_sum _ fun Jv km => (hAmm Jv km).const_mul _]
    refine Finset.sum_congr rfl fun Jv _ => ?_
    rw [decSum_const_mul _ (ENNReal.mul_ne_top (hAp1 Jv kp yp) (hF _)), hAm]
    dsimp only
    rw [hD, decSum_law Q gs ys false m (fun n => (Jv n).val), ← hD]
    ring
  simp_rw [hinner]
  rw [decSum_finset_sum _ fun Jv kp => (hApm Jv kp).mul_const _]
  refine Finset.sum_congr rfl fun Jv _ => ?_
  simp_rw [mul_comm (Ap Jv _ _)]
  rw [decSum_const_mul _ (ENNReal.mul_ne_top (hF _)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)), hAp]
  dsimp only
  rw [hU, decSum_law Q gs ys true m (fun n => (Jv n).val), ← hU,
    ← hUD fun n => ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n).val)]
  ring

end

end TSPConstant.WP_U6c
