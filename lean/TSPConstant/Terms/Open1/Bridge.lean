/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open1.Basic
import TSPConstant.Prob.Poisson.Open

/-!
# The open triples at the marked points: counts and the event `O_k`

Helper module of `Terms/Open1` (package WP-T45). For the sample `marked (2 + m + 1) v w` with the
marked triple at the plane points `vert v` and large `m`:

* `eventually_card_near`: the number of indices outside the marked triple within distance `R` of
  the vertex `a` is the number of free points in the torus image of the disk `B(v_a, R)`;
* the vertex `k` is open, its near and far vertices are `nearV k` and `farV k` on `D`
  (paper:1394-1396), and the sides satisfy `ν_k ≤ μ_k = λ_{k f}`;
* `lt_minExcess_of`: the triple term exceeds a level when every pair does (Definition 8.6);
* `eventually_open2_subset`: no free point within `R_e` of `v_e` and within `R_f` of `v_f` and
  exactly one within `μ_k` of `v_k` give the event `O_k` (paper:1345) with the level conditions
  (8.5) (paper:1347-1350), for large `m`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

/-! ### Indices outside the marked triple -/

theorem freeIdx_injective (m : ℕ) : Function.Injective (WP_T3.freeIdx m) := fun i j h => by
  have h' := congrArg Fin.val h
  rw [WP_T3.val_freeIdx, WP_T3.val_freeIdx] at h'
  exact Fin.ext (by omega)

/-- **The bridge from the sample to the counts**: for large `m`, the indices outside the marked
triple within distance `R` of the vertex `a` are the free points in the torus image of
`B(v_a, R)`. -/
theorem eventually_card_near (v : Fin 2 → Pt) (a : Fin 3) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ w : Fin m → Tor,
      (Finset.univ.filter fun p => p ∉ Finset.univ.map (stdTuple 2 m) ∧
        Dn (marked (2 + m + 1) v w) (stdTuple 2 m a) p ≤ R).card =
      countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v a) R)) := by
  filter_upwards [WP_T3.eventually_lt_Dn_free v a R, WP_T3.eventually_Dn_free_le v a R]
    with m h1 h2 w
  classical
  unfold countIn
  symm
  refine Finset.card_bij (fun i _ => WP_T3.freeIdx m i) (fun i hi => ?_)
    (fun i _ j _ h => freeIdx_injective m h) (fun p hp => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, WP_T3.freeIdx_notMem m i,
      h2 w i (Finset.mem_filter.mp hi).2⟩
  · obtain ⟨-, hpS, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, rfl⟩ := WP_T3.exists_freeIdx hpS
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hi
    exact absurd hd (not_le.mpr (h1 w i hi))

/-! ### The open vertex and its near and far vertices -/

theorem nearV_ne (k : Fin 3) : nearV k ≠ k := by fin_cases k <;> decide

theorem farV_ne (k : Fin 3) : farV k ≠ k := by fin_cases k <;> decide

theorem nearV_ne_farV (k : Fin 3) : nearV k ≠ farV k := by fin_cases k <;> decide

theorem fin3_cover (k a : Fin 3) : a = k ∨ a = nearV k ∨ a = farV k := by
  fin_cases k <;> fin_cases a <;> decide

/-- The pairs of different vertices are `{e, f}`, `{f, k}`, `{e, k}`. -/
theorem pair_cases : ∀ k a b : Fin 3, a ≠ b →
    (a = nearV k ∧ b = farV k) ∨ (b = nearV k ∧ a = farV k) ∨ (a = farV k ∧ b = k) ∨
      (b = farV k ∧ a = k) ∨ (a = nearV k ∧ b = k) ∨ (b = nearV k ∧ a = k) := by
  decide

/-- A symmetric relation on the vertices holds for all pairs of different vertices when it holds
for the three pairs `{e, f}`, `{f, k}`, `{e, k}`. -/
theorem pairs_of {P : Fin 3 → Fin 3 → Prop} (hP : ∀ a b, P a b → P b a) (k : Fin 3)
    (hef : P (nearV k) (farV k)) (hfk : P (farV k) k) (hek : P (nearV k) k) :
    ∀ a b, a ≠ b → P a b := by
  intro a b hab
  rcases pair_cases k a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hef
  · exact hP _ _ hef
  · exact hfk
  · exact hP _ _ hfk
  · exact hek
  · exact hP _ _ hek

/-- The sides of a shape in `D`: `λ₁₃ ≤ λ₂₃ ≤ λ₁₂ = 1` (paper:1394). -/
theorem sides_D {z : Pt} (hz : z ∈ shapeD) :
    side z 0 1 = 1 ∧ side z 0 2 ≤ side z 1 2 ∧ side z 1 2 ≤ 1 := by
  have e0 : triV z 0 = (0, 0) := rfl
  have e1 : triV z 1 = (1, 0) := rfl
  have e2 : triV z 2 = z := rfl
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · simp only [side, e0, e1, euclidDist, BHHBounds.sqDist]
    norm_num
  · simp only [side, e0, e1, e2, euclidDist, BHHBounds.sqDist]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · simp only [side, e1, e2, euclidDist, BHHBounds.sqDist]
    rw [Real.sqrt_le_one]
    nlinarith

/-- On `D` the side to the far vertex is the longer side `μ_k` at the open vertex `k`. -/
theorem side_far_eq {z : Pt} (hz : z ∈ shapeD) (k : Fin 3) :
    side z k (farV k) = longSide z k := by
  obtain ⟨h01, h02, h12⟩ := sides_D hz
  have s10 : side z 1 0 = 1 := by rw [WP_T3.side_symm]; exact h01
  have s21 : side z 2 1 = side z 1 2 := WP_T3.side_symm z 2 1
  have s20 : side z 2 0 = side z 0 2 := WP_T3.side_symm z 2 0
  fin_cases k
  · change side z 0 1 = max (side z 0 1) (side z 0 2)
    rw [h01]
    exact (max_eq_left (h02.trans h12)).symm
  · change side z 1 0 = max (side z 1 2) (side z 1 0)
    rw [s10]
    exact (max_eq_right h12).symm
  · change side z 2 1 = max (side z 2 0) (side z 2 1)
    rw [s21, s20]
    exact (max_eq_right h02).symm

/-- On `D` the near vertex is not farther than the far vertex: `ν_k ≤ μ_k`. -/
theorem side_near_le {z : Pt} (hz : z ∈ shapeD) (k : Fin 3) :
    side z k (nearV k) ≤ side z k (farV k) := by
  rw [side_far_eq hz k]
  exact WP_T3.side_le_longSide z (nearV_ne k).symm

/-! ### The triple term above a level -/

/-- The condition that the pair `{t a, t b}` has excess above the level `y` with the potentials
`κ d₃ + c/2` (Definition 8.6). -/
def pairOK {n : ℕ} (d : Fin n → Fin n → ℝ) (κ c y : ℝ) (t : Tuple 2 n) (a b : Fin 3) : Prop :=
  y < κ * (third d (t a) + third d (t b)) + c - d (t a) (t b)

theorem pairOK_symm {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : ∀ i j, d i j = d j i) (κ c y : ℝ)
    (t : Tuple 2 n) (a b : Fin 3) (h : pairOK d κ c y t a b) : pairOK d κ c y t b a := by
  unfold pairOK at *
  rw [hd, add_comm (third d (t b))]
  exact h

/-- The triple term of a three-point set exceeds the level `y` when the excess of each pair does
(Definition 8.6). -/
theorem lt_minExcess_of {n : ℕ} {d : Fin n → Fin n → ℝ} {κ c y : ℝ} {t : Tuple 2 n}
    (h : ∀ a b : Fin 3, a ≠ b → pairOK d κ c y t a b) :
    y < minExcess d (pot κ c d) (Finset.univ.map t) := by
  have hne : (Finset.univ.map t).offDiag.Nonempty := by
    refine ⟨(t 0, t 1), Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    · exact t.injective.ne (by decide)
  unfold minExcess
  split_ifs
  refine (Finset.lt_inf'_iff hne).mpr fun p hp => ?_
  obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hp1
  obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hp2
  have hab : a ≠ b := fun h => hp12 (by rw [← ha, ← hb, h])
  unfold excess
  refine lt_max_of_lt_left ?_
  rw [← ha, ← hb]
  unfold pot
  have hh := h a b hab
  unfold pairOK at hh
  linarith

/-! ### The event `O_k` at the marked points -/

/-- Lemma 8.5(a) at the marked points: when every free point is farther than `R` from the vertex
`a`, so is the nearest point outside the triple. -/
theorem lt_minOn_free {m : ℕ} {x : Fin (2 + m + 1) → Tor} {a : Fin 3} {R : ℝ} (hm : 1 ≤ m)
    (h : ∀ i, R < Dn x (stdTuple 2 m a) (WP_T3.freeIdx m i)) :
    R < minOn (Finset.univ.filter fun q => q ∉ Finset.univ.map (stdTuple 2 m))
      (Dn x (stdTuple 2 m a)) := by
  have hT : (Finset.univ.filter fun q => q ∉ Finset.univ.map (stdTuple 2 m)).Nonempty :=
    ⟨WP_T3.freeIdx m ⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, WP_T3.freeIdx_notMem m _⟩⟩
  unfold minOn
  split_ifs
  refine (Finset.lt_inf'_iff hT).mpr fun q hq => ?_
  obtain ⟨i, rfl⟩ := WP_T3.exists_freeIdx (Finset.mem_filter.mp hq).2
  exact h i

/-- **Inclusion for the event `O_k`** (paper:1345-1350, proof of Proposition 8.9): for the sorted
triangle `vert v`, radii `R_e ≥ m_e` at the near vertex and `R_f ≥ m_f` at the far vertex, and a
level `y` below the three bounds of (8.5), every configuration with no free point in `B(v_e, R_e)`
and in `B(v_f, R_f)` and exactly one in `B(v_k, μ_k)` lies in the joint event of `O_k` at the
level `y`, for large `m`. -/
theorem eventually_open2_subset {κ c : ℝ} (hκ : 0 < κ) {v : Fin 2 → Pt} (hv : v ∈ sorted3)
    (k : Fin 3) {y Re Rf M : ℝ}
    (hM : euclidDist (WP_T3.vert v k) (WP_T3.vert v (farV k)) = M)
    (hmax : euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k)) ≤ M)
    (he1 : euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v k) ≤ Re)
    (he2 : euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v (farV k)) ≤ Re)
    (hf1 : euclidDist (WP_T3.vert v (farV k)) (WP_T3.vert v k) ≤ Rf)
    (hf2 : euclidDist (WP_T3.vert v (farV k)) (WP_T3.vert v (nearV k)) ≤ Rf)
    (hy1 : y ≤ κ * (Re + Rf) + c - euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v (farV k)))
    (hy2 : y ≤ κ * (Rf + M) + c - M)
    (hy3 : y ≤ κ * (Re + M) + c - euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k))) :
    ∀ᶠ m : ℕ in atTop,
      {w : Fin m → Tor | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) Re)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) Rf)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) M)) = 1} ⊆
      {w | (marked (2 + m + 1) v w, y) ∈ evEv (openSet2 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
  filter_upwards [WP_T3.eventually_Dn_std v,
    WP_T3.eventually_lt_Dn_free v (nearV k) Re, WP_T3.eventually_lt_Dn_free v (farV k) Rf,
    eventually_card_near v k M, eventually_ge_atTop 1] with m hD hFe hFf hN hm w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  set x := marked (2 + m + 1) v w with hx
  set S := Finset.univ.map (stdTuple 2 m) with hS
  have hcard : S.card = 3 := WP_T3.card_std m
  have hmem : ∀ a, stdTuple 2 m a ∈ S := fun a => Finset.mem_map_of_mem _ (Finset.mem_univ a)
  have hfe : ∀ i, Re < Dn x (stdTuple 2 m (nearV k)) (WP_T3.freeIdx m i) := fun i =>
    hFe w i ((countIn_eq_zero_iff w _).mp hw1 i)
  have hff : ∀ i, Rf < Dn x (stdTuple 2 m (farV k)) (WP_T3.freeIdx m i) := fun i =>
    hFf w i ((countIn_eq_zero_iff w _).mp hw2 i)
  -- strict closedness of the near and far vertices
  have hsv : ∀ (a : Fin 3) (R : ℝ),
      (∀ b, b ≠ a → euclidDist (WP_T3.vert v a) (WP_T3.vert v b) ≤ R) →
      (∀ i, R < Dn x (stdTuple 2 m a) (WP_T3.freeIdx m i)) →
      strictVertex (Dn x) S (stdTuple 2 m a) := by
    intro a R hR hfree u hu hua q hq
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨i, rfl⟩ := WP_T3.exists_freeIdx hq
    have hba : b ≠ a := fun h => hua (by rw [h])
    rw [hD w a b]
    exact (hR b hba).trans_lt (hfree i)
  have hsve : strictVertex (Dn x) S (stdTuple 2 m (nearV k)) := by
    refine hsv (nearV k) Re (fun b hb => ?_) hfe
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact he1
    · exact absurd rfl hb
    · exact he2
  have hsvf : strictVertex (Dn x) S (stdTuple 2 m (farV k)) := by
    refine hsv (farV k) Rf (fun b hb => ?_) hff
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact hf1
    · exact hf2
    · exact absurd rfl hb
  -- the count at the open vertex
  have hdk : ∀ b, Dn x (stdTuple 2 m k) (stdTuple 2 m b) ≤ M := by
    intro b
    rw [hD w k b]
    rcases fin3_cover k b with rfl | rfl | rfl
    · rw [BHHBounds.euclidDist_self]
      exact (BHHBounds.euclidDist_nonneg _ _).trans hmax
    · exact hmax
    · exact hM.le
  have hcnt : openCount (Dn x) S (stdTuple 2 m k) =
      countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) M)) := by
    rw [← hN w]
    unfold openCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ⟨fun ⟨u, hu, _, hpu⟩ => ?_, fun hp => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
      exact hpu.trans (hdk b)
    · refine ⟨stdTuple 2 m (farV k), hmem _, (stdTuple 2 m).injective.ne (farV_ne k), ?_⟩
      rw [hD w k (farV k), hM]
      exact hp
  have hopen : openCount (Dn x) S (stdTuple 2 m k) = 1 := hcnt.trans hw3
  have hO : strictO (Dn x) S (stdTuple 2 m k) := by
    refine ⟨fun u hu huk => ?_, hopen⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
    have hbk : b ≠ k := fun h => huk (by rw [h])
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact absurd rfl hbk
    · exact hsve
    · exact hsvf
  -- the values of `d₃` at the three vertices
  have hte : Re < third (Dn x) (stdTuple 2 m (nearV k)) := by
    rw [third_eq_of_strictVertex (by omega) hcard (hmem _) hsve]
    exact lt_minOn_free hm hfe
  have htf : Rf < third (Dn x) (stdTuple 2 m (farV k)) := by
    rw [third_eq_of_strictVertex (by omega) hcard (hmem _) hsvf]
    exact lt_minOn_free hm hff
  have htk : third (Dn x) (stdTuple 2 m k) = M := by
    rw [third_eq_of_strictO hcard (hmem k) (hmem (farV k))
      ((stdTuple 2 m).injective.ne (farV_ne k)) (fun u hu _ => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
        rw [hD w k (farV k), hM]
        exact hdk b) hO, hD w k (farV k), hM]
  refine ⟨⟨?_, hO⟩, ?_⟩
  · unfold WP_T3.SortedT
    rw [hD w 0 2, hD w 1 2, hD w 0 1, WP_T3.vert_zero, WP_T3.vert_one, WP_T3.vert_two]
    obtain ⟨h1, h2⟩ := hv
    rw [BHHBounds.euclidDist_symm (v 1) (0, 0)] at h1
    rw [BHHBounds.euclidDist_symm (v 0) (0, 0)] at h2
    exact ⟨h1, h2⟩
  · refine lt_minExcess_of (pairs_of (pairOK_symm (Dn_symm x) κ c _ _) k ?_ ?_ ?_)
    · unfold pairOK
      rw [hD w]
      have := mul_lt_mul_of_pos_left (add_lt_add hte htf) hκ
      linarith
    · unfold pairOK
      rw [hD w, htk, BHHBounds.euclidDist_symm, hM]
      have := mul_lt_mul_of_pos_left htf hκ
      linarith
    · unfold pairOK
      rw [hD w, htk, BHHBounds.euclidDist_symm]
      have := mul_lt_mul_of_pos_left hte hκ
      linarith

end WP_T45

end

end TSPConstant
