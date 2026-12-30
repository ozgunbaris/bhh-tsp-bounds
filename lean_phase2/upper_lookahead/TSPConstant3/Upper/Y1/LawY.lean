/-
Theorem Y1 in Lean (task B3, 16 December 2026), file 13: the law of the spur classes under the
decoupled neighbours (item B3 (c) of RECORD.md Section 5.2; copy of phase 1 `StripSpur/Law.lean`
for revelation rows).

* `prod_blk_winMeanY`: no point of the pieces of a step qualifies at the level `i` with probability
  `1 - R_i(κ)` (void probability of a Poisson family, `pieceAreaY`).
* `decSum_lawY`: the spur classes of the steps of one direction are independent with the laws
  `spurWY κ_n` (inclusion-exclusion over the disjoint blocks of the pieces, `sameDir_lt`).
* `decSum_two_lawY`: the same for the classes read in the two neighbours.
-/
import TSPConstant3.Upper.Y1.DecY

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt)
open WP_U6a (iPoint)
open WP_U6c (Samp natFindD natFindD_spec natFindD_of_not natFindD_le lamOf winPts decSum winMean
  winMean_void winMean_zero winMean_one blk prod_blk decSum_const_mul decSum_incl_excl
  decSum_finset_sum)

noncomputable section

namespace Y1

variable (Q : RevProblem)

/-! ## Areas -/

/-- The area of the points of a window that qualify for a piece is the area of the piece set. -/
theorem volume_lam_interY (κ : Q.R.DConf) (δ : ℤ) (p : ℕ) (hp : p < Q.P.d) (θ : ℝ) (up : Bool) :
    volume ((fun z : Pt => (z.1, lamOf Q.toP1.G up z.2)) ⁻¹' pieceSetY Q κ δ p hp θ ∩
      Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q p)) ×ˢ Ico 0 Q.R.h) =
      volume (pieceSetY Q κ δ p hp θ) := by
  have hsub : ∀ z ∈ pieceSetY Q κ δ p hp θ,
      z.1 ∈ Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q p)) ∧ z.2 ∈ Icc 0 Q.R.h :=
    fun z hz => ⟨hz.1, hz.2.1⟩
  have hnull : ∀ a : ℝ, volume ((univ : Set ℝ) ×ˢ ({a} : Set ℝ)) = 0 := by
    intro a
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  cases up
  · have hmp : MeasurePreserving (Prod.map id (fun y : ℝ => Q.R.h - y))
        (volume : Measure Pt) volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume Q.R.h)
    have hset : (fun z : Pt => (z.1, lamOf Q.toP1.G false z.2)) ⁻¹' pieceSetY Q κ δ p hp θ ∩
        Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q p)) ×ˢ Ico 0 Q.R.h =
        Prod.map id (fun y : ℝ => Q.R.h - y) ⁻¹'
          (pieceSetY Q κ δ p hp θ \ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))) := by
      ext z
      simp only [lamOf, Bool.false_eq_true, ite_false, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_Ioc, Set.mem_Ico, Prod.map, id, RevProblem.toP1_h]
      constructor
      · rintro ⟨hz, -, h1, h2⟩
        exact ⟨hz, by linarith⟩
      · rintro ⟨hz, hne⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsub _ hz
        refine ⟨hz, ⟨h1, h2⟩, by linarith, ?_⟩
        rcases lt_or_eq_of_le (show z.2 ≤ Q.R.h by linarith) with h | h
        · exact h
        · exact absurd (by rw [h]; ring) hne
    rw [hset, hmp.measure_preimage ((measurableSet_pieceSetY Q κ δ p hp θ).diff
      (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet,
      measure_sdiff_null (hnull 0)]
  · have hset : (fun z : Pt => (z.1, lamOf Q.toP1.G true z.2)) ⁻¹' pieceSetY Q κ δ p hp θ ∩
        Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q p)) ×ˢ Ico 0 Q.R.h =
        pieceSetY Q κ δ p hp θ \ ((univ : Set ℝ) ×ˢ ({Q.R.h} : Set ℝ)) := by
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

theorem volume_csetY {κ : Q.R.DConf} {δ : ℤ} {e : ℕ} (hr : Q.P.rowY κ = some (δ, e)) {p : ℕ}
    (hpe : p ≤ min e Q.P.E) (hp : p < Q.P.d) (j : ℕ) :
    volume (csetY Q κ j p ∩ Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q p)) ×ˢ Ico 0 Q.R.h) =
      volume (pieceSetY Q κ δ p hp (Q.P.θ j)) := by
  have hc : csetY Q κ j p =
      (fun z : Pt => (z.1, lamOf Q.toP1.G (upY δ) z.2)) ⁻¹' pieceSetY Q κ δ p hp (Q.P.θ j) := by
    ext z
    unfold csetY
    rw [hr]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hpe, hp, h⟩⟩
  rw [hc]
  exact volume_lam_interY Q κ δ p hp _ _

/-! ## No qualifying point at a level -/

open Classical in
/-- The indicator that no point of a family qualifies for the piece `p` at the level `i`. -/
def noQY (κ : Q.R.DConf) (i p n : ℕ) (yv : Fin n → Pt) : ℝ≥0∞ :=
  if 1 ≤ i ∧ i ≤ Q.P.Nθ then (if ∀ l, yv l ∉ csetY Q κ i p then 1 else 0)
  else if i = 0 then 1 else 0

theorem noQY_le_one (κ : Q.R.DConf) (i p n : ℕ) (yv : Fin n → Pt) : noQY Q κ i p n yv ≤ 1 := by
  unfold noQY
  split_ifs <;> simp

theorem measurable_noQY (κ : Q.R.DConf) (i p n : ℕ) : Measurable (noQY Q κ i p n) := by
  classical
  unfold noQY
  split_ifs
  · refine Measurable.ite ?_ measurable_const measurable_const
    have : {yv : Fin n → Pt | ∀ l, yv l ∉ csetY Q κ i p} =
        Set.pi Set.univ fun _ => (csetY Q κ i p)ᶜ := by
      ext yv
      simp
    rw [this]
    exact MeasurableSet.univ_pi fun _ => (measurableSet_csetY Q κ i p).compl
  · exact measurable_const
  · exact measurable_const

theorem csetY_mono (κ : Q.R.DConf) (p : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii : i ≤ i')
    (hi' : i' ≤ Q.P.Nθ) : csetY Q κ i p ⊆ csetY Q κ i' p := by
  have hθ : Q.P.θ i ≤ Q.P.θ i' :=
    Q.P.θ_strictMono.monotoneOn ⟨hi, by omega⟩ ⟨by omega, hi'⟩ hii
  unfold csetY
  rcases Q.P.rowY κ with _ | ⟨δ, e⟩
  · exact fun _ h => h
  · rintro z ⟨hpe, hp, hz⟩
    exact ⟨hpe, hp, pieceSetY_mono Q κ δ p hp hθ hz⟩

theorem noQY_anti (κ : Q.R.DConf) (J p n : ℕ) (yv : Fin n → Pt) :
    noQY Q κ J p n yv ≤ noQY Q κ (J - 1) p n yv := by
  classical
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact le_rfl
  by_cases hJN : J ≤ Q.P.Nθ
  · by_cases hJ1 : J - 1 = 0
    · have h1 : noQY Q κ (J - 1) p n yv = 1 := by
        unfold noQY
        rw [hJ1]
        simp
      rw [h1]
      exact noQY_le_one Q κ J p n yv
    · unfold noQY
      rw [if_pos (show 1 ≤ J ∧ J ≤ Q.P.Nθ from ⟨hJ, hJN⟩),
        if_pos (show 1 ≤ J - 1 ∧ J - 1 ≤ Q.P.Nθ from ⟨by omega, by omega⟩)]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        push_neg at h2
        obtain ⟨l, hl⟩ := h2
        exact h1 l (csetY_mono Q κ p (by omega) (by omega) hJN hl)
      · exact zero_le
      · exact le_rfl
  · have h0 : noQY Q κ J p n yv = 0 := by
      unfold noQY
      rw [if_neg (by omega), if_neg (by omega)]
    rw [h0]
    exact zero_le

/-! ## The blocks of the pieces -/

variable {K : ℕ}

theorem decJY_pos (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) :
    1 ≤ decJY Q κ k y u := by
  unfold decJY
  by_cases hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty
  · exact (natFindD_spec hex).1.1
  · rw [natFindD_of_not hex]
    omega

theorem decJY_le (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) :
    decJY Q κ k y u ≤ Q.P.Nθ + 1 := by
  unfold decJY
  by_cases hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty
  · have := (natFindD_spec (c := Q.P.Nθ + 1) hex).1.2
    omega
  · rw [natFindD_of_not hex]

theorem exists_relQualY_iff (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt)
    (u : ℕ) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ Q.P.Nθ) :
    (∃ p, (relQualY Q κ k y u i p).Nonempty) ↔ decJY Q κ k y u ≤ i := by
  constructor
  · intro h
    exact natFindD_le ⟨⟨hi, hiN⟩, h⟩
  · intro h
    have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty := by
      by_contra hno
      have : decJY Q κ k y u = Q.P.Nθ + 1 := natFindD_of_not hno
      omega
    have hspec : (1 ≤ decJY Q κ k y u ∧ decJY Q κ k y u ≤ Q.P.Nθ) ∧
        ∃ p, (relQualY Q κ k y u (decJY Q κ k y u) p).Nonempty := natFindD_spec hex
    obtain ⟨⟨h1, -⟩, p, z, hz1, hz2⟩ := hspec
    exact ⟨p, z, hz1, csetY_mono Q κ p h1 h hiN hz2⟩

/-- The product over the windows of the pieces of the indicators `noQY` at the level `i` is the
indicator that the spur class exceeds `i`. -/
theorem prod_blk_noQY {κ : Q.R.DConf} {δ : ℤ} {e : ℕ} (hr : Q.P.rowY κ = some (δ, e)) {u : ℕ}
    (huK : u + min e Q.P.E < K) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (i : ℕ) :
    ∏ v ∈ blk (K := K) u (min e Q.P.E), noQY Q κ i (v.val - u) (k v) (y v) =
      if i < decJY Q κ k y u then 1 else 0 := by
  classical
  have hD1 := decJY_pos Q κ k y u
  have hDN := decJY_le Q κ k y u
  have hmem : (⟨u, by omega⟩ : Fin K) ∈ blk (K := K) u (min e Q.P.E) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.le_add_right _ _⟩
  by_cases hi : 1 ≤ i ∧ i ≤ Q.P.Nθ
  · have h1 : ∀ v : Fin K, noQY Q κ i (v.val - u) (k v) (y v) =
        if ∀ l, y v l ∉ csetY Q κ i (v.val - u) then 1 else 0 := by
      intro v
      unfold noQY
      rw [if_pos hi]
    simp_rw [h1]
    rw [Finset.prod_boole]
    have hiff : (∀ v ∈ blk (K := K) u (min e Q.P.E), ∀ l, y v l ∉ csetY Q κ i (v.val - u)) ↔
        i < decJY Q κ k y u := by
      rw [← not_le, ← exists_relQualY_iff Q κ k y u hi.1 hi.2]
      constructor
      · rintro h ⟨p, z, ⟨hK, l, rfl⟩, hc⟩
        have hp : p ≤ min e Q.P.E := by
          unfold csetY at hc
          rw [hr] at hc
          exact hc.1
        have hv : (⟨u + p, hK⟩ : Fin K) ∈ blk (K := K) u (min e Q.P.E) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
            show u + p ≤ u + min e Q.P.E by omega⟩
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
    by_cases hc : i < decJY Q κ k y u
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  · by_cases hi0 : i = 0
    · have h1 : ∀ v : Fin K, noQY Q κ i (v.val - u) (k v) (y v) = 1 := by
        intro v
        unfold noQY
        rw [if_neg hi, if_pos hi0]
      simp_rw [h1]
      rw [Finset.prod_const_one, if_pos (by omega)]
    · have h1 : noQY Q κ i ((⟨u, by omega⟩ : Fin K).val - u) (k ⟨u, by omega⟩)
          (y ⟨u, by omega⟩) = 0 := by
        unfold noQY
        rw [if_neg hi, if_neg hi0]
      rw [Finset.prod_eq_zero hmem h1, if_neg (by omega)]

/-- `1 - R_i` at the levels `i ≤ N_θ`, and `0` above. -/
def MQY (κ : Q.R.DConf) (i : ℕ) : ℝ := if i ≤ Q.P.Nθ then 1 - Q.P.RJY κ i else 0

theorem MQY_nonneg (κ : Q.R.DConf) (i : ℕ) : 0 ≤ MQY Q κ i := by
  unfold MQY
  split_ifs
  · linarith [Q.P.RJY_le_one κ i]
  · exact le_rfl

theorem ofReal_MQY_sub (κ : Q.R.DConf) (J : ℕ) :
    ENNReal.ofReal (MQY Q κ (J - 1)) - ENNReal.ofReal (MQY Q κ J) =
      ENNReal.ofReal (Q.P.spurWY κ J) := by
  rw [← ENNReal.ofReal_sub _ (MQY_nonneg Q κ J)]
  congr 1
  unfold MQY RevSpurParams.spurWY
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  by_cases hJN : J ≤ Q.P.Nθ
  · rw [if_pos (by omega), if_pos hJN, if_pos hJN]
    ring
  · rw [if_neg hJN, if_neg hJN, sub_zero]
    by_cases hJ1 : J = Q.P.Nθ + 1
    · rw [if_pos (by omega), if_pos hJ1, hJ1, Nat.add_sub_cancel]
    · rw [if_neg (by omega), if_neg hJ1]

/-- The extension of the row of a configuration (`0` without a row). -/
def rowEY (κ : Q.R.DConf) : ℕ :=
  match Q.P.rowY κ with
  | some (_, e) => e
  | none => 0

theorem uOf_add_lt {m n : ℕ} (hn : n < m) (e : ℕ) : uOf Q n + min e Q.P.E < Q.R.w - 1 + m := by
  have hEd := Q.P.E_lt
  have hdw := Q.P.d_le
  have hd1 := Q.P.d_pos
  have : min e Q.P.E ≤ Q.P.E := min_le_right _ _
  unfold uOf
  omega

/-- **No point of the pieces of a step qualifies at the level `i`** with probability
`1 - R_i(κ)`. -/
theorem prod_blk_winMeanY {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (up : Bool) {m n : ℕ}
    (hn : n < m) {δ : ℤ} {e : ℕ} (hr : Q.P.rowY (κsOf Q q n) = some (δ, e)) (hup : upY δ = up)
    (i : ℕ) :
    ∏ v ∈ blk (K := Q.R.w - 1 + m) (uOf Q n) (min e Q.P.E),
      winMean Q.toP1.G (winClY Q (κsOf Q q) up m v.val)
        (fun n' yv => 1 * noQY Q (κsOf Q q n) i (v.val - uOf Q n) n' yv) =
      ENNReal.ofReal (MQY Q (κsOf Q q n) i) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  have huK := uOf_add_lt Q hn e
  simp_rw [one_mul]
  rw [prod_blk huK]
  simp only [Nat.add_sub_cancel_left]
  have hcl : ∀ p : Fin (min e Q.P.E + 1), winClY Q (κsOf Q q) up m (uOf Q n + p.val) =
      Q.R.gLo (κsOf Q q n) (Q.P.d - 1 - p.val) (gLo_idx_lt Q _) := by
    intro p
    rw [← hup]
    exact winClY_eq Q hy hn hr (Nat.lt_succ_iff.mp p.isLt)
  simp_rw [hcl]
  have hpd : ∀ p : Fin (min e Q.P.E + 1), p.val < Q.P.d := fun p => by
    have := p.isLt
    have : min e Q.P.E ≤ Q.P.E := min_le_right _ _
    omega
  by_cases hi : 1 ≤ i ∧ i ≤ Q.P.Nθ
  · classical
    have h1 : ∀ p : Fin (min e Q.P.E + 1),
        winMean Q.toP1.G (Q.R.gLo (κsOf Q q n) (Q.P.d - 1 - p.val) (gLo_idx_lt Q _))
          (noQY Q (κsOf Q q n) i p.val) =
        ENNReal.ofReal (Real.exp (-Q.P.pieceAreaY (κsOf Q q n) δ p.val (hpd p) (Q.P.θ i))) := by
      intro p
      have hfun : noQY Q (κsOf Q q n) i p.val = fun n' (yv : Fin n' → Pt) =>
          if ∀ l, yv l ∉ csetY Q (κsOf Q q n) i p.val then 1 else 0 := by
        funext n' yv
        unfold noQY
        rw [if_pos hi]
      rw [hfun, winMean_void Q.toP1.G (gLo_nonneg Q _ _ _) (measurableSet_csetY Q _ i p.val)]
      rw [show Q.toP1.G.h = Q.R.h from rfl,
        volume_csetY Q hr (Nat.lt_succ_iff.mp p.isLt) (hpd p), pieceAreaY_eq]
    simp_rw [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg fun p _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    unfold MQY
    rw [if_pos hi.2, Q.P.RJY_some _ hr, if_neg (by omega), sub_sub_cancel]
    congr 3
    unfold RevSpurParams.areaSum
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dif_pos (hpd p)]
  · by_cases hi0 : i = 0
    · have h1 : ∀ p : Fin (min e Q.P.E + 1), noQY Q (κsOf Q q n) i p.val = fun _ _ => 1 := by
        intro p
        funext n' yv
        unfold noQY
        rw [if_neg hi, if_pos hi0]
      simp_rw [h1, winMean_one Q.toP1.G (gLo_nonneg Q _ _ _), Finset.prod_const_one]
      unfold MQY
      rw [hi0, if_pos (Nat.zero_le _), Q.P.RJY_zero, sub_zero, ENNReal.ofReal_one]
    · have h1 : ∀ p : Fin (min e Q.P.E + 1), noQY Q (κsOf Q q n) i p.val = fun _ _ => 0 := by
        intro p
        funext n' yv
        unfold noQY
        rw [if_neg hi, if_neg hi0]
      simp_rw [h1, winMean_zero]
      unfold MQY
      rw [if_neg (by omega), ENNReal.ofReal_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) rfl

/-! ## The law of the spur classes of one direction -/

/-- **The law of the spur classes of one direction**: under the decoupled law of the neighbour of
direction `up`, the spur classes of the steps of this direction are independent with the laws
`spurWY κ_n`. -/
theorem decSum_lawY {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (up : Bool) (m : ℕ)
    (Jv : Fin m → ℕ) :
    decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) up m v.val)
      (fun k y => ∏ n ∈ Finset.univ.filter (fun n : Fin m => upAtY Q (κsOf Q q n) = up),
        if decJY Q (κsOf Q q n) k y (uOf Q n) = Jv n then 1 else 0) =
      ∏ n ∈ Finset.univ.filter (fun n : Fin m => upAtY Q (κsOf Q q n) = up),
        ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n)) := by
  classical
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), S = Finset.univ.filter
      (fun n : Fin m => upAtY Q (κsOf Q q n) = up) := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨pr, hpr⟩ : ∃ pr : Fin m → Prop, pr = fun n : Fin m =>
      (Q.P.rowY (κsOf Q q n)).isSome = true := ⟨_, rfl⟩
  have hnone : ∀ n ∈ S.filter (fun n => ¬pr n), ∀ (k : Fin (Q.R.w - 1 + m) → ℕ)
      (y : (v : Fin (Q.R.w - 1 + m)) → Fin (k v) → Pt),
      (if decJY Q (κsOf Q q n) k y (uOf Q n) = Jv n then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n)) := by
    intro n hn k y
    have hn' := (Finset.mem_filter.mp hn).2
    rw [hpr] at hn'
    have hr : Q.P.rowY (κsOf Q q n) = none := by
      simpa using hn'
    rw [decJY_of_none Q hr]
    unfold RevSpurParams.spurWY
    simp only [Q.P.RJY_none _ hr, sub_zero]
    by_cases h : Q.P.Nθ + 1 = Jv n
    · rw [if_pos h, if_neg (by omega), if_pos h.symm, ENNReal.ofReal_one]
    · rw [if_neg h]
      split_ifs <;> simp_all
  have hsplit : ∀ (k : Fin (Q.R.w - 1 + m) → ℕ)
      (y : (v : Fin (Q.R.w - 1 + m)) → Fin (k v) → Pt),
      ∏ n ∈ S, (if decJY Q (κsOf Q q n) k y (uOf Q n) = Jv n then (1 : ℝ≥0∞) else 0) =
        (∏ n ∈ S.filter (fun n => ¬pr n), ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n))) *
          ∏ n ∈ S.filter pr,
            (if decJY Q (κsOf Q q n) k y (uOf Q n) = Jv n then (1 : ℝ≥0∞) else 0) := by
    intro k y
    rw [← Finset.prod_filter_mul_prod_filter_not S pr, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun n hn => hnone n hn k y
  simp_rw [hsplit]
  rw [decSum_const_mul _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
    ← Finset.prod_filter_mul_prod_filter_not S pr, mul_comm]
  congr 1
  obtain ⟨N, hN⟩ : ∃ N, N = S.filter pr := ⟨_, rfl⟩
  rw [← hN]
  have hrowN : ∀ n ∈ N, ∃ δ e, Q.P.rowY (κsOf Q q n) = some (δ, e) ∧ upY δ = up := by
    intro n hn
    rw [hN] at hn
    obtain ⟨hnS, hnr⟩ := Finset.mem_filter.mp hn
    rw [hS] at hnS
    have hup := (Finset.mem_filter.mp hnS).2
    rw [hpr] at hnr
    obtain ⟨⟨δ, e⟩, hρ⟩ := Option.isSome_iff_exists.mp hnr
    refine ⟨δ, e, hρ, ?_⟩
    unfold upAtY at hup
    rw [hρ] at hup
    exact hup
  obtain ⟨bk, hbk⟩ : ∃ bk : Fin m → Finset (Fin (Q.R.w - 1 + m)), bk = fun n : Fin m =>
      blk (uOf Q n) (min (rowEY Q (κsOf Q q n)) Q.P.E) := ⟨_, rfl⟩
  have hbkρ : ∀ n : Fin m, ∀ δ e, Q.P.rowY (κsOf Q q n) = some (δ, e) →
      bk n = blk (uOf Q n) (min e Q.P.E) := by
    intro n δ e hρ
    rw [hbk]
    dsimp only
    unfold rowEY
    rw [hρ]
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Fin (Q.R.w - 1 + m) → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞,
      a = fun (n : Fin m) (v : Fin (Q.R.w - 1 + m)) =>
        noQY Q (κsOf Q q n) (Jv n - 1) (v.val - uOf Q n) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin m → Fin (Q.R.w - 1 + m) → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞,
      b = fun (n : Fin m) (v : Fin (Q.R.w - 1 + m)) =>
        noQY Q (κsOf Q q n) (Jv n) (v.val - uOf Q n) := ⟨_, rfl⟩
  have hpt : ∀ (k : Fin (Q.R.w - 1 + m) → ℕ) (y : (v : Fin (Q.R.w - 1 + m)) → Fin (k v) → Pt),
      ∏ n ∈ N, (if decJY Q (κsOf Q q n) k y (uOf Q n) = Jv n then (1 : ℝ≥0∞) else 0) =
        (∏ v, (fun (_ : Fin (Q.R.w - 1 + m)) (n : ℕ) (_ : Fin n → Pt) => (1 : ℝ≥0∞)) v (k v)
          (y v)) * ∏ n ∈ N, ((fun _ => (1 : ℝ≥0∞)) n * ∏ v ∈ bk n, a n v (k v) (y v) -
            (fun _ => (1 : ℝ≥0∞)) n * ∏ v ∈ bk n, b n v (k v) (y v)) := by
    intro k y
    rw [Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun n hn => ?_
    obtain ⟨δ, e, hρ, -⟩ := hrowN n hn
    have huK := uOf_add_lt Q n.isLt e
    rw [hbkρ n δ e hρ, ha, hb]
    dsimp only
    rw [prod_blk_noQY Q hρ huK, prod_blk_noQY Q hρ huK, one_mul, one_mul]
    have hD := decJY_pos Q (κsOf Q q n) k y (uOf Q n)
    split_ifs <;> simp <;> omega
  simp_rw [hpt]
  have hcl : ∀ v : Fin (Q.R.w - 1 + m), 0 ≤ winClY Q (κsOf Q q) up m v.val := fun v =>
    winClY_nonneg Q _ up m v.val
  have hdis : ∀ n ∈ N, ∀ n' ∈ N, n ≠ n' → Disjoint (bk n) (bk n') := by
    intro n hn n' hn' hne
    obtain ⟨δ, e, hρ, hup⟩ := hrowN n hn
    obtain ⟨δ', e', hρ', hup'⟩ := hrowN n' hn'
    rw [hbkρ n δ e hρ, hbkρ n' δ' e' hρ']
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := (Finset.mem_filter.mp hv').2
    have hm1 : min e Q.P.E ≤ e := min_le_left _ _
    have hm2 : min e' Q.P.E ≤ e' := min_le_left _ _
    unfold uOf at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := sameDir_lt Q hy h hρ hρ' (hup.trans hup'.symm)
      omega
    · have := sameDir_lt Q hy h hρ' hρ (hup'.trans hup.symm)
      omega
  rw [decSum_incl_excl (G := Q.toP1.G) _ hcl bk (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => le_rfl) a b
    (fun n v n' yv => by rw [ha]; exact noQY_le_one Q _ _ _ n' yv)
    (fun n v n' yv => by rw [ha, hb]; exact noQY_anti Q _ _ _ n' yv)
    (fun n v n' => by rw [ha]; exact measurable_noQY Q _ _ _ n')
    (fun n v n' => by rw [hb]; exact measurable_noQY Q _ _ _ n')
    N hdis _ (fun _ _ _ => le_rfl) (fun _ _ => measurable_const)]
  rw [Finset.prod_eq_one fun v _ => winMean_one Q.toP1.G (hcl v), one_mul]
  refine Finset.prod_congr rfl fun n hn => ?_
  obtain ⟨δ, e, hρ, hup⟩ := hrowN n hn
  rw [hbkρ n δ e hρ, ha, hb]
  dsimp only
  rw [one_mul, one_mul, prod_blk_winMeanY Q hy up n.isLt hρ hup,
    prod_blk_winMeanY Q hy up n.isLt hρ hup, ofReal_MQY_sub]

/-! ## The law of the spur classes read in the two neighbours -/

/-- The spur classes read in the two neighbours. -/
def jsDecY (κs : ℕ → Q.R.DConf) (km : Fin K → ℕ) (ym : (v : Fin K) → Fin (km v) → Pt)
    (kp : Fin K → ℕ) (yp : (v : Fin K) → Fin (kp v) → Pt) (n : ℕ) : ℕ :=
  if upAtY Q (κs n) then decJY Q (κs n) kp yp (uOf Q n) else decJY Q (κs n) km ym (uOf Q n)

theorem combJY_decSideY (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (km : Fin K → ℕ)
    (ym : (v : Fin K) → Fin (km v) → Pt) (kp : Fin K → ℕ) (yp : (v : Fin K) → Fin (kp v) → Pt) :
    combJY Q κs (decSideY Q κs pt km ym) (decSideY Q κs pt kp yp) = jsDecY Q κs km ym kp yp :=
  rfl

theorem measurable_ind_decJY (κ : Q.R.DConf) (k : Fin K → ℕ) (u j : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt =>
      if decJY Q κ k y u = j then (1 : ℝ≥0∞) else 0 := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurable_decJY Q κ k u (measurableSet_singleton j)

/-- **The law of the spur classes** read in the two neighbours: the mean of a function `F` of
the spur classes of the first `m` steps is its mean over the words of spur classes with the
independent weights `spurWY κ_n`. -/
theorem decSum_two_lawY {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (m : ℕ)
    (F : (ℕ → ℕ) → ℝ≥0∞) (hF : ∀ js, F js ≠ ⊤)
    (hFc : ∀ js js', (∀ n < m, js n = js' n) → F js = F js') :
    decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) true m v.val)
      (fun kp yp => decSum Q.toP1.G
        (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) false m v.val) (fun km ym =>
          F (jsDecY Q (κsOf Q q) km ym kp yp))) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
        (∏ n : Fin m, ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n).val)) * F (extJ Q Jv) := by
  classical
  have hdecomp : ∀ js : ℕ → ℕ, (∀ n : Fin m, js n ≤ Q.P.Nθ + 1) →
      F js = ∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
        (∏ n : Fin m, if js n = (Jv n).val then (1 : ℝ≥0∞) else 0) * F (extJ Q Jv) := by
    intro js hjs
    obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Fin m → Fin (Q.P.Nθ + 2),
        J₀ = fun n => ⟨js n, by have := hjs n; omega⟩ := ⟨_, rfl⟩
    rw [Finset.sum_eq_single J₀]
    · rw [Finset.prod_eq_one fun n _ => if_pos (by rw [hJ₀]), one_mul]
      refine hFc _ _ fun n hn => ?_
      unfold extJ
      rw [dif_pos hn, hJ₀]
    · intro Jv _ hne
      obtain ⟨n, hn⟩ : ∃ n, Jv n ≠ J₀ n := by
        by_contra h
        push_neg at h
        exact hne (funext h)
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ n) ?_) _
      refine if_neg fun h => hn (Fin.ext ?_)
      rw [hJ₀]
      exact h.symm
    · intro h
      exact absurd (Finset.mem_univ J₀) h
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin m),
      U = Finset.univ.filter (fun n : Fin m => upAtY Q (κsOf Q q n) = true) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin m),
      D = Finset.univ.filter (fun n : Fin m => upAtY Q (κsOf Q q n) = false) := ⟨_, rfl⟩
  have hUD : ∀ g : Fin m → ℝ≥0∞, (∏ n ∈ U, g n) * ∏ n ∈ D, g n = ∏ n, g n := by
    intro g
    rw [hU, hD, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun n : Fin m => upAtY Q (κsOf Q q n) = true)]
    congr 2
  obtain ⟨Ap, hAp⟩ : ∃ Ap : (Fin m → Fin (Q.P.Nθ + 2)) → (kp : Fin (Q.R.w - 1 + m) → ℕ) →
      ((v : Fin (Q.R.w - 1 + m)) → Fin (kp v) → Pt) → ℝ≥0∞, Ap = fun Jv kp yp =>
        ∏ n ∈ U, if decJY Q (κsOf Q q n) kp yp (uOf Q n) = (Jv n).val then 1 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am : (Fin m → Fin (Q.P.Nθ + 2)) → (km : Fin (Q.R.w - 1 + m) → ℕ) →
      ((v : Fin (Q.R.w - 1 + m)) → Fin (km v) → Pt) → ℝ≥0∞, Am = fun Jv km ym =>
        ∏ n ∈ D, if decJY Q (κsOf Q q n) km ym (uOf Q n) = (Jv n).val then 1 else 0 :=
    ⟨_, rfl⟩
  have hAp1 : ∀ Jv kp yp, Ap Jv kp yp ≠ ⊤ := by
    intro Jv kp yp
    rw [hAp]
    exact ENNReal.prod_ne_top fun n _ => by split_ifs <;> simp
  have hAmm : ∀ Jv km, Measurable (Am Jv km) := by
    intro Jv km
    rw [hAm]
    exact Finset.measurable_prod _ fun n _ => measurable_ind_decJY Q _ km _ _
  have hApm : ∀ Jv kp, Measurable (Ap Jv kp) := by
    intro Jv kp
    rw [hAp]
    exact Finset.measurable_prod _ fun n _ => measurable_ind_decJY Q _ kp _ _
  have hpt : ∀ kp yp km ym, F (jsDecY Q (κsOf Q q) km ym kp yp) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (Ap Jv kp yp * F (extJ Q Jv)) * Am Jv km ym := by
    intro kp yp km ym
    rw [hdecomp _ fun n => by
      unfold jsDecY
      split_ifs
      · exact decJY_le Q _ kp yp _
      · exact decJY_le Q _ km ym _]
    refine Finset.sum_congr rfl fun Jv _ => ?_
    rw [← hUD, hAp, hAm]
    dsimp only
    have h1 : ∏ n ∈ U, (if jsDecY Q (κsOf Q q) km ym kp yp n = (Jv n).val
        then (1 : ℝ≥0∞) else 0) = ∏ n ∈ U, if decJY Q (κsOf Q q n) kp yp (uOf Q n) =
          (Jv n).val then 1 else 0 := by
      refine Finset.prod_congr rfl fun n hn => ?_
      rw [hU] at hn
      unfold jsDecY
      rw [if_pos (Finset.mem_filter.mp hn).2]
    have h2 : ∏ n ∈ D, (if jsDecY Q (κsOf Q q) km ym kp yp n = (Jv n).val
        then (1 : ℝ≥0∞) else 0) = ∏ n ∈ D, if decJY Q (κsOf Q q n) km ym (uOf Q n) =
          (Jv n).val then 1 else 0 := by
      refine Finset.prod_congr rfl fun n hn => ?_
      rw [hD] at hn
      unfold jsDecY
      rw [if_neg (show ¬(upAtY Q (κsOf Q q n) = true) by
        rw [(Finset.mem_filter.mp hn).2]; simp)]
    rw [h1, h2]
    ring
  simp_rw [hpt]
  have hinner : ∀ (kp : Fin (Q.R.w - 1 + m) → ℕ)
      (yp : (v : Fin (Q.R.w - 1 + m)) → Fin (kp v) → Pt),
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) false m v.val)
        (fun km ym => ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (Ap Jv kp yp * F (extJ Q Jv)) *
          Am Jv km ym) =
      ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), Ap Jv kp yp * (F (extJ Q Jv) *
        ∏ n ∈ D, ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n).val)) := by
    intro kp yp
    rw [decSum_finset_sum _ fun Jv km => (hAmm Jv km).const_mul _]
    refine Finset.sum_congr rfl fun Jv _ => ?_
    rw [decSum_const_mul _ (ENNReal.mul_ne_top (hAp1 Jv kp yp) (hF _)), hAm]
    dsimp only
    rw [hD, decSum_lawY Q hy false m (fun n => (Jv n).val), ← hD]
    ring
  simp_rw [hinner]
  rw [decSum_finset_sum _ fun Jv kp => (hApm Jv kp).mul_const _]
  refine Finset.sum_congr rfl fun Jv _ => ?_
  simp_rw [mul_comm (Ap Jv _ _)]
  rw [decSum_const_mul _ (ENNReal.mul_ne_top (hF _)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)), hAp]
  dsimp only
  rw [hU, decSum_lawY Q hy true m (fun n => (Jv n).val), ← hU,
    ← hUD fun n => ENNReal.ofReal (Q.P.spurWY (κsOf Q q n) (Jv n).val)]
  ring

end Y1

end

end TSPConstant3
