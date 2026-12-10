/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg.Gap
import TSPConstant.Limit.Degree
import TSPConstant.Prob.Plane.Four

/-!
# The degree term: Lemmas 8.28 and 8.29 and the sum (8.22) at finite n with their Poisson limits

Helper module of `Prob/Poisson/GapDeg` (package WP-P5c), for WP-T7 (Proposition 8.30
`prop:Mformula`, Proposition 8.32 `prop:Mcells`):

* Lemma 8.29 (`lem:threedisks`): the Venn atoms `WP_P5c.venn A I` of three sets, indexed by the
  nonempty `I ⊆ {0, 1, 2}` as in `MDisks.Psi`, carry the counts of the three sets
  (`WP_P5c.countIn_eq_sum_venn`), the Poisson sum with a void set is
  `e^{-(|B| + ∑ α_I)} ∑_{m ∈ 𝓜(K)} ∏ α_I^{m_I}/m_I!` (`sum_threeEvent_eq`), and
  `tendsto_torPi_threeSets` is the finite-n law with its limit.
* (8.22) (`eq:pformula`) for the event `E'` of the proof of Proposition 8.32: `MDisks.probE`
  is the alternating sum over the sign patterns with the areas of the frozen `MDisks`; the sets of
  a cell at the size `D` and the angle `ω` are `WP_P5c.mSet` with atom areas `D² α^e_I`
  (`WP_P5c.area_venn_mSet`) and `U_e = π + ∑ α^e_I` (`WP_P5c.Ueps_eq`);
  `tendsto_torPi_MDisks` gives `P_m(E') → probE D` for the torus balls of a marked sample,
  `tendsto_toReal_torPi_mEvent` the same in counts, `MDisks.probE_nonneg` its sign.
* The size integral (proof of Proposition 8.32, paper:2367-2371): `lintegral_bin_probE` gives
  `∫_{bin} 2 D⁶ probE D dD = MDisks.Psi Dm D_lo D_hi`.
* Lemma 8.28 (`lem:counts`) at finite n in plane distances: `eventually_lt_kth_marked_iff`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open ProbabilityTheory
open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_P5c

/-- The nonempty subsets of `{0, 1, 2}`: the index type of the Venn atoms of Lemma 8.29 and of
the count vectors of `MDisks.Psi`. -/
abbrev NE3 := {I : Finset (Fin 3) // I.Nonempty}

/-- The Venn atom of three sets with index set `I`: the points that lie in `A j` exactly for
`j ∈ I` (Lemma 8.29, paper:2224-2228). -/
def venn {α : Type*} (A : Fin 3 → Set α) (I : Finset (Fin 3)) : Set α :=
  {p | ∀ j, p ∈ A j ↔ j ∈ I}

/-- The index set of the sets that contain a point. -/
def vennIdx {α : Type*} (A : Fin 3 → Set α) (p : α) : Finset (Fin 3) :=
  by classical exact Finset.univ.filter fun j => p ∈ A j

theorem mem_venn_iff {α : Type*} (A : Fin 3 → Set α) (I : Finset (Fin 3)) (p : α) :
    p ∈ venn A I ↔ vennIdx A p = I := by
  classical
  simp only [venn, mem_ofPred_eq, vennIdx, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Distinct atoms are disjoint. -/
theorem disjoint_venn {α : Type*} (A : Fin 3 → Set α) {I J : Finset (Fin 3)} (hIJ : I ≠ J) :
    Disjoint (venn A I) (venn A J) := by
  rw [Set.disjoint_left]
  intro p hI hJ
  rw [mem_venn_iff] at hI hJ
  exact hIJ (hI.symm.trans hJ)

/-- An atom with a nonempty index set lies in each of its sets. -/
theorem venn_subset {α : Type*} (A : Fin 3 → Set α) {I : Finset (Fin 3)} {j : Fin 3}
    (hj : j ∈ I) : venn A I ⊆ A j :=
  fun _ hp => (hp j).mpr hj

/-- The atoms of measurable sets are measurable. -/
theorem measurableSet_venn {α : Type*} [MeasurableSpace α] {A : Fin 3 → Set α}
    (hA : ∀ j, MeasurableSet (A j)) (I : Finset (Fin 3)) : MeasurableSet (venn A I) := by
  classical
  have h : venn A I = ⋂ j, (if j ∈ I then A j else (A j)ᶜ) := by
    ext p
    simp only [venn, mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun j => ?_
    split_ifs with hj
    · simp [hj]
    · simp [hj]
  rw [h]
  exact MeasurableSet.iInter fun j => by
    split_ifs
    · exact hA j
    · exact (hA j).compl

/-- **Counts in three sets through their atoms**: the count in `A j` is the sum of the counts in
the atoms whose index set contains `j` (the proof of Lemma 8.29, paper:2233-2235). -/
theorem countIn_eq_sum_venn {m : ℕ} (z : Fin m → Tor) (S : Fin 3 → Set Tor) (j : Fin 3) :
    countIn z (S j) =
      ∑ I ∈ Finset.univ.filter (fun I : NE3 => j ∈ I.1), countIn z (venn S I.1) := by
  classical
  unfold countIn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : z l ∈ S j
  · have hne : (vennIdx S (z l)).Nonempty := ⟨j, by simp [vennIdx, hl]⟩
    rw [Finset.sum_eq_single_of_mem (⟨vennIdx S (z l), hne⟩ : NE3)
      (by simp [vennIdx, hl])]
    · simp [hl, mem_venn_iff]
    · intro I _ hI
      have : z l ∉ venn S I.1 := by
        rw [mem_venn_iff]
        intro h
        exact hI (Subtype.ext h.symm)
      simp [this]
  · rw [Finset.sum_eq_zero]
    · simp [hl]
    · intro I hI
      have hjI : j ∈ I.1 := (Finset.mem_filter.mp hI).2
      have : z l ∉ venn S I.1 := fun h => hl (venn_subset S hjI h)
      simp [this]

/-- The union of three sets is the disjoint union of the atoms with nonempty index sets, so its
area is the sum of the atom areas. -/
theorem area_iUnion_eq_sum_venn {A : Fin 3 → Set Pt} (hA : ∀ j, MeasurableSet (A j))
    (hAb : ∀ j, volume (A j) ≠ ∞) : area (⋃ j, A j) = ∑ I : NE3, area (venn A I.1) := by
  classical
  have hU : (⋃ j, A j) = ⋃ I : NE3, venn A I.1 := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have hne : (vennIdx A p).Nonempty := ⟨j, by simp [vennIdx, hj]⟩
      exact ⟨⟨vennIdx A p, hne⟩, (mem_venn_iff A _ p).mpr rfl⟩
    · rintro ⟨I, hI⟩
      obtain ⟨j, hj⟩ := I.2
      exact ⟨j, venn_subset A hj hI⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun I : NE3 => venn A I.1) :=
    fun I J hIJ => disjoint_venn A fun h => hIJ (Subtype.ext h)
  have hfin : ∀ I : NE3, volume (venn A I.1) ≠ ∞ := by
    intro I
    obtain ⟨j, hj⟩ := I.2
    exact ne_top_of_le_ne_top (hAb j) (measure_mono (venn_subset A hj))
  rw [hU, area, measure_iUnion hdisj fun I => measurableSet_venn hA I.1, tsum_fintype,
    ENNReal.toReal_sum fun I _ => hfin I]
  rfl

/-- The count vectors of the event of Lemma 8.29 with a void set: no point in the void set
(index `Sum.inl ()`) and at most `K j` points in the set `j`, counted through the atoms. -/
def threeEvent (K : Fin 3 → ℤ) : Set (Unit ⊕ NE3 → ℕ) :=
  {c | c (Sum.inl ()) = 0 ∧ ∀ j : Fin 3,
    ((∑ I ∈ Finset.univ.filter (fun I : NE3 => j ∈ I.1), c (Sum.inr I) : ℕ) : ℤ) ≤ K j}

/-- The counts of the event are at most `2` when every limit is at most `2`. -/
theorem lt_three_of_mem_threeEvent {K : Fin 3 → ℤ} (hK : ∀ j, K j ≤ 2)
    {c : Unit ⊕ NE3 → ℕ} (hc : c ∈ threeEvent K) (I : Unit ⊕ NE3) : c I < 3 := by
  obtain ⟨h0, h1⟩ := hc
  rcases I with u | I
  · rw [show u = () from rfl, h0]
    norm_num
  · obtain ⟨j, hj⟩ := I.2
    have hmem : I ∈ Finset.univ.filter (fun I : NE3 => j ∈ I.1) := by
      simp [hj]
    have := Finset.single_le_sum (f := fun I => c (Sum.inr I)) (fun _ _ => Nat.zero_le _) hmem
    have h := h1 j
    have hK2 := hK j
    omega

end WP_P5c

open Classical in
/-- **Lemma 8.29 with a void set on the product Poisson law** (`lem:threedisks`, paper:2224-2236):
the finite Poisson sum over the counts of `threeEvent` with the mean `β` of the void set and the
atom means `α_I` is `e^{-(β + ∑ α_I)} ∑_{m ∈ 𝓜(K)} ∏ α_I^{m_I}/m_I!`. -/
theorem sum_threeEvent_eq (K : Fin 3 → ℤ) (β : ℝ) (α : WP_P5c.NE3 → ℝ) :
    (∑ c : Unit ⊕ WP_P5c.NE3 → Fin 3, if (fun I => (c I : ℕ)) ∈ WP_P5c.threeEvent K then
        ∏ I, pw (Sum.elim (fun _ => β) α I) (c I) else 0) =
      Real.exp (-(β + ∑ I, α I)) * ∑ m : WP_P5c.NE3 → Fin 3,
        if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
            (m I : ℕ) : ℕ) : ℤ) ≤ K j
        then ∏ I, α I ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ) else 0 := by
  have hsplit : ∀ F : (Unit ⊕ WP_P5c.NE3 → Fin 3) → ℝ, ∑ c, F c =
      ∑ a : Fin 3, ∑ m : WP_P5c.NE3 → Fin 3, F (Sum.elim (fun _ => a) m) := by
    intro F
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Unit WP_P5c.NE3 (Fin 3)).symm
      (fun p => F ((Equiv.sumArrowEquivProdArrow _ _ _).symm p)) F (fun p => rfl),
      Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.funUnique Unit (Fin 3)) _ _ fun x => ?_
    have hx : x = fun _ => (Equiv.funUnique Unit (Fin 3)) x := by
      funext u
      rfl
    rw [hx]
    rfl
  have hpt : ∀ (a : Fin 3) (m : WP_P5c.NE3 → Fin 3),
      (if (fun I : Unit ⊕ WP_P5c.NE3 => ((Sum.elim (fun _ => a) m I : Fin 3) : ℕ)) ∈
          WP_P5c.threeEvent K then
        ∏ I : Unit ⊕ WP_P5c.NE3, pw (Sum.elim (fun _ => β) α I)
          ((Sum.elim (fun _ => a) m I : Fin 3) : ℕ) else 0) =
      if (a : ℕ) = 0 ∧ ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
          (m I : ℕ) : ℕ) : ℤ) ≤ K j then pw β a * ∏ I, pw (α I) (m I) else 0 := by
    intro a m
    refine if_congr ?_ ?_ rfl
    · simp only [WP_P5c.threeEvent, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    · rw [Fintype.prod_sum_type]
      simp
  rw [hsplit]
  simp only [hpt]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, true_and, one_ne_zero,
    OfNat.ofNat_ne_zero, false_and, ite_false, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [pw_zero, prod_pw, ← mul_assoc, ← Real.exp_add, neg_add]

open Classical in
/-- **Lemma 8.29 with a void set at finite n with its Poisson limit** (`lem:threedisks`,
paper:2224-2236, with the factor `e^{-|B(o, D)|}` of the proof of Proposition 8.30,
paper:2278-2279): for bounded measurable plane sets `B` and `A j` with `B` disjoint from each
`A j`, and limits `K j ≤ 2`, the probability that no free point has its representative in `B` and
at most `K j` in `A j` tends to `e^{-(|B| + ∑ α_I)} ∑_{m ∈ 𝓜(K)} ∏ α_I^{m_I}/m_I!`, with the atom
areas `α_I = area (venn A I)`. A negative limit admits no count vector, so the limit is `0`. -/
theorem tendsto_torPi_threeSets (k : ℕ) {B : Set Pt} {A : Fin 3 → Set Pt}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hA : ∀ j, MeasurableSet (A j))
    (hAb : ∀ j, Bornology.IsBounded (A j)) (hBA : ∀ j, Disjoint B (A j)) (K : Fin 3 → ℤ)
    (hK : ∀ j, K j ≤ 2) :
    Tendsto (fun m : ℕ => torPi m {z | countIn z (torLift (k + m + 1) ⁻¹' B) = 0 ∧
        ∀ j, (countIn z (torLift (k + m + 1) ⁻¹' A j) : ℤ) ≤ K j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(area B + ∑ I : WP_P5c.NE3, area (WP_P5c.venn A I.1))) *
        ∑ m : WP_P5c.NE3 → Fin 3,
          if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
              (m I : ℕ) : ℕ) : ℤ) ≤ K j
          then ∏ I, area (WP_P5c.venn A I.1) ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)
          else 0))) := by
  set P : Unit ⊕ WP_P5c.NE3 → Set Pt := Sum.elim (fun _ => B) (fun I => WP_P5c.venn A I.1)
    with hPdef
  have hP : ∀ I, MeasurableSet (P I) := by
    rintro (u | I)
    · exact hB
    · exact WP_P5c.measurableSet_venn hA _
  have hPb : ∀ I, Bornology.IsBounded (P I) := by
    rintro (u | I)
    · exact hBb
    · obtain ⟨j, hj⟩ := I.2
      exact (hAb j).subset (WP_P5c.venn_subset A hj)
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    rintro (u | I) (u' | I') h
    · exact absurd (by cases u; cases u'; rfl) h
    · obtain ⟨j, hj⟩ := I'.2
      exact (hBA j).mono_right (WP_P5c.venn_subset A hj)
    · obtain ⟨j, hj⟩ := I.2
      exact ((hBA j).mono_right (WP_P5c.venn_subset A hj)).symm
    · exact WP_P5c.disjoint_venn A fun hh => h (congrArg Sum.inr (Subtype.ext hh))
  have h := tendsto_torPi_torLift_free k 3 P hP hPb hdisj (WP_P5c.threeEvent K)
    (fun c hc I => WP_P5c.lt_three_of_mem_threeEvent hK hc I)
  have harea : ∀ I, area (P I) =
      Sum.elim (fun _ => area B) (fun I => area (WP_P5c.venn A I.1)) I := by
    rintro (u | I) <;> rfl
  simp only [harea] at h
  rw [sum_threeEvent_eq] at h
  refine h.congr fun m => ?_
  congr 1
  ext z
  simp only [mem_ofPred_eq, WP_P5c.threeEvent]
  have hc : ∀ j, countIn z (torLift (k + m + 1) ⁻¹' A j) =
      ∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
        countIn z (torLift (k + m + 1) ⁻¹' P (Sum.inr I)) :=
    fun j => WP_P5c.countIn_eq_sum_venn z (fun j => torLift (k + m + 1) ⁻¹' A j) j
  simp only [hc]
  rfl

/-! ### The event `E'` of Proposition 8.32 and the sum (8.22) -/

open Classical in
/-- **The probability of the event `E'`** (8.22) (`eq:pformula`, paper:2254-2256, and the
probability of `E'` in the proof of Proposition 8.32, paper:2363-2366) at the size `D`: the
alternating sum over the sign patterns `e` of `e^{-D² U_e} ∑_{m ∈ 𝓜(k^e)} ∏ (D² α^e_I)^{m_I}/m_I!`,
with the areas `MDisks.Ueps` and `MDisks.alpha` and the limits `MDisks.lim` of the frozen disk
data; a negative limit admits no count vector. -/
def MDisks.probE (Dm : MDisks) (D : ℝ) : ℝ :=
  ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
    (Real.exp (-(D ^ 2 * Dm.Ueps e)) *
      ∑ m : {I : Finset (Fin 3) // I.Nonempty} → Fin 3,
        if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter
            (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ) : ℕ) : ℤ) ≤
            Dm.lim e j
        then ∏ I, (D ^ 2 * Dm.alpha e I.1) ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ) else 0)

namespace WP_P5c

/-- The radius of the disk of site `j` for the sign pattern `e`. -/
def mRad (Dm : MDisks) (e : Fin 3 → Bool) (j : Fin 3) : ℝ :=
  if e j then Dm.rUp j else Dm.rLow j

/-- The plane set `D·A^e_j` of the cell at the size `D` and the angle `ω`: the disk around
`D R_ω a_j` outside `B(o, D)`. -/
def mSet (Dm : MDisks) (D ω : ℝ) (e : Fin 3 → Bool) (j : Fin 3) : Set Pt :=
  cdisk (D • rot ω (Dm.a j)) (D * mRad Dm e j) \ cdisk (0, 0) D

/-- The sets `D·A^e_j` are the images of the sets `A^e_j` of the frozen disk data. -/
theorem preimage_mSet (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ) (e : Fin 3 → Bool)
    (j : Fin 3) : (fun q => D • rot ω q) ⁻¹' mSet Dm D ω e j = Dm.set e j := by
  have h0 : cdisk ((0 : ℝ), (0 : ℝ)) D = cdisk (D • rot ω (0, 0)) (D * 1) := by
    rw [rot_zero, WP_P7a.smul_zero_pt, mul_one]
  rw [mSet, h0, preimage_sdiff, preimage_rotScale_cdisk ω hD, preimage_rotScale_cdisk ω hD,
    MDisks.set, mRad]
  split_ifs <;> rfl

/-- The atom areas of the sets `D·A^e_j` are `D²` times those of `A^e_j`. -/
theorem area_venn_mSet (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ) (e : Fin 3 → Bool)
    (I : Finset (Fin 3)) : area (venn (mSet Dm D ω e) I) = D ^ 2 * Dm.alpha e I := by
  rw [area_eq_rotScale ω hD.ne']
  have h : (fun q => D • rot ω q) ⁻¹' venn (mSet Dm D ω e) I = venn (Dm.set e) I := by
    ext q
    simp only [mem_preimage, venn, mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    rw [← preimage_mSet Dm hD ω e j]
    rfl
  rw [h]
  rfl

/-- The sets `A^e_j` are measurable. -/
theorem measurableSet_set (Dm : MDisks) (e : Fin 3 → Bool) (j : Fin 3) :
    MeasurableSet (Dm.set e j) := by
  unfold MDisks.set
  split_ifs
  · exact (WP_N3a.measurableSet_cdisk _ _).diff (WP_N3a.measurableSet_cdisk _ _)
  · exact (WP_N3a.measurableSet_cdisk _ _).diff (WP_N3a.measurableSet_cdisk _ _)

/-- The sets `A^e_j` have finite area. -/
theorem volume_set_ne_top (Dm : MDisks) (e : Fin 3 → Bool) (j : Fin 3) :
    volume (Dm.set e j) ≠ ∞ := by
  unfold MDisks.set
  split_ifs
  · exact ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (measure_mono sdiff_subset)
  · exact ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (measure_mono sdiff_subset)

/-- `U_e = π + ∑_I α^e_I`: the sets `A^e_j` lie outside `B(o, 1)`, and their union is the disjoint
union of the atoms. -/
theorem Ueps_eq (Dm : MDisks) (e : Fin 3 → Bool) :
    Dm.Ueps e = Real.pi + ∑ I : NE3, Dm.alpha e I.1 := by
  have hd : Disjoint (cdisk ((0 : ℝ), (0 : ℝ)) 1) (⋃ j, Dm.set e j) := by
    rw [Set.disjoint_iUnion_right]
    intro j
    unfold MDisks.set
    exact disjoint_sdiff_right
  have hm : MeasurableSet (⋃ j, Dm.set e j) := MeasurableSet.iUnion (measurableSet_set Dm e)
  have hf1 := WP_N3a.volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ)) 1
  have hf2 : volume (⋃ j, Dm.set e j) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j _ => volume_set_ne_top Dm e j)
      (measure_iUnion_fintype_le _ _)
  rw [MDisks.Ueps, area, measure_union hd hm, ENNReal.toReal_add hf1 hf2]
  change area (cdisk (0, 0) 1) + area (⋃ j, Dm.set e j) = _
  rw [WP_N3a.area_cdisk_eq _ zero_le_one, one_pow, mul_one,
    area_iUnion_eq_sum_venn (measurableSet_set Dm e) (volume_set_ne_top Dm e)]
  rfl

/-- The sets `D·A^e_j` are measurable and bounded and lie outside `B(o, D)`. -/
theorem measurableSet_mSet (Dm : MDisks) (D ω : ℝ) (e : Fin 3 → Bool) (j : Fin 3) :
    MeasurableSet (mSet Dm D ω e j) :=
  (WP_N3a.measurableSet_cdisk _ _).diff (WP_N3a.measurableSet_cdisk _ _)

theorem isBounded_mSet (Dm : MDisks) (D ω : ℝ) (e : Fin 3 → Bool) (j : Fin 3) :
    Bornology.IsBounded (mSet Dm D ω e j) :=
  (isBounded_cdisk _ _).subset sdiff_subset

theorem disjoint_mSet (Dm : MDisks) (D ω : ℝ) (e : Fin 3 → Bool) (j : Fin 3) :
    Disjoint (cdisk (0, 0) D) (mSet Dm D ω e j) :=
  disjoint_sdiff_right

end WP_P5c

open Classical in
/-- The limits of the three-set laws of the sign patterns, at the size `D`. -/
theorem tendsto_torPi_mSet (k : ℕ) (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (e : Fin 3 → Bool) (hK : ∀ j, Dm.lim e j ≤ 2) :
    Tendsto (fun m : ℕ => torPi m {z | countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) D) = 0 ∧
        ∀ j, (countIn z (torLift (k + m + 1) ⁻¹' WP_P5c.mSet Dm D ω e j) : ℤ) ≤ Dm.lim e j})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(D ^ 2 * Dm.Ueps e)) *
        ∑ m : WP_P5c.NE3 → Fin 3,
          if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
              (m I : ℕ) : ℕ) : ℤ) ≤ Dm.lim e j
          then ∏ I, (D ^ 2 * Dm.alpha e I.1) ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)
          else 0))) := by
  have h := tendsto_torPi_threeSets k (WP_N3a.measurableSet_cdisk (0, 0) D)
    (WP_P5c.isBounded_cdisk (0, 0) D) (WP_P5c.measurableSet_mSet Dm D ω e)
    (WP_P5c.isBounded_mSet Dm D ω e) (WP_P5c.disjoint_mSet Dm D ω e) (Dm.lim e) hK
  simp only [WP_P5c.area_venn_mSet Dm hD ω e, WP_N3a.area_cdisk_eq _ hD.le] at h
  have hU : Real.pi * D ^ 2 + ∑ I : WP_P5c.NE3, D ^ 2 * Dm.alpha e I.1 = D ^ 2 * Dm.Ueps e := by
    rw [WP_P5c.Ueps_eq, ← Finset.mul_sum]
    ring
  rw [hU] at h
  exact h

namespace WP_P5c

/-- On the event that no point lies in `T`, the count of `S \ T` is the count of `S`. -/
theorem countIn_sdiff_of_eq_zero {m : ℕ} (z : Fin m → Tor) (S : Set Tor) {T : Set Tor}
    (hT : countIn z T = 0) : countIn z (S \ T) = countIn z S := by
  have h1 := countIn_inter_add_sdiff z S T
  have h2 := countIn_le_of_subset z (inter_subset_right : S ∩ T ⊆ T)
  omega

/-- Sets of free points defined by an integer bound on a count are measurable. -/
theorem measurableSet_countIn_le {m : ℕ} {S : Set Tor} (hS : MeasurableSet S) (K : ℤ) :
    MeasurableSet {z : Fin m → Tor | (countIn z S : ℤ) ≤ K} :=
  (measurable_countIn hS) (Set.to_countable {n : ℕ | (n : ℤ) ≤ K}).measurableSet

/-- The sets `D·A^e_j` depend on `e` only through `e j`. -/
theorem mSet_of_eq (Dm : MDisks) (D ω : ℝ) {e e' : Fin 3 → Bool} {j : Fin 3} (h : e j = e' j) :
    mSet Dm D ω e j = mSet Dm D ω e' j := by
  simp only [mSet, mRad, h]

/-- The lower set lies in the upper set. -/
theorem mSet_false_subset (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ) (j : Fin 3)
    (hr : Dm.rLow j ≤ Dm.rUp j) :
    mSet Dm D ω (fun _ => false) j ⊆ mSet Dm D ω (fun _ => true) j := by
  simp only [mSet, mRad, ite_true, ite_false, Bool.false_eq_true]
  exact sdiff_subset_sdiff (cdisk_mono _ (mul_le_mul_of_nonneg_left hr hD.le)) le_rfl

end WP_P5c

/-- **(8.22) at finite n with its Poisson limit, as counts**: for disk data with
`rLow j ≤ rUp j` and `kUp j ≤ kLow j ≤ 2`, the probability that no free point has its
representative in `B(o, D)`, at most `kLow j` in the lower set `D·A^0_j` and more than `kUp j` in
the upper set `D·A^1_j` (the sets outside `B(o, D)`) tends to `MDisks.probE Dm D`. -/
theorem tendsto_toReal_torPi_mEvent (k : ℕ) (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (hr : ∀ j, Dm.rLow j ≤ Dm.rUp j) (hk : ∀ j, Dm.kUp j ≤ (Dm.kLow j : ℤ))
    (hk2 : ∀ j, Dm.kLow j ≤ 2) :
    Tendsto (fun m : ℕ => (torPi m {z : Fin m → Tor |
      countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) D) = 0 ∧
        (∀ j, countIn z (torLift (k + m + 1) ⁻¹' WP_P5c.mSet Dm D ω (fun _ => false) j) ≤
          Dm.kLow j) ∧
        (∀ j, Dm.kUp j <
          (countIn z (torLift (k + m + 1) ⁻¹' WP_P5c.mSet Dm D ω (fun _ => true) j) : ℤ))}).toReal)
      atTop (𝓝 (Dm.probE D)) := by
  classical
  set P : ℕ → Set Pt → Set Tor := fun n A => torLift n ⁻¹' A with hP
  set lowS : Fin 3 → Set Pt := WP_P5c.mSet Dm D ω (fun _ => false) with hlowS
  set upS : Fin 3 → Set Pt := WP_P5c.mSet Dm D ω (fun _ => true) with hupS
  set E2 : (m : ℕ) → Set (Fin m → Tor) := fun m => {z : Fin m → Tor |
    countIn z (P (k + m + 1) (cdisk (0, 0) D)) = 0 ∧
      (∀ j, countIn z (P (k + m + 1) (lowS j)) ≤ Dm.kLow j) ∧
      (∀ j, Dm.kUp j < (countIn z (P (k + m + 1) (upS j)) : ℤ))} with hE2
  change Tendsto (fun m : ℕ => (torPi m (E2 m)).toReal) atTop (𝓝 (Dm.probE D))
  have hX : ∀ m : ℕ, (torPi m (E2 m)).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (torPi m {z | countIn z (P (k + m + 1) (cdisk (0, 0) D)) = 0 ∧
          ∀ j, (countIn z (P (k + m + 1) (WP_P5c.mSet Dm D ω e j)) : ℤ) ≤ Dm.lim e j}).toReal := by
    intro m
    have hY : ∀ j, MeasurableSet {z : Fin m → Tor |
        (countIn z (P (k + m + 1) (upS j)) : ℤ) ≤ Dm.kUp j} := fun j =>
      WP_P5c.measurableSet_countIn_le (measurable_torLift _ (WP_P5c.measurableSet_mSet _ _ _ _ _))
        _
    have hYX : ∀ j, {z : Fin m → Tor | (countIn z (P (k + m + 1) (upS j)) : ℤ) ≤ Dm.kUp j} ⊆
        {z | (countIn z (P (k + m + 1) (lowS j)) : ℤ) ≤ (Dm.kLow j : ℤ)} := by
      intro j z hz
      have h1 : countIn z (P (k + m + 1) (lowS j)) ≤ countIn z (P (k + m + 1) (upS j)) :=
        WP_P5c.countIn_le_of_subset z (preimage_mono (f := torLift (k + m + 1))
          (WP_P5c.mSet_false_subset Dm hD ω j (hr j)))
      simp only [mem_ofPred_eq] at hz ⊢
      have := hk j
      omega
    have h := toReal_inter_iInter_sdiff (torPi m)
      {z | countIn z (P (k + m + 1) (cdisk (0, 0) D)) = 0}
      (fun j => {z | (countIn z (P (k + m + 1) (lowS j)) : ℤ) ≤ (Dm.kLow j : ℤ)})
      (fun j => {z | (countIn z (P (k + m + 1) (upS j)) : ℤ) ≤ Dm.kUp j}) hY hYX
    have hL : {z | countIn z (P (k + m + 1) (cdisk (0, 0) D)) = 0} ∩
        ⋂ j, ({z : Fin m → Tor | (countIn z (P (k + m + 1) (lowS j)) : ℤ) ≤ (Dm.kLow j : ℤ)} \
          {z | (countIn z (P (k + m + 1) (upS j)) : ℤ) ≤ Dm.kUp j}) = E2 m := by
      ext z
      simp only [hE2, mem_inter_iff, mem_iInter, Set.mem_sdiff, mem_ofPred_eq, not_le,
        Nat.cast_le]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨h0, fun j => (h j).1, fun j => (h j).2⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h0, fun j => ⟨h1 j, h2 j⟩⟩
    rw [hL] at h
    rw [h]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 3
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    cases hej : e j
    · simp only [hlowS, MDisks.lim, hej, Bool.false_eq_true, ite_false]
      rw [WP_P5c.mSet_of_eq Dm D ω (e := e) (e' := fun _ => false) hej]
      exact Iff.rfl
    · simp only [hupS, MDisks.lim, hej, ite_true]
      rw [WP_P5c.mSet_of_eq Dm D ω (e := e) (e' := fun _ => true) hej]
      exact Iff.rfl
  simp only [hX]
  refine tendsto_finsetSum _ fun e _ => Tendsto.const_mul _ ?_
  have hK : ∀ j, Dm.lim e j ≤ 2 := by
    intro j
    simp only [MDisks.lim]
    split_ifs
    · have := hk j
      have := hk2 j
      omega
    · exact_mod_cast hk2 j
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (tendsto_torPi_mSet k Dm hD ω e hK)
  have hnn : 0 ≤ Real.exp (-(D ^ 2 * Dm.Ueps e)) * ∑ m : WP_P5c.NE3 → Fin 3,
      (if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
          (m I : ℕ) : ℕ) : ℤ) ≤ Dm.lim e j
        then ∏ I, (D ^ 2 * Dm.alpha e I.1) ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ) else 0) := by
    refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun m _ => ?_)
    split_ifs
    · exact Finset.prod_nonneg fun I _ => div_nonneg (pow_nonneg (mul_nonneg (sq_nonneg D)
        ENNReal.toReal_nonneg) _) (Nat.cast_nonneg _)
    · exact le_rfl
  rw [ENNReal.toReal_ofReal hnn] at h
  exact h

/-- `MDisks.probE Dm D ≥ 0` for nested disk data: it is a limit of probabilities. -/
theorem MDisks.probE_nonneg (Dm : MDisks) {D : ℝ} (hD : 0 < D)
    (hr : ∀ j, Dm.rLow j ≤ Dm.rUp j) (hk : ∀ j, Dm.kUp j ≤ (Dm.kLow j : ℤ))
    (hk2 : ∀ j, Dm.kLow j ≤ 2) : 0 ≤ Dm.probE D :=
  ge_of_tendsto' (tendsto_toReal_torPi_mEvent 0 Dm hD 0 hr hk hk2) fun _ => ENNReal.toReal_nonneg

/-- **(8.22) at finite n with its Poisson limit** (`eq:pformula`, paper:2254-2280; the event `E'`
of the proof of Proposition 8.32 `prop:Mcells`, paper:2345-2366, with Lemma 8.29): for disk
data with `rLow j ≤ rUp j`, `kUp j ≤ kLow j ≤ 2`, a size `D > 0` and an angle `ω`, the probability
that no free point lies within rescaled distance `D` of the origin, at most `kLow j` free points
lie within `D·rLow j` of `D R_ω a_j`, and more than `kUp j` within `D·rUp j` of it, tends to
`MDisks.probE Dm D`. A site with `kUp j = -1` has no upper condition: the event `kUp j < count`
always holds, and the terms of the patterns with `e j = true` vanish. -/
theorem tendsto_torPi_MDisks (k : ℕ) (Dm : MDisks) {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (hr : ∀ j, Dm.rLow j ≤ Dm.rUp j) (hk : ∀ j, Dm.kUp j ≤ (Dm.kLow j : ℤ))
    (hk2 : ∀ j, Dm.kLow j ≤ 2) :
    Tendsto (fun m : ℕ => torPi m {z |
      (∀ i, D < Real.sqrt ((k + m + 1 : ℕ) : ℝ) * torDist 0 (z i)) ∧
        (∀ j, countIn z {w | Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
          torDist (iota (k + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rLow j} ≤ Dm.kLow j) ∧
        (∀ j, Dm.kUp j < (countIn z {w | Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
          torDist (iota (k + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rUp j} : ℤ))}) atTop
      (𝓝 (ENNReal.ofReal (Dm.probE D))) := by
  have hlim' := (ENNReal.tendsto_ofReal (tendsto_toReal_torPi_mEvent k Dm hD ω hr hk hk2)).congr
    fun m => ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine hlim'.congr' ?_
  have hballs := Filter.eventually_all.mpr fun j : Fin 3 =>
    (WP_P5c.eventually_torBall_eq k (D • rot ω (Dm.a j)) (D * Dm.rLow j)).and
      (WP_P5c.eventually_torBall_eq k (D • rot ω (Dm.a j)) (D * Dm.rUp j))
  filter_upwards [hballs] with m hm
  have hn : k + m + 1 ≠ 0 := by omega
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  have hvoid : countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) D) = 0 ↔
      ∀ i, D < Real.sqrt ((k + m + 1 : ℕ) : ℝ) * torDist 0 (z i) := by
    rw [← WP_P5c.torBall_zero_eq hn D, countIn_eq_zero_iff]
    simp only [mem_ofPred_eq, not_le]
  have hlow : ∀ j, WP_P5c.mSet Dm D ω (fun _ => false) j =
      cdisk (D • rot ω (Dm.a j)) (D * Dm.rLow j) \ cdisk (0, 0) D := fun j => by
    simp only [WP_P5c.mSet, WP_P5c.mRad, Bool.false_eq_true, ite_false]
  have hup : ∀ j, WP_P5c.mSet Dm D ω (fun _ => true) j =
      cdisk (D • rot ω (Dm.a j)) (D * Dm.rUp j) \ cdisk (0, 0) D := fun j => by
    simp only [WP_P5c.mSet, WP_P5c.mRad, ite_true]
  rw [hvoid]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hz : countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) D) = 0 := hvoid.mpr h0
    refine ⟨h0, fun j => ?_, fun j => ?_⟩
    · rw [(hm j).1, ← WP_P5c.countIn_sdiff_of_eq_zero z _ hz]
      have := h1 j
      rwa [hlow] at this
    · rw [(hm j).2, ← WP_P5c.countIn_sdiff_of_eq_zero z _ hz]
      have := h2 j
      rwa [hup] at this
  · rintro ⟨h0, h1, h2⟩
    have hz : countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) D) = 0 := hvoid.mpr h0
    refine ⟨h0, fun j => ?_, fun j => ?_⟩
    · have h1j := h1 j
      rw [(hm j).1, ← WP_P5c.countIn_sdiff_of_eq_zero z _ hz] at h1j
      rw [hlow]
      exact h1j
    · have h2j := h2 j
      rw [(hm j).2, ← WP_P5c.countIn_sdiff_of_eq_zero z _ hz] at h2j
      rw [hup]
      exact h2j

/-! ### The size integral over a bin: `Ψ` of Proposition 8.32 -/

namespace WP_P5c

/-- `U_e ≥ π > 0`. -/
theorem Ueps_pos (Dm : MDisks) (e : Fin 3 → Bool) : 0 < Dm.Ueps e := by
  rw [Ueps_eq]
  have : 0 ≤ ∑ I : NE3, Dm.alpha e I.1 :=
    Finset.sum_nonneg fun I _ => ENNReal.toReal_nonneg
  linarith [Real.pi_pos]

open Classical in
/-- `2 D⁶ P_D(E')` as a finite sum of the terms `D^{2|m|+6} e^{-D² U_e}`. -/
theorem two_mul_pow_six_mul_probE (Dm : MDisks) (D : ℝ) :
    2 * D ^ 6 * Dm.probE D =
      ∑ e : Fin 3 → Bool, ∑ m : NE3 → Fin 3,
        ((-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
          (if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : NE3 => j ∈ I.1),
              (m I : ℕ) : ℕ) : ℤ) ≤ Dm.lim e j
            then ∏ I, Dm.alpha e I.1 ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ) else 0) * 2) *
          (D ^ (2 * (∑ I, (m I : ℕ)) + 6) * Real.exp (-(D ^ 2 * Dm.Ueps e))) := by
  unfold MDisks.probE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : ∏ I : NE3, (D ^ 2 * Dm.alpha e I.1) ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ) =
      D ^ (2 * ∑ I, (m I : ℕ)) * ∏ I : NE3, Dm.alpha e I.1 ^ (m I : ℕ) /
        ((m I : ℕ).factorial : ℝ) := by
    simp_rw [mul_pow, mul_div_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
  split_ifs
  · rw [hprod, pow_add]
    ring
  · ring

end WP_P5c

open Classical in
/-- **The size integral of `2 D⁶ P_D(E')` over a bin is `Ψ`** (the integration step of the proof of
Proposition 8.32, paper:2367-2371, with `I_p` of paper:2304-2308): for nested disk data and a bin
`D_lo < D ≤ D_hi` with `0 ≤ D_lo`, `∫ 2 D⁶ probE = MDisks.Psi Dm D_lo D_hi`, as a lower
integral. -/
theorem lintegral_bin_probE (Dm : MDisks) {Dlo : ℝ} (hlo : 0 ≤ Dlo) (Dhi : Option ℝ)
    (hhi : ∀ D ∈ Dhi, Dlo ≤ D) (hr : ∀ j, Dm.rLow j ≤ Dm.rUp j)
    (hk : ∀ j, Dm.kUp j ≤ (Dm.kLow j : ℤ)) (hk2 : ∀ j, Dm.kLow j ≤ 2) :
    ∫⁻ D in {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'},
        ENNReal.ofReal (2 * D ^ 6) * ENNReal.ofReal (Dm.probE D) =
      ENNReal.ofReal (Dm.Psi Dlo Dhi) := by
  set S : Set ℝ := {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'} with hS
  have hSm : MeasurableSet S := measurableSet_setOf_bin Dlo Dhi
  have hint : ∀ (e : Fin 3 → Bool) (m : WP_P5c.NE3 → Fin 3) (c : ℝ),
      Integrable (fun D : ℝ => c * (D ^ (2 * (∑ I, (m I : ℕ)) + 6) *
        Real.exp (-(D ^ 2 * Dm.Ueps e)))) (volume.restrict S) := fun e m c =>
    (integrableOn_setOf_bin _ (WP_P5c.Ueps_pos Dm e) Dlo Dhi).const_mul c
  have hfi : Integrable (fun D : ℝ => 2 * D ^ 6 * Dm.probE D) (volume.restrict S) := by
    simp only [WP_P5c.two_mul_pow_six_mul_probE]
    exact integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun m _ => hint e m _
  have hnn : 0 ≤ᵐ[volume.restrict S] fun D : ℝ => 2 * D ^ 6 * Dm.probE D := by
    filter_upwards [ae_restrict_mem hSm] with D hD
    have hD0 : 0 < D := lt_of_le_of_lt hlo hD.1
    exact mul_nonneg (by positivity) (MDisks.probE_nonneg Dm hD0 hr hk hk2)
  have hval : ∫ D in S, 2 * D ^ 6 * Dm.probE D =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        ∑ m : WP_P5c.NE3 → Fin 3,
          if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter (fun I : WP_P5c.NE3 => j ∈ I.1),
              (m I : ℕ) : ℕ) : ℤ) ≤ Dm.lim e j
          then (∏ I, Dm.alpha e I.1 ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)) *
            IpBin (2 * (∑ I, (m I : ℕ)) + 7) (Dm.Ueps e) Dlo Dhi
          else 0 := by
    simp only [WP_P5c.two_mul_pow_six_mul_probE]
    rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun m _ => hint e m _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finsetSum _ fun m _ => hint e m _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_IpBin _ (WP_P5c.Ueps_pos Dm e) hlo Dhi hhi]
    split_ifs
    · ring
    · ring
  have hnn' : 0 ≤ ∫ D in S, 2 * D ^ 6 * Dm.probE D := integral_nonneg_of_ae hnn
  calc ∫⁻ D in S, ENNReal.ofReal (2 * D ^ 6) * ENNReal.ofReal (Dm.probE D)
      = ∫⁻ D in S, ENNReal.ofReal (2 * D ^ 6 * Dm.probE D) := by
        refine setLIntegral_congr_fun hSm fun D _ => ?_
        exact (ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * D ^ 6)).symm
    _ = ENNReal.ofReal (∫ D in S, 2 * D ^ 6 * Dm.probE D) :=
        (ofReal_integral_eq_lintegral_ofReal hfi hnn).symm
    _ = ENNReal.ofReal (Dm.Psi Dlo Dhi) := by
        rw [MDisks.Psi, ← hval, max_eq_right hnn']

/-! ### Lemma 8.28 at finite n in plane distances -/

namespace WP_P5c

/-- The marked torus points are the images of the plane points `0, v 0, …, v (k - 1)`. -/
theorem markedPts_eq {k : ℕ} (n : ℕ) (v : Fin k → Pt) (i : Fin (k + 1)) :
    markedPts n v i = iota n ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin (k + 1) → Pt) i) := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [markedPts, Fin.cons_zero]
    exact (iota_zero n).symm
  · simp only [markedPts, Fin.cons_succ]

end WP_P5c

/-- **Lemma 8.28 at finite n** (`lem:counts`, paper:2215-2222): for fixed marked plane points
`v` and a radius `r`, for all large samples, the `K`-th nearest distance at the marked index `i`
exceeds `r` exactly when the other marked points within plane distance `r` of it (the number
`n_i(r)` of the lemma) and the free points with representatives in the plane disk of radius `r`
around it are together fewer than `K`. On the event that no free point lies in `B(o, D)`, the
free count is that of the disk without `B(o, D)` (`WP_P5c.countIn_sdiff_of_eq_zero`), which is
`𝒩_j(r)` of the lemma. -/
theorem eventually_lt_kth_marked_iff (k K : ℕ) (hK : 1 ≤ K) (v : Fin k → Pt) (i : Fin (k + 1))
    (r : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      r < kth (Dn (marked (k + m + 1) v z)) K (stdTuple k m i) ↔
        ((Finset.univ.erase i).filter fun p : Fin (k + 1) =>
            euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin (k + 1) → Pt) i)
              ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin (k + 1) → Pt) p) ≤ r).card +
          countIn z (torLift (k + m + 1) ⁻¹'
            cdisk ((Fin.cons ((0 : ℝ), (0 : ℝ)) v : Fin (k + 1) → Pt) i) r) < K := by
  set y : Fin (k + 1) → Pt := Fin.cons ((0 : ℝ), (0 : ℝ)) v with hy
  set C : ℝ := ∑ p, (|(y p).1| + |(y p).2|) with hC
  have hyC : ∀ p, |(y p).1| ≤ C ∧ |(y p).2| ≤ C := by
    intro p
    have h := Finset.single_le_sum (f := fun p => |(y p).1| + |(y p).2|)
      (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)
    have h1 := abs_nonneg (y p).1
    have h2 := abs_nonneg (y p).2
    constructor <;> linarith
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((k + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (WP_P5c.tendsto_size k))
  filter_upwards [hlim.eventually_gt_atTop (4 * C), WP_P5c.eventually_torBall_eq k (y i) r,
    eventually_gt_atTop K] with m hm hball hKm z
  rw [lt_kth_marked_iff hK (by omega) v z i r]
  have hdist : ∀ p, Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
      torDist (WP_P5c.markedPts (k + m + 1) v i) (WP_P5c.markedPts (k + m + 1) v p) =
      euclidDist (y i) (y p) := by
    intro p
    rw [WP_P5c.markedPts_eq, WP_P5c.markedPts_eq]
    obtain ⟨hi1, hi2⟩ := hyC i
    obtain ⟨hp1, hp2⟩ := hyC p
    refine torDist_iota_eq ?_ ?_
    · calc |(y i).1 - (y p).1| ≤ |(y i).1| + |(y p).1| := abs_sub _ _
        _ ≤ Real.sqrt ((k + m + 1 : ℕ) : ℝ) / 2 := by linarith
    · calc |(y i).2 - (y p).2| ≤ |(y i).2| + |(y p).2| := abs_sub _ _
        _ ≤ Real.sqrt ((k + m + 1 : ℕ) : ℝ) / 2 := by linarith
  simp only [hdist]
  rw [WP_P5c.markedPts_eq, hball]

/-- The hypotheses of `tendsto_torPi_MDisks`, `MDisks.probE_nonneg` and `lintegral_bin_probE`
follow from the conditions `MDisks.Admissible` of a cell at one point. -/
theorem MDisks.Admissible.limits {κ c : ℝ} {Dm : MDisks} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (h : Dm.Admissible κ c ξ1 ξ2 η Dsz) :
    (∀ j, Dm.rLow j ≤ Dm.rUp j) ∧ (∀ j, Dm.kUp j ≤ (Dm.kLow j : ℤ)) ∧ ∀ j, Dm.kLow j ≤ 2 := by
  refine ⟨fun j => (h.nested j).1, fun j => (h.nested j).2.1, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := h.low_ok j
  rcases le_or_gt (Dm.rLow j) 0 with hr | hr
  · exact (h1 hr).2.le
  · have := (h2 hr).2
    omega

end

end TSPConstant
