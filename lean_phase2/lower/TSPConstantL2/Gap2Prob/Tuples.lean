/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Assembly

/-!
# The hypotheses of the limit tools for the functionals of G3 and G4

The limit tools `le_liminf_tuples` and `limsup_tuples_le_of_dominated` (P1 `Prob/Marked.lean`)
need a functional of ordered tuples that is equivariant under relabelling (`hperm`), invariant
under common translations (`htrans`) and measurable (`hmeas`). This file proves the three
properties for

* `PF n x τ = ofReal (Pval κ c t C (Dn x) τ)` on `Tuple 3 n` (G3, `k = 3`), and
* `QF n x τ = Q4val κ c t C (Dn x) τ` on `Tuple 4 n` (G4, `k = 4`), where
  `Q4val = 1{τ|₄ selected} 1{τ 4 bad}`: the far point `x = τ 4` is the fifth point of the tuple.

`sum_Qval_eq` writes the far part of G4 as a sum over `Tuple 4 n`:
`∑_{τ : Tuple 3 n} Qval τ = ∑_{τ : Tuple 4 n} Q4val τ` (each bad point outside the nearest triple is
the fifth point of exactly one tuple), with the general step `sum_tuple_succ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

variable {n : ℕ}

/-! ## Relabelling -/

theorem sCoord_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (τ : Tuple 3 n) :
    sCoord (fun a b => d (σ a) (σ b)) τ = sCoord d (τ.trans σ.toEmbedding) := rfl

theorem sTrip_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (τ : Tuple 3 n) :
    sTrip (fun a b => d (σ a) (σ b)) τ ↔ sTrip d (τ.trans σ.toEmbedding) := by
  unfold sTrip
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p hp => ?_, fun h p hp => ?_⟩)
  · have h' := h (σ.symm p) fun i e => hp i (by rw [e, Equiv.apply_symm_apply])
    rwa [Equiv.apply_symm_apply] at h'
  · exact h (σ p) fun i e => hp i (σ.injective e)

theorem sGood_comp_perm (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (v p : Fin n) :
    sGood κ c t (fun a b => d (σ a) (σ b)) v p ↔ sGood κ c t d (σ v) (σ p) := by
  unfold sGood
  rw [gap_pot_comp_perm]

theorem sNfar_comp_perm (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (τ : Tuple 3 n) :
    sNfar κ c t (fun a b => d (σ a) (σ b)) τ = sNfar κ c t d (τ.trans σ.toEmbedding) := by
  unfold sNfar
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext p
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
    Function.Embedding.trans_apply, gap_pot_comp_perm]
  constructor
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    exact ⟨fun i e => hq i (σ.injective e), hb⟩
  · rintro ⟨hp, hb⟩
    refine ⟨σ.symm p, ⟨fun i e => hp i (by rw [e, Equiv.apply_symm_apply]), ?_⟩,
      Equiv.apply_symm_apply σ p⟩
    rwa [Equiv.apply_symm_apply]

theorem sSel_comp_perm (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Tuple 3 n) :
    sSel κ c t C (fun a b => d (σ a) (σ b)) τ ↔ sSel κ c t C d (τ.trans σ.toEmbedding) := by
  unfold sSel
  rw [sTrip_comp_perm, sCoord_comp_perm, sGood_comp_perm, sGood_comp_perm]
  rfl

theorem Pval_comp_perm (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Tuple 3 n) :
    Pval κ c t C (fun a b => d (σ a) (σ b)) τ = Pval κ c t C d (τ.trans σ.toEmbedding) := by
  classical
  unfold Pval
  exact if_congr (sSel_comp_perm κ c t C d σ τ)
    (by rw [if_congr (sGood_comp_perm κ c t d σ _ _) rfl rfl]; rfl) rfl

/-! ## The functional of G3 -/

/-- The functional of G3 on `Tuple 3 n`. -/
def PF (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) (x : Fin n → Tor) (τ : Tuple 3 n) : ℝ≥0∞ :=
  ENNReal.ofReal (Pval κ c t C (Dn x) τ)

theorem PF_perm (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) :
    ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (τ : Tuple 3 n),
      PF κ c t C n (x ∘ σ) τ = PF κ c t C n x (τ.trans σ.toEmbedding) := by
  intro n x σ τ
  unfold PF
  rw [Dn_comp_perm, Pval_comp_perm]

theorem PF_trans (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) :
    ∀ n (x : Fin n → Tor) (a : Tor) (τ : Tuple 3 n),
      PF κ c t C n (fun i => x i + a) τ = PF κ c t C n x τ := by
  intro n x a τ
  unfold PF
  rw [Dn_add_const]

theorem PF_meas (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    ∀ n (τ : Tuple 3 n), Measurable fun x => PF κ c t C n x τ := fun _ τ =>
  ENNReal.measurable_ofReal.comp ((measurable_Pval κ c t hC τ).comp measurable_Dn)

theorem Pn2_eq (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) :
    Pn2 κ c t C n = (∫⁻ x, ∑ τ : Tuple 3 n, PF κ c t C n x τ ∂torPi n) / n := rfl

/-! ## The functional of G4 on `Tuple 4 n` -/

/-- The tuple `(τ, x)` for a point `x` outside `τ`. -/
def snocEmb {k : ℕ} (τ : Tuple k n) (x : Fin n) (hx : ∀ i, τ i ≠ x) : Tuple (k + 1) n :=
  ⟨Fin.snoc (α := fun _ => Fin n) τ x, by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hx b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hx a)
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg _ (τ.injective hab)⟩

theorem snocEmb_castSucc {k : ℕ} (τ : Tuple k n) (x : Fin n) (hx : ∀ i, τ i ≠ x)
    (i : Fin (k + 1)) : snocEmb τ x hx (Fin.castSucc i) = τ i := by
  change Fin.snoc (α := fun _ => Fin n) (⇑τ) x (Fin.castSucc i) = τ i
  rw [Fin.snoc_castSucc]

theorem snocEmb_last {k : ℕ} (τ : Tuple k n) (x : Fin n) (hx : ∀ i, τ i ≠ x) :
    snocEmb τ x hx (Fin.last (k + 1)) = x := by
  change Fin.snoc (α := fun _ => Fin n) (⇑τ) x (Fin.last (k + 1)) = x
  rw [Fin.snoc_last]

/-- **A sum over `Tuple (k + 1) n`** is a sum over `Tuple k n` and the points outside the tuple. -/
theorem sum_tuple_succ {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Tuple k n → Fin n → M) :
    ∑ τ : Tuple (k + 1) n, f (Fin.castSuccEmb.trans τ) (τ (Fin.last (k + 1))) =
      ∑ τ : Tuple k n, ∑ x ∈ Finset.univ.filter (fun x => ∀ i, τ i ≠ x), f τ x := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun τ _ => ⟨Fin.castSuccEmb.trans τ, τ (Fin.last (k + 1))⟩)
    (fun p hp => snocEmb p.1 p.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
    (fun τ _ => ?_) (fun p _ => Finset.mem_univ _) (fun τ _ => ?_) (fun p hp => ?_)
    (fun τ _ => rfl)
  · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i
    exact τ.injective.ne (Fin.castSucc_lt_last i).ne
  · have hx : ∀ i, (Fin.castSuccEmb.trans τ) i ≠ τ (Fin.last (k + 1)) := fun i =>
      τ.injective.ne (Fin.castSucc_lt_last i).ne
    refine Function.Embedding.ext fun a => ?_
    induction a using Fin.lastCases with
    | last => exact snocEmb_last (Fin.castSuccEmb.trans τ) (τ (Fin.last (k + 1))) hx
    | cast a => exact snocEmb_castSucc (Fin.castSuccEmb.trans τ) (τ (Fin.last (k + 1))) hx a
  · obtain ⟨τ, x⟩ := p
    have hx : ∀ i, τ i ≠ x := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have h1 : Fin.castSuccEmb.trans (snocEmb τ x hx) = τ :=
      Function.Embedding.ext fun a => snocEmb_castSucc τ x hx a
    simp only [h1, snocEmb_last τ x hx]

open Classical in
/-- The far part of G4 on `Tuple 4 n`: `1{the first four points selected} 1{τ 4 bad}`. -/
def Q4val (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ) (τ : Tuple 4 n) : ℝ :=
  if sSel κ c t C d (Fin.castSuccEmb.trans τ) ∧
      gap d (pot κ c d) ((Fin.castSuccEmb.trans τ) 0) (τ (Fin.last 4)) < t then 1 else 0

open Classical in
theorem Qval_eq_sum (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (τ : Tuple 3 n) :
    Qval κ c t C d τ = ∑ x ∈ Finset.univ.filter (fun x => ∀ i, τ i ≠ x),
      (if sSel κ c t C d τ ∧ gap d (pot κ c d) (τ 0) x < t then (1 : ℝ) else 0) := by
  unfold Qval
  by_cases h : sSel κ c t C d τ
  · rw [if_pos h]
    simp only [h, true_and]
    rw [Finset.sum_boole, Finset.filter_filter]
    rfl
  · rw [if_neg h]
    simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- **The far part as a sum over `Tuple 4 n`.** -/
theorem sum_Qval_eq (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ) :
    ∑ τ : Tuple 3 n, Qval κ c t C d τ = ∑ τ : Tuple 4 n, Q4val κ c t C d τ := by
  classical
  simp only [Qval_eq_sum]
  rw [← sum_tuple_succ (k := 3)
    (fun τ x => if sSel κ c t C d τ ∧ gap d (pot κ c d) (τ 0) x < t then (1 : ℝ) else 0)]
  rfl

theorem Q4val_nonneg (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (τ : Tuple 4 n) : 0 ≤ Q4val κ c t C d τ := by
  unfold Q4val
  split_ifs <;> norm_num

theorem Q4val_comp_perm (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Tuple 4 n) :
    Q4val κ c t C (fun a b => d (σ a) (σ b)) τ = Q4val κ c t C d (τ.trans σ.toEmbedding) := by
  classical
  unfold Q4val
  refine if_congr ?_ rfl rfl
  rw [sSel_comp_perm, gap_pot_comp_perm]
  exact Iff.rfl

/-- The functional of G4 on `Tuple 4 n`. -/
def QF (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) (x : Fin n → Tor) (τ : Tuple 4 n) : ℝ≥0∞ :=
  ENNReal.ofReal (Q4val κ c t C (Dn x) τ)

theorem QF_perm (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) :
    ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (τ : Tuple 4 n),
      QF κ c t C n (x ∘ σ) τ = QF κ c t C n x (τ.trans σ.toEmbedding) := by
  intro n x σ τ
  unfold QF
  rw [Dn_comp_perm, Q4val_comp_perm]

theorem QF_trans (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) :
    ∀ n (x : Fin n → Tor) (a : Tor) (τ : Tuple 4 n),
      QF κ c t C n (fun i => x i + a) τ = QF κ c t C n x τ := by
  intro n x a τ
  unfold QF
  rw [Dn_add_const]

theorem measurable_Q4val (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C)
    (τ : Tuple 4 n) : Measurable fun d : Fin n → Fin n → ℝ => Q4val κ c t C d τ := by
  unfold Q4val
  refine Measurable.ite (measurableSet_setOfPred.2 ((measurable_sSel κ c t hC _).and ?_))
    measurable_const measurable_const
  exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_gap_pot κ c _ _) measurable_const)

theorem QF_meas (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    ∀ n (τ : Tuple 4 n), Measurable fun x => QF κ c t C n x τ := fun _ τ =>
  ENNReal.measurable_ofReal.comp ((measurable_Q4val κ c t hC τ).comp measurable_Dn)

/-- `Qn2` as the mean per point of a sum over `Tuple 4 n`, the form of
`limsup_tuples_le_of_dominated` with `k = 4`. -/
theorem Qn2_eq (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) :
    Qn2 κ c t C n = (∫⁻ x, ∑ τ : Tuple 4 n, QF κ c t C n x τ ∂torPi n) / n := by
  unfold Qn2 QF
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ => Qval_nonneg _ _ _ _ _ τ,
    ← ENNReal.ofReal_sum_of_nonneg fun τ _ => Q4val_nonneg _ _ _ _ _ τ, sum_Qval_eq]

end Gap2

end

end TSPConstantL2
