/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3BSound.Family

/-!
# Blocks of square rows in the check of `T₃` with choice (B)

Helper module of WP-N12b for Proposition 8.18 (`prop:cells3`, paper:1868-1965): the check
`TSPCheck.T3B.block` sums the cells of the rows `t₀ ≤ t < t₁` (row `t mod 2^hExp` of the level
`t / 2^hExp`), so that a shard can be smaller than a level. Its rounded sum is a lower bound of
the real sum `4πκ ∑_t rowR3B` (`block_sound3B`), and the cells of the blocks of a monotone
sequence of cuts form one family of pairwise disjoint cells (`allBlockCells3B`,
`allBlockCells_pairwise3B`, `allBlockCells_value3B`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12b

open WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The real sum of the row `j` of the level `l`. -/
noncomputable def rowR3B (κ c : α) (d : α × α) (g : T3Grid) (l j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR3B κ c d g l i j

theorem rowR_nonneg3B (κ c : α) (d : α × α) (g : T3Grid) (l j : ℕ) : 0 ≤ rowR3B κ c d g l j :=
  Finset.sum_nonneg fun _ _ => termR_nonneg3B κ c d g l _ _

theorem rowVal_lo3B (κ c : α) (d : α × α) (g : T3Grid) (l j : ℕ) :
    Elem.Lo (T3B.rowVal κ c d g l j) (rowR3B κ c d g l j) := by
  unfold T3B.rowVal rowR3B
  by_cases hl : (T2.levelAt (T3.toT2 g) l : T2.Level α).ok = true
  · simp only [hl, ↓reduceIte]
    intro hh
    have := DirArithModel.sumDn_le _ (fun i => termR3B κ c d g l i j) 0 _
      (fun i _ _ hf _ => ((cellTerm_lo3B κ c d g l i j) hf).2) hh
    simpa using this
  · have hl' : (T2.levelAt (T3.toT2 g) l : T2.Level α).ok = false := by simpa using hl
    have h0 : ∀ i, termR3B κ c d g l i j = 0 := by
      intro i
      simp [termR3B, cellOK3B, hl']
    simp only [hl', Bool.false_eq_true, ↓reduceIte, h0, Finset.sum_const_zero]
    exact Elem.lo_zLo le_rfl

theorem blockVal_lo3B {κ c : α} (hκ : vl κ = kappa0) (g : T3Grid) (t₀ t₁ : ℕ) :
    Elem.Lo (T3B.blockVal κ c g t₀ t₁) (4 * Real.pi * kappa0 *
      ∑ u ∈ Finset.range (t₁ - t₀), rowR3B κ c (stepOf3 g) g ((t₀ + u) / 2 ^ g.hExp)
        ((t₀ + u) % 2 ^ g.hExp)) := by
  have hs : Elem.Lo (DirArith.sumDn (fun t => T3B.rowVal κ c (stepOf3 g) g (t / 2 ^ g.hExp)
      (t % 2 ^ g.hExp)) t₀ (t₁ - t₀))
      (∑ u ∈ Finset.range (t₁ - t₀), rowR3B κ c (stepOf3 g) g ((t₀ + u) / 2 ^ g.hExp)
        ((t₀ + u) % 2 ^ g.hExp)) := by
    intro h
    exact DirArithModel.sumDn_le _ _ t₀ _ (fun t _ _ hf _ =>
      ((rowVal_lo3B κ c (stepOf3 g) g _ _) hf).2) h
  have h4 : Elem.Lo (Elem.cDn 4 0 : α × Bool) 4 := (Elem.lo_cDn 4 0).mono (by norm_num)
  have h4π := Elem.lo_mul h4 Elem.piLo_sound (by norm_num) Real.pi_pos.le
  have h4πκ := Elem.lo_mul h4π ((Elem.lo_chk κ).mono hκ.le) (by positivity) kappa0_pos.le
  exact Elem.lo_mul h4πκ hs (by have := kappa0_pos; positivity)
    (Finset.sum_nonneg fun _ _ => rowR_nonneg3B _ _ _ _ _ _)

/-- **Soundness of the check of a block of rows**. -/
theorem block_sound3B {κ c : α} (hκ : vl κ = kappa0) (g : T3Grid) (t₀ t₁ : ℕ) (b : α)
    (h : T3B.block κ c g t₀ t₁ b = true) :
    vl b ≤ 4 * Real.pi * kappa0 *
      ∑ u ∈ Finset.range (t₁ - t₀), rowR3B κ c (stepOf3 g) g ((t₀ + u) / 2 ^ g.hExp)
        ((t₀ + u) % 2 ^ g.hExp) := by
  have h' : ((T3B.blockVal κ c g t₀ t₁).2 && Elem.leC b (T3B.blockVal κ c g t₀ t₁).1) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (Elem.leC_spec h'.2).2.2.trans ((blockVal_lo3B hκ g t₀ t₁) h'.1).2

/-! ## The family of cells of the blocks -/

/-- The cells of the row `t` (row `t mod 2^hExp` of the level `t / 2^hExp`). -/
noncomputable def rowCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (t : ℕ) : List (T3Cell kappa0 c0) :=
  (List.range (2 ^ (g.hExp - 1))).flatMap fun i =>
    cellOpt3B hκ hc d g (t / 2 ^ g.hExp) i (t % 2 ^ g.hExp)

theorem mem_rowCells3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α} {g : T3Grid}
    {t : ℕ} {C : T3Cell kappa0 c0} (hC : C ∈ rowCells3B hκ hc d g t) :
    ∃ i, C ∈ cellOpt3B hκ hc d g (t / 2 ^ g.hExp) i (t % 2 ^ g.hExp) := by
  simp only [rowCells3B, List.mem_flatMap] at hC
  obtain ⟨i, -, h⟩ := hC
  exact ⟨i, h⟩

theorem rowCells_pairwise3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (t : ℕ) :
    (rowCells3B hκ hc d g t).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun i _ => ?_) (fun i i' hii _ x hx y hy => ?_)
  · unfold cellOpt3B
    split_ifs <;> simp
  · exact disj_same3B hx hy fun he => by simp only [Prod.mk.injEq] at he; omega

/-- Cells of different rows are disjoint. -/
theorem rowCells_disj3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α}
    {g : T3Grid} {t t' : ℕ} (htt : t < t') {C C' : T3Cell kappa0 c0}
    (hC : C ∈ rowCells3B hκ hc d g t) (hC' : C' ∈ rowCells3B hκ hc d g t') :
    Disjoint C.region C'.region := by
  obtain ⟨i, hi⟩ := mem_rowCells3B hC
  obtain ⟨i', hi'⟩ := mem_rowCells3B hC'
  rcases lt_or_eq_of_le (Nat.div_le_div_right (c := 2 ^ g.hExp) htt.le) with hl | hl
  · exact disj_of_lt3B hi hi' hl
  · rw [hl] at hi
    refine disj_same3B hi hi' fun he => ?_
    simp only [Prod.mk.injEq] at he
    have e1 := Nat.div_add_mod t (2 ^ g.hExp)
    have e2 := Nat.div_add_mod t' (2 ^ g.hExp)
    rw [hl, he.2] at e1
    omega

/-- The cells of the block `[cut kk, cut (kk + 1))` of rows. -/
noncomputable def blockCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (cut : ℕ → ℕ) (kk : ℕ) : List (T3Cell kappa0 c0) :=
  (List.range (cut (kk + 1) - cut kk)).flatMap fun u => rowCells3B hκ hc d g (cut kk + u)

/-- The cells of all blocks. -/
noncomputable def allBlockCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) : List (T3Cell kappa0 c0) :=
  (List.range K).flatMap (blockCells3B hκ hc d g cut)

theorem mem_blockCells3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α}
    {g : T3Grid} {cut : ℕ → ℕ} {kk : ℕ} {C : T3Cell kappa0 c0}
    (hC : C ∈ blockCells3B hκ hc d g cut kk) :
    ∃ u < cut (kk + 1) - cut kk, C ∈ rowCells3B hκ hc d g (cut kk + u) := by
  simp only [blockCells3B, List.mem_flatMap, List.mem_range] at hC
  obtain ⟨u, hu, h⟩ := hC
  exact ⟨u, hu, h⟩

theorem allBlockCells_pairwise3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) {cut : ℕ → ℕ} (hmono : Monotone cut) :
    (allBlockCells3B hκ hc d g K cut).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun a _ => ?_) (fun a b hab _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun u _ => rowCells_pairwise3B _ _ _ _ _)
      (fun u u' huu _ x hx y hy => rowCells_disj3B (by omega) hx hy)
  · obtain ⟨u, hu, hx⟩ := mem_blockCells3B hx
    obtain ⟨u', -, hy⟩ := mem_blockCells3B hy
    exact rowCells_disj3B (WP_N5.cut_lt hmono hab hu) hx hy

theorem rowCells_value3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (t : ℕ) :
    ((rowCells3B hκ hc d g t).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum =
      rowR3B κ c d g (t / 2 ^ g.hExp) (t % 2 ^ g.hExp) := by
  simp only [rowCells3B, WP_N5.sum_map_flatMap_range, cellOpt_value3B, rowR3B]

theorem allBlockCells_value3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) :
    ((allBlockCells3B hκ hc d g K cut).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum =
      ∑ kk ∈ Finset.range K, ∑ u ∈ Finset.range (cut (kk + 1) - cut kk),
        rowR3B κ c d g ((cut kk + u) / 2 ^ g.hExp) ((cut kk + u) % 2 ^ g.hExp) := by
  simp only [allBlockCells3B, blockCells3B, WP_N5.sum_map_flatMap_range, rowCells_value3B]

end WP_N12b

end TSPConstant
