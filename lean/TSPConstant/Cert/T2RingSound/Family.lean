/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2RingSound.Vertex

/-!
# The cell family of the check of `T₂` with the ring term

Helper module of WP-N12a for Proposition 8.12 (`prop:cells2`, paper:1510-1555) with item (vii):
WP-N6's family of cells (`TSPConstant/Cert/T2Sound/Family.lean`) for the value `T2Ring.kPsi` of
an open vertex.

1. `kPsiNN_lo`, `cellPsi_lo`, `cellTerm_lo`, `levelVal_lo`, `rangeVal_lo`, `range_sound`: the
   rounded terms and sums of `T2Ring.range` are lower bounds of the real sums `termR`, `levelR`;
2. `mkCell`, `allCells`, `allCells_pairwise`, `allCells_value`: the cells of all ranges form one
   family of pairwise disjoint cells of Proposition 8.12 with the value of the real sums; at every
   point of a cell the data of `kPsi_sound` (or WP-N6's data of value `0`) are admissible.

The level edges, the test of a used cell and the strip step are WP-N6's (`WP_N6.edge2`,
`WP_N6.levelAt_ok`, `WP_N6.cellOK`, `WP_N6.stepOf`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12a

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-! ## The cells -/

/-- The real value `Ψ_{Z,l,k}`: the computed value when it is confirmed nonnegative, else `0`. -/
noncomputable def psiR (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : ℝ :=
  if (T2Ring.kPsi κ c d nR zlo zhi cd k).2 && Elem.nonneg (T2Ring.kPsi κ c d nR zlo zhi cd k).1 then
    vl (T2Ring.kPsi κ c d nR zlo zhi cd k).1 else 0

theorem psiR_nonneg (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : 0 ≤ psiR κ c d nR zlo zhi cd k := by
  unfold psiR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact (Elem.nonneg_spec h.2).2
  · exact le_rfl

theorem kPsiNN_lo (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : Elem.Lo (T2Ring.kPsiNN κ c d nR zlo zhi cd k) (psiR κ c d nR zlo zhi cd k) := by
  dsimp only [T2Ring.kPsiNN, psiR]
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact fun _ => ⟨(Elem.nonneg_spec h.2).1, le_rfl⟩
  · exact Elem.lo_zLo le_rfl

theorem cellPsi_lo (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    Elem.Lo (T2Ring.cellPsi κ c d nR zlo zhi cd) (∑ k, psiR κ c d nR zlo zhi cd k) := by
  rw [Fin.sum_univ_three]
  exact Elem.lo_add (Elem.lo_add (kPsiNN_lo _ _ _ _ _ _ _ 0) (kPsiNN_lo _ _ _ _ _ _ _ 1))
    (kPsiNN_lo _ _ _ _ _ _ _ 2)

/-- The real value `Ψ_k` of the cell `(i, j)` of the level `l`. -/
noncomputable def psiOf (κ c d : α) (g : T2Grid) (l i j : ℕ) (k : Fin 3) : ℝ :=
  psiR κ c d g.nRho (T2.levelAt g l : T2.Level α).zlo (T2.levelAt g l : T2.Level α).zhi
    (TriCell.cell i j g.hExp) k

/-- The real term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of a used cell. -/
noncomputable def termR (κ c d : α) (g : T2Grid) (l i j : ℕ) : ℝ :=
  if WP_N6.cellOK (α := α) g l i j then
    (1 / 2 ^ g.hExp) ^ 2 * (WP_N6.edge2 g l - WP_N6.edge2 g (l - 1)) *
    ∑ k, psiOf κ c d g l i j k else 0

/-- The real sum of the level `l`. -/
noncomputable def levelR (κ c d : α) (g : T2Grid) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ g.hExp), ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR κ c d g l i j

theorem termR_nonneg (κ c d : α) (g : T2Grid) (l i j : ℕ) : 0 ≤ termR κ c d g l i j := by
  unfold termR
  split_ifs with h
  · simp only [WP_N6.cellOK, Bool.and_eq_true] at h
    obtain ⟨-, hw, -, -, -, -, -⟩ := WP_N6.levelAt_ok (α := α) g l h.1
    have : WP_N6.edge2 g (l - 1) ≤ WP_N6.edge2 g l := WP_N6.edge2_mono g hw (by omega)
    have hs : 0 ≤ ∑ k, psiOf κ c d g l i j k :=
      Finset.sum_nonneg fun k _ => psiR_nonneg _ _ _ _ _ _ _ k
    have : 0 ≤ WP_N6.edge2 g l - WP_N6.edge2 g (l - 1) := by linarith
    positivity
  · exact le_rfl

theorem cellTerm_lo (κ c d : α) (g : T2Grid) (l i j : ℕ) :
    Elem.Lo (T2Ring.cellTerm κ c d g (T2.levelAt g l : T2.Level α) i j) (termR κ c d g l i j) := by
  unfold T2Ring.cellTerm termR
  by_cases h1 : WP_N6.cellOK (α := α) g l i j = true
  · have h1' : ((T2.levelAt g l : T2.Level α).ok && TriCell.sqInD i j g.hExp) = true := h1
    simp only [h1', h1, ↓reduceIte]
    simp only [Bool.and_eq_true] at h1'
    obtain ⟨-, hw, -, -, -, hW, -⟩ := WP_N6.levelAt_ok (α := α) g l h1'.1
    have hwp : 0 ≤ WP_N6.edge2 g l - WP_N6.edge2 g (l - 1) := by
      have := WP_N6.edge2_mono g hw (by omega : l - 1 ≤ l)
      linarith
    have e : (((1 : ℤ) : ℝ) / 2 ^ (2 * g.hExp)) = (1 / 2 ^ g.hExp) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm]
      norm_num
    have h4 := Elem.lo_mul (Elem.lo_mul (Elem.lo_cDn (α := α) 1 (2 * g.hExp)) hW (by positivity)
      hwp) (cellPsi_lo κ c d g.nRho (T2.levelAt g l : T2.Level α).zlo
        (T2.levelAt g l : T2.Level α).zhi
        (TriCell.cell i j g.hExp)) (by positivity)
      (Finset.sum_nonneg fun k _ => psiR_nonneg _ _ _ _ _ _ _ k)
    rw [e] at h4
    exact h4
  · have h1' : ((T2.levelAt g l : T2.Level α).ok && TriCell.sqInD i j g.hExp) = false := by
      simpa [WP_N6.cellOK] using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    have h1'' : WP_N6.cellOK (α := α) g l i j = false := by simpa using h1
    simp only [h1'', Bool.false_eq_true, ↓reduceIte]
    exact Elem.lo_zLo le_rfl

theorem levelVal_lo (κ c d : α) (g : T2Grid) (l : ℕ) :
    Elem.Lo (T2Ring.levelVal κ c d g l) (levelR κ c d g l) := by
  unfold T2Ring.levelVal levelR
  by_cases hl : (T2.levelAt g l : T2.Level α).ok = true
  · simp only [hl, ↓reduceIte]
    have hin : ∀ jj, Elem.Lo (DirArith.sumDn (fun i => T2Ring.cellTerm κ c d g
        (T2.levelAt g l : T2.Level α) i jj) 0 (2 ^ (g.hExp - 1)))
        (∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR κ c d g l i jj) := by
      intro jj hh
      have := DirArithModel.sumDn_le _ (fun i => termR κ c d g l i jj) 0 _
        (fun i _ _ hf _ => ((cellTerm_lo κ c d g l i jj) hf).2) hh
      simpa using this
    intro h
    have := DirArithModel.sumDn_le _ (fun jj => ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)),
      termR κ c d g l i jj) 0 _ (fun jj _ _ hf _ => ((hin jj) hf).2) h
    simpa using this
  · have hl' : (T2.levelAt g l : T2.Level α).ok = false := by simpa using hl
    have h0 : ∀ i j, termR κ c d g l i j = 0 := by
      intro i j
      simp [termR, WP_N6.cellOK, hl']
    simp only [hl', Bool.false_eq_true, ↓reduceIte, h0, Finset.sum_const_zero]
    exact Elem.lo_zLo le_rfl

theorem levelR_nonneg (κ c d : α) (g : T2Grid) (l : ℕ) : 0 ≤ levelR κ c d g l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => termR_nonneg κ c d g l _ _

theorem rangeVal_lo {κ c : α} (hκ : vl κ = kappa0) (g : T2Grid) (l₀ l₁ : ℕ) :
    Elem.Lo (T2Ring.rangeVal κ c g l₀ l₁) (4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (WP_N6.stepOf g) g (l₀ + t)) := by
  have hs : Elem.Lo
      (DirArith.sumDn (fun l => T2Ring.levelVal κ c (WP_N6.stepOf g) g l) l₀ (l₁ - l₀))
      (∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (WP_N6.stepOf g) g (l₀ + t)) := by
    intro h
    exact DirArithModel.sumDn_le _ _ l₀ _ (fun l _ _ hf _ =>
      ((levelVal_lo κ c (WP_N6.stepOf g) g l) hf).2) h
  have h4 : Elem.Lo (Elem.cDn 4 0 : α × Bool) 4 := (Elem.lo_cDn 4 0).mono (by norm_num)
  have h4π := Elem.lo_mul h4 Elem.piLo_sound (by norm_num) Real.pi_pos.le
  have h4πκ := Elem.lo_mul h4π ((Elem.lo_chk κ).mono hκ.le) (by positivity) kappa0_pos.le
  exact Elem.lo_mul h4πκ hs (by have := kappa0_pos; positivity)
    (Finset.sum_nonneg fun _ _ => levelR_nonneg _ _ _ _ _)

/-- **Soundness of the check of a range**: a passed check bounds the part of the sum of
Proposition 8.12 over the levels of the range. -/
theorem range_sound {κ c : α} (hκ : vl κ = kappa0) (g : T2Grid) (l₀ l₁ : ℕ) (b : α)
    (h : T2Ring.range κ c g l₀ l₁ b = true) :
    vl b ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (WP_N6.stepOf g) g (l₀ + t) := by
  have h' : ((T2Ring.rangeVal κ c g l₀ l₁).2 &&
      Elem.leC b (T2Ring.rangeVal κ c g l₀ l₁).1) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (Elem.leC_spec h'.2).2.2.trans ((rangeVal_lo hκ g l₀ l₁) h'.1).2

/-! ## The family of cells -/

omit [DirArithModel α] in
theorem kPsi_cell_ok {κ c d : α} {nR : ℕ} {zlo zhi : α × Bool} {cd : TriCell.Cell α} {k : Fin 3}
    (h : (T2Ring.kPsi κ c d nR zlo zhi cd k).2 = true) : cd.ok = true := by
  dsimp only [T2Ring.kPsi] at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true] at hok
  exact hok.1.1.1.1.1

/-- The cell of Proposition 8.12 for the square `(i, j)` of the level `l`. -/
noncomputable def mkCell {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) (h : WP_N6.cellOK (α := α) g l i j = true) : T2Cell kappa0 c0 where
  x0 := ((i : ℤ) : ℝ) / 2 ^ g.hExp
  y0 := ((j : ℤ) : ℝ) / 2 ^ g.hExp
  h := 1 / 2 ^ g.hExp
  ζlo := WP_N6.edge2 g (l - 1)
  ζhi := WP_N6.edge2 g l
  Ψ := psiOf κ c d g l i j
  h_pos := by positivity
  ζlo_pos := by
    simp only [WP_N6.cellOK, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, -, -, h7⟩ := WP_N6.levelAt_ok (α := α) g l h.1
    exact h3.trans_le (h4 h7).2
  ζ_lt := by
    simp only [WP_N6.cellOK, Bool.and_eq_true] at h
    obtain ⟨hl, hw, -, -, -, -, -⟩ := WP_N6.levelAt_ok (α := α) g l h.1
    unfold WP_N6.edge2
    refine mul_lt_mul_of_pos_right ?_ hw
    exact_mod_cast (by omega : l - 1 < l)
  sub := by
    simp only [WP_N6.cellOK, Bool.and_eq_true] at h
    exact TriCell.sqInD_sound h.2
  adm := by
    intro z hz ζ hζ k
    simp only [WP_N6.cellOK, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, h5, -, h7⟩ := WP_N6.levelAt_ok (α := α) g l h.1
    unfold psiOf psiR
    split_ifs with hk
    · simp only [Bool.and_eq_true] at hk
      obtain ⟨hz', h1, h2, h3', h3'', h3'''⟩ :=
        (TriCell.cell_sound _ _ _ (kPsi_cell_ok hk.1)).2 z hz
      exact kPsi_sound hκ hc d g.nRho h4 h5 (h3.trans_le (h4 h7).2) _
        ⟨hz', h1, h2, h3', h3'', h3'''⟩ hζ k hk.1
    · exact WP_N6.exists_T2Data_zero k z ζ

/-- The cells of the square `(i, j)` of the level `l`: one cell when it is used. -/
noncomputable def cellOpt {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) : List (T2Cell kappa0 c0) :=
  if h : WP_N6.cellOK (α := α) g l i j = true then [mkCell hκ hc d g l i j h] else []

theorem mem_cellOpt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j : ℕ} {C : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j) :
    ∃ h, C = mkCell hκ hc d g l i j h := by
  unfold cellOpt at hC
  split_ifs at hC with h
  · exact ⟨h, List.mem_singleton.mp hC⟩
  · simp at hC

theorem cellOpt_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) : ((cellOpt hκ hc d g l i j).map
      fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum = termR κ c d g l i j := by
  unfold cellOpt termR
  split_ifs with h
  · simp [mkCell]
  · simp

theorem disj_of_lt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j l' i' j' : ℕ} {C C' : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l' i' j') (hll : l < l') : Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  have h2 := h
  simp only [WP_N6.cellOK, Bool.and_eq_true] at h2
  obtain ⟨-, hw, -⟩ := WP_N6.levelAt_ok (α := α) g l h2.1
  have hm : WP_N6.edge2 g l ≤ WP_N6.edge2 g (l' - 1) := WP_N6.edge2_mono g hw (by omega)
  simp only [T2Cell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun x hx hx' => ?_))
  simp only [Set.mem_Ioc] at hx hx'
  linarith [hx.2, hx'.1]

theorem disj_same {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j i' j' : ℕ} {C C' : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l i' j') (hne : (i, j) ≠ (i', j')) :
    Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  simp only [T2Cell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inl (WP_N5.sqr_disjoint fun he => hne ?_))
  simp only [Prod.mk.injEq, Nat.cast_inj] at he ⊢
  exact he

/-- The cells of the level `l` (all squares of `D` of side `2^-hExp`). -/
noncomputable def levelCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (l : ℕ) : List (T2Cell kappa0 c0) :=
  (List.range (2 ^ g.hExp)).flatMap fun j =>
    (List.range (2 ^ (g.hExp - 1))).flatMap fun i => cellOpt hκ hc d g l i j

theorem mem_levelCells {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l : ℕ} {C : T2Cell kappa0 c0} (hC : C ∈ levelCells hκ hc d g l) :
    ∃ i j, C ∈ cellOpt hκ hc d g l i j := by
  simp only [levelCells, List.mem_flatMap] at hC
  obtain ⟨j, -, i, -, h⟩ := hC
  exact ⟨i, j, h⟩

theorem levelCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (l : ℕ) :
    (levelCells hκ hc d g l).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun j _ => ?_) (fun j j' hjj _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun i _ => ?_) (fun i i' hii _ x hx y hy => ?_)
    · unfold cellOpt
      split_ifs <;> simp
    · exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega
  · simp only [List.mem_flatMap] at hx hy
    obtain ⟨i, -, hx⟩ := hx
    obtain ⟨i', -, hy⟩ := hy
    exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega

/-- The cells of the levels `cut kk ≤ l < cut (kk + 1)`. -/
noncomputable def shardCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (cut : ℕ → ℕ) (kk : ℕ) : List (T2Cell kappa0 c0) :=
  (List.range (cut (kk + 1) - cut kk)).flatMap fun t => levelCells hκ hc d g (cut kk + t)

/-- The cells of all ranges. -/
noncomputable def allCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) : List (T2Cell kappa0 c0) :=
  (List.range K).flatMap (shardCells hκ hc d g cut)

theorem allCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) {cut : ℕ → ℕ} (hmono : Monotone cut) :
    (allCells hκ hc d g K cut).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun a _ => ?_) (fun a b hab _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun t _ => levelCells_pairwise _ _ _ _ _)
      (fun t t' htt _ x hx y hy => ?_)
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (by omega)
  · simp only [shardCells, List.mem_flatMap] at hx hy
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', -, hy⟩ := hy
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (WP_N5.cut_lt hmono hab (List.mem_range.mp ht))

theorem allCells_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) :
    ((allCells hκ hc d g K cut).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum =
      ∑ kk ∈ Finset.range K, ∑ t ∈ Finset.range (cut (kk + 1) - cut kk),
        levelR κ c d g (cut kk + t) := by
  simp only [allCells, shardCells, levelCells, WP_N5.sum_map_flatMap_range, cellOpt_value, levelR]

end WP_N12a

end TSPConstant
