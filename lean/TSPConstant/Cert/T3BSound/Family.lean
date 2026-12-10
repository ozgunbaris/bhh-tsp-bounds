/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3BSound.Loops

/-!
# The cell family of the check of `T₃` with choice (B)

Helper module of WP-N12b for Proposition 8.18 (`prop:cells3`, paper:1868-1965): WP-N6's proofs
for `TSPCheck.T3` (`TSPConstant/Cert/T3Sound`), copied for the functions of `TSPCheck.T3B` with
the names suffixed by `B` and WP-N6's `lrK_sound` replaced by `lrKB_sound` (choice (B) of (vii)
where it is certified, module `Cert/T3BSound/Free`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12b

open WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The real value `Ψ_{Z,l,k}`: the computed value when it is confirmed nonnegative, else `0`. -/
noncomputable def psiR3B (κ c : α) (d : α × α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : ℝ :=
  if (T3B.kPsi κ c d nR zlo zhi cd k).2 && Elem.nonneg (T3B.kPsi κ c d nR zlo zhi cd k).1 then
    vl (T3B.kPsi κ c d nR zlo zhi cd k).1 else 0

theorem psiR_nonneg3B (κ c : α) (d : α × α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : 0 ≤ psiR3B κ c d nR zlo zhi cd k := by
  unfold psiR3B
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact (Elem.nonneg_spec h.2).2
  · exact le_rfl

theorem kPsiNN_lo3B (κ c : α) (d : α × α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : Elem.Lo (T3B.kPsiNN κ c d nR zlo zhi cd k) (psiR3B κ c d nR zlo zhi cd k) := by
  unfold T3B.kPsiNN psiR3B
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact fun _ => ⟨(Elem.nonneg_spec h.2).1, le_rfl⟩
  · exact Elem.lo_zLo le_rfl

theorem cellPsi_lo3B (κ c : α) (d : α × α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    Elem.Lo (T3B.cellPsi κ c d nR zlo zhi cd) (∑ k, psiR3B κ c d nR zlo zhi cd k) := by
  rw [Fin.sum_univ_three]
  exact Elem.lo_add (Elem.lo_add (kPsiNN_lo3B _ _ _ _ _ _ _ 0) (kPsiNN_lo3B _ _ _ _ _ _ _ 1))
    (kPsiNN_lo3B _ _ _ _ _ _ _ 2)

/-- The cell `(i, j)` of the level `l` is used. -/
def cellOK3B (g : T3Grid) (l i j : ℕ) : Bool :=
  (T2.levelAt (T3.toT2 g) l : T2.Level α).ok && TriCell.sqInD i j g.hExp

/-- The real value `Ψ_k` of the cell `(i, j)` of the level `l`. -/
noncomputable def psiOf3B (κ c : α) (d : α × α) (g : T3Grid) (l i j : ℕ) (k : Fin 3) : ℝ :=
  psiR3B κ c d g.nRho (T2.levelAt (T3.toT2 g) l : T2.Level α).zlo
    (T2.levelAt (T3.toT2 g) l : T2.Level α).zhi
    (TriCell.cell i j g.hExp) k

/-- The real term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of a used cell. -/
noncomputable def termR3B (κ c : α) (d : α × α) (g : T3Grid) (l i j : ℕ) : ℝ :=
  if cellOK3B (α := α) g l i j then
    (1 / 2 ^ g.hExp) ^ 2 * (edge2 (T3.toT2 g) l - edge2 (T3.toT2 g) (l - 1)) *
    ∑ k, psiOf3B κ c d g l i j k else 0

/-- The real sum of the level `l`. -/
noncomputable def levelR3B (κ c : α) (d : α × α) (g : T3Grid) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ g.hExp), ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR3B κ c d g l i j

theorem termR_nonneg3B (κ c : α) (d : α × α) (g : T3Grid) (l i j : ℕ) :
    0 ≤ termR3B κ c d g l i j := by
  unfold termR3B
  split_ifs with h
  · simp only [cellOK3B, Bool.and_eq_true] at h
    obtain ⟨-, hw, -, -, -, -, -⟩ := levelAt_ok (α := α) (T3.toT2 g) l h.1
    have : edge2 (T3.toT2 g) (l - 1) ≤ edge2 (T3.toT2 g) l := edge2_mono (T3.toT2 g) hw (by omega)
    have hs : 0 ≤ ∑ k, psiOf3B κ c d g l i j k :=
      Finset.sum_nonneg fun k _ => psiR_nonneg3B _ _ _ _ _ _ _ k
    have : 0 ≤ edge2 (T3.toT2 g) l - edge2 (T3.toT2 g) (l - 1) := by linarith
    positivity
  · exact le_rfl

theorem cellTerm_lo3B (κ c : α) (d : α × α) (g : T3Grid) (l i j : ℕ) :
    Elem.Lo (T3B.cellTerm κ c d g (T2.levelAt (T3.toT2 g) l : T2.Level α) i j)
      (termR3B κ c d g l i j) := by
  unfold T3B.cellTerm termR3B
  by_cases h1 : cellOK3B (α := α) g l i j = true
  · have h1' : ((T2.levelAt (T3.toT2 g) l : T2.Level α).ok && TriCell.sqInD i j g.hExp) = true := h1
    simp only [h1', h1, ↓reduceIte]
    simp only [Bool.and_eq_true] at h1'
    obtain ⟨-, hw, -, -, -, hW, -⟩ := levelAt_ok (α := α) (T3.toT2 g) l h1'.1
    have hwp : 0 ≤ edge2 (T3.toT2 g) l - edge2 (T3.toT2 g) (l - 1) := by
      have := edge2_mono (T3.toT2 g) hw (by omega : l - 1 ≤ l)
      linarith
    have e : (((1 : ℤ) : ℝ) / 2 ^ (2 * g.hExp)) = (1 / 2 ^ g.hExp) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm]
      norm_num
    have h4 := Elem.lo_mul (Elem.lo_mul (Elem.lo_cDn (α := α) 1 (2 * g.hExp)) hW (by positivity)
      hwp) (cellPsi_lo3B κ c d g.nRho (T2.levelAt (T3.toT2 g) l : T2.Level α).zlo
        (T2.levelAt (T3.toT2 g) l : T2.Level α).zhi (TriCell.cell i j g.hExp)) (by positivity)
      (Finset.sum_nonneg fun k _ => psiR_nonneg3B _ _ _ _ _ _ _ k)
    rw [e] at h4
    exact h4
  · have h1' : ((T2.levelAt (T3.toT2 g) l : T2.Level α).ok &&
        TriCell.sqInD i j g.hExp) = false := by
      simpa [cellOK3B] using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    have h1'' : cellOK3B (α := α) g l i j = false := by simpa using h1
    simp only [h1'', Bool.false_eq_true, ↓reduceIte]
    exact Elem.lo_zLo le_rfl

theorem levelVal_lo3B (κ c : α) (d : α × α) (g : T3Grid) (l : ℕ) :
    Elem.Lo (T3B.levelVal κ c d g l) (levelR3B κ c d g l) := by
  unfold T3B.levelVal levelR3B
  by_cases hl : (T2.levelAt (T3.toT2 g) l : T2.Level α).ok = true
  · simp only [hl, ↓reduceIte]
    have hin : ∀ jj, Elem.Lo (DirArith.sumDn (fun i => T3B.cellTerm κ c d g
        (T2.levelAt (T3.toT2 g) l : T2.Level α) i jj) 0 (2 ^ (g.hExp - 1)))
        (∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR3B κ c d g l i jj) := by
      intro jj hh
      have := DirArithModel.sumDn_le _ (fun i => termR3B κ c d g l i jj) 0 _
        (fun i _ _ hf _ => ((cellTerm_lo3B κ c d g l i jj) hf).2) hh
      simpa using this
    intro h
    have := DirArithModel.sumDn_le _ (fun jj => ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)),
      termR3B κ c d g l i jj) 0 _ (fun jj _ _ hf _ => ((hin jj) hf).2) h
    simpa using this
  · have hl' : (T2.levelAt (T3.toT2 g) l : T2.Level α).ok = false := by simpa using hl
    have h0 : ∀ i j, termR3B κ c d g l i j = 0 := by
      intro i j
      simp [termR3B, cellOK3B, hl']
    simp only [hl', Bool.false_eq_true, ↓reduceIte, h0, Finset.sum_const_zero]
    exact Elem.lo_zLo le_rfl

theorem levelR_nonneg3B (κ c : α) (d : α × α) (g : T3Grid) (l : ℕ) : 0 ≤ levelR3B κ c d g l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => termR_nonneg3B κ c d g l _ _

theorem rangeVal_lo3B {κ c : α} (hκ : vl κ = kappa0) (g : T3Grid) (l₀ l₁ : ℕ) :
    Elem.Lo (T3B.rangeVal κ c g l₀ l₁) (4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR3B κ c (stepOf3 g) g (l₀ + t)) := by
  have hs : Elem.Lo (DirArith.sumDn (fun l => T3B.levelVal κ c (stepOf3 g) g l) l₀ (l₁ - l₀))
      (∑ t ∈ Finset.range (l₁ - l₀), levelR3B κ c (stepOf3 g) g (l₀ + t)) := by
    intro h
    exact DirArithModel.sumDn_le _ _ l₀ _ (fun l _ _ hf _ =>
      ((levelVal_lo3B κ c (stepOf3 g) g l) hf).2) h
  have h4 : Elem.Lo (Elem.cDn 4 0 : α × Bool) 4 := (Elem.lo_cDn 4 0).mono (by norm_num)
  have h4π := Elem.lo_mul h4 Elem.piLo_sound (by norm_num) Real.pi_pos.le
  have h4πκ := Elem.lo_mul h4π ((Elem.lo_chk κ).mono hκ.le) (by positivity) kappa0_pos.le
  exact Elem.lo_mul h4πκ hs (by have := kappa0_pos; positivity)
    (Finset.sum_nonneg fun _ _ => levelR_nonneg3B _ _ _ _ _)

/-- **Soundness of the check of a range**: a passed check bounds the part of the sum of
Proposition 8.12 over the levels of the range. -/
theorem range_sound3B {κ c : α} (hκ : vl κ = kappa0) (g : T3Grid) (l₀ l₁ : ℕ) (b : α)
    (h : T3B.range κ c g l₀ l₁ b = true) :
    vl b ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR3B κ c (stepOf3 g) g (l₀ + t) := by
  have h' : ((T3B.rangeVal κ c g l₀ l₁).2 && Elem.leC b (T3B.rangeVal κ c g l₀ l₁).1) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (Elem.leC_spec h'.2).2.2.trans ((rangeVal_lo3B hκ g l₀ l₁) h'.1).2

/-! ## The family of cells -/

omit [DirArithModel α] in
theorem kPsi_cell_ok3B {κ c : α} {d : α × α} {nR : ℕ} {zlo zhi : α × Bool}
    {cd : TriCell.Cell α} {k : Fin 3} (h : (T3B.kPsi κ c d nR zlo zhi cd k).2 = true) :
    cd.ok = true := by
  unfold T3B.kPsi at h
  by_cases hok : T3.kOk κ c zlo zhi cd k = true
  · simp only [T3.kOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1
  · simp [hok] at h

/-- The cell of Proposition 8.12 for the square `(i, j)` of the level `l`. -/
noncomputable def mkCell3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α) (g : T3Grid)
    (l i j : ℕ) (h : cellOK3B (α := α) g l i j = true) : T3Cell kappa0 c0 where
  x0 := ((i : ℤ) : ℝ) / 2 ^ g.hExp
  y0 := ((j : ℤ) : ℝ) / 2 ^ g.hExp
  h := 1 / 2 ^ g.hExp
  ζlo := edge2 (T3.toT2 g) (l - 1)
  ζhi := edge2 (T3.toT2 g) l
  Ψ := psiOf3B κ c d g l i j
  h_pos := by positivity
  ζlo_pos := by
    simp only [cellOK3B, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, -, -, h7⟩ := levelAt_ok (α := α) (T3.toT2 g) l h.1
    exact h3.trans_le (h4 h7).2
  ζ_lt := by
    simp only [cellOK3B, Bool.and_eq_true] at h
    obtain ⟨hl, hw, -, -, -, -, -⟩ := levelAt_ok (α := α) (T3.toT2 g) l h.1
    unfold edge2
    refine mul_lt_mul_of_pos_right ?_ hw
    exact_mod_cast (by omega : l - 1 < l)
  sub := by
    simp only [cellOK3B, Bool.and_eq_true] at h
    exact TriCell.sqInD_sound h.2
  adm := by
    intro z hz ζ hζ k
    simp only [cellOK3B, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, h5, -, h7⟩ := levelAt_ok (α := α) (T3.toT2 g) l h.1
    unfold psiOf3B psiR3B
    split_ifs with hk
    · simp only [Bool.and_eq_true] at hk
      obtain ⟨hz', h1, h2, h3', h3'', h3'''⟩ :=
        (TriCell.cell_sound _ _ _ (kPsi_cell_ok3B hk.1)).2 z hz
      exact kPsi3_soundB hκ hc d g.nRho h4 h5 (h3.trans_le (h4 h7).2) _
        ⟨hz', h1, h2, h3', h3'', h3'''⟩ hζ k hk.1
    · exact exists_T3Data_zero k z ζ

/-- The cells of the square `(i, j)` of the level `l`: one cell when it is used. -/
noncomputable def cellOpt3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α) (g : T3Grid)
    (l i j : ℕ) : List (T3Cell kappa0 c0) :=
  if h : cellOK3B (α := α) g l i j = true then [mkCell3B hκ hc d g l i j h] else []

theorem mem_cellOpt3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α} {g : T3Grid}
    {l i j : ℕ} {C : T3Cell kappa0 c0} (hC : C ∈ cellOpt3B hκ hc d g l i j) :
    ∃ h, C = mkCell3B hκ hc d g l i j h := by
  unfold cellOpt3B at hC
  split_ifs at hC with h
  · exact ⟨h, List.mem_singleton.mp hC⟩
  · simp at hC

theorem cellOpt_value3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α) (g : T3Grid)
    (l i j : ℕ) : ((cellOpt3B hκ hc d g l i j).map
      fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum = termR3B κ c d g l i j := by
  unfold cellOpt3B termR3B
  split_ifs with h
  · simp [mkCell3B]
  · simp

theorem disj_of_lt3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α} {g : T3Grid}
    {l i j l' i' j' : ℕ} {C C' : T3Cell kappa0 c0} (hC : C ∈ cellOpt3B hκ hc d g l i j)
    (hC' : C' ∈ cellOpt3B hκ hc d g l' i' j') (hll : l < l') : Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt3B hC
  obtain ⟨h', rfl⟩ := mem_cellOpt3B hC'
  have h2 := h
  simp only [cellOK3B, Bool.and_eq_true] at h2
  obtain ⟨-, hw, -⟩ := levelAt_ok (α := α) (T3.toT2 g) l h2.1
  have hm : edge2 (T3.toT2 g) l ≤ edge2 (T3.toT2 g) (l' - 1) := edge2_mono (T3.toT2 g) hw (by omega)
  simp only [T3Cell.region, mkCell3B]
  refine Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun x hx hx' => ?_))
  simp only [Set.mem_Ioc] at hx hx'
  linarith [hx.2, hx'.1]

theorem disj_same3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α} {g : T3Grid}
    {l i j i' j' : ℕ} {C C' : T3Cell kappa0 c0} (hC : C ∈ cellOpt3B hκ hc d g l i j)
    (hC' : C' ∈ cellOpt3B hκ hc d g l i' j') (hne : (i, j) ≠ (i', j')) :
    Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt3B hC
  obtain ⟨h', rfl⟩ := mem_cellOpt3B hC'
  simp only [T3Cell.region, mkCell3B]
  refine Set.disjoint_prod.mpr (Or.inl (WP_N5.sqr_disjoint fun he => hne ?_))
  simp only [Prod.mk.injEq, Nat.cast_inj] at he ⊢
  exact he

/-- The cells of the level `l` (all squares of `D` of side `2^-hExp`). -/
noncomputable def levelCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (l : ℕ) : List (T3Cell kappa0 c0) :=
  (List.range (2 ^ g.hExp)).flatMap fun j =>
    (List.range (2 ^ (g.hExp - 1))).flatMap fun i => cellOpt3B hκ hc d g l i j

theorem mem_levelCells3B {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α × α} {g : T3Grid}
    {l : ℕ} {C : T3Cell kappa0 c0} (hC : C ∈ levelCells3B hκ hc d g l) :
    ∃ i j, C ∈ cellOpt3B hκ hc d g l i j := by
  simp only [levelCells3B, List.mem_flatMap] at hC
  obtain ⟨j, -, i, -, h⟩ := hC
  exact ⟨i, j, h⟩

theorem levelCells_pairwise3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (l : ℕ) :
    (levelCells3B hκ hc d g l).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun j _ => ?_) (fun j j' hjj _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun i _ => ?_) (fun i i' hii _ x hx y hy => ?_)
    · unfold cellOpt3B
      split_ifs <;> simp
    · exact disj_same3B hx hy fun he => by simp only [Prod.mk.injEq] at he; omega
  · simp only [List.mem_flatMap] at hx hy
    obtain ⟨i, -, hx⟩ := hx
    obtain ⟨i', -, hy⟩ := hy
    exact disj_same3B hx hy fun he => by simp only [Prod.mk.injEq] at he; omega

/-- The cells of the levels `cut kk ≤ l < cut (kk + 1)`. -/
noncomputable def shardCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (cut : ℕ → ℕ) (kk : ℕ) : List (T3Cell kappa0 c0) :=
  (List.range (cut (kk + 1) - cut kk)).flatMap fun t => levelCells3B hκ hc d g (cut kk + t)

/-- The cells of all ranges. -/
noncomputable def allCells3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) : List (T3Cell kappa0 c0) :=
  (List.range K).flatMap (shardCells3B hκ hc d g cut)

theorem allCells_pairwise3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) {cut : ℕ → ℕ} (hmono : Monotone cut) :
    (allCells3B hκ hc d g K cut).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun a _ => ?_) (fun a b hab _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun t _ => levelCells_pairwise3B _ _ _ _ _)
      (fun t t' htt _ x hx y hy => ?_)
    obtain ⟨i, j, hx⟩ := mem_levelCells3B hx
    obtain ⟨i', j', hy⟩ := mem_levelCells3B hy
    exact disj_of_lt3B hx hy (by omega)
  · simp only [shardCells3B, List.mem_flatMap] at hx hy
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', -, hy⟩ := hy
    obtain ⟨i, j, hx⟩ := mem_levelCells3B hx
    obtain ⟨i', j', hy⟩ := mem_levelCells3B hy
    exact disj_of_lt3B hx hy (WP_N5.cut_lt hmono hab (List.mem_range.mp ht))

theorem allCells_value3B {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α × α)
    (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) :
    ((allCells3B hκ hc d g K cut).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum =
      ∑ kk ∈ Finset.range K, ∑ t ∈ Finset.range (cut (kk + 1) - cut kk),
        levelR3B κ c d g (cut kk + t) := by
  simp only [allCells3B, shardCells3B, levelCells3B, WP_N5.sum_map_flatMap_range, cellOpt_value3B,
    levelR3B]


end WP_N12b

end TSPConstant
