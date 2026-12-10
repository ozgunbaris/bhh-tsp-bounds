/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.TSound.Cell

/-!
# The cell family of the check of `T`

Helper module of WP-N5 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 6.7 (`prop:Tcells`,
paper:961-1000). For checked level ranges it builds the family of cells of the proposition and
compares the sums:

1. `cellTerm_lo`, `levelVal_lo`, `rangeVal_lo`: the rounded terms and sums of the checker
   `TSPCheck.T.rangeVal` are lower bounds of the real sums `termR`, `levelR`, and `range_sound`
   turns a passed check `TSPCheck.T.range` into `b ≤ 4πκ₀ ∑ levelR`;
2. `mkCell`: a used square `(i, j)` of a used level `l` is a cell `TCell kappa0 c0` with the
   square `[i h, (i+1) h) × [j h, (j+1) h)`, `h = 2^-k`, the level cell `(ζ_{l-1}, ζ_l]` and the
   computed `Ψ` (admissible by `cellPsi_sound`);
3. `allCells`: the cells of all ranges `cut kk ≤ l < cut (kk + 1)`, pairwise disjoint
   (`allCells_pairwise`: different levels have disjoint level cells, because the edges increase,
   and different squares of one level are disjoint), with the value of the real sums
   (`allCells_value`), as the proof of the proposition argues (paper:998-999).
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N5

open BHHBounds (Pt euclidDist)
open TSPCheck

/-! ## Lists over ranges -/

theorem pairwise_flatMap_range {β : Type*} (R : β → β → Prop) (n : ℕ) (F : ℕ → List β)
    (h1 : ∀ a < n, (F a).Pairwise R)
    (h2 : ∀ a b, a < b → b < n → ∀ x ∈ F a, ∀ y ∈ F b, R x y) :
    ((List.range n).flatMap F).Pairwise R := by
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => h1 a (List.mem_range.mp ha), ?_⟩
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro a b _ hb hab
  exact h2 a b hab (List.mem_range.mp hb)

theorem sum_map_flatMap_range {β : Type*} (f : β → ℝ) (F : ℕ → List β) (n : ℕ) :
    (((List.range n).flatMap F).map f).sum = ∑ a ∈ Finset.range n, ((F a).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

/-- The ranges `cut k ≤ l < cut (k + 1)` of a monotone `cut` lie in increasing order. -/
theorem cut_lt {cut : ℕ → ℕ} (hmono : Monotone cut) {a b t t' : ℕ} (hab : a < b)
    (ht : t < cut (a + 1) - cut a) : cut a + t < cut b + t' := by
  have h1 : cut (a + 1) ≤ cut b := hmono (by omega)
  omega

/-! ## Disjoint squares -/

theorem Ico_disjoint_of_ne {h : ℝ} (hh : 0 < h) {i i' : ℤ} (hne : i ≠ i') :
    Disjoint (Ico ((i : ℝ) * h) ((i : ℝ) * h + h)) (Ico ((i' : ℝ) * h) ((i' : ℝ) * h + h)) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp only [Set.mem_Ico] at hx hx'
    nlinarith [hx.2, hx'.1]
  · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp only [Set.mem_Ico] at hx hx'
    nlinarith [hx.1, hx'.2]

theorem sqr_disjoint {k : ℕ} {i j i' j' : ℤ} (hne : (i, j) ≠ (i', j')) :
    Disjoint (sqr ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) (1 / 2 ^ k))
      (sqr ((i' : ℝ) / 2 ^ k) ((j' : ℝ) / 2 ^ k) (1 / 2 ^ k)) := by
  have hh : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have e : ∀ m : ℤ, (m : ℝ) / 2 ^ k = (m : ℝ) * (1 / 2 ^ k) := fun m => by ring
  unfold sqr
  rw [e i, e j, e i', e j', Set.disjoint_prod]
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun h => hne (by rw [h])
    exact Or.inr (Ico_disjoint_of_ne hh hj)
  · exact Or.inl (Ico_disjoint_of_ne hh hi)

/-! ## The cells of a grid -/

section Cells

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The computed cell value of the square `(i, j)` of the level `l`. -/
def psiOf (κ c d : α) (g : TGrid) (l i j : ℕ) : α × Bool :=
  T.cellPsi κ c d (T.levelAt g l : T.Level α).zlo (T.levelAt g l : T.Level α).zhi
    (TriCell.cell i j (T.levelAt g l : T.Level α).k)

/-- The cell `(i, j)` of the level `l` is used. -/
def cellOK (κ c d : α) (g : TGrid) (l i j : ℕ) : Bool :=
  ((T.levelAt g l : T.Level α).ok && TriCell.sqInD i j (T.levelAt g l : T.Level α).k) &&
    ((psiOf κ c d g l i j).2 && Elem.nonneg (psiOf κ c d g l i j).1)

/-- The real term `h² (ζ_l - ζ_{l-1}) Ψ` of a used cell. -/
noncomputable def termR (κ c d : α) (g : TGrid) (l i j : ℕ) : ℝ :=
  if cellOK κ c d g l i j then (1 / 2 ^ (T.levelAt g l : T.Level α).k) ^ 2 *
    (edgeR g l - edgeR g (l - 1)) * vl (psiOf κ c d g l i j).1 else 0

/-- The real sum of the level `l`. -/
noncomputable def levelR (κ c d : α) (g : TGrid) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (T.levelAt g l : T.Level α).k),
    ∑ i ∈ Finset.range (2 ^ ((T.levelAt g l : T.Level α).k - 1)), termR κ c d g l i j

theorem termR_nonneg (κ c d : α) (g : TGrid) (l i j : ℕ) : 0 ≤ termR κ c d g l i j := by
  unfold termR
  split_ifs with h
  · simp only [cellOK, Bool.and_eq_true] at h
    obtain ⟨⟨hl, -⟩, -, hnn⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hw⟩ := levelAt_ok (α := α) g l hl
    have hw' : 0 ≤ edgeR g l - edgeR g (l - 1) := by
      have := levelAt_ok (α := α) g l hl
      have h1 := (this.2.2.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.2.2.2.1).2
      linarith [this.2.2.2.2.2.2.2.2.2.2.2]
    have := (Elem.nonneg_spec hnn).2
    positivity
  · exact le_rfl

theorem cellTerm_lo (κ c d : α) (g : TGrid) (l i j : ℕ) :
    Elem.Lo (T.cellTerm κ c d (T.levelAt g l : T.Level α) i j) (termR κ c d g l i j) := by
  have e1 : T.cellTerm κ c d (T.levelAt g l : T.Level α) i j =
      if ((T.levelAt g l : T.Level α).ok && TriCell.sqInD i j (T.levelAt g l : T.Level α).k)
      then (if ((psiOf κ c d g l i j).2 && Elem.nonneg (psiOf κ c d g l i j).1) then
        Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * (T.levelAt g l : T.Level α).k))
          (T.levelAt g l : T.Level α).w) (psiOf κ c d g l i j) else Elem.zLo)
      else Elem.zLo := rfl
  rw [e1]
  unfold termR cellOK
  by_cases h1 : ((T.levelAt g l : T.Level α).ok &&
      TriCell.sqInD i j (T.levelAt g l : T.Level α).k) = true
  · by_cases h2 : ((psiOf κ c d g l i j).2 && Elem.nonneg (psiOf κ c d g l i j).1) = true
    · simp only [h1, h2, Bool.and_self, ↓reduceIte]
      simp only [Bool.and_eq_true] at h1 h2
      have hl := levelAt_ok (α := α) g l h1.1
      have hw := hl.2.2.2.2.2.2.2.2.2.1
      have hwp : 0 ≤ edgeR g l - edgeR g (l - 1) := by
        have h3 := (hw hl.2.2.2.2.2.2.2.2.2.2.1).2
        linarith [hl.2.2.2.2.2.2.2.2.2.2.2]
      have hnn := Elem.nonneg_spec h2.2
      have hψ : Elem.Lo (psiOf κ c d g l i j) (vl (psiOf κ c d g l i j).1) :=
        fun _ => ⟨hnn.1, le_rfl⟩
      have e : (((1 : ℤ) : ℝ) / 2 ^ (2 * (T.levelAt g l : T.Level α).k)) =
          (1 / 2 ^ (T.levelAt g l : T.Level α).k) ^ 2 := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm]
        norm_num
      have h4 := Elem.lo_mul (Elem.lo_mul (Elem.lo_cDn (α := α) 1
        (2 * (T.levelAt g l : T.Level α).k)) hw (by positivity) hwp) hψ (by positivity) hnn.2
      rw [e] at h4
      exact h4
    · have h2' : ((psiOf κ c d g l i j).2 && Elem.nonneg (psiOf κ c d g l i j).1) = false := by
        simpa using h2
      simp only [h1, h2', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact Elem.lo_zLo le_rfl
  · have h1' : ((T.levelAt g l : T.Level α).ok && TriCell.sqInD i j
        (T.levelAt g l : T.Level α).k) = false := by simpa using h1
    simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Elem.lo_zLo le_rfl

theorem levelVal_lo (κ c d : α) (g : TGrid) (l : ℕ) :
    Elem.Lo (T.levelVal κ c d g l) (levelR κ c d g l) := by
  unfold T.levelVal levelR
  by_cases hl : (T.levelAt g l : T.Level α).ok = true
  · simp only [hl, ↓reduceIte]
    have hin : ∀ jj, Elem.Lo (DirArith.sumDn (fun i => T.cellTerm κ c d
        (T.levelAt g l : T.Level α) i jj) 0 (2 ^ ((T.levelAt g l : T.Level α).k - 1)))
        (∑ i ∈ Finset.range (2 ^ ((T.levelAt g l : T.Level α).k - 1)), termR κ c d g l i jj) := by
      intro jj hh
      have := DirArithModel.sumDn_le _ (fun i => termR κ c d g l i jj) 0 _
        (fun i _ _ hf _ => ((cellTerm_lo κ c d g l i jj) hf).2) hh
      simpa using this
    intro h
    have := DirArithModel.sumDn_le _ (fun jj => ∑ i ∈ Finset.range
      (2 ^ ((T.levelAt g l : T.Level α).k - 1)), termR κ c d g l i jj) 0 _
      (fun jj _ _ hf _ => ((hin jj) hf).2) h
    simpa using this
  · have hl' : (T.levelAt g l : T.Level α).ok = false := by simpa using hl
    have h0 : ∀ i j, termR κ c d g l i j = 0 := by
      intro i j
      simp [termR, cellOK, hl']
    simp only [hl', Bool.false_eq_true, ↓reduceIte, h0, Finset.sum_const_zero]
    exact Elem.lo_zLo le_rfl

theorem levelR_nonneg (κ c d : α) (g : TGrid) (l : ℕ) : 0 ≤ levelR κ c d g l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => termR_nonneg κ c d g l _ _

/-- The strip step of the check. -/
def stepOf (g : TGrid) : α := (Ival.ofRat g.d : Ival α).hi

theorem rangeVal_lo {κ c : α} (hκ : vl κ = kappa0) (g : TGrid) (l₀ l₁ : ℕ) :
    Elem.Lo (T.rangeVal κ c g l₀ l₁) (4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t)) := by
  have hs : Elem.Lo (DirArith.sumDn (fun l => T.levelVal κ c (stepOf g) g l) l₀ (l₁ - l₀))
      (∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t)) := by
    intro h
    exact DirArithModel.sumDn_le _ _ l₀ _ (fun l _ _ hf _ =>
      ((levelVal_lo κ c (stepOf g) g l) hf).2) h
  have h4 : Elem.Lo (Elem.cDn 4 0 : α × Bool) 4 := (Elem.lo_cDn 4 0).mono (by norm_num)
  have h4π := Elem.lo_mul h4 Elem.piLo_sound (by norm_num) Real.pi_pos.le
  have h4πκ := Elem.lo_mul h4π ((Elem.lo_chk κ).mono hκ.le) (by positivity) kappa0_pos.le
  exact Elem.lo_mul h4πκ hs (by have := kappa0_pos; positivity)
    (Finset.sum_nonneg fun _ _ => levelR_nonneg _ _ _ _ _)

/-- **Soundness of the check of a range**: a passed check bounds the part of the sum of
Proposition 6.7 over the levels of the range. -/
theorem range_sound {κ c : α} (hκ : vl κ = kappa0) (g : TGrid) (l₀ l₁ : ℕ) (b : α)
    (h : T.range κ c g l₀ l₁ b = true) :
    vl b ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t) := by
  have h' : ((T.rangeVal κ c g l₀ l₁).2 && Elem.leC b (T.rangeVal κ c g l₀ l₁).1) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (Elem.leC_spec h'.2).2.2.trans ((rangeVal_lo hκ g l₀ l₁) h'.1).2

/-! ## The family of cells -/

theorem cellOK_spec {κ c d : α} {g : TGrid} {l i j : ℕ} (h : cellOK κ c d g l i j = true) :
    (T.levelAt g l : T.Level α).ok = true ∧ (psiOf κ c d g l i j).2 = true ∧
      0 ≤ vl (psiOf κ c d g l i j).1 := by
  simp only [cellOK, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2.1, (Elem.nonneg_spec h.2.2).2⟩

omit [DirArithModel α] in
theorem cell_ok_of_psi {κ c d : α} {zlo zhi : α × Bool} {cd : TriCell.Cell α}
    (h : (T.cellPsi κ c d zlo zhi cd).2 = true) : cd.ok = true := by
  rw [cellPsi_eq] at h
  by_cases hok : cellOk κ c zlo zhi cd = true
  · simp only [cellOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · simp [hok] at h

/-- The cell of Proposition 6.7 for the square `(i, j)` of the level `l`. -/
noncomputable def mkCell {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : TGrid)
    (l i j : ℕ) (h : cellOK κ c d g l i j = true) : TCell kappa0 c0 where
  x0 := ((i : ℤ) : ℝ) / 2 ^ (T.levelAt g l : T.Level α).k
  y0 := ((j : ℤ) : ℝ) / 2 ^ (T.levelAt g l : T.Level α).k
  h := 1 / 2 ^ (T.levelAt g l : T.Level α).k
  ζlo := edgeR g (l - 1)
  ζhi := edgeR g l
  Ψ := vl (psiOf κ c d g l i j).1
  h_pos := by positivity
  ζlo_pos := by
    obtain ⟨-, -, -, -, h4, h5, -⟩ := levelAt_ok (α := α) g l (cellOK_spec h).1
    exact h4.trans_le h5
  ζ_lt := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h9, h10, h11⟩ := levelAt_ok (α := α) g l (cellOK_spec h).1
    have := (h9 h10).2
    linarith
  sub := (TriCell.cell_sound _ _ _ (cell_ok_of_psi (cellOK_spec h).2.1)).1
  adm := by
    intro z hz ζ hζ
    obtain ⟨-, -, -, -, h4, h5, h6, h7, -⟩ := levelAt_ok (α := α) g l (cellOK_spec h).1
    obtain ⟨hz', h1, h2, h3, h3', h3''⟩ :=
      (TriCell.cell_sound _ _ _ (cell_ok_of_psi (cellOK_spec h).2.1)).2 z hz
    exact cellPsi_sound hκ hc d h6 h7 (h4.trans_le h5) _ ⟨hz', h1, h2, h3, h3', h3''⟩ hζ
      (cellOK_spec h).2.1

/-- The cells of the square `(i, j)` of the level `l`: one cell when it is used. -/
noncomputable def cellOpt {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : TGrid)
    (l i j : ℕ) : List (TCell kappa0 c0) :=
  if h : cellOK κ c d g l i j = true then [mkCell hκ hc d g l i j h] else []

theorem mem_cellOpt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : TGrid}
    {l i j : ℕ} {C : TCell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j) :
    ∃ h, C = mkCell hκ hc d g l i j h := by
  unfold cellOpt at hC
  split_ifs at hC with h
  · exact ⟨h, List.mem_singleton.mp hC⟩
  · simp at hC

theorem cellOpt_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : TGrid)
    (l i j : ℕ) : ((cellOpt hκ hc d g l i j).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * D.Ψ).sum =
      termR κ c d g l i j := by
  unfold cellOpt termR
  split_ifs with h
  · simp [mkCell]
  · simp

theorem disj_of_lt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : TGrid}
    {l i j l' i' j' : ℕ} {C C' : TCell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l' i' j') (hll : l < l') : Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  obtain ⟨-, hw, hr, -⟩ := levelAt_ok (α := α) g l (cellOK_spec h).1
  have hm : edgeR g l ≤ edgeR g (l' - 1) := edgeR_mono g hw hr (by omega)
  simp only [TCell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun x hx hx' => ?_))
  simp only [Set.mem_Ioc] at hx hx'
  linarith [hx.2, hx'.1]

theorem disj_same {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : TGrid}
    {l i j i' j' : ℕ} {C C' : TCell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l i' j') (hne : (i, j) ≠ (i', j')) :
    Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  simp only [TCell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inl (sqr_disjoint fun he => hne ?_))
  simp only [Prod.mk.injEq, Nat.cast_inj] at he ⊢
  exact he

/-- The cells of the level `l` (Proposition 6.7: all squares of `D` of the side of the level). -/
noncomputable def levelCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (l : ℕ) : List (TCell kappa0 c0) :=
  (List.range (2 ^ (T.levelAt g l : T.Level α).k)).flatMap fun j =>
    (List.range (2 ^ ((T.levelAt g l : T.Level α).k - 1))).flatMap fun i =>
      cellOpt hκ hc d g l i j

theorem mem_levelCells {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : TGrid}
    {l : ℕ} {C : TCell kappa0 c0} (hC : C ∈ levelCells hκ hc d g l) :
    ∃ i j, C ∈ cellOpt hκ hc d g l i j := by
  simp only [levelCells, List.mem_flatMap] at hC
  obtain ⟨j, -, i, -, h⟩ := hC
  exact ⟨i, j, h⟩

theorem levelCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (l : ℕ) :
    (levelCells hκ hc d g l).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine pairwise_flatMap_range _ _ _ (fun j _ => ?_) (fun j j' hjj _ x hx y hy => ?_)
  · refine pairwise_flatMap_range _ _ _ (fun i _ => ?_) (fun i i' hii _ x hx y hy => ?_)
    · unfold cellOpt
      split_ifs <;> simp
    · exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega
  · simp only [List.mem_flatMap] at hx hy
    obtain ⟨i, -, hx⟩ := hx
    obtain ⟨i', -, hy⟩ := hy
    exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega

/-- The cells of the levels `cut kk ≤ l < cut (kk + 1)`. -/
noncomputable def shardCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (cut : ℕ → ℕ) (kk : ℕ) : List (TCell kappa0 c0) :=
  (List.range (cut (kk + 1) - cut kk)).flatMap fun t => levelCells hκ hc d g (cut kk + t)

/-- The cells of all ranges. -/
noncomputable def allCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (K : ℕ) (cut : ℕ → ℕ) : List (TCell kappa0 c0) :=
  (List.range K).flatMap (shardCells hκ hc d g cut)

theorem allCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (K : ℕ) {cut : ℕ → ℕ} (hmono : Monotone cut) :
    (allCells hκ hc d g K cut).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine pairwise_flatMap_range _ _ _ (fun a _ => ?_) (fun a b hab _ x hx y hy => ?_)
  · refine pairwise_flatMap_range _ _ _ (fun t _ => levelCells_pairwise _ _ _ _ _)
      (fun t t' htt _ x hx y hy => ?_)
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (by omega)
  · simp only [shardCells, List.mem_flatMap] at hx hy
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', -, hy⟩ := hy
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (cut_lt hmono hab (List.mem_range.mp ht))

theorem allCells_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : TGrid) (K : ℕ) (cut : ℕ → ℕ) :
    ((allCells hκ hc d g K cut).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * D.Ψ).sum =
      ∑ kk ∈ Finset.range K, ∑ t ∈ Finset.range (cut (kk + 1) - cut kk),
        levelR κ c d g (cut kk + t) := by
  simp only [allCells, shardCells, levelCells, sum_map_flatMap_range, cellOpt_value, levelR]

end Cells

end WP_N5

end TSPConstant
