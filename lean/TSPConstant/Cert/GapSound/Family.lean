/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapSound.Cell

/-!
# Soundness of the gap check: levels and the data of (8.15)

Helper module of WP-N7 (BLUEPRINT.md Section 5.6): the contributions of the cells
(`contrib_lo`), one level (`levelEval_lo`), a range of levels (`run_lo`, `levels_sound`), and the
`GapData` of the sum (8.15) (`gapData`, Lemma 8.21(b),(c) with Proposition 8.24, paper:2111-2116)
whose value is the sum of the level terms `D j` (`gapData_value`).
-/

namespace TSPConstant

namespace WP_N7

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions DirArithModel

set_option maxRecDepth 4000

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Levels -/

theorem stepAt_pos (E : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (t : ℕ), t < (L.map Prod.snd).sum → 0 < stepAt E L t
  | [], t, h => by simp at h
  | (e, n) :: rest, t, h => by
    simp only [List.map_cons, List.sum_cons] at h
    unfold stepAt
    split_ifs with ht
    · positivity
    · exact stepAt_pos E rest (t - n) (by omega)

theorem xiNum_pos (g : GapGrid) (j : ℕ) (hj : j < nlev g) : 0 < xiNum g j := by
  cases j with
  | zero => exact stepAt_pos _ _ _ hj
  | succ k => simp only [xiNum]; have := stepAt_pos g.epsExp g.levels (k + 1) hj; omega

theorem xiNum_lt (g : GapGrid) {j : ℕ} : ∀ {j' : ℕ}, j < j' → j' < nlev g → xiNum g j < xiNum g j'
  | 0, h, _ => by omega
  | k + 1, h, h' => by
    simp only [xiNum]
    have hs := stepAt_pos g.epsExp g.levels (k + 1) h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · have := xiNum_lt g h1 (by omega)
      omega
    · subst h1
      omega

/-- The step `ξ_j - ξ_{j-1}` as a real number. -/
theorem xi_step (g : GapGrid) (j : ℕ) :
    xi g j - (if j = 0 then 0 else xi g (j - 1)) = ud g.epsExp (stepAt g.epsExp g.levels j) := by
  cases j with
  | zero => simp [xi, xiNum]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, xi, xiNum]
    unfold ud
    push_cast
    ring

/-! ## The data of one cell at every level -/

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

/-- The number of rings that the checker uses for the cell `x` at the level `j`. -/
def Lof (κ c : α) (g : GapGrid) (x : Cell) (j : ℕ) : ℕ :=
  findL κ c g (edge g x.1) (xiNum g j) (edge g (x.2.2 + 1))

include hκ hc in
/-- The `NbarData` of the cell `x` at the level `j`: the checker's data when it certified
`g > 0`, otherwise data with enough rings. -/
noncomputable def nbOf (x : Cell) (j : ℕ) : NbarData kappa0 c0 (xi g j) (cellOf g x) :=
  if h : (nbarIv κ c g x (xiNum g j) (Lof κ c g x j)).2 = true then
    nbData g hg x j (Lof κ c g x j) (gpos_of_nbar hκ hc g x j _ h)
  else nbData g hg x j _ (Classical.choose_spec (exists_L g x j))

/-- The lower bound `P̲(C)` of the cell `x`. -/
noncomputable def plowR (α : Type) [DirArith α] [DirArithModel α] (g : GapGrid) (x : Cell) : ℝ :=
  min (val (plowIv g x : Ival α).lo) (cornerSum (cellOf g x) G0)

/-- The term `(P̲(C) - N̄_{ξ_j}(C)/2)₊` of (8.15). -/
noncomputable def termC (x : Cell) (j : ℕ) : ℝ :=
  max (plowR α g x - (nbOf hκ hc g hg x j).value / 2) 0

theorem termC_nonneg (x : Cell) (j : ℕ) : 0 ≤ termC hκ hc g hg x j := le_max_right _ _

theorem plowR_eq (x : Cell) (hx : x ∈ initCells α g) :
    plowR α g x = val (plowIv g x : Ival α).lo := by
  simp only [initCells, List.mem_filter, plowOk, Bool.and_eq_true] at hx
  have hok : (plowIv g x : Ival α).ok = true := by
    simp only [Ival.certPos, Bool.and_eq_true] at hx
    exact hx.2.2.1
  exact min_eq_left ((plowIv_sound g x).lo_le hok)

theorem contrib_lo (x : Cell) (hx : x ∈ initCells α g) (j : ℕ) :
    Elem.Lo (contrib κ c g x (xiNum g j)).1 (termC hκ hc g hg x j) := by
  unfold contrib
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have h1 : (nbarIv κ c g x (xiNum g j) (Lof κ c g x j)).2 = true := h.1
    have hN := nbarIv_sound hκ hc g hg x j (Lof κ c g x j) (gpos_of_nbar hκ hc g x j _ h1)
    have hv := (Encl.point (plowIv g x : Ival α).lo).sub (hN.mul halfIv_sound)
    have hok : ((Ival.point (plowIv g x : Ival α).lo).sub
        ((nbarIv κ c g x (xiNum g j) (Lof κ c g x j)).1.mul halfIv)).ok = true := by
      have := h.2
      simp only [Ival.certPos, Bool.and_eq_true] at this
      exact this.1
    intro _
    refine ⟨hv.fin_lo hok, ?_⟩
    refine (hv.lo_le hok).trans (le_trans (le_of_eq ?_) (le_max_left _ _))
    unfold nbOf
    simp only [h1, ↓reduceDIte]
    rw [plowR_eq g x hx]
    ring
  · exact Elem.lo_zLo (termC_nonneg hκ hc g hg x j)

theorem loSum_lo (f : Cell → α × Bool) (F : Cell → ℝ) :
    ∀ (xs : List Cell) (acc : α × Bool) (s : ℝ), Elem.Lo acc s → (∀ x ∈ xs, Elem.Lo (f x) (F x)) →
      Elem.Lo (loSum (xs.map f) acc) (s + (xs.map F).sum)
  | [], acc, s, h, _ => by simpa [loSum] using h
  | x :: xs, acc, s, h, hf => by
    simp only [List.map_cons, loSum, List.sum_cons]
    have := loSum_lo f F xs _ _ (Elem.lo_add h (hf x (by simp))) fun y hy => hf y (by simp [hy])
    exact this.mono (le_of_eq (by ring))

omit [DirArithModel α] in
theorem levelEval_fst (j : ℕ) (cs : List Cell) :
    (levelEval κ c g j cs).1 =
      loSum (cs.map fun x => (contrib κ c g x (xiNum g j)).1) Elem.zLo := by
  simp [levelEval, List.map_map, Function.comp_def]

omit [DirArithModel α] in
theorem levelEval_snd (j : ℕ) (cs : List Cell) : List.Sublist (levelEval κ c g j cs).2 cs := by
  simp only [levelEval, List.filter_map, List.map_map]
  exact (List.map_id'' (fun _ => rfl) _ ▸ List.filter_sublist)

theorem levelEval_lo (j : ℕ) (cs : List Cell) (hcs : List.Sublist cs (initCells α g)) :
    Elem.Lo (levelEval κ c g j cs).1 ((cs.map fun x => termC hκ hc g hg x j).sum) := by
  rw [levelEval_fst]
  refine (loSum_lo (fun x => (contrib κ c g x (xiNum g j)).1) (fun x => termC hκ hc g hg x j) cs
    Elem.zLo 0 (Elem.lo_zLo le_rfl) fun x hx => ?_).mono (le_of_eq (zero_add _))
  exact contrib_lo hκ hc g hg x (hcs.subset hx) j

/-- The term of level `j` in (8.15) over all cells. -/
noncomputable def levD (j : ℕ) : ℝ :=
  ud g.epsExp (stepAt g.epsExp g.levels j) *
    ((initCells α g).map fun x => termC hκ hc g hg x j).sum

theorem levD_nonneg (j : ℕ) : 0 ≤ levD hκ hc g hg j := by
  unfold levD
  refine mul_nonneg (ud_nonneg _ (by positivity)) (List.sum_nonneg fun y hy => ?_)
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
  exact termC_nonneg hκ hc g hg x j

omit [DirArithModel α] in
theorem sum_shift (D : ℕ → ℝ) (j n : ℕ) :
    D j + ∑ t ∈ Finset.range n, D (j + 1 + t) = ∑ t ∈ Finset.range (n + 1), D (j + t) := by
  rw [Finset.sum_range_succ', add_comm]
  simp only [add_zero]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  omega

omit [DirArithModel α] in
theorem run_step (n j : ℕ) (cs : List Cell) (acc : α × Bool) :
    run κ c g (n + 1) j cs acc = run κ c g n (j + 1) (levelEval κ c g j cs).2
      (Elem.addLo acc (Elem.mulLo (Elem.cDn (stepAt g.epsExp g.levels j : ℤ) g.epsExp)
        (levelEval κ c g j cs).1)) := rfl

theorem run_lo (n : ℕ) : ∀ (j : ℕ) (cs : List Cell) (acc : α × Bool) (s : ℝ),
    List.Sublist cs (initCells α g) → Elem.Lo acc s →
    Elem.Lo (run κ c g n j cs acc) (s + ∑ t ∈ Finset.range n, levD hκ hc g hg (j + t)) := by
  induction n with
  | zero =>
    intro j cs acc s _ h
    simpa [run] using h
  | succ n ih =>
    intro j cs acc s hcs h
    rw [run_step]
    have hS := levelEval_lo hκ hc g hg j cs hcs
    have hnn : ∀ l : List Cell, 0 ≤ (l.map fun x => termC hκ hc g hg x j).sum := fun l =>
      List.sum_nonneg fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact termC_nonneg hκ hc g hg x j
    have hsub : (cs.map fun x => termC hκ hc g hg x j).sum ≤
        ((initCells α g).map fun x => termC hκ hc g hg x j).sum :=
      (hcs.map _).sum_le_sum fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact termC_nonneg hκ hc g hg x j
    have hst : (0 : ℝ) ≤ ud g.epsExp (stepAt g.epsExp g.levels j) := ud_nonneg _ (by positivity)
    have hd : Elem.Lo (Elem.cDn (stepAt g.epsExp g.levels j : ℤ) g.epsExp : α × Bool)
        (ud g.epsExp (stepAt g.epsExp g.levels j)) := Elem.lo_cDn _ _
    have hm := (Elem.lo_mul hd hS hst (hnn cs)).mono (mul_le_mul_of_nonneg_left hsub hst)
    have := ih (j + 1) _ _ _ ((levelEval_snd (κ := κ) (c := c) g j cs).trans hcs)
      (Elem.lo_add h hm)
    refine this.mono (le_of_eq ?_)
    rw [← sum_shift]
    simp only [levD]
    ring

omit [DirArithModel α] in
theorem levels_ok {b : α} {j₀ j₁ : ℕ} (h : levels κ c g j₀ j₁ b = true) :
    gridOk g = true ∧ j₀ ≤ j₁ ∧ j₁ ≤ nlev g ∧ (levelsVal κ c g j₀ j₁).2 = true ∧
      Elem.leC b (levelsVal κ c g j₀ j₁).1 = true := by
  simp only [levels, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

theorem levels_bound {b : α} {j₀ j₁ : ℕ} (h : levels κ c g j₀ j₁ b = true) :
    val b ≤ ∑ t ∈ Finset.range (j₁ - j₀), levD hκ hc g hg (j₀ + t) := by
  obtain ⟨-, -, -, h1, h2⟩ := levels_ok g h
  have hr := run_lo hκ hc g hg (j₁ - j₀) j₀ (initCells α g) Elem.zLo 0 (List.Sublist.refl _)
    (Elem.lo_zLo le_rfl)
  obtain ⟨-, hv⟩ := hr h1
  have h3 : val b ≤ val (run κ c g (j₁ - j₀) j₀ (initCells α g) Elem.zLo).1 :=
    (Elem.leC_spec h2).2.2
  linarith

end Data

/-! ## The data of (8.15) -/

theorem allCells_nodup (g : GapGrid) : (allCells g).Nodup := by
  unfold allCells
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ =>
    (List.nodup_range).map fun a b h => by simpa using h, ?_⟩, ?_⟩
  · refine (List.nodup_range).imp fun {j j'} hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨k, -, rfl⟩ ⟨k', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.2.1.symm
  · refine (List.nodup_range).imp fun {i i'} hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨j, -, k, -, rfl⟩ ⟨j', -, k', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

theorem ioc_disj (g : GapGrid) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (Set.Ioc (ud g.epsExp (edge g i)) (ud g.epsExp (edge g (i + 1))))
      (Set.Ioc (ud g.epsExp (edge g i')) (ud g.epsExp (edge g (i' + 1)))) := by
  rw [Set.Ioc_disjoint_Ioc]
  have hu := uC_pos g
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : edge g (i + 1) ≤ edge g i' := by
      unfold edge; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
    exact (min_le_left _ _).trans ((ud_le_iff _).mpr this |>.trans (le_max_right _ _))
  · have : edge g (i' + 1) ≤ edge g i := by
      unfold edge; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
    exact (min_le_right _ _).trans ((ud_le_iff _).mpr this |>.trans (le_max_left _ _))

theorem box_disj (g : GapGrid) {x y : Cell} (h : x ≠ y) :
    Disjoint (cellOf g x).box (cellOf g y).box := by
  obtain ⟨i, j, k⟩ := x
  obtain ⟨i', j', k'⟩ := y
  simp only [GapCell.box, cellOf, Set.disjoint_prod]
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      have hk : k ≠ k' := fun hk => h (by rw [hk])
      exact Or.inr (Or.inr (ioc_disj g hk))
    · exact Or.inr (Or.inl (ioc_disj g hj))
  · exact Or.inl (ioc_disj g hi)

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

/-- The entry of (8.15) for the cell `x`. -/
noncomputable def mkEntry (x : Cell) :
    GapEntry kappa0 c0 (fun j : Fin (nlev g) => xi g j) where
  C := cellOf g x
  Plow := plowR α g x
  nb j := nbOf hκ hc g hg x j
  cell_ok := cellOf_ok g x
  Plow_le := min_le_right _ _

/-- **The data of (8.15)**: all levels of the grid and the cells of `initCells`. -/
noncomputable def gapData : GapData kappa0 c0 where
  nlev := nlev g
  ξ j := xi g j
  ξ_pos j := by
    unfold xi
    rw [show (0 : ℝ) = ud g.epsExp 0 by simp [ud]]
    exact (ud_lt_iff _).mpr (by exact_mod_cast xiNum_pos g j j.2)
  ξ_mono a b hab := (ud_lt_iff _).mpr (by exact_mod_cast xiNum_lt g hab b.2)
  cells := (initCells α g).map (mkEntry hκ hc g hg)
  disj := by
    rw [List.pairwise_map]
    exact ((allCells_nodup g).filter _).imp fun hne => box_disj g hne

theorem gapData_value :
    (gapData hκ hc g hg).value = ∑ j ∈ Finset.range (nlev g), levD hκ hc g hg j := by
  unfold GapData.value
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := xi_step g j
  simp only [gapData, List.map_map, levD, ← hs]
  congr 1

end Data

end WP_N7

end TSPConstant
