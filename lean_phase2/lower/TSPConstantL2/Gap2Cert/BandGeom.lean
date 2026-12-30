/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBox
import TSPConstantL2.Limit.Gap2

/-!
# Band checker, real side: boxes, consecutive pairs and the assembly of `GapData2`

* `volume_crd_eq`, `obox_ae_eq_cbox`: the faces of a box are null sets, so an open and a closed box
  with the same ends have the same integrals;
* `exists_pair_mem`: a point between the first and the last element of a list lies between two
  consecutive elements; `pairs_sep`: consecutive pairs of a sorted list are ordered;
* `exists_gapData2`: per-level lists of pairwise almost disjoint measurable cells with
  `L ≤ cellVal` give a `GapData2` (Theorem 3.10 with Theorem O9), and
  `exists_gapData2_of_pieces` collects pieces with levels into the levels.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

namespace Band

noncomputable section

open MainCell

/-! ## Faces of boxes -/

theorem volume_crd_eq (i : Fin 3) (x : ℝ) : volume {q : P3 | crd q i = x} = 0 := by
  have hv : (volume : Measure P3) = (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume) :=
    rfl
  fin_cases i
  · show volume {q : P3 | crd q 0 = x} = 0
    have e : {q : P3 | crd q 0 = x} = ({x} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
      ext q; simp [crd]
    rw [e, hv, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · show volume {q : P3 | crd q 1 = x} = 0
    have e : {q : P3 | crd q 1 = x} = (univ : Set ℝ) ×ˢ (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
      ext q; simp [crd]
    rw [e, hv, Measure.prod_prod, Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]
  · show volume {q : P3 | crd q 2 = x} = 0
    have e : {q : P3 | crd q 2 = x} = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ ({x} : Set ℝ)) := by
      ext q; simp [crd]
    rw [e, hv, Measure.prod_prod, Measure.prod_prod, Real.volume_singleton, mul_zero, mul_zero]

/-- The open and the closed box with the same ends are equal up to a null set. -/
theorem obox_ae_eq_cbox (a b : Fin 3 → ℝ) : (obox a b : Set P3) =ᵐ[volume] cbox a b := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 (obox_subset_cbox a b), measure_empty]
  · refine measure_mono_null (t := ⋃ i : Fin 3, ({q : P3 | crd q i = a i} ∪ {q | crd q i = b i}))
      ?_ ?_
    · intro q ⟨hc, ho⟩
      rw [mem_cbox_iff] at hc
      rw [mem_obox_iff] at ho
      push Not at ho
      obtain ⟨i, hi⟩ := ho
      refine mem_iUnion.2 ⟨i, ?_⟩
      obtain ⟨h1, h2⟩ := hc i
      by_cases e : crd q i = a i
      · exact Or.inl e
      · right
        have : a i < crd q i := lt_of_le_of_ne h1 (Ne.symm e)
        simp only [mem_Ioo, not_and, not_lt] at hi
        exact le_antisymm h2 (hi this)
    · exact measure_iUnion_null fun i => measure_union_null (volume_crd_eq i _) (volume_crd_eq i _)

/-- Set integrals over the open and the closed box agree. -/
theorem setIntegral_obox (a b : Fin 3 → ℝ) (f : P3 → ℝ) :
    ∫ q in obox a b, f q = ∫ q in cbox a b, f q :=
  setIntegral_congr_set (obox_ae_eq_cbox a b)

/-! ## Consecutive pairs -/

/-- Consecutive pairs of a list. -/
def pairsL {β : Type*} (l : List β) : List (β × β) := l.zip l.tail

theorem pairsL_cons_cons {β : Type*} (a b : β) (l : List β) :
    pairsL (a :: b :: l) = (a, b) :: pairsL (b :: l) := rfl

/-- A point between the first and the last element lies between two consecutive elements. -/
theorem exists_pair_mem {β : Type*} (f : β → ℝ) :
    ∀ (l : List β) (d e : β) (x : ℝ), f (l.headD d) ≤ x → x ≤ f (l.getLastD e) → 2 ≤ l.length →
      ∃ p ∈ pairsL l, f p.1 ≤ x ∧ x ≤ f p.2
  | [], _, _, _, _, _, h => by simp at h
  | [_], _, _, _, _, _, h => by simp at h
  | a :: b :: l, d, e, x, h0, h1, _ => by
    by_cases hb : x ≤ f b
    · exact ⟨(a, b), by simp [pairsL_cons_cons], h0, hb⟩
    · push Not at hb
      cases l with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil] at h1
        linarith
      | cons c l =>
        obtain ⟨p, hp, h⟩ := exists_pair_mem f (b :: c :: l) d e x (by simpa using hb.le)
          (by simpa [List.getLastD_cons] using h1) (by simp)
        exact ⟨p, by rw [pairsL_cons_cons]; exact List.mem_cons_of_mem _ hp, h⟩

/-- Consecutive comparisons. -/
def Consec {β : Type*} (r : β → β → Prop) : List β → Prop
  | a :: b :: rest => r a b ∧ Consec r (b :: rest)
  | _ => True

theorem consec_head_le {β : Type*} (f : β → ℝ) :
    ∀ (l : List β) (a : β), Consec (fun x y => f x ≤ f y) (a :: l) → ∀ y ∈ l, f a ≤ f y
  | [], _, _, y, hy => by simp at hy
  | b :: l, a, h, y, hy => by
    obtain ⟨hab, hrest⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hab
    · exact hab.trans (consec_head_le f l b hrest y hy)

/-- Consecutive pairs of a sorted list are ordered: an earlier pair ends before a later one
starts. -/
theorem pairs_sep {β : Type*} (f : β → ℝ) :
    ∀ (l : List β), Consec (fun x y => f x ≤ f y) l →
      (pairsL l).Pairwise fun p q => f p.2 ≤ f q.1
  | [], _ => by simp [pairsL]
  | [_], _ => by simp [pairsL]
  | a :: b :: l, h => by
    rw [pairsL_cons_cons, List.pairwise_cons]
    refine ⟨fun q hq => ?_, pairs_sep f (b :: l) h.2⟩
    have hq1 : q.1 ∈ b :: l := by
      have := List.of_mem_zip hq
      exact this.1
    rcases List.mem_cons.1 hq1 with e | hq1
    · rw [e]
    · exact consec_head_le f l b h.2 _ hq1

theorem mem_pairsL {β : Type*} {l : List β} {p : β × β} (h : p ∈ pairsL l) : p.1 ∈ l ∧ p.2 ∈ l := by
  have := List.of_mem_zip h
  exact ⟨this.1, List.mem_of_mem_tail this.2⟩

/-! ## Assembly of `GapData2` -/

variable {κ c : ℝ}

/-- `t_j - t_{j-1}` with `t_{-1} = 0`. -/
def wOf (t : ℕ → ℝ) (j : ℕ) : ℝ := t j - if j = 0 then 0 else t (j - 1)

/-- Measurable cells with `L ≤ cellVal` at the level `t`. -/
def CellsOK (κ c t : ℝ) (es : List (Set P3 × ℝ)) : Prop :=
  ∀ e ∈ es, MeasurableSet e.1 ∧ e.2 ≤ cellVal κ c t e.1

/-- The sum `∑ max (L, 0)`. -/
def posSum (es : List (Set P3 × ℝ)) : ℝ := (es.map fun e => max e.2 0).sum

theorem posSum_nonneg (es : List (Set P3 × ℝ)) : 0 ≤ posSum es :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_right _ _

/-- The entry of a cell. -/
def entryOf {t : ℝ} {es : List (Set P3 × ℝ)} (h : CellsOK κ c t es) (e : {x // x ∈ es}) :
    GapEntry2 κ c t where
  C := e.1.1
  L := e.1.2
  meas := (h e.1 e.2).1
  L_le := (h e.1 e.2).2

/-- The `GapData2` of per-level lists of cells. -/
def mkData (n : ℕ) (t : ℕ → ℝ) (ht0 : ∀ j < n, 0 < t j)
    (htm : ∀ i j, i < j → j < n → t i < t j) (cs : ℕ → List (Set P3 × ℝ))
    (hok : ∀ j < n, CellsOK κ c (t j) (cs j))
    (hd : ∀ j < n, (cs j).Pairwise fun e e' => AEDisjoint volume e.1 e'.1) : GapData2 κ c where
  nlev := n
  t j := t j
  t_pos j := ht0 j j.2
  t_mono i j hij := htm i j (Fin.lt_def.1 hij) j.2
  cells j := (cs j).attach.map (entryOf (hok j j.2))
  disj j := by
    have h := hd j j.2
    rw [← List.attach_map_subtype_val (cs j), List.pairwise_map] at h
    rw [List.pairwise_map]
    exact h

theorem posSum_attach {t : ℝ} {es : List (Set P3 × ℝ)} (h : CellsOK κ c t es) :
    ((es.attach.map (entryOf h)).map fun E => max E.L 0).sum = posSum es := by
  rw [List.map_map]
  have : ((fun E : GapEntry2 κ c t => max E.L 0) ∘ entryOf h) =
      (fun e : Set P3 × ℝ => max e.2 0) ∘ Subtype.val := rfl
  rw [this, ← List.map_map, List.attach_map_subtype_val]
  rfl

/-- **Theorem 3.10 with Theorem O9, data form**: per-level lists of pairwise almost disjoint
measurable cells with `L ≤ cellVal` give a `GapData2` with the value `∑_j w_j ∑ max (L, 0)`. -/
theorem exists_gapData2 (n : ℕ) (t : ℕ → ℝ) (ht0 : ∀ j < n, 0 < t j)
    (htm : ∀ i j, i < j → j < n → t i < t j) (cs : ℕ → List (Set P3 × ℝ))
    (hok : ∀ j < n, CellsOK κ c (t j) (cs j))
    (hd : ∀ j < n, (cs j).Pairwise fun e e' => AEDisjoint volume e.1 e'.1) :
    ∃ A : GapData2 κ c, A.value = ∑ j : Fin n, wOf t j * posSum (cs j) := by
  refine ⟨mkData n t ht0 htm cs hok hd, ?_⟩
  show ∑ j : Fin n, ((t j - if h : (j : ℕ) = 0 then 0 else t (j - 1)) *
    ((((cs j).attach.map (entryOf (hok j j.2))).map fun E => max E.L 0).sum)) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [posSum_attach]
  unfold wOf
  split_ifs <;> rfl

theorem posSum_flatMap {β : Type*} (f : β → List (Set P3 × ℝ)) :
    ∀ Ps : List β, posSum (Ps.flatMap f) = (Ps.map fun P => posSum (f P)).sum
  | [] => by simp [posSum]
  | P :: Ps => by
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← posSum_flatMap f Ps]
    unfold posSum
    rw [List.map_append, List.sum_append]

/-- A piece of a level: its cells (pairwise disjoint, inside the footprint `F`) and their sum. -/
structure PieceOK (κ c t : ℝ) (F : Set P3) (es : List (Set P3 × ℝ)) : Prop where
  ok : CellsOK κ c t es
  disj : es.Pairwise fun e e' => Disjoint e.1 e'.1
  sub : ∀ e ∈ es, e.1 ⊆ F

theorem sum_fin_ite {β : Type*} (n : ℕ) (w : ℕ → ℝ) (lev : β → ℕ) (S : β → ℝ) :
    ∀ Ps : List β, (∀ P ∈ Ps, lev P < n) →
      ∑ j : Fin n, w j * (Ps.map fun P => if lev P = j then S P else 0).sum =
        (Ps.map fun P => w (lev P) * S P).sum
  | [], _ => by simp
  | P :: Ps, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [sum_fin_ite n w lev S Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)]
    congr 1
    have hP := h P List.mem_cons_self
    rw [Finset.sum_eq_single ⟨lev P, hP⟩]
    · simp
    · intro j _ hj
      have : lev P ≠ j := fun e => hj (Fin.ext e.symm)
      simp [this]
    · simp

/-- **Pieces with levels give a `GapData2`**: pieces of the same level have almost disjoint
footprints. -/
theorem exists_gapData2_of_pieces {β : Type*} (n : ℕ) (t : ℕ → ℝ) (ht0 : ∀ j < n, 0 < t j)
    (htm : ∀ i j, i < j → j < n → t i < t j) (Ps : List β) (lev : β → ℕ) (F : β → Set P3)
    (es : β → List (Set P3 × ℝ)) (hlev : ∀ P ∈ Ps, lev P < n)
    (hP : ∀ P ∈ Ps, PieceOK κ c (t (lev P)) (F P) (es P))
    (hsep : Ps.Pairwise fun P P' => lev P = lev P' → AEDisjoint volume (F P) (F P')) :
    ∃ A : GapData2 κ c, (Ps.map fun P => wOf t (lev P) * posSum (es P)).sum ≤ A.value := by
  let cs : ℕ → List (Set P3 × ℝ) := fun j => Ps.flatMap fun P => if lev P = j then es P else []
  have hok : ∀ j < n, CellsOK κ c (t j) (cs j) := by
    intro j _ e he
    obtain ⟨P, hP', he'⟩ := List.mem_flatMap.1 he
    split_ifs at he' with h
    · have := (hP P hP').ok e he'
      rwa [h] at this
    · simp at he'
  have hd : ∀ j < n, (cs j).Pairwise fun e e' => AEDisjoint volume e.1 e'.1 := by
    intro j _
    refine List.pairwise_flatMap.2 ⟨fun P hP' => ?_, ?_⟩
    · split_ifs
      · exact (hP P hP').disj.imp fun h => h.aedisjoint
      · simp
    · refine List.Pairwise.imp_of_mem ?_ hsep
      intro P P' hPm hP'm hsep' e he e' he'
      split_ifs at he he' with h1 h2 h2
      · exact (hsep' (h1.trans h2.symm)).mono ((hP P hPm).sub e he) ((hP P' hP'm).sub e' he')
      all_goals simp at he he'
  obtain ⟨A, hA⟩ := exists_gapData2 n t ht0 htm cs hok hd
  refine ⟨A, le_of_eq ?_⟩
  rw [hA]
  have e1 : ∀ j : Fin n, posSum (cs j) =
      (Ps.map fun P => if lev P = j then posSum (es P) else 0).sum := by
    intro j
    simp only [cs]
    rw [posSum_flatMap]
    congr 1
    refine List.map_congr_left fun P _ => ?_
    split_ifs <;> simp [posSum]
  simp_rw [e1]
  exact (sum_fin_ite n (wOf t) lev (fun P => posSum (es P)) Ps hlev).symm

end

end Band

end Gap2

end TSPConstantL2
