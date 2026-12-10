/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.OKeefe.Upper.TourHelpers

/-!
# Shortcutting and doubled edges (helpers of `Upper/Spur/Forest.lean`)

Owned by WP-U6d. The proofs of the frozen `tourLength_le_cycleLen` (shortcutting,
paper:3831-3833) and `cycleLen_with_doubled_edges` (Lemma 9.17, `ub:lem:forest`) were written by
WP-U6a in `Upper/Spur/Forest.lean`; WP-U6d moved them here unchanged, so that the assembly of
Theorem 9.11 (`Upper/Spur/CouplingSpur.lean`) can use them and `Forest.lean` can import the
assembly without an import cycle (`lean_work/wp/WP-U6s.md`, Section 8, Option 1).

* `WP_U6a.pathLen_eq_listPathLen`, `WP_U6a.cycleLen_eq_okeefe`, `WP_U6a.cycleLen_detour`,
  `WP_U6a.exists_detour`: WP-U6a's helpers, with their names kept, so that WP-U6a's audit stays
  valid.
* `WP_U6d.tourLength_le_cycleLen'`, `WP_U6d.cycleLen_with_doubled_edges'`: the two frozen
  statements of `Forest.lean` with WP-U6a's proofs.
-/

namespace TSPConstant

open BHHBounds (Pt euclidDist)

namespace WP_U6a

theorem pathLen_eq_listPathLen : ∀ l : List Pt, pathLen l = BHHBounds.Upper.listPathLen l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [pathLen, BHHBounds.Upper.listPathLen, pathLen_eq_listPathLen (b :: rest)]

/-- The frozen `cycleLen` agrees with O'Keefe's `cycleLen`. -/
theorem cycleLen_eq_okeefe : ∀ l : List Pt, cycleLen l = BHHBounds.Upper.cycleLen l
  | [] => rfl
  | [a] => by simp [cycleLen, pathLen, BHHBounds.Upper.cycleLen, BHHBounds.euclidDist_self]
  | a :: b :: rest => by
    rw [cycleLen, BHHBounds.Upper.cycleLen, pathLen_eq_listPathLen]

/-- Inserting the detour `a, b, a` at a visit of `a` adds `2 |a - b|`. -/
theorem cycleLen_detour (a b : Pt) (L : List Pt) :
    cycleLen (a :: b :: a :: L) = cycleLen (a :: L) + 2 * euclidDist b a := by
  have hl : (a :: b :: a :: L).getLast (List.cons_ne_nil _ _) =
      (a :: L).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
  rw [cycleLen, cycleLen, hl, pathLen, pathLen, BHHBounds.euclidDist_symm a b]
  ring

/-- A detour from a visited point `a` to a point `b` and back (the depth-first walk of the proof
of Lemma 9.17, one edge at a time). -/
theorem exists_detour (W : List Pt) (a b : Pt) (ha : a ∈ W) :
    ∃ W' : List Pt, (∀ x, x ∈ W' ↔ x ∈ W ∨ x = b) ∧
      cycleLen W' = cycleLen W + 2 * euclidDist b a := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  refine ⟨l₁ ++ a :: b :: a :: l₂, fun x => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons]
    tauto
  · rw [cycleLen_eq_okeefe, cycleLen_eq_okeefe, BHHBounds.Upper.cycleLen_append_comm,
      BHHBounds.Upper.cycleLen_append_comm l₁, ← cycleLen_eq_okeefe, ← cycleLen_eq_okeefe]
    exact cycleLen_detour a b (l₂ ++ l₁)

end WP_U6a

namespace WP_U6d

/-- Shortcutting (`paper:3831-3833`; O'Keefe, `Upper/TourHelpers.lean:227`): a closed walk through
all points is at least as long as a shortest tour. The statement of the frozen
`tourLength_le_cycleLen`, with WP-U6a's proof. -/
theorem tourLength_le_cycleLen' {n : ℕ} (x : Fin n → Pt) (hx : Function.Injective x)
    (W : List Pt) (hW : ∀ i, x i ∈ W) : BHHBounds.tourLength x ≤ cycleLen W := by
  classical
  rw [WP_U6a.cycleLen_eq_okeefe]
  refine BHHBounds.Upper.tourLength_le_cycleLen_of_inj x W
    (fun i => ⟨W.idxOf (x i), List.idxOf_lt_length_iff.mpr (hW i)⟩) ?_ ?_
  · intro i j hij
    have h := congrArg Fin.val hij
    simp only at h
    apply hx
    have hi := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hW i))
    have hj := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hW j))
    rw [← hi, ← hj]
    simp only [h]
  · intro i
    exact List.getElem_idxOf _

/-- Lemma 9.17 (`paper:3797-3811`): doubled edges to points with a larger first coordinate can be
added to a closed walk at the cost of twice their length. The statement of the frozen
`cycleLen_with_doubled_edges`, with WP-U6a's proof. -/
theorem cycleLen_with_doubled_edges' (X Sp : Finset Pt) (hSp : Sp ⊆ X) (z : Pt → Pt)
    (hz : ∀ u ∈ Sp, z u ∈ X ∧ u.1 < (z u).1) (W₀ : List Pt) (hW₀ : ∀ x ∈ X \ Sp, x ∈ W₀)
    (hW₀X : ∀ x ∈ W₀, x ∈ X) :
    ∃ W : List Pt, (∀ x ∈ X, x ∈ W) ∧ (∀ x ∈ W, x ∈ X) ∧
      cycleLen W = cycleLen W₀ + 2 * ∑ u ∈ Sp, euclidDist u (z u) := by
  classical
  induction Sp using Finset.induction_on_max_value (fun u : Pt => u.1) generalizing W₀ with
  | empty => exact ⟨W₀, fun x hx => hW₀ x (by simpa using hx), hW₀X, by simp⟩
  | insert u s hu hmax ih =>
    have huX : u ∈ X := hSp (Finset.mem_insert_self u s)
    obtain ⟨hzX, hzlt⟩ := hz u (Finset.mem_insert_self u s)
    have hzs : z u ∉ insert u s := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h] at hzlt; exact lt_irrefl _ hzlt
      · exact absurd (hmax _ h) (not_le.mpr hzlt)
    have hzW : z u ∈ W₀ := hW₀ _ (Finset.mem_sdiff.mpr ⟨hzX, hzs⟩)
    obtain ⟨W₁, hW₁, hlen⟩ := WP_U6a.exists_detour W₀ (z u) u hzW
    obtain ⟨W, hWX, hXW, hWlen⟩ := ih (fun x hx => hSp (Finset.mem_insert_of_mem hx))
      (fun v hv => hz v (Finset.mem_insert_of_mem hv)) W₁
      (fun x hx => by
        rw [hW₁]
        rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxs⟩
        by_cases hxu : x = u
        · exact Or.inr hxu
        · exact Or.inl (hW₀ x (Finset.mem_sdiff.mpr ⟨hxX, by simp [hxu, hxs]⟩)))
      (fun x hx => by
        rcases (hW₁ x).mp hx with h | h
        · exact hW₀X x h
        · exact h ▸ huX)
    refine ⟨W, hWX, hXW, ?_⟩
    rw [hWlen, hlen, Finset.sum_insert hu]
    ring

end WP_U6d

end TSPConstant
