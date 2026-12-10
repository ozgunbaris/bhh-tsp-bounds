/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.OKeefe.Asymptotics
import TSPConstant.OKeefe.Upper.TourHelpers
import TSPConstant.Upper.Spur.Forest.Walk
import TSPConstant.Upper.Spur.CouplingSpur

/-!
# Doubled edges and the certificate with spurs

Frozen statements (BLUEPRINT.md Section 5.7, PU:440-447, :495-508, BC:260-268), owned by WP-U6:
shortcutting (paper:3831-3833), Lemma 9.17 (`ub:lem:forest`) and Theorem 9.11 (`ub:thm:spur`) in
O'Keefe's fixed-n form, with `upper_of_table` (the M5b-H shape, BC:262), whose proof is complete.

WP-U6a proves `tourLength_le_cycleLen` (from O'Keefe's `tourLength_le_cycleLen_of_inj`) and
`cycleLen_with_doubled_edges` (Lemma 9.17: the spurs are inserted as detours `z(u), u, z(u)` in
the order of decreasing first coordinate of `u`, so that the target of a spur is always already on
the walk). The helpers are in the namespace `TSPConstant.WP_U6a`; WP-U6d moved them to
`Upper/Spur/Forest/Walk.lean`, because the proof of Theorem 9.11 uses them and this file imports
that proof.

WP-U6d proves `expectedTourLength_div_sqrt_le_of_cert` as
`WP_U6d.expectedTourLength_div_sqrt_le_of_cert'` (`Upper/Spur/CouplingSpur.lean`) from
WP-U6s's interface `WP_U6s.stripSpur_bound` (Proposition 9.16 with spurs).
-/

namespace TSPConstant

open Filter
open BHHBounds (Pt euclidDist)

/-- Theorem 9.11 in the form of O'Keefe's `expectedTourLength_div_sqrt_le_of_dp`
(`Upper/PoissonCoupling.lean:863-866`): a table `V` that satisfies the certificate inequality
for every state bounds `E L_n / √n` asymptotically by `g`. No sign condition on `V` is needed,
because `certOp (V + const) = certOp V + const`. -/
theorem expectedTourLength_div_sqrt_le_of_cert (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost)
    (V : Q.State → ℝ) (g : ℝ) (hcert : ∀ s, Q.certOp V s ≤ V s + g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ g + ε :=
  WP_U6d.expectedTourLength_div_sqrt_le_of_cert' Q hcost V g hcert

/-- M5b-H shape, Theorem 9.11: a table with the certificate inequality on every state of `Q`
bounds `β`. Complete proof from `expectedTourLength_div_sqrt_le_of_cert`. -/
theorem upper_of_table (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost) (g : ℝ)
    (hV : ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + g)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ g := by
  obtain ⟨V, hV⟩ := hV
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_div_sqrt_le_of_cert Q hcost V g hV ε hε)

/-- Shortcutting (`paper:3831-3833`; O'Keefe, `Upper/TourHelpers.lean:227`): a closed walk through
all points is at least as long as a shortest tour. -/
theorem tourLength_le_cycleLen {n : ℕ} (x : Fin n → Pt) (hx : Function.Injective x) (W : List Pt)
    (hW : ∀ i, x i ∈ W) : BHHBounds.tourLength x ≤ cycleLen W := by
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
added to a closed walk at the cost of twice their length. -/
theorem cycleLen_with_doubled_edges (X Sp : Finset Pt) (hSp : Sp ⊆ X) (z : Pt → Pt)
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

end TSPConstant
