/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Completion


/-!
# Runs of the late family with spurs

Owned by WP-U6a, helper of `Upper/Spur/Rule` (Definition 9.15, Step 4 of the proof of
Proposition 9.16, `ub:prop:spurstrip`). A step either applies a choice or first spurs an isolated
window vertex (its label becomes closed, WP-U2's `spur_sound`) and then applies a choice.

* `SpurStepOK`, `spurList`: one step of a run with spurs and the list of spurred vertices.
* `run_spur_sound`: after `M` steps the labels describe a path forest on the vertices that are not
  spurred, of the length of the edges of the choices.
-/

namespace TSPConstant.WP_U6a

section Run

variable {w : ℕ} {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)

/-- One step of a run with spurs: without a spur the choice is applied to the labels; with a spur
of the window label `i`, which is isolated, the label `i` becomes closed first (Section 9.6,
paper:3570-3582). -/
def SpurStepOK (lab lab' : Fin w → Lab w) (sp : Option (Fin w)) (ch : List (Edge w)) : Prop :=
  match sp with
  | none => applyChoice lab ch = some lab'
  | some i => lab i = Lab.isolated ∧ applyChoice (Function.update lab i Lab.closed) ch = some lab'

/-- The vertices spurred in the first `M` steps: the spur of label `i` at step `m` (time
`w - 1 + m`) removes the vertex `w - 1 + m - i`. -/
def spurList (sp : ℕ → Option (Fin w)) : ℕ → List ℕ
  | 0 => []
  | M + 1 => spurList sp M ++ ((sp M).map fun i => w - 1 + M - i.val).toList

theorem mem_of_isolated {lab : Fin w → Lab w} {t : ℕ} {L : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) {i : Fin w} (hi : lab i = Lab.isolated) : t - i.val ∈ L := by
  obtain ⟨l, hl, _, he⟩ := hm.path_of_mates (Or.inl ⟨rfl, hi⟩)
  exact F.cover.subset (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, he.left_mem⟩))

include hsym in
/-- **A run of the late family with spurs** (Definition 9.15, Step 4 of the proof of Proposition
9.16): after `M` steps the labels describe a path forest on a list `L` of vertices; `L` and the
spurred vertices together are the vertices `0, ..., w + M - 1`, and the forest's length is the sum
of the lengths of the edges of the choices. -/
theorem run_spur_sound (hw : 1 ≤ w) (labs : ℕ → Fin w → Lab w) (chs : ℕ → List (Edge w))
    (sp : ℕ → Option (Fin w)) (h0 : labs 0 = startLab w) :
    ∀ M : ℕ, (∀ m < M, SpurStepOK (labs m) (labs (m + 1)) (sp m) (chs m)) →
      ∃ (L : List ℕ) (F : PathForest L), (L ++ spurList sp M).Perm (List.range (w + M)) ∧
        LabMatches (labs M) (w - 1 + M) F ∧
        F.len dist p = ∑ m ∈ Finset.range M,
          ((chs m).map fun e => dist (p (w + m - e.1.1.val)) (p (w + m - e.1.2.val))).sum
  | 0, _ => by
    obtain ⟨F, hm, hlen⟩ := start_matches dist p hw
    exact ⟨_, F, by simp [spurList], by rw [h0]; simpa using hm, by simpa using hlen⟩
  | M + 1, hstep => by
    obtain ⟨L, F, hperm, hm, hlen⟩ :=
      run_spur_sound hw labs chs sp h0 M fun m hm => hstep m (by omega)
    have ht : w - 1 + M + 1 = w + M := by omega
    have hrange : (List.range (w + M) ++ [w + M]).Perm (List.range (w + (M + 1))) := by
      rw [← List.range_succ]
      exact List.Perm.refl _
    have hnotin : ∀ L' : List ℕ, L'.Sublist L → w - 1 + M + 1 ∉ L' := by
      intro L' hL' hmem
      have := hperm.subset (List.mem_append_left _ (hL'.subset hmem))
      rw [ht, List.mem_range] at this
      omega
    have hs := hstep M (by omega)
    unfold SpurStepOK at hs
    rcases hsp : sp M with _ | i
    · rw [hsp] at hs
      obtain ⟨F', hm', hlen'⟩ :=
        applyChoice_sound dist hsym p hm (hnotin L (List.Sublist.refl _)) hs
      refine ⟨L ++ [w - 1 + M + 1], F', ?_, ?_, ?_⟩
      · simp only [spurList, hsp, Option.map_none, Option.toList_none, List.append_nil]
        rw [ht]
        refine List.Perm.trans ?_ (hperm.append_right [w + M] |>.trans hrange)
        exact List.perm_iff_count.mpr fun x => by simp only [List.count_append]; omega
      · rw [show w - 1 + (M + 1) = w - 1 + M + 1 by omega]
        exact hm'
      · rw [hlen', hlen, Finset.sum_range_succ, ht]
    · rw [hsp] at hs
      obtain ⟨hiso, happ⟩ := hs
      obtain ⟨F₁, hm₁, hlen₁, _⟩ := spur_sound dist p hm hiso
      have hnot₁ : w - 1 + M + 1 ∉ L.erase (w - 1 + M - i.val) :=
        hnotin _ (List.erase_sublist)
      obtain ⟨F', hm', hlen'⟩ := applyChoice_sound dist hsym p hm₁ hnot₁ happ
      refine ⟨L.erase (w - 1 + M - i.val) ++ [w - 1 + M + 1], F', ?_, ?_, ?_⟩
      · have hv := mem_of_isolated hm hiso
        simp only [spurList, hsp, Option.map_some, Option.toList_some]
        rw [ht]
        have hL : L.Perm ((L.erase (w - 1 + M - i.val)) ++ [w - 1 + M - i.val]) :=
          (List.perm_cons_erase hv).trans (List.perm_append_singleton _ _).symm
        refine List.Perm.trans ?_ (((hL.symm.append_right (spurList sp M)).append_right
          [w + M]).trans (hperm.append_right [w + M] |>.trans hrange))
        exact List.perm_iff_count.mpr fun x => by simp only [List.count_append]; omega
      · rw [show w - 1 + (M + 1) = w - 1 + M + 1 by omega]
        exact hm'
      · rw [hlen', hlen₁, hlen, Finset.sum_range_succ, ht]

end Run

end TSPConstant.WP_U6a
