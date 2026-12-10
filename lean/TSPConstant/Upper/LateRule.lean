/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

The structures `PathForest` and `LabMatches` and the proofs of `foldlM_labJoin_sound` and
`applyChoice_sound` are adapted from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d), files
BHHBounds/Upper/Automaton.lean (`LinearForest`, `Matches`) and
BHHBounds/Upper/AutomatonSound.lean (`foldlM_connectToNew_sound`, `stepState_sound`).
Copyright (c) 2026 Devin O'Keefe. Released under the MIT license; the license text is in the file
LICENSE-OKeefe at the root of this Lean project. Changes: `LinearForest k` became `PathForest L`,
with the fields `anchor`, `free`, `anchor_ne`, `anchor_head`, `free_ne` renamed to `main`,
`others`, `main_ne`, `main_head`, `others_ne`, the vertex list `L` in place of
`List.range (k + 1)` in `cover`, and the new field `nodup`; `Matches` became `LabMatches`, with
the labels `Lab n` of `Upper/Statements` in place of the mate vectors `Mate w`, the label index `i`
for the vertex `t - i` in place of `slotGlobal`, the fields `anchor_end`, `anchor_unique`,
`free_ends`, `mate_valid` renamed to `main_end`, `main_unique`, `others_ends`, `label_ok`, and the
new field `le`; the two proofs keep the case structure and the closing steps of O'Keefe's proofs,
with `labJoin`, `present` and `shiftOut` in place of `connectToNew`, `addIsolated` and
`shiftWindow`, and `PathForest.len` in place of `LinearForest.totalLen`.
-/
import TSPConstant.Upper.Statements
import TSPConstant.OKeefe.Upper.Automaton

/-!
# The late-decision rule

The meaning of the frontier labels of Section 9.5 of the paper and the soundness of the label
updates of `Upper/Statements` (BLUEPRINT.md Section 4.3, owned by WP-U2).

* `PathForest L`: a configuration with the properties (C1) to (C3) (paper:3290-3300) as a family of
  paths on the vertex list `L`: the main path from vertex `0` and the other components, each a list
  of vertices in path order. The vertex `0` is the paper's vertex `1`. With spurs (paper:3570-3582)
  `L` is the list of the vertices that are not spurred.
* `LabMatches lab t F`: the labels `lab` describe `F`, where label index `i` is the vertex `t - i`
  (the window position `i + 1` at time `t`, or the present vertex `i` at the arrival of `t`).
* `LabMatches.labJoin_sound`: **Lemma 9.7** (`ub:lem:join`, cases (a) to (e)): `labJoin` adds an
  edge between the ends of two different components and updates the labels correctly; the forest
  has one component fewer and is longer by the length of the edge.
* `present_sound`, `shiftOut_sound`, `applyChoice_sound`: the arrival step (paper:3338-3348): the
  new point is isolated, the edges of a choice are added one after the other, and the oldest present
  vertex leaves the window closed. `applyChoice_sound` holds for every choice, so for both families
  of paper:3349-3354.
* `spur_sound`: the spur of an isolated window vertex (paper:3576-3582).
* `startLab`, `start_matches`, `run_sound`: the start `(I, ..., I, M)` of the late family at the
  time `n₀ = w` (paper:3352) and a run of `M` arrivals from it, whose length is the sum of the
  lengths of the added edges (Definitions 9.9 and 9.10); `FrontierAutomaton.Sound.run`: the same
  for a walk in a sound frontier automaton (assumption (A4)).

The forests follow O'Keefe's `LinearForest` and `Matches` (`OKeefe/Upper/Automaton.lean`), whose
path lengths, orientations and permutation lemmas are used here, with two changes: the vertex list
`L` is a parameter, so that spurred vertices can leave the forest, and the labels are those of
`Lab` with the newest vertex at index `0`.
-/

namespace TSPConstant

open BHHBounds.Upper (orientStart orientEnd orientStart_ne orientEnd_ne orientStart_ends
  orientEnd_ends orientStart_perm orientEnd_perm orientStart_len orientEnd_len pathLen_append
  perm_flatten perm_map_sum)

/-- The two ends of a non-empty list are `x` and `y`, in some order. -/
def PathEnds (l : List ℕ) (hl : l ≠ []) (x y : ℕ) : Prop :=
  (l.head hl = x ∧ l.getLast hl = y) ∨ (l.head hl = y ∧ l.getLast hl = x)

lemma PathEnds.symm {l : List ℕ} {hl : l ≠ []} {x y : ℕ} (h : PathEnds l hl x y) :
    PathEnds l hl y x :=
  Or.symm h

lemma PathEnds.left_mem {l : List ℕ} {hl : l ≠ []} {x y : ℕ} (h : PathEnds l hl x y) : x ∈ l := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1 ▸ List.head_mem hl
  · exact h2 ▸ List.getLast_mem hl

lemma PathEnds.right_mem {l : List ℕ} {hl : l ≠ []} {x y : ℕ} (h : PathEnds l hl x y) : y ∈ l :=
  h.symm.left_mem

/-- A configuration with the properties (C1) to (C3) of paper:3290-3300, as a family of paths that
covers the vertex list `L`: the main path from vertex `0`, and the other components (secondary
paths and isolated vertices), each a non-empty list of vertices in path order. -/
structure PathForest (L : List ℕ) where
  main : List ℕ
  others : List (List ℕ)
  main_ne : main ≠ []
  main_head : main.head main_ne = 0
  others_ne : ∀ l ∈ others, l ≠ []
  nodup : (main ++ others.flatten).Nodup
  cover : (main ++ others.flatten).Perm L

namespace PathForest

variable {L : List ℕ} (F : PathForest L)

/-- Total length of the paths for a distance `dist` and points `p`. -/
noncomputable def len {α : Type*} (dist : α → α → ℝ) (p : ℕ → α) : ℝ :=
  BHHBounds.Upper.pathLen dist F.main p +
    (F.others.map fun l => BHHBounds.Upper.pathLen dist l p).sum

/-- The main end. -/
def mainEnd : ℕ := F.main.getLast F.main_ne

lemma mainEnd_mem : F.mainEnd ∈ F.main := List.getLast_mem F.main_ne

lemma others_disjoint {l₁ l₂ : List ℕ} (h₁ : l₁ ∈ F.others) (h₂ : l₂ ∈ F.others) {x : ℕ}
    (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : l₁ = l₂ := by
  by_contra hne
  have hnd := (List.nodup_append.mp F.nodup).2.1
  rw [List.nodup_flatten] at hnd
  obtain ⟨rest, hp⟩ : ∃ rest, F.others.Perm (l₁ :: l₂ :: rest) := by
    refine ⟨(F.others.erase l₁).erase l₂, ?_⟩
    have h₂' : l₂ ∈ F.others.erase l₁ := (List.mem_erase_of_ne (Ne.symm hne)).mpr h₂
    exact (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂').cons l₁)
  have hpw := (hp.pairwise_iff (fun {a b} (h : List.Disjoint a b) => h.symm)).mp hnd.2
  have hd : List.Disjoint l₁ l₂ := (List.pairwise_cons.mp hpw).1 l₂ (List.mem_cons_self ..)
  exact hd hx₁ hx₂

lemma main_others_disjoint {l : List ℕ} (hl : l ∈ F.others) {x : ℕ} (hx₁ : x ∈ F.main)
    (hx₂ : x ∈ l) : False :=
  (List.nodup_append.mp F.nodup).2.2 x hx₁ x (List.mem_flatten.mpr ⟨l, hl, hx₂⟩) rfl

lemma others_nodup : F.others.Nodup := by
  have hnd := (List.nodup_append.mp F.nodup).2.1
  rw [List.nodup_flatten] at hnd
  refine hnd.2.imp_of_mem fun {a b} ha _ hab heq => ?_
  subst heq
  have hne := F.others_ne a ha
  exact hab (List.head_mem hne) (List.head_mem hne)

lemma eq_singleton {l : List ℕ} (hl : l ∈ F.others) (hlne : l ≠ []) {x : ℕ}
    (h : PathEnds l hlne x x) : l = [x] := by
  have hnd : l.Nodup := by
    have hnd := (List.nodup_append.mp F.nodup).2.1
    rw [List.nodup_flatten] at hnd
    exact hnd.1 l hl
  have h1 : l.head hlne = x := by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have h2 : l.getLast hlne = x := by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
  match l, hlne, hnd with
  | [a], _, _ => simp only [List.head_cons] at h1; rw [h1]
  | a :: b :: rest, _, hnd =>
    exfalso
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil _ _) ∈ b :: rest := by
      rw [List.getLast_cons (List.cons_ne_nil b rest)]
      exact List.getLast_mem (List.cons_ne_nil b rest)
    rw [h2] at hlast
    simp only [List.head_cons] at h1
    rw [List.nodup_cons] at hnd
    exact hnd.1 (h1 ▸ hlast)

section Merge

variable {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)
include hsym

/-- Join the main end to the end `b` of another path `l` with other end `c`: the main path
becomes the main path followed by `l` from `b` to `c` (cases (b) and (d) of Lemma 9.7). -/
lemma exists_mergeMain {l : List ℕ} (hl : l ∈ F.others) (hlne : l ≠ []) {b c : ℕ}
    (hends : PathEnds l hlne b c) :
    ∃ F' : PathForest L, F'.others = F.others.erase l ∧ F'.mainEnd = c ∧
      (∀ x, x ∈ F'.main ↔ x ∈ F.main ∨ x ∈ l) ∧
      F'.len dist p = F.len dist p + dist (p F.mainEnd) (p b) := by
  have hl'ne : orientStart l hlne b ≠ [] := orientStart_ne l hlne b
  have hl'e := orientStart_ends l hlne b c hends
  have hpo : F.others.Perm (l :: F.others.erase l) := List.perm_cons_erase hl
  have hperm : (F.main ++ orientStart l hlne b ++ (F.others.erase l).flatten).Perm
      (F.main ++ F.others.flatten) := by
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((orientStart_perm l hlne b).append_right _).trans ?_
    have := perm_flatten hpo
    rw [List.flatten_cons] at this
    exact this.symm
  have hne : F.main ++ orientStart l hlne b ≠ [] := by simp [F.main_ne]
  refine ⟨{ main := F.main ++ orientStart l hlne b
            others := F.others.erase l
            main_ne := hne
            main_head := by rw [List.head_append_of_ne_nil F.main_ne]; exact F.main_head
            others_ne := fun l₀ h₀ => F.others_ne l₀ (List.mem_of_mem_erase h₀)
            nodup := hperm.nodup_iff.mpr F.nodup
            cover := hperm.trans F.cover }, rfl, ?_, ?_, ?_⟩
  · change (F.main ++ orientStart l hlne b).getLast hne = c
    rw [List.getLast_append_of_ne_nil _ hl'ne]
    exact hl'e.2
  · intro x
    change x ∈ F.main ++ orientStart l hlne b ↔ _
    rw [List.mem_append, (orientStart_perm l hlne b).mem_iff]
  · change BHHBounds.Upper.pathLen dist (F.main ++ orientStart l hlne b) p +
        ((F.others.erase l).map fun l => BHHBounds.Upper.pathLen dist l p).sum =
      BHHBounds.Upper.pathLen dist F.main p +
        (F.others.map fun l => BHHBounds.Upper.pathLen dist l p).sum + dist (p F.mainEnd) (p b)
    rw [pathLen_append dist p _ _ F.main_ne hl'ne, hl'e.1, orientStart_len dist hsym p l hlne b,
      perm_map_sum _ hpo, List.map_cons, List.sum_cons]
    unfold mainEnd
    ring

/-- Join the end `b₁` of a path `l₁` (other end `c₁`) to the end `b₂` of a different path `l₂`
(other end `c₂`): the two paths become one path from `c₁` to `c₂` (cases (a), (c) and (e) of
Lemma 9.7). -/
lemma exists_mergeOthers {l₁ l₂ : List ℕ} (h₁ : l₁ ∈ F.others) (h₂ : l₂ ∈ F.others)
    (hne : l₁ ≠ l₂) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) {b₁ c₁ b₂ c₂ : ℕ}
    (he₁ : PathEnds l₁ hl₁ b₁ c₁) (he₂ : PathEnds l₂ hl₂ b₂ c₂) :
    ∃ F' : PathForest L, F'.main = F.main ∧ ∃ (l' : List ℕ) (hl' : l' ≠ []),
      F'.others = l' :: (F.others.erase l₁).erase l₂ ∧ PathEnds l' hl' c₁ c₂ ∧
      (∀ x, x ∈ l' ↔ x ∈ l₁ ∨ x ∈ l₂) ∧
      F'.len dist p = F.len dist p + dist (p b₁) (p b₂) := by
  set rest := (F.others.erase l₁).erase l₂
  have h₂' : l₂ ∈ F.others.erase l₁ := (List.mem_erase_of_ne (Ne.symm hne)).mpr h₂
  have hpo : F.others.Perm (l₁ :: l₂ :: rest) :=
    (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂').cons l₁)
  have ha := orientEnd_ends l₁ hl₁ b₁ c₁ he₁.symm
  have hb := orientStart_ends l₂ hl₂ b₂ c₂ he₂
  have hane := orientEnd_ne l₁ hl₁ b₁
  have hbne := orientStart_ne l₂ hl₂ b₂
  set l' := orientEnd l₁ hl₁ b₁ ++ orientStart l₂ hl₂ b₂ with hl'def
  have hl' : l' ≠ [] := by simp [l', hane]
  have hpl' : l'.Perm (l₁ ++ l₂) :=
    (orientEnd_perm l₁ hl₁ b₁).append (orientStart_perm l₂ hl₂ b₂)
  have hperm : (F.main ++ (l' :: rest).flatten).Perm (F.main ++ F.others.flatten) := by
    refine List.Perm.append_left _ ?_
    have := perm_flatten hpo
    simp only [List.flatten_cons] at this ⊢
    refine (hpl'.append_right _).trans ?_
    rw [List.append_assoc]
    exact this.symm
  refine ⟨{ main := F.main
            others := l' :: rest
            main_ne := F.main_ne
            main_head := F.main_head
            others_ne := fun l₀ h₀ => by
              rcases List.mem_cons.mp h₀ with rfl | h₀
              · exact hl'
              · exact F.others_ne l₀ (List.mem_of_mem_erase (List.mem_of_mem_erase h₀))
            nodup := hperm.nodup_iff.mpr F.nodup
            cover := hperm.trans F.cover }, rfl, l', hl', rfl, ?_, ?_, ?_⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [List.head_append_of_ne_nil hane]; exact ha.1
    · rw [List.getLast_append_of_ne_nil _ hbne]; exact hb.2
  · intro x
    rw [hpl'.mem_iff, List.mem_append]
  · change BHHBounds.Upper.pathLen dist F.main p +
        ((l' :: rest).map fun l => BHHBounds.Upper.pathLen dist l p).sum =
      BHHBounds.Upper.pathLen dist F.main p +
        (F.others.map fun l => BHHBounds.Upper.pathLen dist l p).sum + dist (p b₁) (p b₂)
    rw [perm_map_sum _ hpo]
    simp only [List.map_cons, List.sum_cons]
    rw [hl'def, pathLen_append dist p _ _ hane hbne, ha.2, hb.1,
      orientEnd_len dist hsym p l₁ hl₁ b₁, orientStart_len dist hsym p l₂ hl₂ b₂]
    ring

end Merge

end PathForest

lemma PathEnds.eq_or_eq {l : List ℕ} {hl : l ≠ []} {x y u v : ℕ} (h : PathEnds l hl x y)
    (h' : PathEnds l hl u v) : u = x ∨ u = y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl (h3.symm.trans h1)
  · exact Or.inr (h4.symm.trans h2)
  · exact Or.inr (h3.symm.trans h1)
  · exact Or.inl (h4.symm.trans h2)

/-- `LabMates lab i j`: the label index `i` is isolated and `j = i`, or `i` and `j` are the two ends
of one secondary path. -/
def LabMates {n : ℕ} (lab : Fin n → Lab n) (i j : Fin n) : Prop :=
  (i = j ∧ lab i = .isolated) ∨ (i ≠ j ∧ lab i = .sec j ∧ lab j = .sec i)

namespace LabMates

variable {n : ℕ} {lab lab' : Fin n → Lab n} {i j j' : Fin n}

lemma symm (h : LabMates lab i j) : LabMates lab j i := by
  rcases h with ⟨rfl, h⟩ | ⟨hne, h1, h2⟩
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨Ne.symm hne, h2, h1⟩

lemma congr (h : LabMates lab i j) (hi : lab' i = lab i) (hj : lab' j = lab j) :
    LabMates lab' i j := by
  rcases h with ⟨rfl, h⟩ | ⟨hne, h1, h2⟩
  · exact Or.inl ⟨rfl, hi.trans h⟩
  · exact Or.inr ⟨hne, hi.trans h1, hj.trans h2⟩

lemma unique (h : LabMates lab i j) (h' : LabMates lab i j') : j = j' := by
  rcases h with ⟨rfl, h⟩ | ⟨_, h1, _⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨_, h1', _⟩
  · rfl
  · rw [h] at h1'; exact absurd h1' (by simp)
  · rw [h1] at h'; exact absurd h' (by simp)
  · rw [h1] at h1'; exact Lab.sec.inj h1'

lemma ne_closed (h : LabMates lab i j) : lab i ≠ .closed := by
  rcases h with ⟨_, h⟩ | ⟨_, h, _⟩ <;> rw [h] <;> simp

lemma ne_main (h : LabMates lab i j) : lab i ≠ .main := by
  rcases h with ⟨_, h⟩ | ⟨_, h, _⟩ <;> rw [h] <;> simp

end LabMates

/-- The labels `lab` of `n` active vertices, where label index `i` is the vertex `t - i`, describe
the path forest `F` (paper:3302-3309): the main end has the label main, the two ends of every other
path are mates, and every label that is not closed or main is an end of another path. -/
structure LabMatches {n : ℕ} (lab : Fin n → Lab n) (t : ℕ) {L : List ℕ} (F : PathForest L) :
    Prop where
  le : n ≤ t + 1
  main_end : ∃ i, lab i = .main ∧ t - i.val = F.mainEnd
  main_unique : ∀ i, lab i = .main → t - i.val = F.mainEnd
  others_ends : ∀ l ∈ F.others, ∃ (hl : l ≠ []) (i j : Fin n),
    LabMates lab i j ∧ PathEnds l hl (t - i.val) (t - j.val)
  label_ok : ∀ i, lab i = .closed ∨ lab i = .main ∨
    ∃ j, LabMates lab i j ∧ ∃ l ∈ F.others, ∃ hl : l ≠ [], PathEnds l hl (t - i.val) (t - j.val)

namespace LabMatches

variable {n : ℕ} {lab lab' : Fin n → Lab n} {t : ℕ} {L : List ℕ} {F : PathForest L}

lemma pos_inj (hm : LabMatches lab t F) {i j : Fin n} (h : t - i.val = t - j.val) : i = j := by
  have := hm.le
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

/-- The path of a label index that is not closed and not main, with its mate. -/
lemma path_of_mates (hm : LabMatches lab t F) {i j : Fin n} (hij : LabMates lab i j) :
    ∃ l ∈ F.others, ∃ hl : l ≠ [], PathEnds l hl (t - i.val) (t - j.val) := by
  rcases hm.label_ok i with h | h | ⟨j', hj', l, hl, hlne, he⟩
  · exact absurd h hij.ne_closed
  · exact absurd h hij.ne_main
  · rw [hij.unique hj'] at *
    exact ⟨l, hl, hlne, he⟩

/-- A secondary end is the mate of its other end. -/
lemma mates_of_sec (hm : LabMatches lab t F) {i q : Fin n} (h : lab i = .sec q) :
    LabMates lab i q := by
  rcases hm.label_ok i with h' | h' | ⟨j, hij, _⟩
  · rw [h] at h'; exact absurd h' (by simp)
  · rw [h] at h'; exact absurd h' (by simp)
  · rcases hij with ⟨_, h'⟩ | ⟨hne, h1, h2⟩
    · rw [h] at h'; exact absurd h' (by simp)
    · rw [h, Lab.sec.injEq] at h1
      subst h1
      exact Or.inr ⟨hne, h, h2⟩

section Join

variable {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)
include hsym

/-- Joining the main end `im` to the end `b` of another component with other end `c` (cases (b)
and (d) of Lemma 9.7): the labels `lab'` with `c` main, `im` closed, `b` closed and all other
labels unchanged describe the merged forest, which has one component fewer and is longer by the
added edge. -/
theorem joinMain (hm : LabMatches lab t F) {im b c : Fin n} (him : lab im = .main)
    (hbc : LabMates lab b c) (h1 : lab' c = .main) (h2 : lab' im = .closed)
    (h3 : b ≠ c → lab' b = .closed) (h4 : ∀ k, k ≠ im → k ≠ b → k ≠ c → lab' k = lab k) :
    ∃ F' : PathForest L, LabMatches lab' t F' ∧ F'.others.length + 1 = F.others.length ∧
      F'.len dist p = F.len dist p + dist (p (t - im.val)) (p (t - b.val)) := by
  obtain ⟨l, hl, hlne, he⟩ := hm.path_of_mates hbc
  obtain ⟨F', hFo, hFe, hFm, hFlen⟩ := F.exists_mergeMain dist hsym p hl hlne he
  have hmain : t - im.val = F.mainEnd := hm.main_unique im him
  have hnd := F.others_nodup
  -- a vertex of another path is not the main end and not an end of `l`
  have hfar : ∀ (u : Fin n) (l' : List ℕ), l' ∈ F.others → l' ≠ l → t - u.val ∈ l' →
      u ≠ im ∧ u ≠ b ∧ u ≠ c := by
    intro u l' hl' hne hu
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact F.main_others_disjoint hl' (hmain ▸ F.mainEnd_mem) hu
    · rintro rfl
      exact hne (F.others_disjoint hl' hl hu he.left_mem)
    · rintro rfl
      exact hne (F.others_disjoint hl' hl hu he.right_mem)
  have hne_im_c : im ≠ c := by
    rintro rfl
    exact F.main_others_disjoint hl (hmain ▸ F.mainEnd_mem) he.right_mem
  refine ⟨F', ⟨hm.le, ⟨c, h1, hFe.symm⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    by_cases hkc : k = c
    · rw [hkc, hFe]
    by_cases hkim : k = im
    · rw [hkim, h2] at hk; exact absurd hk (by simp)
    by_cases hkb : k = b
    · rw [hkb, h3 (hkb ▸ hkc)] at hk; exact absurd hk (by simp)
    rw [h4 k hkim hkb hkc] at hk
    exact absurd (hm.pos_inj ((hm.main_unique k hk).trans hmain.symm)) hkim
  · intro l' hl'
    rw [hFo, hnd.mem_erase_iff] at hl'
    obtain ⟨hlne', u, v, huv, he'⟩ := hm.others_ends l' hl'.2
    obtain ⟨hu1, hu2, hu3⟩ := hfar u l' hl'.2 hl'.1 he'.left_mem
    obtain ⟨hv1, hv2, hv3⟩ := hfar v l' hl'.2 hl'.1 he'.right_mem
    exact ⟨hlne', u, v, huv.congr (h4 u hu1 hu2 hu3) (h4 v hv1 hv2 hv3), he'⟩
  · intro k
    by_cases hkc : k = c
    · exact Or.inr (Or.inl (hkc ▸ h1))
    by_cases hkim : k = im
    · exact Or.inl (hkim ▸ h2)
    by_cases hkb : k = b
    · exact Or.inl (hkb ▸ h3 (hkb ▸ hkc))
    rw [h4 k hkim hkb hkc]
    rcases hm.label_ok k with h | h | ⟨j, hkj, l', hl', hlne', he'⟩
    · exact Or.inl h
    · exact absurd (hm.pos_inj ((hm.main_unique k h).trans hmain.symm)) hkim
    · have hne : l' ≠ l := by
        rintro rfl
        rcases he.eq_or_eq he' with h | h
        · exact hkb (hm.pos_inj h)
        · exact hkc (hm.pos_inj h)
      obtain ⟨hj1, hj2, hj3⟩ := hfar j l' hl' hne he'.right_mem
      refine Or.inr (Or.inr ⟨j, hkj.congr (h4 k hkim hkb hkc) (h4 j hj1 hj2 hj3), l', ?_, hlne',
        he'⟩)
      rw [hFo, hnd.mem_erase_iff]
      exact ⟨hne, hl'⟩
  · rw [hFo, List.length_erase_of_mem hl]
    have := List.length_pos_of_mem hl
    omega
  · rw [hFlen, hmain]

/-- Joining the end `b₁` of a component with other end `c₁` to the end `b₂` of a different
component with other end `c₂` (cases (a), (c) and (e) of Lemma 9.7): the labels `lab'` with `c₁`,
`c₂` mates, `b₁`, `b₂` closed and all other labels unchanged describe the merged forest, which has
one component fewer and is longer by the added edge. -/
theorem joinOthers (hm : LabMatches lab t F) {b₁ c₁ b₂ c₂ : Fin n} (hm₁ : LabMates lab b₁ c₁)
    (hm₂ : LabMates lab b₂ c₂) (hd₁ : b₂ ≠ b₁) (hd₂ : b₂ ≠ c₁) (h1 : lab' c₁ = .sec c₂)
    (h2 : lab' c₂ = .sec c₁) (h3 : b₁ ≠ c₁ → lab' b₁ = .closed) (h4 : b₂ ≠ c₂ → lab' b₂ = .closed)
    (h5 : ∀ k, k ≠ b₁ → k ≠ c₁ → k ≠ b₂ → k ≠ c₂ → lab' k = lab k) :
    ∃ F' : PathForest L, LabMatches lab' t F' ∧ F'.others.length + 1 = F.others.length ∧
      F'.len dist p = F.len dist p + dist (p (t - b₁.val)) (p (t - b₂.val)) := by
  obtain ⟨l₁, hl₁, hl₁ne, he₁⟩ := hm.path_of_mates hm₁
  obtain ⟨l₂, hl₂, hl₂ne, he₂⟩ := hm.path_of_mates hm₂
  have hne : l₁ ≠ l₂ := by
    rintro rfl
    rcases he₁.eq_or_eq he₂ with h | h
    · exact hd₁ (hm.pos_inj h)
    · exact hd₂ (hm.pos_inj h)
  obtain ⟨F', hFm, l', hl', hFo, he', hl'mem, hFlen⟩ :=
    F.exists_mergeOthers dist hsym p hl₁ hl₂ hne hl₁ne hl₂ne he₁ he₂
  have hnd := F.others_nodup
  have hfar : ∀ (u : Fin n) (l'' : List ℕ), l'' ∈ F.others → l'' ≠ l₁ → l'' ≠ l₂ →
      t - u.val ∈ l'' → u ≠ b₁ ∧ u ≠ c₁ ∧ u ≠ b₂ ∧ u ≠ c₂ := by
    intro u l'' hl'' hn1 hn2 hu
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact hn1 (F.others_disjoint hl'' hl₁ hu he₁.left_mem)
    · exact hn1 (F.others_disjoint hl'' hl₁ hu he₁.right_mem)
    · exact hn2 (F.others_disjoint hl'' hl₂ hu he₂.left_mem)
    · exact hn2 (F.others_disjoint hl'' hl₂ hu he₂.right_mem)
  have hmainfar : ∀ u : Fin n, t - u.val ∈ F.main → u ≠ b₁ ∧ u ≠ c₁ ∧ u ≠ b₂ ∧ u ≠ c₂ := by
    intro u hu
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact F.main_others_disjoint hl₁ hu he₁.left_mem
    · exact F.main_others_disjoint hl₁ hu he₁.right_mem
    · exact F.main_others_disjoint hl₂ hu he₂.left_mem
    · exact F.main_others_disjoint hl₂ hu he₂.right_mem
  have hc₁₂ : c₁ ≠ c₂ := by
    intro h
    exact hne (F.others_disjoint hl₁ hl₂ he₁.right_mem (h ▸ he₂.right_mem))
  have hmates' : LabMates lab' c₁ c₂ := Or.inr ⟨hc₁₂, h1, h2⟩
  have hFe : F'.mainEnd = F.mainEnd := by unfold PathForest.mainEnd; simp only [hFm]
  -- the touched labels are not main
  have hnm : ∀ k, lab' k = .main → k ≠ b₁ ∧ k ≠ c₁ ∧ k ≠ b₂ ∧ k ≠ c₂ := by
    intro k hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · by_cases h : k = c₁
      · rw [h, h1] at hk; exact absurd hk (by simp)
      · rw [h3 h] at hk; exact absurd hk (by simp)
    · rw [h1] at hk; exact absurd hk (by simp)
    · by_cases h : k = c₂
      · rw [h, h2] at hk; exact absurd hk (by simp)
      · rw [h4 h] at hk; exact absurd hk (by simp)
    · rw [h2] at hk; exact absurd hk (by simp)
  have hrest : ∀ l'', l'' ∈ (F.others.erase l₁).erase l₂ ↔
      l'' ∈ F.others ∧ l'' ≠ l₁ ∧ l'' ≠ l₂ := by
    intro l''
    rw [(hnd.erase l₁).mem_erase_iff, hnd.mem_erase_iff]
    tauto
  refine ⟨F', ⟨hm.le, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨im, him, hime⟩ := hm.main_end
    obtain ⟨g1, g2, g3, g4⟩ := hmainfar im (hime ▸ F.mainEnd_mem)
    exact ⟨im, (h5 im g1 g2 g3 g4).trans him, hime.trans hFe.symm⟩
  · intro k hk
    obtain ⟨g1, g2, g3, g4⟩ := hnm k hk
    rw [hFe]
    exact hm.main_unique k ((h5 k g1 g2 g3 g4).symm.trans hk)
  · intro l'' hl''
    rw [hFo, List.mem_cons] at hl''
    rcases hl'' with rfl | hl''
    · exact ⟨hl', c₁, c₂, hmates', he'⟩
    · obtain ⟨hl'', hn1, hn2⟩ := (hrest l'').mp hl''
      obtain ⟨hlne'', u, v, huv, he''⟩ := hm.others_ends l'' hl''
      obtain ⟨u1, u2, u3, u4⟩ := hfar u l'' hl'' hn1 hn2 he''.left_mem
      obtain ⟨v1, v2, v3, v4⟩ := hfar v l'' hl'' hn1 hn2 he''.right_mem
      exact ⟨hlne'', u, v, huv.congr (h5 u u1 u2 u3 u4) (h5 v v1 v2 v3 v4), he''⟩
  · intro k
    by_cases hk1 : k = c₁
    · subst hk1
      exact Or.inr (Or.inr ⟨c₂, hmates', l', by rw [hFo]; exact List.mem_cons_self .., hl', he'⟩)
    by_cases hk2 : k = c₂
    · subst hk2
      exact Or.inr (Or.inr ⟨c₁, hmates'.symm, l', by rw [hFo]; exact List.mem_cons_self .., hl',
        he'.symm⟩)
    by_cases hk3 : k = b₁
    · exact Or.inl (hk3 ▸ h3 (hk3 ▸ hk1))
    by_cases hk4 : k = b₂
    · exact Or.inl (hk4 ▸ h4 (hk4 ▸ hk2))
    rw [h5 k hk3 hk1 hk4 hk2]
    rcases hm.label_ok k with h | h | ⟨j, hkj, l'', hl'', hlne'', he''⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hn1 : l'' ≠ l₁ := by
        rintro rfl
        rcases he₁.eq_or_eq he'' with h | h
        · exact hk3 (hm.pos_inj h)
        · exact hk1 (hm.pos_inj h)
      have hn2 : l'' ≠ l₂ := by
        rintro rfl
        rcases he₂.eq_or_eq he'' with h | h
        · exact hk4 (hm.pos_inj h)
        · exact hk2 (hm.pos_inj h)
      obtain ⟨j1, j2, j3, j4⟩ := hfar j l'' hl'' hn1 hn2 he''.right_mem
      refine Or.inr (Or.inr ⟨j, hkj.congr (h5 k hk3 hk1 hk4 hk2) (h5 j j1 j2 j3 j4), l'', ?_,
        hlne'', he''⟩)
      rw [hFo]
      exact List.mem_cons_of_mem _ ((hrest l'').mpr ⟨hl'', hn1, hn2⟩)
  · rw [hFo, List.length_cons, List.length_erase_of_mem ((List.mem_erase_of_ne hne.symm).mpr hl₂),
      List.length_erase_of_mem hl₁]
    have h2pos : 2 ≤ F.others.length := by
      have := (List.perm_cons_erase hl₁).length_eq
      have h₂' : l₂ ∈ F.others.erase l₁ := (List.mem_erase_of_ne hne.symm).mpr hl₂
      have := List.length_pos_of_mem h₂'
      rw [List.length_erase_of_mem hl₁] at this
      omega
    omega
  · exact hFlen

/-- **Lemma 9.7** (`ub:lem:join`, cases (a) to (e)): if the labels describe a path forest and
`labJoin` adds the edge `{i, j}` between two label indices, the new labels describe a path forest
on the same vertices with one component fewer, whose length is larger by the length of the edge
between the vertices `t - i` and `t - j`. -/
theorem labJoin_sound (hm : LabMatches lab t F) {i j : Fin n} (h : labJoin lab i j = some lab') :
    ∃ F' : PathForest L, LabMatches lab' t F' ∧ F'.others.length + 1 = F.others.length ∧
      F'.len dist p = F.len dist p + dist (p (t - i.val)) (p (t - j.val)) := by
  unfold labJoin at h
  by_cases hij : i = j
  · rw [ite_eq_left hij] at h; exact absurd h (by simp)
  rw [ite_eq_right hij] at h
  have hji : j ≠ i := Ne.symm hij
  -- the mate `q` of a secondary end `k` is not `k`, and not a vertex with another label
  have hsec : ∀ {k q : Fin n}, lab k = .sec q → LabMates lab k q ∧ k ≠ q := fun {k q} hk => by
    have hkq := hm.mates_of_sec hk
    refine ⟨hkq, ?_⟩
    rcases hkq with ⟨_, h'⟩ | ⟨hne, _⟩
    · rw [hk] at h'; exact absurd h' (by simp)
    · exact hne
  have hother : ∀ {k k' q : Fin n}, lab k = .sec q → k' ≠ k → lab k' ≠ .sec k → k' ≠ q :=
    fun {k k' q} hk hk' hl => by
    rintro rfl
    rcases (hsec hk).1 with ⟨h1, _⟩ | ⟨_, _, h2⟩
    · exact hk' h1.symm
    · exact hl h2
  cases hi : lab i <;> cases hj : lab j <;> simp only [hi, hj, Option.some.injEq,
    reduceCtorEq] at h
  · -- (a) two isolated vertices
    exact joinOthers dist hsym p (lab' := lab') hm (b₁ := i) (c₁ := i) (b₂ := j) (c₂ := j)
      (Or.inl ⟨rfl, hi⟩) (Or.inl ⟨rfl, hj⟩) hji hji (by rw [← h]; simp [hij]) (by rw [← h]; simp)
      (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun k hk1 _ hk3 _ => by rw [← h]; simp [hk1, hk3])
  · -- (b) isolated and main
    obtain ⟨F', h1, h2, h3⟩ := joinMain dist hsym p (lab' := lab') hm (im := j) (b := i) (c := i)
      hj (Or.inl ⟨rfl, hi⟩) (by rw [← h]; simp [hij]) (by rw [← h]; simp)
      (fun h => absurd rfl h) (fun k hk1 hk2 _ => by rw [← h]; simp [hk1, hk2])
    exact ⟨F', h1, h2, by rw [h3, hsym]⟩
  · -- (c) isolated and an end of a secondary path
    rename_i q
    obtain ⟨hjq, hjq'⟩ := hsec hj
    have hiq : i ≠ q := hother hj hij (by rw [hi]; simp)
    exact joinOthers dist hsym p (lab' := lab') hm (b₁ := i) (c₁ := i) (b₂ := j) (c₂ := q)
      (Or.inl ⟨rfl, hi⟩) hjq hji hji (by rw [← h]; simp [hiq]) (by rw [← h]; simp)
      (fun h => absurd rfl h) (fun _ => by rw [← h]; simp [hjq', hji])
      (fun k hk1 _ hk3 hk4 => by rw [← h]; simp [hk1, hk3, hk4])
  · -- (b) main and isolated
    exact joinMain dist hsym p (lab' := lab') hm (im := i) (b := j) (c := j) hi
      (Or.inl ⟨rfl, hj⟩) (by rw [← h]; simp [hji]) (by rw [← h]; simp)
      (fun h => absurd rfl h) (fun k hk1 hk2 _ => by rw [← h]; simp [hk1, hk2])
  · -- (d) main and an end of a secondary path
    rename_i q
    obtain ⟨hjq, hjq'⟩ := hsec hj
    have hiq : i ≠ q := hother hj hij (by rw [hi]; simp)
    exact joinMain dist hsym p (lab' := lab') hm (im := i) (b := j) (c := q) hi hjq
      (by rw [← h]; simp) (by rw [← h]; simp [hij, hiq])
      (fun _ => by rw [← h]; simp [hjq'])
      (fun k hk1 hk2 hk3 => by rw [← h]; simp [hk1, hk2, hk3])
  · -- (c) an end of a secondary path and isolated
    rename_i q
    obtain ⟨hiq, hiq'⟩ := hsec hi
    have hjq : j ≠ q := hother hi hji (by rw [hj]; simp)
    exact joinOthers dist hsym p (lab' := lab') hm (b₁ := i) (c₁ := q) (b₂ := j) (c₂ := j) hiq
      (Or.inl ⟨rfl, hj⟩) hji hjq (by rw [← h]; simp) (by rw [← h]; simp [hjq])
      (fun _ => by rw [← h]; simp [hiq', hij]) (fun h => absurd rfl h)
      (fun k hk1 hk2 hk3 _ => by rw [← h]; simp [hk1, hk2, hk3])
  · -- (d) an end of a secondary path and main
    rename_i q
    obtain ⟨hiq, hiq'⟩ := hsec hi
    have hjq : j ≠ q := hother hi hji (by rw [hj]; simp)
    obtain ⟨F', h1, h2, h3⟩ := joinMain dist hsym p (lab' := lab') hm (im := j) (b := i) (c := q)
      hj hiq (by rw [← h]; simp) (by rw [← h]; simp [hji, hjq])
      (fun _ => by rw [← h]; simp [hiq'])
      (fun k hk1 hk2 hk3 => by rw [← h]; simp [hk1, hk2, hk3])
    exact ⟨F', h1, h2, by rw [h3, hsym]⟩
  · -- (e) ends of two secondary paths
    rename_i q q'
    split_ifs at h with hqj
    simp only [Option.some.injEq] at h
    obtain ⟨hiq, hiq'⟩ := hsec hi
    obtain ⟨hjq, hjq'⟩ := hsec hj
    have hqq : q ≠ q' := by
      intro e
      have h1 := (hsec hi).1
      rcases h1 with ⟨_, h'⟩ | ⟨_, _, h1⟩
      · rw [hi] at h'; exact absurd h' (by simp)
      rcases hjq with ⟨_, h'⟩ | ⟨_, _, h2⟩
      · rw [hj] at h'; exact absurd h' (by simp)
      rw [← e, h1, Lab.sec.injEq] at h2
      exact hij h2
    have hiq'' : i ≠ q' := hother hj hij (by rw [hi]; simp [hqj])
    exact joinOthers dist hsym p (lab' := lab') hm (b₁ := i) (c₁ := q) (b₂ := j) (c₂ := q') hiq
      hjq hji (Ne.symm hqj) (by rw [← h]; simp [hqq]) (by rw [← h]; simp)
      (fun _ => by rw [← h]; simp [hiq', hiq'', hij])
      (fun _ => by rw [← h]; simp [hjq', Ne.symm hqj])
      (fun k hk1 hk2 hk3 hk4 => by rw [← h]; simp [hk1, hk2, hk3, hk4])

end Join

end LabMatches

/-! ## The arrival step -/

section Arrival

variable {w : ℕ} {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)

namespace WP_U2

lemma mates_present {lab : Fin w → Lab w} {u v : Fin w} (h : LabMates lab u v) :
    LabMates (present lab) u.succ v.succ := by
  rcases h with ⟨rfl, h⟩ | ⟨hne, h1, h2⟩
  · exact Or.inl ⟨rfl, by simp [present, h, liftLab]⟩
  · exact Or.inr ⟨fun e => hne (Fin.succ_injective _ e), by simp [present, h1, liftLab],
      by simp [present, h2, liftLab]⟩

end WP_U2

open WP_U2

/-- The new point arrives as an isolated vertex (paper:3338-3341): the present labels describe the
forest with the new singleton path `[t + 1]`. -/
theorem present_sound {lab : Fin w → Lab w} {t : ℕ} {L : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) (hnew : t + 1 ∉ L) :
    ∃ F' : PathForest (L ++ [t + 1]), LabMatches (present lab) (t + 1) F' ∧
      F'.others.length = F.others.length + 1 ∧ F'.len dist p = F.len dist p := by
  have hperm : (F.main ++ (F.others ++ [[t + 1]]).flatten).Perm (L ++ [t + 1]) := by
    rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc]
    exact F.cover.append_right _
  have hnd : (F.main ++ (F.others ++ [[t + 1]]).flatten).Nodup := by
    rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc, List.nodup_append]
    refine ⟨F.nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hab hb
    exact hnew (F.cover.subset ha)
  refine ⟨{ main := F.main
            others := F.others ++ [[t + 1]]
            main_ne := F.main_ne
            main_head := F.main_head
            others_ne := fun l hl => by
              rcases List.mem_append.mp hl with hl | hl
              · exact F.others_ne l hl
              · rw [List.mem_singleton] at hl; subst hl; simp
            nodup := hnd
            cover := hperm }, ⟨by have := hm.le; omega, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · obtain ⟨im, him, hime⟩ := hm.main_end
    refine ⟨im.succ, by simp [present, him, liftLab], ?_⟩
    change t + 1 - (im.val + 1) = F.mainEnd
    rw [Nat.add_sub_add_right, hime]
  · intro k hk
    cases k using Fin.cases with
    | zero => simp [present] at hk
    | succ k =>
      have : lab k = .main := by
        simp only [present, Fin.cases_succ] at hk
        cases h : lab k <;> simp_all [liftLab]
      rw [Fin.val_succ, Nat.add_sub_add_right]
      exact hm.main_unique k this
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨hlne, u, v, huv, he⟩ := hm.others_ends l hl
      refine ⟨hlne, u.succ, v.succ, mates_present huv, ?_⟩
      simpa only [Fin.val_succ, Nat.add_sub_add_right] using he
    · rw [List.mem_singleton] at hl
      subst hl
      exact ⟨by simp, 0, 0, Or.inl ⟨rfl, by simp [present]⟩, Or.inl ⟨by simp, by simp⟩⟩
  · intro k
    cases k using Fin.cases with
    | zero =>
      exact Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, by simp [present]⟩, [t + 1], by simp, by simp,
        Or.inl ⟨by simp, by simp⟩⟩)
    | succ k =>
      rcases hm.label_ok k with h | h | ⟨j, hkj, l, hl, hlne, he⟩
      · exact Or.inl (by simp [present, h, liftLab])
      · exact Or.inr (Or.inl (by simp [present, h, liftLab]))
      · refine Or.inr (Or.inr ⟨j.succ, mates_present hkj, l, List.mem_append_left _ hl, hlne, ?_⟩)
        simpa only [Fin.val_succ, Nat.add_sub_add_right] using he
  · simp [PathForest.len, BHHBounds.Upper.pathLen]

namespace WP_U2

lemma lowerLab_eq {x : Lab (w + 1)} {y : Lab w} (h : lowerLab x = some y) :
    (x = .closed ∧ y = .closed) ∨ (x = .isolated ∧ y = .isolated) ∨ (x = .main ∧ y = .main) ∨
      ∃ q : Fin w, x = .sec q.castSucc ∧ y = .sec q := by
  cases x with
  | closed => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | isolated => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | main => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | sec r =>
    simp only [lowerLab] at h
    split_ifs at h with hr
    · exact Or.inr (Or.inr (Or.inr ⟨⟨r.val, hr⟩, rfl, (Option.some.inj h).symm⟩))

lemma lowerLab_sec (q : Fin w) : lowerLab (Lab.sec q.castSucc) = some (Lab.sec q) := by
  simp [lowerLab]

lemma mates_lower {lab : Fin (w + 1) → Lab (w + 1)} {lab' : Fin w → Lab w}
    (key : ∀ i : Fin w, lowerLab (lab i.castSucc) = some (lab' i)) {u v : Fin w}
    (h : LabMates lab u.castSucc v.castSucc) : LabMates lab' u v := by
  rcases h with ⟨huv, h⟩ | ⟨hne, h1, h2⟩
  · have := key u
    rw [h] at this
    exact Or.inl ⟨Fin.castSucc_injective _ huv, (Option.some.inj this).symm⟩
  · have k1 := key u
    have k2 := key v
    rw [h1, lowerLab_sec] at k1
    rw [h2, lowerLab_sec] at k2
    exact Or.inr ⟨fun e => hne (congrArg _ e), (Option.some.inj k1).symm,
      (Option.some.inj k2).symm⟩

end WP_U2

open WP_U2

/-- The oldest present vertex leaves the window (paper:3342-3348): if `shiftOut` accepts the
present labels, the new window labels describe the same forest. -/
theorem shiftOut_sound {lab : Fin (w + 1) → Lab (w + 1)} {t : ℕ} {L : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) {lab' : Fin w → Lab w} (h : shiftOut lab = some lab') :
    LabMatches lab' t F := by
  unfold shiftOut at h
  split_ifs at h with hc
  have key : ∀ i : Fin w, lowerLab (lab i.castSucc) = some (lab' i) := by
    intro i
    rw [← Option.some.inj h]
    exact (Option.some_get _).symm
  have hlast : ∀ u : Fin (w + 1), lab u ≠ .closed → u ≠ Fin.last w := by
    rintro u hu rfl
    exact hu hc.1
  refine ⟨by have := hm.le; omega, ?_, ?_, ?_, ?_⟩
  · obtain ⟨im, him, hime⟩ := hm.main_end
    have hne := hlast im (by rw [him]; simp)
    refine ⟨im.castPred hne, ?_, ?_⟩
    · have := key (im.castPred hne)
      rw [Fin.castSucc_castPred, him] at this
      exact (Option.some.inj this).symm
    · rw [Fin.coe_castPred]; exact hime
  · intro i hi
    have := key i
    rcases lowerLab_eq this with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨q, _, h2⟩
    · rw [hi] at h2; exact absurd h2 (by simp)
    · rw [hi] at h2; exact absurd h2 (by simp)
    · exact hm.main_unique _ h1
    · rw [hi] at h2; exact absurd h2 (by simp)
  · intro l hl
    obtain ⟨hlne, u, v, huv, he⟩ := hm.others_ends l hl
    have hu := hlast u huv.ne_closed
    have hv := hlast v huv.symm.ne_closed
    refine ⟨hlne, u.castPred hu, v.castPred hv, mates_lower key ?_, ?_⟩
    · rw [Fin.castSucc_castPred, Fin.castSucc_castPred]; exact huv
    · rw [Fin.coe_castPred, Fin.coe_castPred]; exact he
  · intro i
    rcases hm.label_ok i.castSucc with h' | h' | ⟨j, hij, l, hl, hlne, he⟩
    · have := key i
      rw [h'] at this
      exact Or.inl (Option.some.inj this).symm
    · have := key i
      rw [h'] at this
      exact Or.inr (Or.inl (Option.some.inj this).symm)
    · have hj := hlast j hij.symm.ne_closed
      refine Or.inr (Or.inr ⟨j.castPred hj, mates_lower key ?_, l, hl, hlne, ?_⟩)
      · rw [Fin.castSucc_castPred]; exact hij
      · rw [Fin.coe_castPred]; exact he

include hsym in
/-- The edges of a choice added one after the other (`List.foldlM` of `labJoin`): the labels
describe the forest with these edges, which is longer by their lengths. -/
theorem foldlM_labJoin_sound {t : ℕ} {L : List ℕ} :
    ∀ (c : List (Edge w)) {lab lab' : Fin (w + 1) → Lab (w + 1)} {F : PathForest L},
      LabMatches lab t F → c.foldlM (fun l e => labJoin l e.1.1 e.1.2) lab = some lab' →
      ∃ F' : PathForest L, LabMatches lab' t F' ∧
        F'.len dist p = F.len dist p +
          (c.map fun e => dist (p (t - e.1.1.val)) (p (t - e.1.2.val))).sum
  | [], lab, lab', F, hm, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨F, hm, by simp⟩
  | e :: c, lab, lab', F, hm, h => by
    simp only [List.foldlM_cons] at h
    cases h1 : labJoin lab e.1.1 e.1.2 with
    | none => simp [h1] at h
    | some lab₁ =>
      rw [h1] at h
      obtain ⟨F₁, hm₁, _, hlen₁⟩ := LabMatches.labJoin_sound dist hsym p hm h1
      obtain ⟨F₂, hm₂, hlen₂⟩ := foldlM_labJoin_sound c hm₁ h
      refine ⟨F₂, hm₂, ?_⟩
      rw [hlen₂, hlen₁, List.map_cons, List.sum_cons]
      ring

include hsym in
/-- **The arrival step** (paper:3338-3348, Definition 9.10): if the window labels describe a path
forest on `L` at time `t` and `applyChoice` accepts the choice `c` at the arrival of the vertex
`t + 1`, the new window labels describe a path forest on `L ++ [t + 1]` at time `t + 1`, longer
by the edges of `c`; the edge `{i, j}` of present vertices joins the vertices `t + 1 - i` and
`t + 1 - j`. -/
theorem applyChoice_sound {lab : Fin w → Lab w} {t : ℕ} {L : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) (hnew : t + 1 ∉ L) {c : List (Edge w)} {lab' : Fin w → Lab w}
    (h : applyChoice lab c = some lab') :
    ∃ F' : PathForest (L ++ [t + 1]), LabMatches lab' (t + 1) F' ∧
      F'.len dist p = F.len dist p +
        (c.map fun e => dist (p (t + 1 - e.1.1.val)) (p (t + 1 - e.1.2.val))).sum := by
  unfold applyChoice at h
  cases h1 : c.foldlM (fun l e => labJoin l e.1.1 e.1.2) (present lab) with
  | none => simp [h1] at h
  | some lab₁ =>
    rw [h1] at h
    obtain ⟨F₀, hm₀, _, hlen₀⟩ := present_sound dist p hm hnew
    obtain ⟨F₁, hm₁, hlen₁⟩ := foldlM_labJoin_sound dist hsym p c hm₀ h1
    exact ⟨F₁, shiftOut_sound hm₁ h, by rw [hlen₁, hlen₀]⟩

/-- The spur of an isolated window vertex `i` (Section 9.6, paper:3570-3582): the vertex leaves
the forest and gets the label closed; the other labels describe the forest on the remaining
vertices, which has the same length and one component fewer. -/
theorem spur_sound {lab : Fin w → Lab w} {t : ℕ} {L : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) {i : Fin w} (hi : lab i = .isolated) :
    ∃ F' : PathForest (L.erase (t - i.val)),
      LabMatches (Function.update lab i .closed) t F' ∧ F'.len dist p = F.len dist p ∧
        F'.others.length + 1 = F.others.length := by
  obtain ⟨l, hl, hlne, he⟩ := hm.path_of_mates (Or.inl ⟨rfl, hi⟩)
  have hleq := F.eq_singleton hl hlne he
  subst hleq
  set v := t - i.val
  set R := (F.others.erase [v]).flatten
  have hpo : F.others.Perm ([v] :: F.others.erase [v]) := List.perm_cons_erase hl
  have h1 : (F.main ++ F.others.flatten).Perm (v :: (F.main ++ R)) := by
    refine (List.Perm.append_left _ ?_).trans List.perm_middle
    have := perm_flatten hpo
    rwa [List.flatten_cons, List.singleton_append] at this
  have hperm : (F.main ++ R).Perm (L.erase v) := by
    have := (F.cover.symm.trans h1).erase v
    rw [List.erase_cons_head] at this
    exact this.symm
  have hnd : (F.main ++ R).Nodup := (List.nodup_cons.mp (h1.nodup_iff.mp F.nodup)).2
  have hnd' := F.others_nodup
  refine ⟨{ main := F.main
            others := F.others.erase [v]
            main_ne := F.main_ne
            main_head := F.main_head
            others_ne := fun l₀ h₀ => F.others_ne l₀ (List.mem_of_mem_erase h₀)
            nodup := hnd
            cover := hperm }, ⟨hm.le, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨im, him, hime⟩ := hm.main_end
    have hne : im ≠ i := by rintro rfl; rw [hi] at him; exact absurd him (by simp)
    exact ⟨im, by rw [Function.update_of_ne hne]; exact him, hime⟩
  · intro k hk
    have hne : k ≠ i := by rintro rfl; simp at hk
    rw [Function.update_of_ne hne] at hk
    exact hm.main_unique k hk
  · intro l' hl'
    rw [hnd'.mem_erase_iff] at hl'
    obtain ⟨hlne', u, u', huu, he'⟩ := hm.others_ends l' hl'.2
    have hfar : ∀ x : Fin w, t - x.val ∈ l' → x ≠ i := by
      rintro x hx rfl
      exact hl'.1 (F.others_disjoint hl'.2 hl hx (List.mem_singleton_self _))
    refine ⟨hlne', u, u', huu.congr ?_ ?_, he'⟩
    · rw [Function.update_of_ne (hfar u he'.left_mem)]
    · rw [Function.update_of_ne (hfar u' he'.right_mem)]
  · intro k
    by_cases hk : k = i
    · subst hk; exact Or.inl (by simp)
    rw [Function.update_of_ne hk]
    rcases hm.label_ok k with h | h | ⟨j, hkj, l', hl', hlne', he'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hne : l' ≠ [v] := by
        rintro rfl
        have := he'.left_mem
        rw [List.mem_singleton] at this
        exact hk (hm.pos_inj this)
      have hj : j ≠ i := by
        rintro rfl
        exact hne (F.others_disjoint hl' hl he'.right_mem (List.mem_singleton_self _))
      refine Or.inr (Or.inr ⟨j, hkj.congr (Function.update_of_ne hk _ _)
        (Function.update_of_ne hj _ _), l', ?_, hlne', he'⟩)
      rw [hnd'.mem_erase_iff]
      exact ⟨hne, hl'⟩
  · change BHHBounds.Upper.pathLen dist F.main p +
        ((F.others.erase [v]).map fun l => BHHBounds.Upper.pathLen dist l p).sum =
      BHHBounds.Upper.pathLen dist F.main p +
        (F.others.map fun l => BHHBounds.Upper.pathLen dist l p).sum
    rw [perm_map_sum _ hpo, List.map_cons, List.sum_cons]
    simp [BHHBounds.Upper.pathLen]
  · change (F.others.erase [v]).length + 1 = F.others.length
    rw [List.length_erase_of_mem hl]
    have := List.length_pos_of_mem hl
    omega

end Arrival

/-! ## Runs of the late family -/

section Run

variable {w : ℕ} {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)

/-- The same forest seen as a forest on a permutation of its vertex list. -/
def PathForest.ofPerm {L L' : List ℕ} (F : PathForest L) (h : L.Perm L') : PathForest L' :=
  { F with cover := F.cover.trans h }

lemma LabMatches.ofPerm {n t : ℕ} {lab : Fin n → Lab n} {L L' : List ℕ} {F : PathForest L}
    (hm : LabMatches lab t F) (h : L.Perm L') : LabMatches lab t (F.ofPerm h) :=
  ⟨hm.le, hm.main_end, hm.main_unique, hm.others_ends, hm.label_ok⟩

/-- The start of the late family (paper:3352): the frontier state `(I, ..., I, M)`. -/
def startLab (w : ℕ) : Fin w → Lab w := fun i => if i.val + 1 = w then .main else .isolated

namespace WP_U2

lemma flatten_map_singleton (f : ℕ → ℕ) :
    ∀ l : List ℕ, (l.map fun k => [f k]).flatten = l.map f
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton f l]

end WP_U2

open WP_U2

/-- The configuration of the late family at the time `n₀ = w` (that is `t = w - 1`), without
edges: the labels `(I, ..., I, M)` describe the forest of the `w` singletons with the main path
`[0]` (paper:3352). -/
theorem start_matches (hw : 1 ≤ w) :
    ∃ F : PathForest (List.range w), LabMatches (startLab w) (w - 1) F ∧ F.len dist p = 0 := by
  have hcov : ([0] ++ ((List.range (w - 1)).map fun k => [k + 1]).flatten) = List.range w := by
    rw [flatten_map_singleton (· + 1)]
    have : w = w - 1 + 1 := by omega
    conv_rhs => rw [this, List.range_succ_eq_map]
    rfl
  refine ⟨{ main := [0]
            others := (List.range (w - 1)).map fun k => [k + 1]
            main_ne := by simp
            main_head := rfl
            others_ne := fun l hl => by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
              simp
            nodup := by rw [hcov]; exact List.nodup_range
            cover := by rw [hcov] }, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨w - 1, by omega⟩, by simp [startLab]; omega, ?_⟩
    simp [PathForest.mainEnd]
  · intro k hk
    have : k.val + 1 = w := by
      by_contra h
      simp [startLab, h] at hk
    simp [PathForest.mainEnd]
    omega
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hk
    refine ⟨by simp, ⟨w - 2 - k, by omega⟩, ⟨w - 2 - k, by omega⟩,
      Or.inl ⟨rfl, by simp [startLab]; omega⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
    · simp only [List.head_cons, List.getLast_singleton]
      omega
  · intro k
    by_cases hk : k.val + 1 = w
    · exact Or.inr (Or.inl (by simp [startLab, hk]))
    · refine Or.inr (Or.inr ⟨k, Or.inl ⟨rfl, by simp [startLab, hk]⟩, [w - 1 - k.val], ?_, by simp,
        Or.inl ⟨rfl, rfl⟩⟩)
      refine List.mem_map.mpr ⟨w - 2 - k.val, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      omega
  · change BHHBounds.Upper.pathLen dist [0] p +
        (((List.range (w - 1)).map fun k => [k + 1]).map fun l =>
          BHHBounds.Upper.pathLen dist l p).sum = 0
    rw [show BHHBounds.Upper.pathLen dist [0] p = 0 from rfl, zero_add, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rfl

include hsym in
/-- **A run of the late family** (paper:3352, Definitions 9.9 and 9.10): if `labs 0` is the start
`(I, ..., I, M)` at the time `n₀ = w` and the step `m` applies the choice `chs m` at the arrival
of the vertex `w + m`, then after `M` arrivals the labels describe a path forest on the vertices
`0, ..., w + M - 1` at the time `w - 1 + M`, whose length is the sum of the lengths of all added
edges; an edge `{i, j}` of present vertices at step `m` joins the vertices `w + m - i` and
`w + m - j`. -/
theorem run_sound (hw : 1 ≤ w) (labs : ℕ → Fin w → Lab w) (chs : ℕ → List (Edge w))
    (h0 : labs 0 = startLab w) :
    ∀ M : ℕ, (∀ m < M, applyChoice (labs m) (chs m) = some (labs (m + 1))) →
      ∃ F : PathForest (List.range (w + M)), LabMatches (labs M) (w - 1 + M) F ∧
        F.len dist p = ∑ m ∈ Finset.range M,
          ((chs m).map fun e => dist (p (w + m - e.1.1.val)) (p (w + m - e.1.2.val))).sum
  | 0, _ => by
    obtain ⟨F, hm, hlen⟩ := start_matches dist p hw
    exact ⟨F, by rw [h0]; simpa using hm, by simpa using hlen⟩
  | M + 1, hstep => by
    obtain ⟨F, hm, hlen⟩ := run_sound hw labs chs h0 M fun m hm => hstep m (by omega)
    have ht : w - 1 + M + 1 = w + M := by omega
    have hnew : w - 1 + M + 1 ∉ List.range (w + M) := by rw [ht]; simp
    obtain ⟨F', hm', hlen'⟩ := applyChoice_sound dist hsym p hm hnew (hstep M (by omega))
    have hperm : (List.range (w + M) ++ [w - 1 + M + 1]).Perm (List.range (w + (M + 1))) := by
      rw [ht, ← List.range_succ]
      exact List.Perm.refl _
    refine ⟨F'.ofPerm hperm, ?_, ?_⟩
    · have : w - 1 + (M + 1) = w - 1 + M + 1 := by omega
      rw [this]
      exact hm'.ofPerm hperm
    · change F'.len dist p = _
      rw [hlen', hlen, Finset.sum_range_succ, ht]

include hsym in
/-- A walk in a sound frontier automaton from its start (Definition 9.9, assumption (A4)): after
`M` steps the labels of the frontier state describe a path forest on the vertices
`0, ..., w + M - 1`, whose length is the sum of the lengths of the edges of the choices. -/
theorem FrontierAutomaton.Sound.run {A : FrontierAutomaton w} {d : ℕ} (hA : A.Sound d)
    (hw : 1 ≤ w) (f : ℕ → A.F) (ch : ℕ → List (Edge w)) (h0 : f 0 = A.start) (M : ℕ)
    (hstep : ∀ m < M, (ch m, f (m + 1)) ∈ A.trans (f m)) :
    ∃ F : PathForest (List.range (w + M)), LabMatches (A.label (f M)) (w - 1 + M) F ∧
      F.len dist p = ∑ m ∈ Finset.range M,
        ((ch m).map fun e => dist (p (w + m - e.1.1.val)) (p (w + m - e.1.2.val))).sum :=
  run_sound dist hsym p hw (fun m => A.label (f m)) ch (by rw [h0]; exact hA.2.2) M
    fun m hm => hA.1 (f m) _ (hstep m hm)

end Run

end TSPConstant
