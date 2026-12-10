/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Completion
import TSPCheck.Upper.Aut

/-!
# Frontier automata of window 4 and 5

The late-decision automata of Section 9.5 of the paper for the windows `w = 4` and `w = 5`, with
the spur of the designated vertex `d = 2` of Section 9.6, as `FrontierAutomaton` with `F := Fin N`
(BLUEPRINT.md Sections 4.3 and 7.2, owned by WP-U2).

* `lateAut4`: 41 live frontier states and 113 allowed choices; 11 states allow a spur.
* `lateAut5`: 159 live frontier states and 587 allowed choices; 41 states allow a spur
  (paper:3359, :3586-3587; Supplement, Section S4.3).
* `lateAut4_sound`, `lateAut5_sound`: `FrontierAutomaton.Sound` for `d = 2`, that is, assumptions
  (A4) and (A4') of Section 10 for these tables (Definition 9.9 `ub:def:rule`, the label update of
  Lemma 9.7 `ub:lem:join`, the start `(I, ..., I, M)` of the late family, paper:3352), proved by
  `decide` with the instance `instDecSound` of `Upper/Statements`.
* `lateAut4_late`, `lateAut5_late`: every edge of every choice contains the present vertex `w`
  (the late family, paper:3352) and every choice has at most two edges.
* `FrontierAutomaton.noSpur`: the same tables without spurs, for the rules without spurs of
  Theorem 9.1(a); `Sound` holds for every designated index.
* `lateAut4_tables`, `lateAut5_tables`: an index table of `TSPCheck.Upper.AutTables` that lists the
  same choices and spur targets gives the field `aut_eq` of `TSPConstant.Represents`;
  `WP_U2.autTablesOf` builds such index tables from a table of choices (`autTablesOf_choices`,
  `autTablesOf_spur`), and `lateAut4_tables_of_eq`, `lateAut5_tables_of_eq` give `aut_eq` for
  them. Checking an equation `T.choices f = lateTable5.getD f []` for all `f` by `decide` on
  literal arrays took 134 s and 18.9 GB (lean_work/wp/WP-U2.md), so the route through
  `autTablesOf` is the one to use for `w = 5`.

The tables (lines between the markers `generated` below) were written by
`lean_work/wp/WP-U2_files/gen_tables.py` from the paper's program
`PROJECT/upper/spur/ub_automaton.py` (`build('late', w, spos=2)`), which computes the live states
by a reachability search and a greatest fixed point (paper:3355-3359); the states keep the order
of that program. `Sound` checks every listed transition against `applyChoice`, independently of how
the tables were found. `set_option maxRecDepth 100000` stands before the automata
(verify_lean.md D1).
-/

namespace TSPConstant

namespace WP_U2

open TSPCheck.Upper

/-- The window labels given by a list: entry `i` is the label of window index `i` (window position
`i + 1`); missing entries are closed. -/
def labOfList {w : ℕ} (l : List (Lab w)) : Fin w → Lab w := fun i => l.getD i.val .closed

/-- The edge `{i, j}` of present vertices with `i < j ≤ w`, or `none`. -/
def edgeOfPair (w i j : ℕ) : Option (Edge w) :=
  if h : i < j ∧ j < w + 1 then some ⟨(⟨i, h.1.trans h.2⟩, ⟨j, h.2⟩), Fin.mk_lt_mk.mpr h.1⟩
  else none

/-- A choice given by a list of pairs of present vertices. -/
def choiceOfPairs (w : ℕ) (l : List (ℕ × ℕ)) : List (Edge w) :=
  l.filterMap fun p => edgeOfPair w p.1 p.2

/-- The allowed choices of frontier state `f` read from a table of pairs `(edges, next state)`. -/
def transOfTable (w N : ℕ) (table : List (List (List (ℕ × ℕ) × ℕ))) (f : Fin N) :
    List (List (Edge w) × Fin N) :=
  (table.getD f.val []).filterMap fun p =>
    if h : p.2 < N then some (choiceOfPairs w p.1, ⟨p.2, h⟩) else none

/-- The spur target of frontier state `f` read from a table, where an entry `≥ N` means none (as in
`TSPCheck.Upper.AutTables.spur`). -/
def spurOfTable (N : ℕ) (spur : List ℕ) (f : Fin N) : Option (Fin N) :=
  if h : spur.getD f.val N < N then some ⟨spur.getD f.val N, h⟩ else none

/-- The frontier automaton with states `Fin N` given by tables of labels, choices and spur
targets. -/
def autOfTables (w N : ℕ) (labels : List (List (Lab w)))
    (table : List (List (List (ℕ × ℕ) × ℕ))) (spur : List ℕ) (start : Fin N)
    (hne : ∀ f, transOfTable w N table f ≠ []) : FrontierAutomaton w where
  F := Fin N
  label f := labOfList (labels.getD f.val [])
  start := start
  trans := transOfTable w N table
  trans_ne := hne
  spurTo := spurOfTable N spur

/-- An index table of the checker that lists the choices and spur targets of an automaton built
by `autOfTables` gives the field `aut_eq` of `TSPConstant.Represents`. -/
theorem autOfTables_aut_eq {w N : ℕ} {labels : List (List (Lab w))}
    {table : List (List (List (ℕ × ℕ) × ℕ))} {spur : List ℕ} {start : Fin N}
    {hne : ∀ f, transOfTable w N table f ≠ []} (T : TSPCheck.Upper.AutTables) (hN : T.nF = N)
    (hch : ∀ f : Fin N, (transOfTable w N table f).map
      (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), p.2.val)) = T.choices f.val)
    (hsp : ∀ f : Fin N, (spurOfTable N spur f).map Fin.val = T.spur f.val) :
    ∃ e : (autOfTables w N labels table spur start hne).F ≃ Fin T.nF,
      (∀ f, ((autOfTables w N labels table spur start hne).trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, ((autOfTables w N labels table spur start hne).spurTo f).map (fun f' => (e f').val) =
        T.spur (e f).val := by
  subst hN
  exact ⟨Equiv.refl _, fun f => hch f, fun f => hsp f⟩

/-- The prefix sums `0, a₀, a₀ + a₁, ...` of a list (`l.length + 1` entries). -/
def prefixSums (l : List ℕ) : List ℕ := (List.range (l.length + 1)).map fun k => (l.take k).sum

lemma prefixSums_getElem? (l : List ℕ) {k : ℕ} (hk : k ≤ l.length) :
    (prefixSums l)[k]? = some (l.take k).sum := by
  simp [prefixSums, List.getElem?_range (Nat.lt_succ_of_le hk)]

lemma sum_take_succ_of_getElem? {l : List ℕ} {k a : ℕ} (h : l[k]? = some a) :
    (l.take (k + 1)).sum = (l.take k).sum + a := by
  rw [List.take_add_one, h, List.sum_append]
  simp

/-- The index tables of `TSPCheck.Upper.AutTables` for a table of choices: the choices of all
states one after the other, the edges of all choices one after the other, and the pointers into
them as prefix sums of the numbers of choices and of edges. -/
def autTablesOf (w nF : ℕ) (table : List (List (List (ℕ × ℕ) × ℕ))) (spur : List ℕ) :
    AutTables where
  w := w
  nF := nF
  chPtr := (prefixSums (table.map List.length)).toArray
  edgePtr := (prefixSums (table.flatten.map fun c => c.1.length)).toArray
  edgeI := ((table.flatten.map Prod.fst).flatten.map Prod.fst).toArray
  edgeJ := ((table.flatten.map Prod.fst).flatten.map Prod.snd).toArray
  chNext := (table.flatten.map Prod.snd).toArray
  spurTo := spur.toArray

/-- The entry `j` of the list `f` of `L` sits in the flattened list after the entries of the lists
before `f`. -/
lemma getElem?_flatten_sum {β : Type*} :
    ∀ (L : List (List β)) {f j : ℕ}, f < L.length → j < (L.getD f []).length →
      L.flatten[((L.map List.length).take f).sum + j]? = (L.getD f [])[j]?
  | [], _, _, hf, _ => absurd hf (by simp)
  | a :: L, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj ⊢
    simp only [List.flatten_cons, List.take_zero, List.sum_nil, zero_add]
    exact List.getElem?_append_left hj
  | a :: L, f + 1, j, hf, hj => by
    simp only [List.getD_cons_succ] at hj ⊢
    simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons]
    rw [List.getElem?_append_right (by omega)]
    rw [← getElem?_flatten_sum L (f := f) (j := j) (by simpa using hf) hj]
    congr 1
    omega

lemma toArray_getD {β : Type*} (l : List β) (i : ℕ) (d : β) : l.toArray.getD i d = l.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- The choices read back from `autTablesOf` are the rows of the table. -/
theorem autTablesOf_choices (w nF : ℕ) (table : List (List (List (ℕ × ℕ) × ℕ)))
    (spur : List ℕ) {f : ℕ} (hf : f < table.length) :
    (autTablesOf w nF table spur).choices f = table.getD f [] := by
  set row := table.getD f []
  set X := table.flatten
  set lens := table.map List.length
  set lo := (lens.take f).sum
  have hlens : lens[f]? = some row.length := by
    simp [lens, row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  have hlo : (autTablesOf w nF table spur).chPtr.getD f 0 = lo := by
    change (prefixSums lens).toArray.getD f 0 = lo
    rw [toArray_getD, List.getD_eq_getElem?_getD,
      prefixSums_getElem? lens (by simp [lens]; omega)]
    rfl
  have hhi : (autTablesOf w nF table spur).chPtr.getD (f + 1) 0 = lo + row.length := by
    change (prefixSums lens).toArray.getD (f + 1) 0 = lo + row.length
    rw [toArray_getD, List.getD_eq_getElem?_getD,
      prefixSums_getElem? lens (by simp [lens]; omega), sum_take_succ_of_getElem? hlens]
    rfl
  unfold AutTables.choices
  simp only [hlo, hhi, Nat.add_sub_cancel_left]
  rw [List.range'_eq_map_range, List.map_map]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  simp only [Function.comp_apply]
  -- the choice `j` of the row
  have hj : j < row.length := hj₂
  have hX : X[lo + j]? = some row[j] := by
    rw [getElem?_flatten_sum table hf hj, List.getElem?_eq_getElem hj]
  set c := row[j]
  have hXlen : lo + j < X.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hX
    exact absurd hX (by simp)
  set elens := X.map fun c => c.1.length
  have helens : elens[lo + j]? = some c.1.length := by
    rw [List.getElem?_map, hX]; rfl
  have hep0 : (autTablesOf w nF table spur).edgePtr.getD (lo + j) 0 =
      (elens.take (lo + j)).sum := by
    change (prefixSums elens).toArray.getD (lo + j) 0 = _
    rw [toArray_getD, List.getD_eq_getElem?_getD,
      prefixSums_getElem? _ (by simp only [elens, List.length_map]; omega)]
    rfl
  have hep1 : (autTablesOf w nF table spur).edgePtr.getD (lo + j + 1) 0 =
      (elens.take (lo + j)).sum + c.1.length := by
    change (prefixSums elens).toArray.getD (lo + j + 1) 0 = _
    rw [toArray_getD, List.getD_eq_getElem?_getD,
      prefixSums_getElem? _ (by simp only [elens, List.length_map]; omega),
      sum_take_succ_of_getElem? helens]
    rfl
  have hnext : (autTablesOf w nF table spur).chNext.getD (lo + j) 0 = c.2 := by
    change (X.map Prod.snd).toArray.getD (lo + j) 0 = c.2
    rw [toArray_getD, List.getD_eq_getElem?_getD, List.getElem?_map, hX]
    rfl
  rw [hep0, hep1, hnext, Nat.add_sub_cancel_left]
  set elo := (elens.take (lo + j)).sum
  have hE : ∀ k, k < c.1.length → ((X.map Prod.fst).flatten)[elo + k]? = c.1[k]? := by
    intro k hk
    have hlen : (X.map Prod.fst).map List.length = elens := by
      simp only [elens, List.map_map]
      rfl
    have := getElem?_flatten_sum (X.map Prod.fst) (f := lo + j) (j := k)
      (by simpa using hXlen)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_map, hX]; exact hk)
    rw [hlen] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, hX]
    rfl
  have hedges : ((List.range' elo c.1.length).map fun e =>
      ((autTablesOf w nF table spur).edgeI.getD e 0,
        (autTablesOf w nF table spur).edgeJ.getD e 0)) = c.1 := by
    rw [List.range'_eq_map_range, List.map_map]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    rw [List.getElem_map, List.getElem_range]
    simp only [Function.comp_apply]
    have h1 := hE k hk₂
    rw [List.getElem?_eq_getElem hk₂] at h1
    change (((X.map Prod.fst).flatten.map Prod.fst).toArray.getD (elo + k) 0,
      ((X.map Prod.fst).flatten.map Prod.snd).toArray.getD (elo + k) 0) = c.1[k]
    rw [toArray_getD, toArray_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map, h1]
    rfl
  rw [hedges]

/-- The spur targets read back from `autTablesOf` are those of `spurOfTable`. -/
theorem autTablesOf_spur (w nF : ℕ) (table : List (List (List (ℕ × ℕ) × ℕ))) (spur : List ℕ)
    (f : ℕ) (hf : f < nF) :
    (autTablesOf w nF table spur).spur f = (spurOfTable nF spur ⟨f, hf⟩).map Fin.val := by
  unfold AutTables.spur spurOfTable
  change (if spur.toArray.getD f nF < nF then some (spur.toArray.getD f nF) else none) = _
  rw [toArray_getD]
  split_ifs <;> rfl

end WP_U2

open WP_U2

/-- The same automaton without spurs: the rules without spurs of Theorem 9.1(a). -/
def FrontierAutomaton.noSpur {w : ℕ} (A : FrontierAutomaton w) : FrontierAutomaton w :=
  { A with spurTo := fun _ => none }

/-- Without spurs, `Sound` holds for every designated index once it holds for one. -/
theorem FrontierAutomaton.Sound.noSpur {w : ℕ} {A : FrontierAutomaton w} {d : ℕ}
    (h : A.Sound d) (d' : ℕ) : A.noSpur.Sound d' :=
  ⟨h.1, fun _ _ hf => by simp [FrontierAutomaton.noSpur] at hf, h.2.2⟩

-- generated by gen_tables.py: begin

/-- Labels of the 41 live frontier states of window 4, in the order of the paper's
program (`build('late', 4, spos=2)` of `PROJECT/upper/spur/ub_automaton.py`). -/
def lateLabels4 : List (List (Lab 4)) := [
  [.isolated, .closed, .closed, .main],
  [.isolated, .closed, .isolated, .main],
  [.isolated, .closed, .main, .closed],
  [.isolated, .closed, .main, .isolated],
  [.isolated, .isolated, .closed, .main],
  [.isolated, .isolated, .isolated, .main],
  [.isolated, .isolated, .main, .closed],
  [.isolated, .isolated, .main, .isolated],
  [.isolated, .main, .closed, .closed],
  [.isolated, .main, .closed, .isolated],
  [.isolated, .main, .isolated, .closed],
  [.isolated, .main, .isolated, .isolated],
  [.isolated, .main, .sec 3, .sec 2],
  [.isolated, .sec 3, .main, .sec 1],
  [.isolated, .sec 2, .sec 1, .main],
  [.main, .closed, .closed, .closed],
  [.main, .closed, .closed, .isolated],
  [.main, .closed, .isolated, .closed],
  [.main, .closed, .isolated, .isolated],
  [.main, .closed, .sec 3, .sec 2],
  [.main, .isolated, .closed, .closed],
  [.main, .isolated, .closed, .isolated],
  [.main, .isolated, .isolated, .closed],
  [.main, .isolated, .isolated, .isolated],
  [.main, .isolated, .sec 3, .sec 2],
  [.main, .sec 3, .closed, .sec 1],
  [.main, .sec 3, .isolated, .sec 1],
  [.main, .sec 2, .sec 1, .closed],
  [.main, .sec 2, .sec 1, .isolated],
  [.sec 3, .closed, .main, .sec 0],
  [.sec 2, .closed, .sec 0, .main],
  [.sec 3, .isolated, .main, .sec 0],
  [.sec 2, .isolated, .sec 0, .main],
  [.sec 3, .main, .closed, .sec 0],
  [.sec 3, .main, .isolated, .sec 0],
  [.sec 2, .main, .sec 0, .closed],
  [.sec 2, .main, .sec 0, .isolated],
  [.sec 1, .sec 0, .closed, .main],
  [.sec 1, .sec 0, .isolated, .main],
  [.sec 1, .sec 0, .main, .closed],
  [.sec 1, .sec 0, .main, .isolated]]

/-- Allowed choices of window 4: for every frontier state the list of the pairs
`(edges, next state)`, the edges as pairs of present vertices in the order in which they
are added. -/
def lateTable4 : List (List (List (ℕ × ℕ) × ℕ)) := [
  [([(0, 4)], 20), ([(1, 4)], 8)],
  [([(0, 4)], 21), ([(1, 4)], 9), ([(3, 4)], 4)],
  [([], 4)],
  [([(1, 4), (0, 4)], 37), ([(3, 4), (0, 4)], 20), ([(1, 4), (3, 4)], 8)],
  [([(0, 4)], 22), ([(1, 4)], 10), ([(2, 4)], 6)],
  [([(0, 4)], 23), ([(1, 4)], 11), ([(2, 4)], 7), ([(3, 4)], 5)],
  [([], 5)],
  [([(1, 4), (0, 4)], 38), ([(2, 4), (0, 4)], 32), ([(3, 4), (0, 4)], 22), ([(1, 4), (2, 4)], 14),
    ([(1, 4), (3, 4)], 10), ([(2, 4), (3, 4)], 6)],
  [([], 6)],
  [([(1, 4), (0, 4)], 39), ([(2, 4), (0, 4)], 20), ([(1, 4), (2, 4)], 8)],
  [([], 7)],
  [([(1, 4), (0, 4)], 40), ([(2, 4), (0, 4)], 21), ([(3, 4), (0, 4)], 31), ([(1, 4), (2, 4)], 9),
    ([(1, 4), (3, 4)], 13), ([(2, 4), (3, 4)], 4)],
  [([(0, 4)], 31), ([(1, 4)], 13), ([(2, 4)], 4)],
  [([(0, 4)], 32), ([(1, 4)], 14), ([(3, 4)], 6)],
  [([(0, 4)], 24), ([(1, 4)], 12), ([(2, 4)], 4), ([(3, 4)], 6)],
  [([], 8)],
  [([(1, 4), (0, 4)], 15)],
  [([], 9)],
  [([(1, 4), (0, 4)], 16), ([(3, 4), (0, 4)], 33), ([(1, 4), (3, 4)], 0)],
  [([(0, 4)], 33), ([(1, 4)], 0)],
  [([], 10)],
  [([(1, 4), (0, 4)], 17), ([(2, 4), (0, 4)], 35), ([(1, 4), (2, 4)], 2)],
  [([], 11)],
  [([(1, 4), (0, 4)], 18), ([(2, 4), (0, 4)], 36), ([(3, 4), (0, 4)], 34), ([(1, 4), (2, 4)], 3),
    ([(1, 4), (3, 4)], 1), ([(2, 4), (3, 4)], 12)],
  [([(0, 4)], 34), ([(1, 4)], 1), ([(2, 4)], 12)],
  [([(0, 4)], 35), ([(1, 4)], 2)],
  [([(0, 4)], 36), ([(1, 4)], 3), ([(3, 4)], 12)],
  [([], 12)],
  [([(1, 4), (0, 4)], 19), ([(2, 4), (0, 4)], 33), ([(3, 4), (0, 4)], 35), ([(1, 4), (2, 4)], 0),
    ([(1, 4), (3, 4)], 2)],
  [([(0, 4)], 37), ([(3, 4)], 8)],
  [([(0, 4)], 25), ([(1, 4)], 0), ([(3, 4)], 8)],
  [([(0, 4)], 38), ([(2, 4)], 14), ([(3, 4)], 10)],
  [([(0, 4)], 26), ([(1, 4)], 1), ([(2, 4)], 13), ([(3, 4)], 10)],
  [([(0, 4)], 39), ([(2, 4)], 8)],
  [([(0, 4)], 40), ([(2, 4)], 9), ([(3, 4)], 13)],
  [([], 13)],
  [([(1, 4), (0, 4)], 29), ([(2, 4), (0, 4)], 25), ([(3, 4), (0, 4)], 39), ([(1, 4), (2, 4)], 0),
    ([(2, 4), (3, 4)], 8)],
  [([(0, 4)], 27), ([(1, 4)], 2), ([(2, 4)], 8)],
  [([(0, 4)], 28), ([(1, 4)], 3), ([(2, 4)], 9), ([(3, 4)], 14)],
  [([], 14)],
  [([(1, 4), (0, 4)], 30), ([(2, 4), (0, 4)], 37), ([(3, 4), (0, 4)], 27), ([(1, 4), (3, 4)], 2),
    ([(2, 4), (3, 4)], 8)]]

/-- The frontier state after the spur of the designated vertex `d = 2` of window 4,
or `41` (no spur). -/
def lateSpur4 : List ℕ := [
  41, 41, 41, 41, 0, 1, 2, 3, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 15, 16, 17, 18, 19,
  41, 41, 41, 41, 41, 41, 29, 30, 41, 41, 41, 41, 41, 41, 41, 41]

-- start state of window 4: index 5

/-- Labels of the 159 live frontier states of window 5, in the order of the paper's
program (`build('late', 5, spos=2)` of `PROJECT/upper/spur/ub_automaton.py`). -/
def lateLabels5 : List (List (Lab 5)) := [
  [.isolated, .closed, .closed, .closed, .main],
  [.isolated, .closed, .closed, .isolated, .main],
  [.isolated, .closed, .closed, .main, .closed],
  [.isolated, .closed, .closed, .main, .isolated],
  [.isolated, .closed, .isolated, .closed, .main],
  [.isolated, .closed, .isolated, .isolated, .main],
  [.isolated, .closed, .isolated, .main, .closed],
  [.isolated, .closed, .isolated, .main, .isolated],
  [.isolated, .closed, .main, .closed, .closed],
  [.isolated, .closed, .main, .closed, .isolated],
  [.isolated, .closed, .main, .isolated, .closed],
  [.isolated, .closed, .main, .isolated, .isolated],
  [.isolated, .closed, .main, .sec 4, .sec 3],
  [.isolated, .closed, .sec 4, .main, .sec 2],
  [.isolated, .closed, .sec 3, .sec 2, .main],
  [.isolated, .isolated, .closed, .closed, .main],
  [.isolated, .isolated, .closed, .isolated, .main],
  [.isolated, .isolated, .closed, .main, .closed],
  [.isolated, .isolated, .closed, .main, .isolated],
  [.isolated, .isolated, .isolated, .closed, .main],
  [.isolated, .isolated, .isolated, .isolated, .main],
  [.isolated, .isolated, .isolated, .main, .closed],
  [.isolated, .isolated, .isolated, .main, .isolated],
  [.isolated, .isolated, .main, .closed, .closed],
  [.isolated, .isolated, .main, .closed, .isolated],
  [.isolated, .isolated, .main, .isolated, .closed],
  [.isolated, .isolated, .main, .isolated, .isolated],
  [.isolated, .isolated, .main, .sec 4, .sec 3],
  [.isolated, .isolated, .sec 4, .main, .sec 2],
  [.isolated, .isolated, .sec 3, .sec 2, .main],
  [.isolated, .main, .closed, .closed, .closed],
  [.isolated, .main, .closed, .closed, .isolated],
  [.isolated, .main, .closed, .isolated, .closed],
  [.isolated, .main, .closed, .isolated, .isolated],
  [.isolated, .main, .closed, .sec 4, .sec 3],
  [.isolated, .main, .isolated, .closed, .closed],
  [.isolated, .main, .isolated, .closed, .isolated],
  [.isolated, .main, .isolated, .isolated, .closed],
  [.isolated, .main, .isolated, .isolated, .isolated],
  [.isolated, .main, .isolated, .sec 4, .sec 3],
  [.isolated, .main, .sec 4, .closed, .sec 2],
  [.isolated, .main, .sec 4, .isolated, .sec 2],
  [.isolated, .main, .sec 3, .sec 2, .closed],
  [.isolated, .main, .sec 3, .sec 2, .isolated],
  [.isolated, .sec 4, .closed, .main, .sec 1],
  [.isolated, .sec 3, .closed, .sec 1, .main],
  [.isolated, .sec 4, .isolated, .main, .sec 1],
  [.isolated, .sec 3, .isolated, .sec 1, .main],
  [.isolated, .sec 4, .main, .closed, .sec 1],
  [.isolated, .sec 4, .main, .isolated, .sec 1],
  [.isolated, .sec 3, .main, .sec 1, .closed],
  [.isolated, .sec 3, .main, .sec 1, .isolated],
  [.isolated, .sec 2, .sec 1, .closed, .main],
  [.isolated, .sec 2, .sec 1, .isolated, .main],
  [.isolated, .sec 2, .sec 1, .main, .closed],
  [.isolated, .sec 2, .sec 1, .main, .isolated],
  [.main, .closed, .closed, .closed, .closed],
  [.main, .closed, .closed, .closed, .isolated],
  [.main, .closed, .closed, .isolated, .closed],
  [.main, .closed, .closed, .isolated, .isolated],
  [.main, .closed, .closed, .sec 4, .sec 3],
  [.main, .closed, .isolated, .closed, .closed],
  [.main, .closed, .isolated, .closed, .isolated],
  [.main, .closed, .isolated, .isolated, .closed],
  [.main, .closed, .isolated, .isolated, .isolated],
  [.main, .closed, .isolated, .sec 4, .sec 3],
  [.main, .closed, .sec 4, .closed, .sec 2],
  [.main, .closed, .sec 4, .isolated, .sec 2],
  [.main, .closed, .sec 3, .sec 2, .closed],
  [.main, .closed, .sec 3, .sec 2, .isolated],
  [.main, .isolated, .closed, .closed, .closed],
  [.main, .isolated, .closed, .closed, .isolated],
  [.main, .isolated, .closed, .isolated, .closed],
  [.main, .isolated, .closed, .isolated, .isolated],
  [.main, .isolated, .closed, .sec 4, .sec 3],
  [.main, .isolated, .isolated, .closed, .closed],
  [.main, .isolated, .isolated, .closed, .isolated],
  [.main, .isolated, .isolated, .isolated, .closed],
  [.main, .isolated, .isolated, .isolated, .isolated],
  [.main, .isolated, .isolated, .sec 4, .sec 3],
  [.main, .isolated, .sec 4, .closed, .sec 2],
  [.main, .isolated, .sec 4, .isolated, .sec 2],
  [.main, .isolated, .sec 3, .sec 2, .closed],
  [.main, .isolated, .sec 3, .sec 2, .isolated],
  [.main, .sec 4, .closed, .closed, .sec 1],
  [.main, .sec 4, .closed, .isolated, .sec 1],
  [.main, .sec 3, .closed, .sec 1, .closed],
  [.main, .sec 3, .closed, .sec 1, .isolated],
  [.main, .sec 4, .isolated, .closed, .sec 1],
  [.main, .sec 4, .isolated, .isolated, .sec 1],
  [.main, .sec 3, .isolated, .sec 1, .closed],
  [.main, .sec 3, .isolated, .sec 1, .isolated],
  [.main, .sec 2, .sec 1, .closed, .closed],
  [.main, .sec 2, .sec 1, .closed, .isolated],
  [.main, .sec 2, .sec 1, .isolated, .closed],
  [.main, .sec 2, .sec 1, .isolated, .isolated],
  [.main, .sec 2, .sec 1, .sec 4, .sec 3],
  [.main, .sec 3, .sec 4, .sec 1, .sec 2],
  [.main, .sec 4, .sec 3, .sec 2, .sec 1],
  [.sec 4, .closed, .closed, .main, .sec 0],
  [.sec 3, .closed, .closed, .sec 0, .main],
  [.sec 4, .closed, .isolated, .main, .sec 0],
  [.sec 3, .closed, .isolated, .sec 0, .main],
  [.sec 4, .closed, .main, .closed, .sec 0],
  [.sec 4, .closed, .main, .isolated, .sec 0],
  [.sec 3, .closed, .main, .sec 0, .closed],
  [.sec 3, .closed, .main, .sec 0, .isolated],
  [.sec 2, .closed, .sec 0, .closed, .main],
  [.sec 2, .closed, .sec 0, .isolated, .main],
  [.sec 2, .closed, .sec 0, .main, .closed],
  [.sec 2, .closed, .sec 0, .main, .isolated],
  [.sec 4, .isolated, .closed, .main, .sec 0],
  [.sec 3, .isolated, .closed, .sec 0, .main],
  [.sec 4, .isolated, .isolated, .main, .sec 0],
  [.sec 3, .isolated, .isolated, .sec 0, .main],
  [.sec 4, .isolated, .main, .closed, .sec 0],
  [.sec 4, .isolated, .main, .isolated, .sec 0],
  [.sec 3, .isolated, .main, .sec 0, .closed],
  [.sec 3, .isolated, .main, .sec 0, .isolated],
  [.sec 2, .isolated, .sec 0, .closed, .main],
  [.sec 2, .isolated, .sec 0, .isolated, .main],
  [.sec 2, .isolated, .sec 0, .main, .closed],
  [.sec 2, .isolated, .sec 0, .main, .isolated],
  [.sec 4, .main, .closed, .closed, .sec 0],
  [.sec 4, .main, .closed, .isolated, .sec 0],
  [.sec 3, .main, .closed, .sec 0, .closed],
  [.sec 3, .main, .closed, .sec 0, .isolated],
  [.sec 4, .main, .isolated, .closed, .sec 0],
  [.sec 4, .main, .isolated, .isolated, .sec 0],
  [.sec 3, .main, .isolated, .sec 0, .closed],
  [.sec 3, .main, .isolated, .sec 0, .isolated],
  [.sec 2, .main, .sec 0, .closed, .closed],
  [.sec 2, .main, .sec 0, .closed, .isolated],
  [.sec 2, .main, .sec 0, .isolated, .closed],
  [.sec 2, .main, .sec 0, .isolated, .isolated],
  [.sec 2, .main, .sec 0, .sec 4, .sec 3],
  [.sec 3, .main, .sec 4, .sec 0, .sec 2],
  [.sec 4, .main, .sec 3, .sec 2, .sec 0],
  [.sec 1, .sec 0, .closed, .closed, .main],
  [.sec 1, .sec 0, .closed, .isolated, .main],
  [.sec 1, .sec 0, .closed, .main, .closed],
  [.sec 1, .sec 0, .closed, .main, .isolated],
  [.sec 1, .sec 0, .isolated, .closed, .main],
  [.sec 1, .sec 0, .isolated, .isolated, .main],
  [.sec 1, .sec 0, .isolated, .main, .closed],
  [.sec 1, .sec 0, .isolated, .main, .isolated],
  [.sec 1, .sec 0, .main, .closed, .closed],
  [.sec 1, .sec 0, .main, .closed, .isolated],
  [.sec 1, .sec 0, .main, .isolated, .closed],
  [.sec 1, .sec 0, .main, .isolated, .isolated],
  [.sec 1, .sec 0, .main, .sec 4, .sec 3],
  [.sec 1, .sec 0, .sec 4, .main, .sec 2],
  [.sec 1, .sec 0, .sec 3, .sec 2, .main],
  [.sec 3, .sec 4, .main, .sec 0, .sec 1],
  [.sec 4, .sec 3, .main, .sec 1, .sec 0],
  [.sec 2, .sec 4, .sec 0, .main, .sec 1],
  [.sec 2, .sec 3, .sec 0, .sec 1, .main],
  [.sec 4, .sec 2, .sec 1, .main, .sec 0],
  [.sec 3, .sec 2, .sec 1, .sec 0, .main]]

/-- Allowed choices of window 5: for every frontier state the list of the pairs
`(edges, next state)`, the edges as pairs of present vertices in the order in which they
are added. -/
def lateTable5 : List (List (List (ℕ × ℕ) × ℕ)) := [
  [([(0, 5)], 70), ([(1, 5)], 30)],
  [([(0, 5)], 71), ([(1, 5)], 31), ([(4, 5)], 15)],
  [([], 15)],
  [([(1, 5), (0, 5)], 138), ([(4, 5), (0, 5)], 70), ([(1, 5), (4, 5)], 30)],
  [([(0, 5)], 72), ([(1, 5)], 32), ([(3, 5)], 17)],
  [([(0, 5)], 73), ([(1, 5)], 33), ([(3, 5)], 18), ([(4, 5)], 16)],
  [([], 16)],
  [([(1, 5), (0, 5)], 139), ([(3, 5), (0, 5)], 112), ([(4, 5), (0, 5)], 72), ([(1, 5), (3, 5)], 45),
    ([(1, 5), (4, 5)], 32), ([(3, 5), (4, 5)], 17)],
  [([], 17)],
  [([(1, 5), (0, 5)], 140), ([(3, 5), (0, 5)], 70), ([(1, 5), (3, 5)], 30)],
  [([], 18)],
  [([(1, 5), (0, 5)], 141), ([(3, 5), (0, 5)], 71), ([(4, 5), (0, 5)], 111), ([(1, 5), (3, 5)], 31),
    ([(1, 5), (4, 5)], 44), ([(3, 5), (4, 5)], 15)],
  [([(0, 5)], 111), ([(1, 5)], 44), ([(3, 5)], 15)],
  [([(0, 5)], 112), ([(1, 5)], 45), ([(4, 5)], 17)],
  [([(0, 5)], 74), ([(1, 5)], 34), ([(3, 5)], 15), ([(4, 5)], 17)],
  [([(0, 5)], 75), ([(1, 5)], 35), ([(2, 5)], 23)],
  [([(0, 5)], 76), ([(1, 5)], 36), ([(2, 5)], 24), ([(4, 5)], 19)],
  [([], 19)],
  [([(1, 5), (0, 5)], 142), ([(2, 5), (0, 5)], 119), ([(4, 5), (0, 5)], 75), ([(1, 5), (2, 5)], 52),
    ([(1, 5), (4, 5)], 35), ([(2, 5), (4, 5)], 23)],
  [([(0, 5)], 77), ([(1, 5)], 37), ([(2, 5)], 25), ([(3, 5)], 21)],
  [([(0, 5)], 78), ([(1, 5)], 38), ([(2, 5)], 26), ([(3, 5)], 22), ([(4, 5)], 20)],
  [([], 20)],
  [([(1, 5), (0, 5)], 143), ([(2, 5), (0, 5)], 120), ([(3, 5), (0, 5)], 114),
    ([(4, 5), (0, 5)], 77), ([(1, 5), (2, 5)], 53), ([(1, 5), (3, 5)], 47), ([(1, 5), (4, 5)], 37),
    ([(2, 5), (3, 5)], 29), ([(2, 5), (4, 5)], 25), ([(3, 5), (4, 5)], 21)],
  [([], 21)],
  [([(1, 5), (0, 5)], 144), ([(2, 5), (0, 5)], 121), ([(3, 5), (0, 5)], 75), ([(1, 5), (2, 5)], 54),
    ([(1, 5), (3, 5)], 35), ([(2, 5), (3, 5)], 23)],
  [([], 22)],
  [([(1, 5), (0, 5)], 145), ([(2, 5), (0, 5)], 122), ([(3, 5), (0, 5)], 76),
    ([(4, 5), (0, 5)], 113), ([(1, 5), (2, 5)], 55), ([(1, 5), (3, 5)], 36), ([(1, 5), (4, 5)], 46),
    ([(2, 5), (3, 5)], 24), ([(2, 5), (4, 5)], 28), ([(3, 5), (4, 5)], 19)],
  [([(0, 5)], 113), ([(1, 5)], 46), ([(2, 5)], 28), ([(3, 5)], 19)],
  [([(0, 5)], 114), ([(1, 5)], 47), ([(2, 5)], 29), ([(4, 5)], 21)],
  [([(0, 5)], 79), ([(1, 5)], 39), ([(2, 5)], 27), ([(3, 5)], 19), ([(4, 5)], 21)],
  [([], 23)],
  [([(1, 5), (0, 5)], 146), ([(2, 5), (0, 5)], 70), ([(1, 5), (2, 5)], 30)],
  [([], 24)],
  [([(1, 5), (0, 5)], 147), ([(2, 5), (0, 5)], 71), ([(4, 5), (0, 5)], 115), ([(1, 5), (2, 5)], 31),
    ([(1, 5), (4, 5)], 48), ([(2, 5), (4, 5)], 15)],
  [([(0, 5)], 115), ([(1, 5)], 48), ([(2, 5)], 15)],
  [([], 25)],
  [([(1, 5), (0, 5)], 148), ([(2, 5), (0, 5)], 72), ([(3, 5), (0, 5)], 117), ([(1, 5), (2, 5)], 32),
    ([(1, 5), (3, 5)], 50), ([(2, 5), (3, 5)], 17)],
  [([], 26)],
  [([(1, 5), (0, 5)], 149), ([(2, 5), (0, 5)], 73), ([(3, 5), (0, 5)], 118),
    ([(4, 5), (0, 5)], 116), ([(1, 5), (2, 5)], 33), ([(1, 5), (3, 5)], 51), ([(1, 5), (4, 5)], 49),
    ([(2, 5), (3, 5)], 18), ([(2, 5), (4, 5)], 16), ([(3, 5), (4, 5)], 27)],
  [([(0, 5)], 116), ([(1, 5)], 49), ([(2, 5)], 16), ([(3, 5)], 27)],
  [([(0, 5)], 117), ([(1, 5)], 50), ([(2, 5)], 17)],
  [([(0, 5)], 118), ([(1, 5)], 51), ([(2, 5)], 18), ([(4, 5)], 27)],
  [([], 27)],
  [([(1, 5), (0, 5)], 150), ([(2, 5), (0, 5)], 74), ([(3, 5), (0, 5)], 115),
    ([(4, 5), (0, 5)], 117), ([(1, 5), (2, 5)], 34), ([(1, 5), (3, 5)], 48), ([(1, 5), (4, 5)], 50),
    ([(2, 5), (3, 5)], 15), ([(2, 5), (4, 5)], 17)],
  [([(0, 5)], 119), ([(1, 5)], 52), ([(4, 5)], 23)],
  [([(0, 5)], 80), ([(1, 5)], 40), ([(2, 5)], 15), ([(4, 5)], 23)],
  [([(0, 5)], 120), ([(1, 5)], 53), ([(3, 5)], 29), ([(4, 5)], 25)],
  [([(0, 5)], 81), ([(1, 5)], 41), ([(2, 5)], 16), ([(3, 5)], 28), ([(4, 5)], 25)],
  [([(0, 5)], 121), ([(1, 5)], 54), ([(3, 5)], 23)],
  [([(0, 5)], 122), ([(1, 5)], 55), ([(3, 5)], 24), ([(4, 5)], 28)],
  [([], 28)],
  [([(1, 5), (0, 5)], 151), ([(2, 5), (0, 5)], 111), ([(3, 5), (0, 5)], 80),
    ([(4, 5), (0, 5)], 121), ([(1, 5), (2, 5)], 44), ([(1, 5), (3, 5)], 40), ([(1, 5), (4, 5)], 54),
    ([(2, 5), (3, 5)], 15), ([(3, 5), (4, 5)], 23)],
  [([(0, 5)], 82), ([(1, 5)], 42), ([(2, 5)], 17), ([(3, 5)], 23)],
  [([(0, 5)], 83), ([(1, 5)], 43), ([(2, 5)], 18), ([(3, 5)], 24), ([(4, 5)], 29)],
  [([], 29)],
  [([(1, 5), (0, 5)], 152), ([(2, 5), (0, 5)], 112), ([(3, 5), (0, 5)], 119),
    ([(4, 5), (0, 5)], 82), ([(1, 5), (2, 5)], 45), ([(1, 5), (3, 5)], 52), ([(1, 5), (4, 5)], 42),
    ([(2, 5), (4, 5)], 17), ([(3, 5), (4, 5)], 23)],
  [([], 30)],
  [([(1, 5), (0, 5)], 56)],
  [([], 31)],
  [([(1, 5), (0, 5)], 57), ([(4, 5), (0, 5)], 123), ([(1, 5), (4, 5)], 0)],
  [([(0, 5)], 123), ([(1, 5)], 0)],
  [([], 32)],
  [([(1, 5), (0, 5)], 58), ([(3, 5), (0, 5)], 125), ([(1, 5), (3, 5)], 2)],
  [([], 33)],
  [([(1, 5), (0, 5)], 59), ([(3, 5), (0, 5)], 126), ([(4, 5), (0, 5)], 124), ([(1, 5), (3, 5)], 3),
    ([(1, 5), (4, 5)], 1), ([(3, 5), (4, 5)], 34)],
  [([(0, 5)], 124), ([(1, 5)], 1), ([(3, 5)], 34)],
  [([(0, 5)], 125), ([(1, 5)], 2)],
  [([(0, 5)], 126), ([(1, 5)], 3), ([(4, 5)], 34)],
  [([], 34)],
  [([(1, 5), (0, 5)], 60), ([(3, 5), (0, 5)], 123), ([(4, 5), (0, 5)], 125), ([(1, 5), (3, 5)], 0),
    ([(1, 5), (4, 5)], 2)],
  [([], 35)],
  [([(1, 5), (0, 5)], 61), ([(2, 5), (0, 5)], 131), ([(1, 5), (2, 5)], 8)],
  [([], 36)],
  [([(1, 5), (0, 5)], 62), ([(2, 5), (0, 5)], 132), ([(4, 5), (0, 5)], 127), ([(1, 5), (2, 5)], 9),
    ([(1, 5), (4, 5)], 4), ([(2, 5), (4, 5)], 40)],
  [([(0, 5)], 127), ([(1, 5)], 4), ([(2, 5)], 40)],
  [([], 37)],
  [([(1, 5), (0, 5)], 63), ([(2, 5), (0, 5)], 133), ([(3, 5), (0, 5)], 129), ([(1, 5), (2, 5)], 10),
    ([(1, 5), (3, 5)], 6), ([(2, 5), (3, 5)], 42)],
  [([], 38)],
  [([(1, 5), (0, 5)], 64), ([(2, 5), (0, 5)], 134), ([(3, 5), (0, 5)], 130),
    ([(4, 5), (0, 5)], 128), ([(1, 5), (2, 5)], 11), ([(1, 5), (3, 5)], 7), ([(1, 5), (4, 5)], 5),
    ([(2, 5), (3, 5)], 43), ([(2, 5), (4, 5)], 41), ([(3, 5), (4, 5)], 39)],
  [([(0, 5)], 128), ([(1, 5)], 5), ([(2, 5)], 41), ([(3, 5)], 39)],
  [([(0, 5)], 129), ([(1, 5)], 6), ([(2, 5)], 42)],
  [([(0, 5)], 130), ([(1, 5)], 7), ([(2, 5)], 43), ([(4, 5)], 39)],
  [([], 39)],
  [([(1, 5), (0, 5)], 65), ([(2, 5), (0, 5)], 135), ([(3, 5), (0, 5)], 127),
    ([(4, 5), (0, 5)], 129), ([(1, 5), (2, 5)], 12), ([(1, 5), (3, 5)], 4), ([(1, 5), (4, 5)], 6),
    ([(2, 5), (3, 5)], 40), ([(2, 5), (4, 5)], 42)],
  [([(0, 5)], 131), ([(1, 5)], 8)],
  [([(0, 5)], 132), ([(1, 5)], 9), ([(4, 5)], 40)],
  [([], 40)],
  [([(1, 5), (0, 5)], 66), ([(2, 5), (0, 5)], 123), ([(4, 5), (0, 5)], 131), ([(1, 5), (2, 5)], 0),
    ([(1, 5), (4, 5)], 8)],
  [([(0, 5)], 133), ([(1, 5)], 10), ([(3, 5)], 42)],
  [([(0, 5)], 134), ([(1, 5)], 11), ([(3, 5)], 43), ([(4, 5)], 41)],
  [([], 41)],
  [([(1, 5), (0, 5)], 67), ([(2, 5), (0, 5)], 124), ([(3, 5), (0, 5)], 136),
    ([(4, 5), (0, 5)], 133), ([(1, 5), (2, 5)], 1), ([(1, 5), (3, 5)], 13), ([(1, 5), (4, 5)], 10),
    ([(2, 5), (3, 5)], 34), ([(3, 5), (4, 5)], 42)],
  [([], 42)],
  [([(1, 5), (0, 5)], 68), ([(2, 5), (0, 5)], 125), ([(3, 5), (0, 5)], 131), ([(1, 5), (2, 5)], 2),
    ([(1, 5), (3, 5)], 8)],
  [([], 43)],
  [([(1, 5), (0, 5)], 69), ([(2, 5), (0, 5)], 126), ([(3, 5), (0, 5)], 132),
    ([(4, 5), (0, 5)], 137), ([(1, 5), (2, 5)], 3), ([(1, 5), (3, 5)], 9), ([(1, 5), (4, 5)], 14),
    ([(2, 5), (4, 5)], 34), ([(3, 5), (4, 5)], 40)],
  [([(0, 5)], 137), ([(1, 5)], 14), ([(2, 5)], 34), ([(3, 5)], 40)],
  [([(0, 5)], 136), ([(1, 5)], 13), ([(2, 5)], 34), ([(4, 5)], 42)],
  [([(0, 5)], 135), ([(1, 5)], 12), ([(3, 5)], 40), ([(4, 5)], 42)],
  [([(0, 5)], 138), ([(4, 5)], 30)],
  [([(0, 5)], 84), ([(1, 5)], 0), ([(4, 5)], 30)],
  [([(0, 5)], 139), ([(3, 5)], 45), ([(4, 5)], 32)],
  [([(0, 5)], 85), ([(1, 5)], 1), ([(3, 5)], 44), ([(4, 5)], 32)],
  [([(0, 5)], 140), ([(3, 5)], 30)],
  [([(0, 5)], 141), ([(3, 5)], 31), ([(4, 5)], 44)],
  [([], 44)],
  [([(1, 5), (0, 5)], 99), ([(3, 5), (0, 5)], 84), ([(4, 5), (0, 5)], 140), ([(1, 5), (3, 5)], 0),
    ([(3, 5), (4, 5)], 30)],
  [([(0, 5)], 86), ([(1, 5)], 2), ([(3, 5)], 30)],
  [([(0, 5)], 87), ([(1, 5)], 3), ([(3, 5)], 31), ([(4, 5)], 45)],
  [([], 45)],
  [([(1, 5), (0, 5)], 100), ([(3, 5), (0, 5)], 138), ([(4, 5), (0, 5)], 86), ([(1, 5), (4, 5)], 2),
    ([(3, 5), (4, 5)], 30)],
  [([(0, 5)], 142), ([(2, 5)], 52), ([(4, 5)], 35)],
  [([(0, 5)], 88), ([(1, 5)], 4), ([(2, 5)], 48), ([(4, 5)], 35)],
  [([(0, 5)], 143), ([(2, 5)], 53), ([(3, 5)], 47), ([(4, 5)], 37)],
  [([(0, 5)], 89), ([(1, 5)], 5), ([(2, 5)], 49), ([(3, 5)], 46), ([(4, 5)], 37)],
  [([(0, 5)], 144), ([(2, 5)], 54), ([(3, 5)], 35)],
  [([(0, 5)], 145), ([(2, 5)], 55), ([(3, 5)], 36), ([(4, 5)], 46)],
  [([], 46)],
  [([(1, 5), (0, 5)], 101), ([(2, 5), (0, 5)], 155), ([(3, 5), (0, 5)], 88),
    ([(4, 5), (0, 5)], 144), ([(1, 5), (2, 5)], 13), ([(1, 5), (3, 5)], 4), ([(2, 5), (3, 5)], 48),
    ([(2, 5), (4, 5)], 54), ([(3, 5), (4, 5)], 35)],
  [([(0, 5)], 90), ([(1, 5)], 6), ([(2, 5)], 50), ([(3, 5)], 35)],
  [([(0, 5)], 91), ([(1, 5)], 7), ([(2, 5)], 51), ([(3, 5)], 36), ([(4, 5)], 47)],
  [([], 47)],
  [([(1, 5), (0, 5)], 102), ([(2, 5), (0, 5)], 156), ([(3, 5), (0, 5)], 142),
    ([(4, 5), (0, 5)], 90), ([(1, 5), (2, 5)], 14), ([(1, 5), (4, 5)], 6), ([(2, 5), (3, 5)], 52),
    ([(2, 5), (4, 5)], 50), ([(3, 5), (4, 5)], 35)],
  [([(0, 5)], 146), ([(2, 5)], 30)],
  [([(0, 5)], 147), ([(2, 5)], 31), ([(4, 5)], 48)],
  [([], 48)],
  [([(1, 5), (0, 5)], 103), ([(2, 5), (0, 5)], 84), ([(4, 5), (0, 5)], 146), ([(1, 5), (2, 5)], 0),
    ([(2, 5), (4, 5)], 30)],
  [([(0, 5)], 148), ([(2, 5)], 32), ([(3, 5)], 50)],
  [([(0, 5)], 149), ([(2, 5)], 33), ([(3, 5)], 51), ([(4, 5)], 49)],
  [([], 49)],
  [([(1, 5), (0, 5)], 104), ([(2, 5), (0, 5)], 85), ([(3, 5), (0, 5)], 153),
    ([(4, 5), (0, 5)], 148), ([(1, 5), (2, 5)], 1), ([(1, 5), (3, 5)], 12), ([(2, 5), (3, 5)], 44),
    ([(2, 5), (4, 5)], 32), ([(3, 5), (4, 5)], 50)],
  [([], 50)],
  [([(1, 5), (0, 5)], 105), ([(2, 5), (0, 5)], 86), ([(3, 5), (0, 5)], 146), ([(1, 5), (2, 5)], 2),
    ([(2, 5), (3, 5)], 30)],
  [([], 51)],
  [([(1, 5), (0, 5)], 106), ([(2, 5), (0, 5)], 87), ([(3, 5), (0, 5)], 147),
    ([(4, 5), (0, 5)], 154), ([(1, 5), (2, 5)], 3), ([(1, 5), (4, 5)], 12), ([(2, 5), (3, 5)], 31),
    ([(2, 5), (4, 5)], 45), ([(3, 5), (4, 5)], 48)],
  [([(0, 5)], 154), ([(1, 5)], 12), ([(2, 5)], 45), ([(3, 5)], 48)],
  [([(0, 5)], 153), ([(1, 5)], 12), ([(2, 5)], 44), ([(4, 5)], 50)],
  [([(0, 5)], 150), ([(2, 5)], 34), ([(3, 5)], 48), ([(4, 5)], 50)],
  [([(0, 5)], 92), ([(1, 5)], 8), ([(2, 5)], 30)],
  [([(0, 5)], 93), ([(1, 5)], 9), ([(2, 5)], 31), ([(4, 5)], 52)],
  [([], 52)],
  [([(1, 5), (0, 5)], 107), ([(2, 5), (0, 5)], 138), ([(4, 5), (0, 5)], 92), ([(1, 5), (4, 5)], 8),
    ([(2, 5), (4, 5)], 30)],
  [([(0, 5)], 94), ([(1, 5)], 10), ([(2, 5)], 32), ([(3, 5)], 54)],
  [([(0, 5)], 95), ([(1, 5)], 11), ([(2, 5)], 33), ([(3, 5)], 55), ([(4, 5)], 53)],
  [([], 53)],
  [([(1, 5), (0, 5)], 108), ([(2, 5), (0, 5)], 139), ([(3, 5), (0, 5)], 158),
    ([(4, 5), (0, 5)], 94), ([(1, 5), (3, 5)], 14), ([(1, 5), (4, 5)], 10), ([(2, 5), (3, 5)], 45),
    ([(2, 5), (4, 5)], 32), ([(3, 5), (4, 5)], 54)],
  [([], 54)],
  [([(1, 5), (0, 5)], 109), ([(2, 5), (0, 5)], 140), ([(3, 5), (0, 5)], 92), ([(1, 5), (3, 5)], 8),
    ([(2, 5), (3, 5)], 30)],
  [([], 55)],
  [([(1, 5), (0, 5)], 110), ([(2, 5), (0, 5)], 141), ([(3, 5), (0, 5)], 93),
    ([(4, 5), (0, 5)], 157), ([(1, 5), (3, 5)], 9), ([(1, 5), (4, 5)], 13), ([(2, 5), (3, 5)], 31),
    ([(2, 5), (4, 5)], 44), ([(3, 5), (4, 5)], 52)],
  [([(0, 5)], 157), ([(1, 5)], 13), ([(2, 5)], 44), ([(3, 5)], 52)],
  [([(0, 5)], 158), ([(1, 5)], 14), ([(2, 5)], 45), ([(4, 5)], 54)],
  [([(0, 5)], 96), ([(1, 5)], 12), ([(2, 5)], 34), ([(3, 5)], 52), ([(4, 5)], 54)],
  [([(0, 5)], 155), ([(1, 5)], 13), ([(3, 5)], 48), ([(4, 5)], 54)],
  [([(0, 5)], 151), ([(2, 5)], 44), ([(3, 5)], 40), ([(4, 5)], 54)],
  [([(0, 5)], 156), ([(1, 5)], 14), ([(3, 5)], 52), ([(4, 5)], 50)],
  [([(0, 5)], 97), ([(1, 5)], 13), ([(2, 5)], 45), ([(3, 5)], 40), ([(4, 5)], 50)],
  [([(0, 5)], 152), ([(2, 5)], 45), ([(3, 5)], 52), ([(4, 5)], 42)],
  [([(0, 5)], 98), ([(1, 5)], 14), ([(2, 5)], 44), ([(3, 5)], 48), ([(4, 5)], 42)]]

/-- The frontier state after the spur of the designated vertex `d = 2` of window 5,
or `159` (no spur). -/
def lateSpur5 : List ℕ := [
  159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159,
  159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159,
  159, 159, 159, 159, 159, 159, 159, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 159,
  159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159,
  159, 159, 159, 159, 159, 159, 159, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 159,
  159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159,
  159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159]

-- start state of window 5: index 20

-- generated by gen_tables.py: end

set_option maxRecDepth 100000

/-- The late-decision automaton of window 4 (Definition 9.9 for the late family): 41 live frontier
states, 113 allowed choices; 11 states allow the spur of the designated vertex `d = 2`. -/
def lateAut4 : FrontierAutomaton 4 :=
  autOfTables 4 41 lateLabels4 lateTable4 lateSpur4 5 (by decide +kernel)

/-- The late-decision automaton of window 5 (Definition 9.9 for the late family): 159 live frontier
states, 587 allowed choices; 41 states allow the spur of the designated vertex `d = 2`. -/
def lateAut5 : FrontierAutomaton 5 :=
  autOfTables 5 159 lateLabels5 lateTable5 lateSpur5 20 (by decide +kernel)

/-- (A4) and (A4') for window 4 and `d = 2`: every listed choice is applied by `applyChoice` to
the listed next state, every spur closes the isolated designated vertex, and the start is
`(I, I, I, M)`. -/
theorem lateAut4_sound : lateAut4.Sound 2 := by decide +kernel

/-- (A4) and (A4') for window 5 and `d = 2`: every listed choice is applied by `applyChoice` to
the listed next state, every spur closes the isolated designated vertex, and the start is
`(I, I, I, I, M)`. -/
theorem lateAut5_sound : lateAut5.Sound 2 := by decide +kernel

/-- Window 4 is a late-decision automaton: every edge of a choice contains the oldest present
vertex `4`, and a choice has at most two edges. -/
theorem lateAut4_late :
    ∀ f, ∀ p ∈ lateAut4.trans f, p.1.length ≤ 2 ∧ ∀ e ∈ p.1, e.1.2 = Fin.last 4 := by
  decide +kernel

/-- Window 5 is a late-decision automaton: every edge of a choice contains the oldest present
vertex `5`, and a choice has at most two edges. -/
theorem lateAut5_late :
    ∀ f, ∀ p ∈ lateAut5.trans f, p.1.length ≤ 2 ∧ ∀ e ∈ p.1, e.1.2 = Fin.last 5 := by
  decide +kernel

/-- The numbers of states, choices and spur states of window 4: 41, 113 and 11. -/
theorem lateAut4_counts : Fintype.card lateAut4.F = 41 ∧
    ((List.finRange 41).map fun f => (lateAut4.trans f).length).sum = 113 ∧
    ((List.finRange 41).filter fun f => (lateAut4.spurTo f).isSome).length = 11 := by
  refine ⟨Fintype.card_fin 41, ?_, ?_⟩ <;> decide +kernel

/-- The numbers of states, choices and spur states of window 5: 159, 587 and 41. -/
theorem lateAut5_counts : Fintype.card lateAut5.F = 159 ∧
    ((List.finRange 159).map fun f => (lateAut5.trans f).length).sum = 587 ∧
    ((List.finRange 159).filter fun f => (lateAut5.spurTo f).isSome).length = 41 := by
  refine ⟨Fintype.card_fin 159, ?_, ?_⟩ <;> decide +kernel

/-- The choices of window 4 as pairs of present vertices are the rows of `lateTable4`. -/
theorem lateAut4_trans_pairs (f : Fin 41) :
    (transOfTable 4 41 lateTable4 f).map
      (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), p.2.val)) = lateTable4.getD f.val [] := by
  revert f; decide +kernel

/-- The choices of window 5 as pairs of present vertices are the rows of `lateTable5`. -/
theorem lateAut5_trans_pairs (f : Fin 159) :
    (transOfTable 5 159 lateTable5 f).map
      (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), p.2.val)) = lateTable5.getD f.val [] := by
  revert f; decide +kernel

/-- The field `aut_eq` of `Represents` for window 4, from an index table with the rows of
`lateTable4` and the spur targets of `lateSpur4`. -/
theorem lateAut4_tables (T : TSPCheck.Upper.AutTables) (hN : T.nF = 41)
    (hch : ∀ f < 41, T.choices f = lateTable4.getD f [])
    (hsp : ∀ (f : ℕ) (hf : f < 41), T.spur f = (spurOfTable 41 lateSpur4 ⟨f, hf⟩).map Fin.val) :
    ∃ e : lateAut4.F ≃ Fin T.nF,
      (∀ f, (lateAut4.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut4.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val :=
  autOfTables_aut_eq T hN (fun f => (lateAut4_trans_pairs f).trans (hch f.val f.isLt).symm)
    (fun f => (hsp f.val f.isLt).symm)

/-- The field `aut_eq` of `Represents` for window 5, from an index table with the rows of
`lateTable5` and the spur targets of `lateSpur5`. -/
theorem lateAut5_tables (T : TSPCheck.Upper.AutTables) (hN : T.nF = 159)
    (hch : ∀ f < 159, T.choices f = lateTable5.getD f [])
    (hsp : ∀ (f : ℕ) (hf : f < 159),
      T.spur f = (spurOfTable 159 lateSpur5 ⟨f, hf⟩).map Fin.val) :
    ∃ e : lateAut5.F ≃ Fin T.nF,
      (∀ f, (lateAut5.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut5.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val :=
  autOfTables_aut_eq T hN (fun f => (lateAut5_trans_pairs f).trans (hch f.val f.isLt).symm)
    (fun f => (hsp f.val f.isLt).symm)

/-- The field `aut_eq` of `Represents` for window 4 from the index tables
`autTablesOf 4 41 lateTable4 lateSpur4`. -/
theorem lateAut4_tables_of_eq (T : TSPCheck.Upper.AutTables)
    (hT : T = autTablesOf 4 41 lateTable4 lateSpur4) :
    ∃ e : lateAut4.F ≃ Fin T.nF,
      (∀ f, (lateAut4.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut4.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val := by
  subst hT
  have hlen : lateTable4.length = 41 := by decide
  exact lateAut4_tables _ rfl (fun f hf => autTablesOf_choices _ _ _ _ (hlen ▸ hf))
    (fun f hf => autTablesOf_spur _ _ _ _ f hf)

/-- The field `aut_eq` of `Represents` for window 5 from the index tables
`autTablesOf 5 159 lateTable5 lateSpur5`. -/
theorem lateAut5_tables_of_eq (T : TSPCheck.Upper.AutTables)
    (hT : T = autTablesOf 5 159 lateTable5 lateSpur5) :
    ∃ e : lateAut5.F ≃ Fin T.nF,
      (∀ f, (lateAut5.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut5.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val := by
  subst hT
  have hlen : lateTable5.length = 159 := by decide
  exact lateAut5_tables _ rfl (fun f hf => autTablesOf_choices _ _ _ _ (hlen ▸ hf))
    (fun f hf => autTablesOf_spur _ _ _ _ f hf)

end TSPConstant
