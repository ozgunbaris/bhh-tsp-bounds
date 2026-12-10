/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Radii
import TSPConstant.Geom.Union4

/-!
# Soundness of the intersection tables of a cell

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: the areas that
`Mbar.cellVal` uses for Proposition 8.32 (`prop:Mcells`, paper:2310-2383) and Lemma 8.28. The
code `Mbar.code e J` of the sites `J` and the sign pattern `e` names the disks of
`Mbar.codeDisks` (`codeDisks_spec`), and `nIv_sound` shows that `Mbar.nIv` encloses
`N(J) = |⋂_{j ∈ J} X_j \ B(o, 1)|`, from the enclosures of Lemma A.1 (`interIv_sound`).
`set_toMD` identifies `X_j \ B(o, 1)` with the set `A^ε_j` of the disks `toMD`.
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 TSPCheck.Mbar DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-! ## The disks of an intersection code -/

/-- The base-3 digit `j` of a code: `0` site absent, `1` lower disk, `2` upper disk. -/
def digit (c j : ℕ) : ℕ := (c / 3 ^ j) % 3

/-- One step of `Mbar.codeDisks`. -/
def cdStep (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) (acc : Option (List (Dk α))) (j : ℕ) :
    Option (List (Dk α)) :=
  match acc with
  | none => none
  | some ds =>
    let t := (c / 3 ^ j) % 3
    if t == 0 then some ds
    else if t == 1 then (if pres j then some (ds ++ [L j]) else none)
    else some (ds ++ [U j])

omit [DirArith α] [DirArithModel α] in
theorem codeDisks_eq (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) :
    codeDisks L U pres c = (List.range 3).foldl (cdStep L U pres c) (some []) := rfl

theorem interS_append (ds : List (Dk α)) (d : Dk α) :
    interS (ds ++ [d]) = interS ds ∩ dsk d := by
  ext z
  simp only [interS, List.mem_append, List.mem_singleton, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inl he), h d (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ e (he | rfl)
    exacts [h1 e he, h2]

/-- The meaning of the fold of `codeDisks` over a list of sites. -/
theorem cdFold_spec (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) :
    ∀ (js : List ℕ) (ds0 : List (Dk α)),
    (∀ ds, js.foldl (cdStep L U pres c) (some ds0) = some ds →
      interS ds = interS ds0 ∩ {z | ∀ j ∈ js, (digit c j = 1 → z ∈ dsk (L j)) ∧
        (digit c j = 2 → z ∈ dsk (U j))} ∧
      ∀ d ∈ ds, d ∈ ds0 ∨ ∃ j ∈ js, (digit c j = 1 ∧ pres j = true ∧ d = L j) ∨ d = U j) ∧
    (js.foldl (cdStep L U pres c) (some ds0) = none →
      ∃ j ∈ js, digit c j = 1 ∧ pres j = false) := by
  intro js
  induction js with
  | nil =>
    intro ds0
    refine ⟨fun ds h => ?_, fun h => by simp at h⟩
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    refine ⟨?_, fun d hd => Or.inl hd⟩
    ext z
    simp
  | cons j js ih =>
    intro ds0
    have hfold_none : ∀ js' : List ℕ, js'.foldl (cdStep L U pres c) none = none := by
      intro js'
      induction js' with
      | nil => rfl
      | cons k ks ihk => simpa [List.foldl_cons, cdStep] using ihk
    have hd3 : digit c j < 3 := Nat.mod_lt _ (by norm_num)
    simp only [List.foldl_cons]
    by_cases h0 : digit c j = 0
    · have hs : cdStep L U pres c (some ds0) j = some ds0 := by
        simp [cdStep, digit] at h0 ⊢
        simp [h0]
      rw [hs]
      obtain ⟨ih1, ih2⟩ := ih ds0
      refine ⟨fun ds h => ?_, fun h => ?_⟩
      · obtain ⟨e1, e2⟩ := ih1 ds h
        refine ⟨?_, fun d hd => (e2 d hd).imp id fun ⟨k, hk, hk'⟩ =>
          ⟨k, List.mem_cons_of_mem _ hk, hk'⟩⟩
        rw [e1]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, h0]
        simp
      · obtain ⟨k, hk, hk'⟩ := ih2 h
        exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
    by_cases h1 : digit c j = 1
    · by_cases hp : pres j = true
      · have hs : cdStep L U pres c (some ds0) j = some (ds0 ++ [L j]) := by
          simp [cdStep, digit] at h1 ⊢
          simp [h1, hp]
        rw [hs]
        obtain ⟨ih1, ih2⟩ := ih (ds0 ++ [L j])
        refine ⟨fun ds h => ?_, fun h => ?_⟩
        · obtain ⟨e1, e2⟩ := ih1 ds h
          refine ⟨?_, fun d hd => ?_⟩
          · rw [e1, interS_append]
            ext z
            simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, h1]
            norm_num
            tauto
          · rcases e2 d hd with hd' | ⟨k, hk, hk'⟩
            · rcases List.mem_append.1 hd' with hd'' | hd''
              · exact Or.inl hd''
              · simp only [List.mem_singleton] at hd''
                exact Or.inr ⟨j, List.mem_cons_self, Or.inl ⟨h1, hp, hd''⟩⟩
            · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
        · obtain ⟨k, hk, hk'⟩ := ih2 h
          exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
      · have hs : cdStep L U pres c (some ds0) j = none := by
          simp [cdStep, digit] at h1 ⊢
          simp [h1, hp]
        rw [hs, hfold_none]
        refine ⟨fun ds h => by simp at h, fun _ => ⟨j, List.mem_cons_self, h1, by simpa using hp⟩⟩
    · have h2 : digit c j = 2 := by omega
      have hs : cdStep L U pres c (some ds0) j = some (ds0 ++ [U j]) := by
        simp [cdStep, digit] at h2 ⊢
        simp [h2]
      rw [hs]
      obtain ⟨ih1, ih2⟩ := ih (ds0 ++ [U j])
      refine ⟨fun ds h => ?_, fun h => ?_⟩
      · obtain ⟨e1, e2⟩ := ih1 ds h
        refine ⟨?_, fun d hd => ?_⟩
        · rw [e1, interS_append]
          ext z
          simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, h2]
          norm_num
          tauto
        · rcases e2 d hd with hd' | ⟨k, hk, hk'⟩
          · rcases List.mem_append.1 hd' with hd'' | hd''
            · exact Or.inl hd''
            · simp only [List.mem_singleton] at hd''
              exact Or.inr ⟨j, List.mem_cons_self, Or.inr hd''⟩
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
      · obtain ⟨k, hk, hk'⟩ := ih2 h
        exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

omit [DirArithModel α] in
/-- The fold keeps the disks found before it and adds one for each nonzero digit. -/
theorem cdFold_length (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) :
    ∀ (js : List ℕ) (ds0 ds : List (Dk α)), js.foldl (cdStep L U pres c) (some ds0) = some ds →
      ds0.length ≤ ds.length ∧ ((∃ j ∈ js, digit c j ≠ 0) → ds0.length < ds.length) := by
  intro js
  induction js with
  | nil =>
    intro ds0 ds h
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  | cons j js ih =>
    intro ds0 ds h
    have hfold_none : ∀ js' : List ℕ, js'.foldl (cdStep L U pres c) none = none := by
      intro js'
      induction js' with
      | nil => rfl
      | cons k ks ihk => simpa [List.foldl_cons, cdStep] using ihk
    simp only [List.foldl_cons] at h
    by_cases h0 : digit c j = 0
    · have hs : cdStep L U pres c (some ds0) j = some ds0 := by
        simp [cdStep, digit] at h0 ⊢
        simp [h0]
      rw [hs] at h
      obtain ⟨e1, e2⟩ := ih ds0 ds h
      refine ⟨e1, fun ⟨k, hk, hk'⟩ => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd h0 hk'
      · exact e2 ⟨k, hk, hk'⟩
    · have : ∃ d, cdStep L U pres c (some ds0) j = some (ds0 ++ [d]) ∨
          cdStep L U pres c (some ds0) j = none := by
        simp only [cdStep, digit] at h0 ⊢
        split_ifs <;> simp_all
      obtain ⟨d, hd | hd⟩ := this
      · rw [hd] at h
        obtain ⟨e1, -⟩ := ih _ ds h
        simp only [List.length_append, List.length_singleton] at e1
        exact ⟨by omega, fun _ => by omega⟩
      · rw [hd, hfold_none] at h
        simp at h

/-- **The disks of a code** (`Mbar.codeDisks`): the intersection of the disks of the nonzero
digits, or `none` when a lower disk of a digit `1` is absent. -/
theorem codeDisks_spec (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) :
    (∀ ds, codeDisks L U pres c = some ds →
      interS ds = {z | ∀ j < 3, (digit c j = 1 → z ∈ dsk (L j)) ∧
        (digit c j = 2 → z ∈ dsk (U j))} ∧
      (∀ d ∈ ds, ∃ j < 3, (digit c j = 1 ∧ pres j = true ∧ d = L j) ∨ d = U j) ∧
      ((∃ j < 3, digit c j ≠ 0) → ds ≠ [])) ∧
    (codeDisks L U pres c = none → ∃ j < 3, digit c j = 1 ∧ pres j = false) := by
  rw [codeDisks_eq]
  obtain ⟨h1, h2⟩ := cdFold_spec L U pres c (List.range 3) []
  refine ⟨fun ds h => ?_, fun h => ?_⟩
  · obtain ⟨e1, e2⟩ := h1 ds h
    obtain ⟨-, e3⟩ := cdFold_length L U pres c (List.range 3) [] ds h
    refine ⟨?_, fun d hd => ?_, fun ⟨j, hj, hj'⟩ => ?_⟩
    · rw [e1]
      ext z
      simp [interS, List.mem_range]
    · rcases e2 d hd with hd' | ⟨j, hj, hj'⟩
      · simp at hd'
      · exact ⟨j, List.mem_range.1 hj, hj'⟩
    · have := e3 ⟨j, List.mem_range.2 hj, hj'⟩
      intro h0
      simp [h0] at this
  · obtain ⟨j, hj, hj'⟩ := h2 h
    exact ⟨j, List.mem_range.1 hj, hj'⟩

omit [DirArith α] [DirArithModel α] in
/-- A fold that ends with disks met every lower disk of a digit `1`. -/
theorem cdFold_pres (L U : ℕ → Dk α) (pres : ℕ → Bool) (c : ℕ) :
    ∀ (js : List ℕ) (ds0 ds : List (Dk α)), js.foldl (cdStep L U pres c) (some ds0) = some ds →
      ∀ j ∈ js, digit c j = 1 → pres j = true := by
  intro js
  induction js with
  | nil => intro ds0 ds h j hj; simp at hj
  | cons j js ih =>
    intro ds0 ds h k hk hd
    have hfold_none : ∀ js' : List ℕ, js'.foldl (cdStep L U pres c) none = none := by
      intro js'
      induction js' with
      | nil => rfl
      | cons k ks ihk => simpa [List.foldl_cons, cdStep] using ihk
    simp only [List.foldl_cons] at h
    cases hs : cdStep L U pres c (some ds0) j with
    | none => rw [hs, hfold_none] at h; simp at h
    | some ds1 =>
      rw [hs] at h
      rcases List.mem_cons.1 hk with rfl | hk
      · by_contra hp
        simp only [Bool.not_eq_true] at hp
        simp only [digit] at hd
        simp [cdStep, hd, hp] at hs
      · exact ih ds1 ds h k hk hd

omit [DirArith α] [DirArithModel α] in
theorem codeDisks_pres (L U : ℕ → Dk α) (pres : ℕ → Bool) {c : ℕ} {ds : List (Dk α)}
    (h : codeDisks L U pres c = some ds) {j : ℕ} (hj : j < 3) (hd : digit c j = 1) :
    pres j = true := by
  rw [codeDisks_eq] at h
  exact cdFold_pres L U pres c _ [] ds h j (List.mem_range.2 hj) hd

omit [DirArithModel α] in
theorem interTables_getD (L U : ℕ → Dk α) (pres : ℕ → Bool) {c : ℕ} (hc : c < 27) :
    ((codeDisks L U pres c = none ∨ codeDisks L U pres c = some []) →
      (interTables L U pres).getD c (Ival.zero, Ival.zero) = (Ival.zero, Ival.zero)) ∧
    ∀ d ds, codeDisks L U pres c = some (d :: ds) →
      (interTables L U pres).getD c (Ival.zero, Ival.zero) = (interIv (d :: ds),
        interIv (⟨DirArith.zeroDn, DirArith.zeroDn, DirArith.ofDyadicDn 1 0⟩ :: d :: ds)) := by
  refine ⟨fun h => ?_, fun d ds h => ?_⟩
  · rcases h with h | h <;> simp [interTables, List.getD_eq_getElem?_getD, hc, h]
  · simp [interTables, List.getD_eq_getElem?_getD, hc, h]

/-- The digits of the code of the sites `J` and the pattern `e`. -/
theorem digit_code {J : List ℕ}
    (hJ : J ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]) (e : ℕ) {j : ℕ}
    (hj : j < 3) : digit (Mbar.code e J) j = if j ∈ J then 1 + (e >>> j) % 2 else 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
  interval_cases j <;>
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [digit, Mbar.code, List.foldl_cons, List.foldl_nil, List.mem_cons, List.not_mem_nil,
    Nat.shiftRight_eq_div_pow] <;>
  norm_num <;> omega

/-- The real lower disk of site `j` (empty when absent). -/
def lowS (L : ℕ → Dk α) (pres : ℕ → Bool) (j : ℕ) : Set Pt := if pres j then dsk (L j) else ∅

/-- The real disk of site `j` for the pattern `e` (bit `j` of `e`: `1` upper, `0` lower). -/
def Xe (L U : ℕ → Dk α) (pres : ℕ → Bool) (e j : ℕ) : Set Pt :=
  if (e >>> j) % 2 = 1 then dsk (U j) else lowS L pres j

theorem code_lt {J : List ℕ} (hJ : J ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]])
    (e : ℕ) : Mbar.code e J < 27 := by
  have b0 : e / 2 ^ 0 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have b1 : e / 2 ^ 1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have b2 : e / 2 ^ 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Mbar.code, List.foldl_cons, List.foldl_nil, Nat.shiftRight_eq_div_pow] <;>
  omega

theorem mem_of_J {J : List ℕ} (hJ : J ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]])
    {j : ℕ} (h : j ∈ J) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h <;> omega

theorem volume_interS_ne_top {d : Dk α} {ds : List (Dk α)} : volume (interS (d :: ds)) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ hz => hz d List.mem_cons_self) (WP_N3a.volume_cdisk_ne_top _ _)

/-- **Enclosure of `N(J) = |⋂_{j ∈ J} X_j \ B(o,1)|`** by `Mbar.nIv`: the table of `P(J)` and
`Q(J)` from `Union4.interIv` (Lemma A.1). -/
theorem nIv_sound {L U : ℕ → Dk α} {pres : ℕ → Bool} {J : List ℕ}
    (hJ : J ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]) (e : ℕ)
    (hL : ∀ j < 3, pres j = true → 0 ≤ val (L j).r) (hU : ∀ j < 3, 0 ≤ val (U j).r)
    (h0 : val (DirArith.zeroDn : α) = 0) (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) :
    Encl (nIv (interTables L U pres) e J)
      (area ({z | ∀ j ∈ J, z ∈ Xe L U pres e j} \ cdisk (0, 0) 1)) := by
  have hc := code_lt hJ e
  have hdig := fun j (hj : j < 3) => digit_code hJ e hj
  have hb : ∀ j, (e >>> j) % 2 = 0 ∨ (e >>> j) % 2 = 1 := fun j => Nat.mod_two_eq_zero_or_one _
  have hJne : ∃ j < 3, digit (Mbar.code e J) j ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, j ∈ J := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine ⟨j, mem_of_J hJ hj, ?_⟩
    rw [hdig j (mem_of_J hJ hj), ite_eq_left_of_eq_true _ _ (eq_true hj)]
    omega
  obtain ⟨hs1, hs2⟩ := codeDisks_spec L U pres (Mbar.code e J)
  obtain ⟨hT1, hT2⟩ := interTables_getD L U pres hc
  unfold nIv
  dsimp only
  rcases hcd : codeDisks L U pres (Mbar.code e J) with _ | ⟨_ | ⟨d, ds⟩⟩
  · -- a lower disk of the code is absent: the set is empty
    rw [hT1 (Or.inl hcd)]
    obtain ⟨j, hj, hd1, hp⟩ := hs2 hcd
    rw [hdig j hj] at hd1
    have hjJ : j ∈ J := by by_contra h; rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hd1; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hjJ)] at hd1
    have hX : Xe L U pres e j = ∅ := by
      have hb0 : (e >>> j) % 2 ≠ 1 := by omega
      simp [Xe, hb0, lowS, hp]
    have hS : {z | ∀ j ∈ J, z ∈ Xe L U pres e j} \ cdisk (0, 0) 1 = ∅ := by
      ext z
      simp only [mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz
      have := hz j hjJ
      rw [hX] at this
      simp at this
    rw [hS]
    exact (Encl.zero.sub Encl.zero).congr (by simp [area])
  · exact absurd rfl ((hs1 [] hcd).2.2 hJne)
  · rw [hT2 d ds hcd]
    obtain ⟨e1, e2, -⟩ := hs1 _ hcd
    have hpres : ∀ j < 3, digit (Mbar.code e J) j = 1 → pres j = true :=
      fun j hj hd => codeDisks_pres L U pres hcd hj hd
    have hr : ∀ d' ∈ d :: ds, 0 ≤ val d'.r := by
      intro d' hd'
      obtain ⟨j, hj, ⟨hd1, hp, rfl⟩ | rfl⟩ := e2 d' hd'
      exacts [hL j hj hp, hU j hj]
    have hS : interS (d :: ds) = {z | ∀ j ∈ J, z ∈ Xe L U pres e j} := by
      rw [e1]
      ext z
      simp only [mem_ofPred_eq]
      constructor
      · intro hz j hjJ
        have hj := mem_of_J hJ hjJ
        have h := hz j hj
        rw [hdig j hj, ite_eq_left_of_eq_true _ _ (eq_true hjJ)] at h
        rcases hb j with hb' | hb'
        · have hp := hpres j hj (by rw [hdig j hj, ite_eq_left_of_eq_true _ _ (eq_true hjJ), hb'])
          simp only [Xe, hb', zero_ne_one, ↓reduceIte, lowS, hp]
          exact h.1 (by omega)
        · simp only [Xe, hb', ↓reduceIte]
          exact h.2 (by omega)
      · intro hz j hj
        rw [hdig j hj]
        by_cases hjJ : j ∈ J
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hjJ)]
          have h := hz j hjJ
          rcases hb j with hb' | hb'
          · have hp := hpres j hj (by rw [hdig j hj, ite_eq_left_of_eq_true _ _ (eq_true hjJ), hb'])
            simp only [Xe, hb', zero_ne_one, ↓reduceIte, lowS, hp] at h
            exact ⟨fun _ => h, fun h2 => by omega⟩
          · simp only [Xe, hb', ↓reduceIte] at h
            exact ⟨fun h2 => by omega, fun _ => h⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjJ)]
          exact ⟨fun h => by omega, fun h => by omega⟩
    have hB : dsk (⟨DirArith.zeroDn, DirArith.zeroDn, DirArith.ofDyadicDn 1 0⟩ : Dk α) =
        cdisk (0, 0) 1 := by
      simp [dsk, ctr, h0, h1]
    have hQ : interS ((⟨DirArith.zeroDn, DirArith.zeroDn, DirArith.ofDyadicDn 1 0⟩ : Dk α) ::
        d :: ds) = interS (d :: ds) ∩ cdisk (0, 0) 1 := by
      ext z
      simp only [interS, List.mem_cons, mem_ofPred_eq, mem_inter_iff, forall_eq_or_imp, hB]
      tauto
    have hr' : ∀ d' ∈ (⟨DirArith.zeroDn, DirArith.zeroDn, DirArith.ofDyadicDn 1 0⟩ : Dk α) ::
        d :: ds, 0 ≤ val d'.r := by
      intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · simp [h1]
      · exact hr d' hd'
    refine ((interIv_sound hr).sub (interIv_sound hr')).congr ?_
    rw [hQ, ← area_diff (WP_N3a.measurableSet_cdisk _ _) volume_interS_ne_top, hS]

/-! ## The sets of a cell and their Venn atoms -/

/-- The sign pattern of the integer `e < 8`: bit `j` of `e` selects the upper disk of site `j`. -/
def eF (e : ℕ) : Fin 3 → Bool := fun j => (e >>> j.val) % 2 == 1

theorem cdisk_neg (p : Pt) : cdisk p (-1) = ∅ := by
  ext q
  simp only [cdisk, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  linarith [BHHBounds.euclidDist_nonneg q p]

/-- The set `A^ε_j` of the disks `toMD` is the real disk of `Xe` outside `B(o, 1)`. -/
theorem set_toMD (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) (j : Fin 3) :
    (toMD a1x a1y a2x a2y R).set (eF e) j =
      Xe (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α))
        (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)) R.pres e j \
        cdisk (0, 0) 1 := by
  unfold MDisks.set Xe lowS
  simp only [toMD, eF, beq_iff_eq]
  by_cases hb : (e >>> j.val) % 2 = 1
  · simp only [hb, ↓reduceIte]
    rfl
  · simp only [hb, ↓reduceIte]
    by_cases hp : R.pres j.val = true
    · simp only [hp, ↓reduceIte]
      rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, cdisk_neg]

theorem mem_nset {X : ℕ → Set Pt} {J : List ℕ} {z : Pt} :
    z ∈ {z | ∀ j ∈ J, z ∈ X j} \ cdisk (0, 0) 1 ↔
      (∀ j ∈ J, z ∈ X j) ∧ z ∉ cdisk (0, 0) 1 := by
  simp only [mem_sdiff, mem_ofPred_eq]


end

end WP_N8b

end TSPConstant
