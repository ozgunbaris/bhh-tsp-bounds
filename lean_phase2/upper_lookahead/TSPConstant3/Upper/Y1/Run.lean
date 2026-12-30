/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 3: the run of the revelation rule.

The rule of Theorem Y1 (`THEOREM_Y1_v2.md` Definition 6) on a sequence of decision configurations
`κs n` (the configuration revealed at the arrival step `n`) and spur classes `Js n` (the spur class
of the point designated at the step `n`), from the cell configuration `c0`:

* the threshold index `bestJY` minimises the bracket of (Y1), the choice `bestChoiceY` minimises
  `c̄(κ, σ) + V(f(σ), sh κ)`;
* the designated point is spurred (`spurNowY`) when the automaton allows a spur, the configuration
  has a row, and the spur class lies in `[1, J*]`;
* `lenStepY`: the lengths of the edges of the choice plus twice the doubled edge to the target.

The copy of phase 1's `Spur/StripSpur/Run.lean` (lines 290 to 550) for this rule: the run is a run
with spurs of the frontier automaton (`spurStepOKY`, by (A4), (A4')), so phase 1's
`WP_U6a.run_spur_sound` and the completion give the path (`exists_path_spurY`). The step and the
sequences are abstract here; `Y1/Strip.lean` (planned) reads them from a strip and its neighbours.
-/
import TSPConstant3.Upper.Y1.Basic
import TSPConstant.Upper.Spur.StripSpur.Run

open MeasureTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-! ## The minimising threshold index and choice -/

/-- The bracket of (Y1) for the threshold index `J` and the spur state `f'`. -/
def bracketY (s : Q.State) (κ : Q.R.DConf) (f' : Q.A.F) (J : ℕ) : ℝ :=
  (1 - Q.P.RJY κ J) * Q.bestValueY V s.1 κ + Q.P.RJY κ J * Q.bestValueY V f' κ + Q.P.ThetaJY κ J

theorem exists_bestJY (s : Q.State) (κ : Q.R.DConf) (f' : Q.A.F) :
    ∃ J ∈ Finset.range (Q.P.Nθ + 1), bracketY Q V s κ f' J =
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ (bracketY Q V s κ f') := by
  obtain ⟨J, hJ, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (Q.P.Nθ + 1)) ⟨0, by simp⟩
    (bracketY Q V s κ f')
  exact ⟨J, hJ, h.symm⟩

/-- A threshold index that minimises the bracket of (Y1). -/
def bestJY (s : Q.State) (κ : Q.R.DConf) (f' : Q.A.F) : ℕ := (exists_bestJY Q V s κ f').choose

theorem bestJY_le (s : Q.State) (κ : Q.R.DConf) (f' : Q.A.F) : bestJY Q V s κ f' ≤ Q.P.Nθ :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (exists_bestJY Q V s κ f').choose_spec.1)

theorem bracketY_bestJY (s : Q.State) (κ : Q.R.DConf) (f' : Q.A.F) :
    bracketY Q V s κ f' (bestJY Q V s κ f') =
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ (bracketY Q V s κ f') :=
  (exists_bestJY Q V s κ f').choose_spec.2

/-- An allowed choice of the frontier state `f` that minimises `c̄(κ, σ) + V(f(σ), sh κ)`. -/
def bestChoiceY (f : Q.A.F) (κ : Q.R.DConf) : List (Edge Q.R.w) × Q.A.F :=
  (WP_U3.exists_mem_listMin_eq
    (fun p : List (Edge Q.R.w) × Q.A.F => Q.choiceCostY κ p.1 + V (p.2, Q.R.shift κ))
    (Q.A.trans f) (Q.A.trans_ne f)).choose

theorem bestChoiceY_mem (f : Q.A.F) (κ : Q.R.DConf) : bestChoiceY Q V f κ ∈ Q.A.trans f :=
  (WP_U3.exists_mem_listMin_eq
    (fun p : List (Edge Q.R.w) × Q.A.F => Q.choiceCostY κ p.1 + V (p.2, Q.R.shift κ))
    (Q.A.trans f) (Q.A.trans_ne f)).choose_spec.1

theorem bestChoiceY_value (f : Q.A.F) (κ : Q.R.DConf) :
    Q.choiceCostY κ (bestChoiceY Q V f κ).1 + V ((bestChoiceY Q V f κ).2, Q.R.shift κ) =
      Q.bestValueY V f κ :=
  (WP_U3.exists_mem_listMin_eq
    (fun p : List (Edge Q.R.w) × Q.A.F => Q.choiceCostY κ p.1 + V (p.2, Q.R.shift κ))
    (Q.A.trans f) (Q.A.trans_ne f)).choose_spec.2

/-! ## One step of the rule -/

/-- The frontier state after the spur, when the designated point of the decision configuration `κ`
with spur class `J` is spurred: the state allows a spur, `κ` has a row, and `1 ≤ J ≤ J*`. -/
def spurNowY (s : Q.State) (κ : Q.R.DConf) (J : ℕ) : Option Q.A.F :=
  match Q.A.spurTo s.1, Q.P.rowY κ with
  | some f', some _ => if 1 ≤ J ∧ J ≤ bestJY Q V s κ f' then some f' else none
  | _, _ => none

/-- The choice of one step (with the next frontier state). -/
def stepChoiceY (s : Q.State) (κ : Q.R.DConf) (J : ℕ) : List (Edge Q.R.w) × Q.A.F :=
  match spurNowY Q V s κ J with
  | some f' => bestChoiceY Q V f' κ
  | none => bestChoiceY Q V s.1 κ

/-- The next decision state. -/
def stepY (s : Q.State) (κ : Q.R.DConf) (J : ℕ) : Q.State :=
  ((stepChoiceY Q V s κ J).2, Q.R.shift κ)

theorem spurNowY_some {s : Q.State} {κ : Q.R.DConf} {J : ℕ} {f' : Q.A.F}
    (h : spurNowY Q V s κ J = some f') :
    Q.A.spurTo s.1 = some f' ∧ (∃ ρ, Q.P.rowY κ = some ρ) ∧ 1 ≤ J ∧ J ≤ Q.P.Nθ ∧
      J ≤ bestJY Q V s κ f' := by
  unfold spurNowY at h
  rcases h1 : Q.A.spurTo s.1 with _ | f₀
  · rw [h1] at h
    exact absurd h (by simp)
  rcases h2 : Q.P.rowY κ with _ | ρ
  · rw [h1, h2] at h
    exact absurd h (by simp)
  rw [h1, h2] at h
  dsimp only at h
  split_ifs at h with h3
  obtain rfl := Option.some.inj h
  have hJ := bestJY_le Q V s κ f₀
  exact ⟨rfl, ⟨ρ, rfl⟩, h3.1, h3.2.trans hJ, h3.2⟩

/-- Without a spur state or a row, no spur. -/
theorem spurNowY_eq_none {s : Q.State} {κ : Q.R.DConf} (J : ℕ)
    (h : Q.A.spurTo s.1 = none ∨ Q.P.rowY κ = none) : spurNowY Q V s κ J = none := by
  unfold spurNowY
  rcases h with h | h
  · rw [h]
  · rcases Q.A.spurTo s.1 with _ | f' <;> rw [h]

/-- With a spur state and a row, the designated point is spurred exactly for `1 ≤ J ≤ J*`. -/
theorem spurNowY_of_some {s : Q.State} {κ : Q.R.DConf} {f' : Q.A.F} {ρ : ℤ × ℕ}
    (hf : Q.A.spurTo s.1 = some f') (hρ : Q.P.rowY κ = some ρ) (J : ℕ) :
    spurNowY Q V s κ J = if 1 ≤ J ∧ J ≤ bestJY Q V s κ f' then some f' else none := by
  unfold spurNowY
  rw [hf, hρ]

/-! ## The run -/

/-- The decision states of the run from the cell configuration `c0`. -/
def runStateY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) : ℕ → Q.State
  | 0 => (Q.A.start, c0)
  | n + 1 => stepY Q V (runStateY c0 κs Js n) (κs n) (Js n)

/-- The frontier state after the spur at the step `n`, if the designated point is spurred. -/
def runSpurY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) : Option Q.A.F :=
  spurNowY Q V (runStateY Q V c0 κs Js n) (κs n) (Js n)

/-- The choice of the step `n`. -/
def runChoiceY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    List (Edge Q.R.w) × Q.A.F :=
  stepChoiceY Q V (runStateY Q V c0 κs Js n) (κs n) (Js n)

/-- The cost of the step `n`: the edges of the choice at the arrival of the vertex `w + n`, plus
twice the doubled edge from the designated vertex `w + n - d` to the point `z` if it is spurred. -/
def lenStepY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (pt : ℕ → Pt) (z : Pt) (n : ℕ) :
    ℝ :=
  WP_U3.choiceLen pt (Q.R.w - 1 + n) (runChoiceY Q V c0 κs Js n).1 +
    if (runSpurY Q V c0 κs Js n).isSome then 2 * euclidDist (pt (Q.R.w + n - Q.P.d)) z else 0

theorem runStateY_succ (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    runStateY Q V c0 κs Js (n + 1) = ((runChoiceY Q V c0 κs Js n).2, Q.R.shift (κs n)) := rfl

theorem runStateY_snd (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    (runStateY Q V c0 κs Js (n + 1)).2 = Q.R.shift (κs n) := rfl

theorem runChoiceY_mem (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    ∃ f, runChoiceY Q V c0 κs Js n ∈ Q.A.trans f := by
  unfold runChoiceY stepChoiceY
  rcases spurNowY Q V (runStateY Q V c0 κs Js n) (κs n) (Js n) with _ | f'
  · exact ⟨_, bestChoiceY_mem Q V _ _⟩
  · exact ⟨_, bestChoiceY_mem Q V _ _⟩

theorem lenStepY_nonneg (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (pt : ℕ → Pt) (z : Pt)
    (n : ℕ) : 0 ≤ lenStepY Q V c0 κs Js pt z n := by
  unfold lenStepY
  refine add_nonneg (WP_U3.choiceLen_nonneg _ _ _) ?_
  split_ifs
  · exact mul_nonneg zero_le_two (BHHBounds.euclidDist_nonneg _ _)
  · exact le_rfl

/-! ## The path with spurs -/

/-- The spurred window label of the step `n` (the designated label `d - 1`), if any. -/
def spurOptY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) : Option (Fin Q.R.w) :=
  (runSpurY Q V c0 κs Js n).map fun _ =>
    ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩

/-- The vertices spurred in the first `M` steps. -/
def spurVertsY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (M : ℕ) : List ℕ :=
  WP_U6a.spurList (spurOptY Q V c0 κs Js) M

theorem mem_spurVertsY {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {Js : ℕ → ℕ} {M u : ℕ} :
    u ∈ spurVertsY Q V c0 κs Js M ↔
      ∃ m < M, (runSpurY Q V c0 κs Js m).isSome ∧ u = Q.R.w + m - Q.P.d := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  unfold spurVertsY
  rw [WP_U6c.mem_spurList]
  constructor
  · rintro ⟨m, hm, i, h1, h2⟩
    unfold spurOptY at h1
    rcases h : runSpurY Q V c0 κs Js m with _ | f'
    · rw [h] at h1
      exact absurd h1 (by simp)
    · rw [h] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      refine ⟨m, hm, by rw [h]; rfl, ?_⟩
      rw [h2, ← h1]
      dsimp only
      omega
  · rintro ⟨m, hm, h1, h2⟩
    obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp h1
    refine ⟨m, hm, ⟨Q.P.d - 1, by omega⟩, by unfold spurOptY; rw [hf']; rfl, ?_⟩
    rw [h2]
    dsimp only
    omega

theorem sum_spurVertsY {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {Js : ℕ → ℕ} (f : ℕ → ℝ) (M : ℕ) :
    ((spurVertsY Q V c0 κs Js M).map f).sum =
      ∑ m ∈ range M, if (runSpurY Q V c0 κs Js m).isSome then f (Q.R.w + m - Q.P.d) else 0 := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  induction M with
  | zero => simp [spurVertsY, WP_U6a.spurList]
  | succ M ih =>
    unfold spurVertsY at ih ⊢
    rw [WP_U6a.spurList, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    congr 1
    unfold spurOptY
    rcases runSpurY Q V c0 κs Js M with _ | f'
    · simp
    · simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Option.isSome_some, ite_true]
      congr 1
      omega

/-- One step of the run is a step with spurs of the frontier automaton (WP-U6a's `SpurStepOK`), by
the soundness (A4), (A4') of the automaton. -/
theorem spurStepOKY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    WP_U6a.SpurStepOK (Q.A.label (runStateY Q V c0 κs Js n).1)
      (Q.A.label (runStateY Q V c0 κs Js (n + 1)).1) (spurOptY Q V c0 κs Js n)
      (runChoiceY Q V c0 κs Js n).1 := by
  rw [runStateY_succ]
  unfold spurOptY
  rcases h : runSpurY Q V c0 κs Js n with _ | f'
  · have hc : runChoiceY Q V c0 κs Js n = bestChoiceY Q V (runStateY Q V c0 κs Js n).1 (κs n) := by
      unfold runChoiceY stepChoiceY
      unfold runSpurY at h
      rw [h]
    simp only [Option.map_none]
    unfold WP_U6a.SpurStepOK
    rw [hc]
    exact Q.sound.1 _ _ (bestChoiceY_mem Q V _ _)
  · obtain ⟨hsp, -, -, -, -⟩ := spurNowY_some Q V h
    obtain ⟨hd, hiso, hlab⟩ := Q.sound.2.1 _ _ hsp
    have hc : runChoiceY Q V c0 κs Js n = bestChoiceY Q V f' (κs n) := by
      unfold runChoiceY stepChoiceY
      unfold runSpurY at h
      rw [h]
    simp only [Option.map_some]
    unfold WP_U6a.SpurStepOK
    dsimp only
    refine ⟨hiso, ?_⟩
    rw [← hlab, hc]
    exact Q.sound.1 f' _ (bestChoiceY_mem Q V f' _)

theorem choiceLen_eqY (pt : ℕ → Pt) (n : ℕ) (ch : List (Edge Q.R.w)) :
    WP_U3.choiceLen pt (Q.R.w - 1 + n) ch =
      (ch.map fun e => euclidDist (pt (Q.R.w + n - e.1.1.val)) (pt (Q.R.w + n - e.1.2.val))).sum := by
  unfold WP_U3.choiceLen
  rw [show Q.R.w - 1 + n + 1 = Q.R.w + n by have := Q.R.w_pos; omega]

/-- **The path with spurs** (Proposition Y1.11(i) and Step 4 of its proof, as phase 1's
`exists_path_spur`): the run of `M` steps, completed by at most `w - 1` edges between window
vertices, is a path through the vertices `0, ..., w + M - 1` that are not spurred; it starts at
`0`, ends at one of the last `w` vertices, and its length plus twice the doubled edges to the
points `zt u` is at most the costs of the `M` steps plus `(w - 1) B`. -/
theorem exists_path_spurY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (pt zt : ℕ → Pt)
    (M : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b : Fin Q.R.w,
      euclidDist (pt (Q.R.w - 1 + M - a.val)) (pt (Q.R.w - 1 + M - b.val)) ≤ B) :
    ∃ (P : List ℕ) (hne : P ≠ []),
      (P ++ spurVertsY Q V c0 κs Js M).Perm (List.range (Q.R.w + M)) ∧
      P.head hne = 0 ∧ M ≤ P.getLast hne ∧
      BHHBounds.Upper.listPathLen (P.map pt) +
          2 * ((spurVertsY Q V c0 κs Js M).map fun u => euclidDist (pt u) (zt u)).sum ≤
        ∑ n ∈ range M, lenStepY Q V c0 κs Js pt (zt (Q.R.w + n - Q.P.d)) n +
          ((Q.R.w : ℝ) - 1) * B := by
  have hw := Q.R.w_pos
  obtain ⟨L, F, hperm, hm, hlen⟩ := WP_U6a.run_spur_sound euclidDist BHHBounds.euclidDist_symm
    pt hw (fun n => Q.A.label (runStateY Q V c0 κs Js n).1)
    (fun n => (runChoiceY Q V c0 κs Js n).1) (spurOptY Q V c0 κs Js) Q.sound.2.2 M
    (fun m _ => spurStepOKY Q V c0 κs Js m)
  obtain ⟨path, hne, hpperm, hhead, ⟨i, hi⟩, hplen⟩ :=
    exists_completion_le euclidDist BHHBounds.euclidDist_symm pt hm hB0 hB
  refine ⟨path, hne, (hpperm.append_right _).trans hperm, hhead, ?_, ?_⟩
  · rw [hi]
    have := i.isLt
    omega
  · rw [BHHBounds.Upper.listPathLen_map_eq_pathLen, sum_spurVertsY, Finset.mul_sum]
    have hsum : ∑ n ∈ range M, lenStepY Q V c0 κs Js pt (zt (Q.R.w + n - Q.P.d)) n =
        F.len euclidDist pt + ∑ n ∈ range M, (if (runSpurY Q V c0 κs Js n).isSome then
          2 * euclidDist (pt (Q.R.w + n - Q.P.d)) (zt (Q.R.w + n - Q.P.d)) else 0) := by
      rw [hlen, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold lenStepY
      rw [choiceLen_eqY]
    have h2 : ∑ n ∈ range M, 2 * (if (runSpurY Q V c0 κs Js n).isSome then
          euclidDist (pt (Q.R.w + n - Q.P.d)) (zt (Q.R.w + n - Q.P.d)) else 0) =
        ∑ n ∈ range M, (if (runSpurY Q V c0 κs Js n).isSome then
          2 * euclidDist (pt (Q.R.w + n - Q.P.d)) (zt (Q.R.w + n - Q.P.d)) else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [h2, hsum]
    linarith

/-! ## The edges of a choice -/

/-- The largest number of edges of an allowed choice is at most this number. -/
def maxEdgesY : ℕ := ∑ f : Q.A.F, ((Q.A.trans f).map fun p => p.1.length).sum

theorem length_le_maxEdgesY {f : Q.A.F} {p : List (Edge Q.R.w) × Q.A.F} (hp : p ∈ Q.A.trans f) :
    p.1.length ≤ maxEdgesY Q := by
  unfold maxEdgesY
  calc p.1.length ≤ ((Q.A.trans f).map fun p => p.1.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hp)
    _ ≤ _ := Finset.single_le_sum (f := fun f : Q.A.F => ((Q.A.trans f).map fun p =>
        p.1.length).sum) (fun f _ => Nat.zero_le _) (Finset.mem_univ f)

/-- The edges of the choice of a step are at most `maxEdges (X + h)` long when the window
vertices have first coordinates in `[0, X]` and heights in `[0, h]`. -/
theorem choiceLen_runChoiceY_le (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (pt : ℕ → Pt)
    (n : ℕ) {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h)
    (hpt : ∀ k ≤ Q.R.w + n, (pt k).1 ∈ Icc 0 X ∧ (pt k).2 ∈ Icc 0 h) :
    WP_U3.choiceLen pt (Q.R.w - 1 + n) (runChoiceY Q V c0 κs Js n).1 ≤
      (maxEdgesY Q : ℝ) * (X + h) := by
  set ch := (runChoiceY Q V c0 κs Js n).1
  obtain ⟨f, hf⟩ := runChoiceY_mem Q V c0 κs Js n
  have hlen : (ch.length : ℝ) ≤ maxEdgesY Q := by exact_mod_cast length_le_maxEdgesY Q hf
  rw [choiceLen_eqY]
  have hb : ∀ e ∈ ch, euclidDist (pt (Q.R.w + n - e.1.1.val)) (pt (Q.R.w + n - e.1.2.val)) ≤
      X - 0 + h := by
    intro e _
    have h1 := hpt (Q.R.w + n - e.1.1.val) (Nat.sub_le _ _)
    have h2 := hpt (Q.R.w + n - e.1.2.val) (Nat.sub_le _ _)
    exact euclidDist_le_of_strip h1.1 h2.1 h1.2 h2.2
  have hs := List.sum_le_length_nsmul (ch.map fun e => euclidDist (pt (Q.R.w + n - e.1.1.val))
    (pt (Q.R.w + n - e.1.2.val))) (X - 0 + h) (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hb e he)
  rw [List.length_map, nsmul_eq_mul] at hs
  have hXh : 0 ≤ X + h := by linarith
  rw [sub_zero] at hs
  nlinarith

end Y1

end

end TSPConstant3
