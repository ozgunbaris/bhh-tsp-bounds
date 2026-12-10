/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Rule
import TSPConstant.Upper.Spur.Rule.Run
import TSPConstant.Upper.Spur.Pieces.Arrivals

/-!
# The rule with spurs on a strip and its neighbours

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Proposition 9.16 `ub:prop:spurstrip`,
Definition 9.15 `ub:def:spurrule`, Section 9.6). The strip is a sample `q` of an infinite
renewal strip (vertex `j` is `iPoint q j`, vertex `0` at `x = 0`), with the neighbours `rm` below
and `rp` above, each in the coordinates of its own strip.

* `rowAt`, `rowAt_spec`: the row `ρ_u` of a vertex from the classes ("Rows in terms of the
  state").
* `psiRel`, `pieceSet` (`pieceArea = volume pieceSet`), `qualAt`: the bound cost `ψ_p` of (9.5)
  and the neighbour points that qualify for a vertex at a level.
* `spurClass`, `tgtIdx`, `realJ`, `realTgt`: the spur class `J_u` (the least level with a
  qualifying neighbour vertex) and the target (the least qualifying vertex index).
* `runState`, `runSpur`, `runChoice`, `lenStep`: the rule with spurs of WP-U6a (`spurStep`) run
  on the class sequences and given spur classes, and the cost `ℓ` of one arrival step.
* `exists_path_spur`, `path_lenR`: the path with spurs (Proposition 9.16(i), (ii), Steps 4 and
  5), the field `path` of `WP_U6s.StripSpurBound`.
* `lenR_le`: the pointwise bound of one step (Step 6), the field `len_le`.
* `measurable_lenR`: the field `measurable_len`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)

noncomputable section

/-- A sample of an infinite renewal strip (gaps and heights). -/
abbrev Samp := (ℕ → ℝ) × (ℕ → ℝ)

/-- A sample of a strip and its two neighbours (below, above). -/
abbrev Samp3 := Samp × Samp × Samp

/-! ## Least elements and measurability through countable data -/

open Classical in
/-- The least `j` with `p j`, and `c` if there is none. -/
def natFindD (p : ℕ → Prop) (c : ℕ) : ℕ := if h : ∃ j, p j then Nat.find h else c

theorem natFindD_spec {p : ℕ → Prop} {c : ℕ} (h : ∃ j, p j) : p (natFindD p c) := by
  classical
  unfold natFindD
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem natFindD_le {p : ℕ → Prop} {c j : ℕ} (hj : p j) : natFindD p c ≤ j := by
  classical
  unfold natFindD
  rw [dite_eq_left ⟨j, hj⟩]
  exact Nat.find_min' _ hj

theorem natFindD_of_not {p : ℕ → Prop} {c : ℕ} (h : ¬∃ j, p j) : natFindD p c = c := by
  unfold natFindD
  rw [dite_eq_right h]

theorem natFindD_eq_iff {p : ℕ → Prop} {c j : ℕ} (h : ∃ j, p j) :
    natFindD p c = j ↔ p j ∧ ∀ i < j, ¬p i := by
  classical
  unfold natFindD
  rw [dite_eq_left h]
  exact Nat.find_eq_iff h

theorem natFindD_congr {p p' : ℕ → Prop} (h : ∀ j, p j ↔ p' j) (c : ℕ) :
    natFindD p c = natFindD p' c := by
  have : p = p' := funext fun j => propext (h j)
  rw [this]

theorem measurable_natFindD {Ω : Type*} [MeasurableSpace Ω] (p : Ω → ℕ → Prop)
    (hp : ∀ j, MeasurableSet {ω | p ω j}) (c : ℕ) :
    Measurable fun ω => natFindD (p ω) c := by
  refine measurable_to_countable' fun j => ?_
  have hex : MeasurableSet {ω | ∃ j, p ω j} := by
    have : {ω | ∃ j, p ω j} = ⋃ j, {ω | p ω j} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion hp
  have h : (fun ω => natFindD (p ω) c) ⁻¹' {j} =
      ({ω | p ω j} ∩ ⋂ i ∈ Finset.range j, {ω | p ω i}ᶜ) ∪
        ({ω | ∃ j, p ω j}ᶜ ∩ {_ω | c = j}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_range]
    by_cases hω : ∃ j, p ω j
    · rw [natFindD_eq_iff hω]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, fun i hi => h2 i hi⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨h1, fun i hi => h2 i hi⟩
        · exact absurd hω h1
    · rw [natFindD_of_not hω]
      constructor
      · intro h
        exact Or.inr ⟨hω, h⟩
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact absurd ⟨j, h1⟩ hω
        · exact h2
  rw [h]
  refine ((hp j).inter ?_).union (hex.compl.inter (MeasurableSet.const _))
  exact MeasurableSet.biInter (Finset.range j).countable_toSet fun i _ => (hp i).compl

/-- A function of countable data and of the sample is measurable when the data are measurable
and the function is measurable for every value of the data. -/
theorem measurable_of_data {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] {D : Ω → β} (hD : Measurable D)
    {F : β → Ω → γ} (hF : ∀ b, Measurable (F b)) : Measurable fun ω => F (D ω) ω :=
  (measurable_from_prod_countable_right (f := fun x : β × Ω => F x.1 x.2) hF).comp
    (hD.prodMk measurable_id)

/-- A set described through countable data is measurable when the data are measurable and the
set is measurable for every value of the data. -/
theorem measurableSet_of_data {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {D : Ω → β} (hD : Measurable D) {P : β → Ω → Prop}
    (hP : ∀ b, MeasurableSet {ω | P b ω}) : MeasurableSet {ω | P (D ω) ω} := by
  have : {ω | P (D ω) ω} = ⋃ b, (D ⁻¹' {b} ∩ {ω | P b ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun h => ⟨D ω, rfl, h⟩, fun ⟨b, hb, h⟩ => ?_⟩
    rw [hb]
    exact h
  rw [this]
  exact MeasurableSet.iUnion fun b => (hD (measurableSet_singleton b)).inter (hP b)

/-! ## Rows, pieces and qualification -/

variable (Q : SpurProblem)

/-- The row `ρ_u` of the vertex `u` (Section 9.6, "Rows in terms of the state"): the row of the
designated vertex at the arrival of the vertex `u + d`, computed from the classes `gs` of the
gaps and `ys` of the heights. -/
def rowAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u : ℕ) : Option (Row Q.G) :=
  Q.rowOf (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1)) (gs (u + Q.P.d - 1))

theorem mem_filter_any {α : Type*} {p : α → Prop} (inst : DecidablePred p) (s : Finset α)
    (a : α) : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

theorem ext_mem (c : Q.Config) :
    Q.ext c ≤ Q.P.E ∧ ∀ i ∈ Finset.Icc 1 (Q.ext c),
      Q.P.dir (c.2 ⟨Q.P.d - 1 - i, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) ≠
        Q.P.dir (c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) := by
  have key : ∀ s : Finset ℕ, s.Nonempty → (∀ e ∈ s, e ≤ Q.P.E ∧ ∀ i ∈ Finset.Icc 1 e,
      Q.P.dir (c.2 ⟨Q.P.d - 1 - i, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) ≠
        Q.P.dir (c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩)) →
      s.sup id ≤ Q.P.E ∧ ∀ i ∈ Finset.Icc 1 (s.sup id),
      Q.P.dir (c.2 ⟨Q.P.d - 1 - i, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) ≠
        Q.P.dir (c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) := by
    intro s hne hs
    obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup s hne id
    rw [heq]
    exact hs e he
  unfold SpurProblem.ext
  apply key
  · exact ⟨0, (mem_filter_any _ _ _).mpr ⟨by simp, fun i hi => absurd (Finset.mem_Icc.mp hi)
      (by omega)⟩⟩
  · intro e he
    rw [mem_filter_any, Finset.mem_range] at he
    exact ⟨by omega, he.2⟩

/-- The row of a vertex: its height class is the class of the vertex, its gap classes are the
classes of the gaps after the vertex, its extension is at most `E`, its direction is not `0`,
and the extension vertices have a different direction (Section 9.6). -/
theorem rowAt_spec {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u : ℕ} {ρ : Row Q.G}
    (h : rowAt Q gs ys u = some ρ) :
    ρ.b = ys u ∧ (∀ p : Fin (ρ.e + 1), ρ.gaps p = gs (u + p.val)) ∧ ρ.e ≤ Q.P.E ∧
      Q.P.dir ρ.b ≠ 0 ∧ ∀ i, 1 ≤ i → i ≤ ρ.e → Q.P.dir (ys (u + i)) ≠ Q.P.dir (ys u) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  unfold rowAt SpurProblem.rowOf at h
  simp only at h
  split_ifs at h with hdir
  obtain rfl := Option.some.inj h
  have hy : ∀ i (hi : i ≤ Q.P.d - 1),
      (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1)).2 ⟨Q.P.d - 1 - i, by omega⟩ = ys (u + i) := by
    intro i hi
    change ys (u + Q.P.d - 1 - (Q.P.d - 1 - i)) = ys (u + i)
    congr 1
    omega
  have hb : (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1)).2 ⟨Q.P.d - 1, by omega⟩ = ys u := by
    have := hy 0 (Nat.zero_le _)
    simpa using this
  obtain ⟨hext, hdirs⟩ := ext_mem Q (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1))
  refine ⟨hb, fun p => ?_, min_le_right _ _, hdir, fun i hi1 hie => ?_⟩
  · have hpe : p.val ≤ min (Q.ext (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1))) Q.P.E :=
      Nat.lt_succ_iff.mp p.isLt
    dsimp only
    unfold SpurProblem.gammaOf
    split_ifs with h0
    · congr 1
      simp only at h0
      omega
    · change gs (u + Q.P.d - 1 - 1 - (Q.P.d - 1 - p.val - 1)) = gs (u + p.val)
      congr 1
      simp only at h0
      omega
  · have hie' : i ≤ Q.ext (WP_U3.timeConfig Q gs ys (u + Q.P.d - 1)) :=
      le_trans hie (min_le_left _ _)
    have h1 := hdirs i (Finset.mem_Icc.mpr ⟨hi1, hie'⟩)
    rw [hy i (by omega), hb] at h1
    exact h1

/-- The bound cost `ψ_p` of (9.5) for the row `ρ` and the piece `p`, at the horizontal offset `x`
from the start of the piece and the distance `lam` from the common side. -/
def psiRel (ρ : Row Q.G) (p : Fin (ρ.e + 1)) (x lam : ℝ) : ℝ :=
  2 * Real.sqrt ((∑ i : Fin p.val, Q.G.classMean (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩) +
      x) ^ 2 + (∑ i : Fin p.val, Q.G.classVar (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩)) +
      (Q.P.sideDist ρ.b + lam) ^ 2 + Q.G.hClassVar ρ.b)

/-- The set of (9.5) whose area enters `R_J`: the points of `D_{a_{p+1}}` with bound cost at most
`θ`. -/
def pieceSet (ρ : Row Q.G) (p : Fin (ρ.e + 1)) (θ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc 0 (Q.G.q (ρ.gaps p)) ∧ z.2 ∈ Icc 0 Q.G.h ∧ psiRel Q ρ p z.1 z.2 ≤ θ}

theorem pieceArea_eq (ρ : Row Q.G) (p : Fin (ρ.e + 1)) (θ : ℝ) :
    Q.P.pieceArea ρ p θ = (volume (pieceSet Q ρ p θ)).toReal := rfl

/-- The distance from the common side of a neighbour point at the height `y` of its own strip:
`y` above the strip (`up`), `h - y` below. -/
def lamOf (G : StripGrid) (up : Bool) (y : ℝ) : ℝ := if up then y else G.h - y

/-- The direction of a row: `true` for `+1` (the neighbour above). -/
def upOf (ρ : Row Q.G) : Bool := decide (Q.P.dir ρ.b = 1)

/-- A neighbour point `z`, in the coordinates of its own strip, lies in a piece of the row `ρ`
whose piece `p` starts at `base p`, and has bound cost at most `θ`. -/
def QualPt (ρ : Row Q.G) (base : Fin (ρ.e + 1) → ℝ) (θ : ℝ) (z : Pt) : Prop :=
  ∃ p, (z.1 - base p, lamOf Q.G (upOf Q ρ) z.2) ∈ pieceSet Q ρ p θ

/-- The vertex `u` of the strip with the points `pt` qualifies the neighbour point `z` at the
level `j`: `z` lies in a piece of `u` and its bound cost is at most `θ_j` (Section 9.6). -/
def qualAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (u j : ℕ) (z : Pt) :
    Prop :=
  match rowAt Q gs ys u with
  | some ρ => QualPt Q ρ (fun p => (pt (u + p.val)).1) (Q.P.θ j) z
  | none => False

/-- The direction of the vertex `u` (`true` for the neighbour above; `false` without a row). -/
def upAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u : ℕ) : Bool :=
  match rowAt Q gs ys u with
  | some ρ => upOf Q ρ
  | none => false

/-- The neighbour in a direction. -/
def pick (up : Bool) (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) := if up then rp else rm

/-- The spur class `J_u` (Section 9.6): the least level `j ≤ N_θ` at which a vertex of the
neighbour `r` qualifies, and `N_θ + 1` if there is none. -/
def spurClass (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (r : (ℕ → ℝ) × (ℕ → ℝ)) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAt Q gs ys pt u j (iPoint r i))
    (Q.P.Nθ + 1)

/-- The target of the vertex `u`: the least index of a vertex of the neighbour `r` that
qualifies at the level of the spur class. -/
def tgtIdx (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (r : (ℕ → ℝ) × (ℕ → ℝ)) (u : ℕ) : ℕ :=
  natFindD (fun i => qualAt Q gs ys pt u (spurClass Q gs ys pt r u) (iPoint r i)) 0

/-- The vertex `i` of a neighbour in the coordinates of the middle strip (the same point as
`WP_U6s.nbrPt`). -/
def tgtPt (G : StripGrid) (up : Bool) (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (i : ℕ) : Pt :=
  if up then ((iPoint rp i).1, G.h + (iPoint rp i).2) else ((iPoint rm i).1, (iPoint rm i).2 - G.h)

/-- The spur class of the vertex `u` of the real strip, read in the neighbour of its direction. -/
def realJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (u : ℕ) : ℕ :=
  spurClass Q gs ys pt (pick (upAt Q gs ys u) rm rp) u

/-- The target index of the vertex `u` of the real strip. -/
def realTgt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (u : ℕ) : ℕ :=
  tgtIdx Q gs ys pt (pick (upAt Q gs ys u) rm rp) u

/-! ## The run of the rule with spurs -/

variable (V : Q.State → ℝ)

/-- A spur class as an element of `Fin (N_θ + 2)`. -/
def clampJ (j : ℕ) : Fin (Q.P.Nθ + 2) := ⟨min j (Q.P.Nθ + 1), by omega⟩

/-- The innovation of the arrival step `n` (the vertex `w + n` arrives): the class of the new gap,
the class of the new height, and the spur class of the designated vertex `w + n - d`. -/
def innov (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) : WP_U6a.Innov Q :=
  (gs (Q.w - 1 + n), ys (Q.w + n), clampJ Q (Js (Q.w + n - Q.P.d)))

/-- The states of the rule with spurs (Definition 9.15, WP-U6a's `spurStep`) on the classes `gs`,
`ys` and the spur classes `Js` of the vertices, from the start of the late family. -/
def runState (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) : ℕ → Q.State
  | 0 => (Q.A.start, WP_U3.timeConfig Q gs ys (Q.w - 1))
  | n + 1 => WP_U6a.spurStep Q V (runState gs ys Js n) (innov Q gs ys Js n)

/-- The frontier state after the spur at the step `n`, if the designated vertex is spurred. -/
def runSpur (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) : Option Q.A.F :=
  WP_U6a.spurNow Q V (runState Q V gs ys Js n) (innov Q gs ys Js n)

/-- The choice of the step `n` (with the next frontier state). -/
def runChoice (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    List (Edge Q.w) × Q.A.F :=
  match runSpur Q V gs ys Js n with
  | some f' => (WP_U3.bestRule Q V).choice (f', (runState Q V gs ys Js n).2) (gs (Q.w - 1 + n))
      (ys (Q.w + n))
  | none => (WP_U3.bestRule Q V).choice (runState Q V gs ys Js n) (gs (Q.w - 1 + n))
      (ys (Q.w + n))

/-- The cost of the arrival step `n` (`ℓ` of the proof of Proposition 9.16): the lengths of the
edges of the choice, plus twice the doubled edge to the target point `z` if the designated vertex
is spurred. -/
def lenStep (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (pt : ℕ → Pt) (z : Pt)
    (n : ℕ) : ℝ :=
  WP_U3.choiceLen pt (Q.w - 1 + n) (runChoice Q V gs ys Js n).1 +
    if (runSpur Q V gs ys Js n).isSome then 2 * euclidDist (pt (Q.w + n - Q.P.d)) z else 0

theorem spurStep_snd (s : Q.State) (x : WP_U6a.Innov Q) :
    (WP_U6a.spurStep Q V s x).2 = Q.nextConfig s.2 x.1 x.2.1 := by
  unfold WP_U6a.spurStep
  rcases WP_U6a.spurNow Q V s x with _ | f' <;> rfl

theorem runState_snd (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) :
    ∀ n, (runState Q V gs ys Js n).2 = WP_U3.timeConfig Q gs ys (Q.w - 1 + n)
  | 0 => rfl
  | n + 1 => by
    change (WP_U6a.spurStep Q V (runState Q V gs ys Js n) (innov Q gs ys Js n)).2 = _
    rw [spurStep_snd, runState_snd gs ys Js n]
    have h : Q.w + n = Q.w - 1 + n + 1 := by have := Q.w_pos; omega
    unfold innov
    dsimp only
    rw [h, WP_U3.nextConfig_timeConfig]
    rfl

theorem runState_succ_fst (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    (runState Q V gs ys Js (n + 1)).1 = (runChoice Q V gs ys Js n).2 := by
  change (WP_U6a.spurStep Q V (runState Q V gs ys Js n) (innov Q gs ys Js n)).1 = _
  unfold WP_U6a.spurStep runChoice runSpur
  rcases WP_U6a.spurNow Q V (runState Q V gs ys Js n) (innov Q gs ys Js n) with _ | f' <;> rfl

/-- The row of the designated vertex at the step `n` is the row of the vertex `w + n - d`. -/
theorem rowOf_runState (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    Q.rowOf (runState Q V gs ys Js n).2 (gs (Q.w - 1 + n)) = rowAt Q gs ys (Q.w + n - Q.P.d) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  rw [runState_snd]
  unfold rowAt
  have h : Q.w + n - Q.P.d + Q.P.d - 1 = Q.w - 1 + n := by omega
  rw [h]

/-- A spur at the step `n`: the frontier state allows it, the designated vertex has a row, and
its spur class lies in `[1, N_θ]`. -/
theorem runSpur_some {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {Js : ℕ → ℕ} {n : ℕ}
    {f' : Q.A.F} (h : runSpur Q V gs ys Js n = some f') :
    Q.A.spurTo (runState Q V gs ys Js n).1 = some f' ∧
      (∃ ρ, rowAt Q gs ys (Q.w + n - Q.P.d) = some ρ) ∧
      1 ≤ Js (Q.w + n - Q.P.d) ∧ Js (Q.w + n - Q.P.d) ≤ Q.P.Nθ := by
  unfold runSpur WP_U6a.spurNow at h
  rcases h1 : Q.A.spurTo (runState Q V gs ys Js n).1 with _ | f₀
  · rw [h1] at h
    exact absurd h (by simp)
  rcases h2 : Q.rowOf (runState Q V gs ys Js n).2 (innov Q gs ys Js n).1 with _ | ρ
  · rw [h1, h2] at h
    exact absurd h (by simp)
  rw [h1, h2] at h
  dsimp only at h
  split_ifs at h with h3
  obtain rfl := Option.some.inj h
  have h2' : rowAt Q gs ys (Q.w + n - Q.P.d) = some ρ := by
    rw [← rowOf_runState Q V gs ys Js n]
    exact h2
  have hJ := WP_U6a.bestJ_le Q V (runState Q V gs ys Js n) (innov Q gs ys Js n).1
    (innov Q gs ys Js n).2.1 f₀ ρ
  have hc : (innov Q gs ys Js n).2.2.val = min (Js (Q.w + n - Q.P.d)) (Q.P.Nθ + 1) := rfl
  refine ⟨rfl, ⟨ρ, h2'⟩, ?_, ?_⟩ <;> omega

/-! ## The path with spurs (Step 4 of the proof of Proposition 9.16) -/

/-- The spurred window label of the step `n` (the designated label `d - 1`), if any. -/
def spurOpt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    Option (Fin Q.w) :=
  (runSpur Q V gs ys Js n).map fun _ =>
    ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩

/-- The vertices spurred in the first `M` steps. -/
def spurVerts (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (M : ℕ) : List ℕ :=
  WP_U6a.spurList (spurOpt Q V gs ys Js) M

theorem mem_spurList {w : ℕ} (sp : ℕ → Option (Fin w)) (u : ℕ) :
    ∀ M, u ∈ WP_U6a.spurList sp M ↔ ∃ m < M, ∃ i, sp m = some i ∧ u = w - 1 + m - i.val
  | 0 => by simp [WP_U6a.spurList]
  | M + 1 => by
    have ih := mem_spurList sp u M
    simp only [WP_U6a.spurList, List.mem_append, ih]
    rcases h : sp M with _ | i
    · simp only [Option.map_none, Option.toList_none, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨m, hm, i, h1, h2⟩
        exact ⟨m, by omega, i, h1, h2⟩
      · rintro ⟨m, hm, i, h1, h2⟩
        refine ⟨m, ?_, i, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact hm
        · rw [h] at h1
          exact absurd h1 (by simp)
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton]
      constructor
      · rintro (⟨m, hm, j, h1, h2⟩ | h2)
        · exact ⟨m, by omega, j, h1, h2⟩
        · exact ⟨M, by omega, i, h, h2⟩
      · rintro ⟨m, hm, j, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact Or.inl ⟨m, hm, j, h1, h2⟩
        · right
          rw [h] at h1
          rw [h2, Option.some.inj h1]

theorem mem_spurVerts {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {Js : ℕ → ℕ} {M u : ℕ} :
    u ∈ spurVerts Q V gs ys Js M ↔
      ∃ m < M, (runSpur Q V gs ys Js m).isSome ∧ u = Q.w + m - Q.P.d := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  unfold spurVerts
  rw [mem_spurList]
  constructor
  · rintro ⟨m, hm, i, h1, h2⟩
    unfold spurOpt at h1
    rcases h : runSpur Q V gs ys Js m with _ | f'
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
    refine ⟨m, hm, ⟨Q.P.d - 1, by omega⟩, by unfold spurOpt; rw [hf']; rfl, ?_⟩
    rw [h2]
    dsimp only
    omega

theorem sum_spurVerts {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {Js : ℕ → ℕ} (f : ℕ → ℝ)
    (M : ℕ) : ((spurVerts Q V gs ys Js M).map f).sum =
      ∑ m ∈ range M, if (runSpur Q V gs ys Js m).isSome then f (Q.w + m - Q.P.d) else 0 := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  induction M with
  | zero => simp [spurVerts, WP_U6a.spurList]
  | succ M ih =>
    unfold spurVerts at ih ⊢
    rw [WP_U6a.spurList, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    congr 1
    unfold spurOpt
    rcases runSpur Q V gs ys Js M with _ | f'
    · simp
    · simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Option.isSome_some, ite_true]
      congr 1
      omega

/-- One step of the run is a step with spurs of the frontier automaton (WP-U6a's
`SpurStepOK`), by the soundness (A4), (A4') of the automaton. -/
theorem spurStepOK (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    WP_U6a.SpurStepOK (Q.A.label (runState Q V gs ys Js n).1)
      (Q.A.label (runState Q V gs ys Js (n + 1)).1) (spurOpt Q V gs ys Js n)
      (runChoice Q V gs ys Js n).1 := by
  rw [runState_succ_fst]
  unfold spurOpt
  rcases h : runSpur Q V gs ys Js n with _ | f'
  · have hc : runChoice Q V gs ys Js n = (WP_U3.bestRule Q V).choice (runState Q V gs ys Js n)
        (gs (Q.w - 1 + n)) (ys (Q.w + n)) := by
      unfold runChoice
      rw [h]
    simp only [Option.map_none]
    unfold WP_U6a.SpurStepOK
    rw [hc]
    exact Q.sound.1 _ _ ((WP_U3.bestRule Q V).choice_mem _ _ _)
  · obtain ⟨hsp, -, -, -⟩ := runSpur_some Q V h
    obtain ⟨hd, hiso, hlab⟩ := Q.sound.2.1 _ _ hsp
    have hc : runChoice Q V gs ys Js n = (WP_U3.bestRule Q V).choice
        (f', (runState Q V gs ys Js n).2) (gs (Q.w - 1 + n)) (ys (Q.w + n)) := by
      unfold runChoice
      rw [h]
    simp only [Option.map_some]
    unfold WP_U6a.SpurStepOK
    dsimp only
    refine ⟨hiso, ?_⟩
    rw [← hlab, hc]
    exact Q.sound.1 f' _ ((WP_U3.bestRule Q V).choice_mem (f', _) _ _)

theorem choiceLen_eq (pt : ℕ → Pt) (n : ℕ) (ch : List (Edge Q.w)) :
    WP_U3.choiceLen pt (Q.w - 1 + n) ch =
      (ch.map fun e => euclidDist (pt (Q.w + n - e.1.1.val)) (pt (Q.w + n - e.1.2.val))).sum := by
  unfold WP_U3.choiceLen
  rw [show Q.w - 1 + n + 1 = Q.w + n by have := Q.w_pos; omega]

/-- **The path with spurs** (Proposition 9.16(i) and Step 4 of its proof): the run of `M` steps,
completed by at most `w - 1` edges between window vertices, is a path through the vertices
`0, ..., w + M - 1` that are not spurred; it starts at `0`, ends at one of the last `w`
vertices, and its length plus twice the doubled edges to the points `zt u` is at most the costs
of the `M` steps plus `(w - 1) B`, where `B` bounds the distances of the last `w` vertices. -/
theorem exists_path_spur (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ)
    (pt zt : ℕ → Pt) (M : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b : Fin Q.w,
      euclidDist (pt (Q.w - 1 + M - a.val)) (pt (Q.w - 1 + M - b.val)) ≤ B) :
    ∃ (P : List ℕ) (hne : P ≠ []), (P ++ spurVerts Q V gs ys Js M).Perm (List.range (Q.w + M)) ∧
      P.head hne = 0 ∧ M ≤ P.getLast hne ∧
      BHHBounds.Upper.listPathLen (P.map pt) +
          2 * ((spurVerts Q V gs ys Js M).map fun u => euclidDist (pt u) (zt u)).sum ≤
        ∑ n ∈ range M, lenStep Q V gs ys Js pt (zt (Q.w + n - Q.P.d)) n +
          ((Q.w : ℝ) - 1) * B := by
  have hw := Q.w_pos
  obtain ⟨L, F, hperm, hm, hlen⟩ := WP_U6a.run_spur_sound euclidDist BHHBounds.euclidDist_symm
    pt hw (fun n => Q.A.label (runState Q V gs ys Js n).1)
    (fun n => (runChoice Q V gs ys Js n).1) (spurOpt Q V gs ys Js) Q.sound.2.2 M
    (fun m _ => spurStepOK Q V gs ys Js m)
  obtain ⟨path, hne, hpperm, hhead, ⟨i, hi⟩, hplen⟩ :=
    exists_completion_le euclidDist BHHBounds.euclidDist_symm pt hm hB0 hB
  refine ⟨path, hne, (hpperm.append_right _).trans hperm, hhead, ?_, ?_⟩
  · rw [hi]
    have := i.isLt
    omega
  · rw [BHHBounds.Upper.listPathLen_map_eq_pathLen, sum_spurVerts, Finset.mul_sum]
    have hsum : ∑ n ∈ range M, lenStep Q V gs ys Js pt (zt (Q.w + n - Q.P.d)) n =
        F.len euclidDist pt + ∑ n ∈ range M, (if (runSpur Q V gs ys Js n).isSome then
          2 * euclidDist (pt (Q.w + n - Q.P.d)) (zt (Q.w + n - Q.P.d)) else 0) := by
      rw [hlen, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold lenStep
      rw [choiceLen_eq]
    have h2 : ∑ n ∈ range M, 2 * (if (runSpur Q V gs ys Js n).isSome then
          euclidDist (pt (Q.w + n - Q.P.d)) (zt (Q.w + n - Q.P.d)) else 0) =
        ∑ n ∈ range M, (if (runSpur Q V gs ys Js n).isSome then
          2 * euclidDist (pt (Q.w + n - Q.P.d)) (zt (Q.w + n - Q.P.d)) else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [h2, hsum]
    linarith

/-! ## The real strip -/

/-- The gap classes of a sample of an infinite strip. -/
def classG (G : StripGrid) (q : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → Fin G.Ng :=
  fun l => WP_U3.classOf G.Ng_pos G.gapSet (q.1 l)

/-- The height classes of a sample of an infinite strip. -/
def classH (G : StripGrid) (q : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → Fin G.Ny :=
  fun j => WP_U3.classOf G.Ny_pos G.heightSet (q.2 j)

/-- The cost of the arrival step `n` of the rule with spurs on a strip `q` with the neighbours
`rm` (below) and `rp` (above): the field `len` of `WP_U6s.StripSpurBound`. -/
def lenR (q rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (n : ℕ) : ℝ :=
  lenStep Q V (classG Q.G q) (classH Q.G q)
    (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) (iPoint q)
    (tgtPt Q.G (upAt Q (classG Q.G q) (classH Q.G q) (Q.w + n - Q.P.d)) rm rp
      (realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp (Q.w + n - Q.P.d))) n

theorem iPoint_fst_succ (q : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) :
    (iPoint q (k + 1)).1 = (iPoint q k).1 + q.1 k := by
  simp [iPoint, Finset.sum_range_succ]

theorem iPoint_fst_zero (q : (ℕ → ℝ) × (ℕ → ℝ)) : (iPoint q 0).1 = 0 := by
  simp [iPoint]

theorem iPoint_fst_mono {q : (ℕ → ℝ) × (ℕ → ℝ)} (hq : ∀ l, 0 ≤ q.1 l) :
    Monotone fun k => (iPoint q k).1 := by
  intro k k' hkk'
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkk') fun l _ _ => hq l

theorem iPoint_fst_nonneg {q : (ℕ → ℝ) × (ℕ → ℝ)} (hq : ∀ l, 0 ≤ q.1 l) (k : ℕ) :
    0 ≤ (iPoint q k).1 := by
  have := iPoint_fst_mono hq (Nat.zero_le k)
  simp only [iPoint_fst_zero] at this
  exact this

/-- The lower end `q_a` of the class of a nonnegative gap is at most the gap. -/
theorem q_classOf_le (G : StripGrid) {x : ℝ} (hx : 0 ≤ x) :
    G.q (WP_U3.classOf G.Ng_pos G.gapSet x) ≤ x := by
  have hmem : x ∈ ⋃ a, G.gapSet a := by
    rw [WP_U1.iUnion_gapSet]
    exact hx
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hmem
  rw [WP_U3.classOf_eq (WP_U1.gapSet_disjoint G) ha]
  exact WP_U1.gapSet_subset_Ici G a ha

/-- A qualifying neighbour point of the vertex `u` of a strip with positive gaps lies strictly to
the right of the vertex `u` and not to the right of the vertex `u + d`, and its height lies in
`[0, h]` (the target of Lemma 9.13(b)). -/
theorem qualAt_bounds (q : (ℕ → ℝ) × (ℕ → ℝ)) (hq : ∀ l, 0 ≤ q.1 l) (ys : ℕ → Fin Q.G.Ny)
    {u j : ℕ} {z : Pt} (h : qualAt Q (classG Q.G q) ys (iPoint q) u j z) :
    (iPoint q u).1 < z.1 ∧ z.1 ≤ (iPoint q (u + Q.P.d)).1 ∧ z.2 ∈ Icc 0 Q.G.h := by
  unfold qualAt at h
  rcases hr : rowAt Q (classG Q.G q) ys u with _ | ρ
  · rw [hr] at h
    exact h.elim
  rw [hr] at h
  obtain ⟨p, hp1, hp2, -⟩ := h
  obtain ⟨-, hgaps, hE, -, -⟩ := rowAt_spec Q hr
  have hEd := Q.P.E_lt
  have hpe : p.val ≤ ρ.e := Nat.lt_succ_iff.mp p.isLt
  have hmono := iPoint_fst_mono hq
  rw [hgaps p] at hp1
  have hq' : Q.G.q (classG Q.G q (u + p.val)) ≤ q.1 (u + p.val) := q_classOf_le Q.G (hq _)
  have h1 : (iPoint q u).1 ≤ (iPoint q (u + p.val)).1 := hmono (Nat.le_add_right u p.val)
  have h2 : (iPoint q (u + p.val + 1)).1 ≤ (iPoint q (u + Q.P.d)).1 := hmono (by omega)
  have h3 := iPoint_fst_succ q (u + p.val)
  refine ⟨by linarith [hp1.1], by linarith [hp1.2], ?_⟩
  unfold lamOf at hp2
  split_ifs at hp2
  · exact hp2
  · exact ⟨by linarith [hp2.2], by linarith [hp2.1]⟩

/-- When the spur class of a vertex is at most `N_θ`, its target qualifies at that level. -/
theorem qualAt_realTgt {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt}
    {rm rp : (ℕ → ℝ) × (ℕ → ℝ)} {u : ℕ} (h : realJ Q gs ys pt rm rp u ≤ Q.P.Nθ) :
    qualAt Q gs ys pt u (realJ Q gs ys pt rm rp u)
      (iPoint (pick (upAt Q gs ys u) rm rp) (realTgt Q gs ys pt rm rp u)) := by
  have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧
      ∃ i, qualAt Q gs ys pt u j (iPoint (pick (upAt Q gs ys u) rm rp) i) := by
    by_contra hne
    unfold realJ spurClass at h
    rw [natFindD_of_not hne] at h
    omega
  exact natFindD_spec (natFindD_spec hex).2

theorem tgtPt_fst (G : StripGrid) (up : Bool) (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (i : ℕ) :
    (tgtPt G up rm rp i).1 = (iPoint (pick up rm rp) i).1 := by
  cases up <;> rfl

theorem tgtPt_snd_mem (G : StripGrid) (up : Bool) (rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (i : ℕ)
    (h : (iPoint (pick up rm rp) i).2 ∈ Icc 0 G.h) :
    (tgtPt G up rm rp i).2 ∈ Icc (-G.h) (2 * G.h) := by
  cases up
  · simp only [pick, tgtPt, Bool.false_eq_true, ite_false] at h ⊢
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · simp only [pick, tgtPt, ite_true] at h ⊢
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem euclidDist_le_abs_add (P R : Pt) : euclidDist P R ≤ |P.1 - R.1| + |P.2 - R.2| := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (P.1 - R.1), abs_nonneg (P.2 - R.2), sq_abs (P.1 - R.1),
    sq_abs (P.2 - R.2), mul_nonneg (abs_nonneg (P.1 - R.1)) (abs_nonneg (P.2 - R.2))]

/-- The largest number of edges of an allowed choice is at most this number. -/
def maxEdges : ℕ := ∑ f : Q.A.F, ((Q.A.trans f).map fun p => p.1.length).sum

theorem length_le_maxEdges {f : Q.A.F} {p : List (Edge Q.w) × Q.A.F} (hp : p ∈ Q.A.trans f) :
    p.1.length ≤ maxEdges Q := by
  unfold maxEdges
  calc p.1.length ≤ ((Q.A.trans f).map fun p => p.1.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hp)
    _ ≤ _ := Finset.single_le_sum (f := fun f : Q.A.F => ((Q.A.trans f).map fun p =>
        p.1.length).sum) (fun f _ => Nat.zero_le _) (Finset.mem_univ f)

theorem runChoice_mem (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    ∃ f, runChoice Q V gs ys Js n ∈ Q.A.trans f := by
  unfold runChoice
  rcases runSpur Q V gs ys Js n with _ | f'
  · exact ⟨_, (WP_U3.bestRule Q V).choice_mem _ _ _⟩
  · exact ⟨_, (WP_U3.bestRule Q V).choice_mem _ _ _⟩

/-- **The pointwise bound of one step** (Step 6 of the proof of Proposition 9.16): on a strip
with positive gaps and heights in `[0, h)`, the cost of the step `n` is at most
`(maxEdges + 4) (X_{w+n} + h)`. -/
theorem lenR_le (q rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (hq : ∀ l, 0 < q.1 l)
    (hy : ∀ j, q.2 j ∈ Ico 0 Q.G.h) (n : ℕ) :
    lenR Q V q rm rp n ≤ ((maxEdges Q : ℝ) + 4) * ((iPoint q (Q.w + n)).1 + Q.G.h) := by
  have hq0 : ∀ l, 0 ≤ q.1 l := fun l => (hq l).le
  have hh := Q.G.h_pos
  have hmono := iPoint_fst_mono hq0
  have hX0 := iPoint_fst_nonneg hq0 (Q.w + n)
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  set X := (iPoint q (Q.w + n)).1 with hX
  have hyI : ∀ k, (iPoint q k).2 ∈ Icc 0 Q.G.h := fun k =>
    ⟨(hy k).1, (hy k).2.le⟩
  -- the edges of the choice
  have hedge : WP_U3.choiceLen (iPoint q) (Q.w - 1 + n)
      (runChoice Q V (classG Q.G q) (classH Q.G q)
        (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) n).1 ≤
      (maxEdges Q : ℝ) * (X + Q.G.h) := by
    set ch := (runChoice Q V (classG Q.G q) (classH Q.G q)
        (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) n).1
    obtain ⟨f, hf⟩ := runChoice_mem Q V (classG Q.G q) (classH Q.G q)
        (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) n
    have hlen : (ch.length : ℝ) ≤ maxEdges Q := by exact_mod_cast length_le_maxEdges Q hf
    rw [choiceLen_eq]
    have hb : ∀ e ∈ ch, euclidDist (iPoint q (Q.w + n - e.1.1.val))
        (iPoint q (Q.w + n - e.1.2.val)) ≤ X + Q.G.h := by
      intro e _
      have hmem : ∀ k, (iPoint q (Q.w + n - k)).1 ∈ Icc 0 X := fun k =>
        ⟨iPoint_fst_nonneg hq0 _, hmono (Nat.sub_le _ _)⟩
      have := euclidDist_le_of_strip (hmem e.1.1.val) (hmem e.1.2.val) (hyI _) (hyI _)
      linarith
    have hs := List.sum_le_length_nsmul (ch.map fun e => euclidDist (iPoint q (Q.w + n - e.1.1.val))
      (iPoint q (Q.w + n - e.1.2.val))) (X + Q.G.h) (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact hb e he)
    rw [List.length_map, nsmul_eq_mul] at hs
    have hXh : 0 ≤ X + Q.G.h := by linarith
    nlinarith
  -- the doubled edge
  have hspur : (if (runSpur Q V (classG Q.G q) (classH Q.G q)
        (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) n).isSome then
        2 * euclidDist (iPoint q (Q.w + n - Q.P.d))
          (tgtPt Q.G (upAt Q (classG Q.G q) (classH Q.G q) (Q.w + n - Q.P.d)) rm rp
            (realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp (Q.w + n - Q.P.d)))
        else 0) ≤ 4 * (X + Q.G.h) := by
    split_ifs with hs
    · obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨-, -, -, hJ⟩ := runSpur_some Q V hf'
      have hqual := qualAt_realTgt Q hJ
      obtain ⟨hb1, hb2, hb3⟩ := qualAt_bounds Q q hq0 _ hqual
      rw [show Q.w + n - Q.P.d + Q.P.d = Q.w + n by omega] at hb2
      set u := Q.w + n - Q.P.d
      set z := tgtPt Q.G (upAt Q (classG Q.G q) (classH Q.G q) u) rm rp
        (realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp u)
      have hz1 : z.1 = (iPoint (pick (upAt Q (classG Q.G q) (classH Q.G q) u) rm rp)
          (realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp u)).1 := tgtPt_fst _ _ _ _ _
      have hu0 := iPoint_fst_nonneg hq0 u
      have hdx : |(iPoint q u).1 - z.1| ≤ X := by
        rw [abs_le]
        constructor <;> linarith
      have hdy : |(iPoint q u).2 - z.2| ≤ 2 * Q.G.h := by
        have hyu := hyI u
        have hz2 : z.2 ∈ Icc (-Q.G.h) (2 * Q.G.h) := tgtPt_snd_mem Q.G _ _ _ _ hb3
        rw [abs_le]
        constructor <;> linarith [hyu.1, hyu.2, hz2.1, hz2.2]
      have := euclidDist_le_abs_add (iPoint q u) z
      linarith
    · linarith
  unfold lenR lenStep
  nlinarith

/-! ## The field `path` of `WP_U6s.StripSpurBound` -/

/-- `WP_U6s.SpurPath` for the sample `(q, rm, rp)` of a strip and its two neighbours (the same
proposition, stated without the module `StripSpur`). -/
def SpurPathC (G : StripGrid) (w : ℕ) (q rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (K : ℕ) (P Sp : List ℕ)
    (tgt : ℕ → Bool × ℕ) (B : ℝ) : Prop :=
  ∃ hne : P ≠ [], (P ++ Sp).Perm (List.range (K + 1)) ∧ P.head hne = 0 ∧
    K + 1 - w ≤ P.getLast hne ∧
    (∀ u ∈ Sp, (iPoint q u).1 < (tgtPt G (tgt u).1 rm rp (tgt u).2).1 ∧
      (tgtPt G (tgt u).1 rm rp (tgt u).2).1 ≤ (iPoint q K).1) ∧
    BHHBounds.Upper.listPathLen (P.map (iPoint q)) +
        2 * (Sp.map fun u => euclidDist (iPoint q u) (tgtPt G (tgt u).1 rm rp (tgt u).2)).sum ≤
      B

theorem listPathLen_range (p : ℕ → Pt) : ∀ k : ℕ,
    BHHBounds.Upper.listPathLen ((List.range (k + 1)).map p) =
      ∑ i ∈ range k, euclidDist (p i) (p (i + 1))
  | 0 => by simp [BHHBounds.Upper.listPathLen]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton,
      BHHBounds.Upper.listPathLen_append_singleton _ (by simp), listPathLen_range p k,
      Finset.sum_range_succ]
    congr 2
    simp [List.getLast_map, List.getLast_range]

/-- **The path with spurs of a strip** (Proposition 9.16(i), (ii), Steps 4 and 5): for a strip
with positive gaps and heights in `[0, h)` and every `K`, a path through the vertices
`0, ..., K` that are not spurred, from the vertex `0` to one of the last `w` vertices, with
targets in the neighbours, whose length plus twice the doubled edges is at most the costs of the
first `K + 1 - w` steps plus `(w - 1) (X_K - X_{K+1-w} + h)`. -/
theorem path_lenR (q rm rp : (ℕ → ℝ) × (ℕ → ℝ)) (hq : ∀ l, 0 < q.1 l)
    (hy : ∀ j, q.2 j ∈ Ico 0 Q.G.h) (K : ℕ) :
    ∃ (P Sp : List ℕ) (tgt : ℕ → Bool × ℕ), SpurPathC Q.G Q.w q rm rp K P Sp tgt
      (∑ n ∈ range (K + 1 - Q.w), lenR Q V q rm rp n +
        ((Q.w : ℝ) - 1) * ((iPoint q K).1 - (iPoint q (K + 1 - Q.w)).1 + Q.G.h)) := by
  have hw := Q.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hq0 : ∀ l, 0 ≤ q.1 l := fun l => (hq l).le
  have hmono := iPoint_fst_mono hq0
  have hyI : ∀ k, (iPoint q k).2 ∈ Icc 0 Q.G.h := fun k => ⟨(hy k).1, (hy k).2.le⟩
  have hh := Q.G.h_pos
  by_cases hK : Q.w ≤ K + 1
  · obtain ⟨M, hM⟩ : ∃ M, K = Q.w - 1 + M := ⟨K + 1 - Q.w, by omega⟩
    have hKM : K + 1 - Q.w = M := by omega
    have hB0 : 0 ≤ (iPoint q K).1 - (iPoint q M).1 + Q.G.h := by
      have := hmono (show M ≤ K by omega)
      dsimp only at this
      linarith
    have hB : ∀ a b : Fin Q.w, euclidDist (iPoint q (Q.w - 1 + M - a.val))
        (iPoint q (Q.w - 1 + M - b.val)) ≤ (iPoint q K).1 - (iPoint q M).1 + Q.G.h := by
      intro a b
      rw [← hM]
      have := euclidDist_window_le hK hmono hyI a b
      rw [hKM] at this
      exact this
    obtain ⟨P, hne, hperm, hhead, hlast, hlen⟩ := exists_path_spur Q V (classG Q.G q)
      (classH Q.G q) (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) (iPoint q)
      (fun u => tgtPt Q.G (upAt Q (classG Q.G q) (classH Q.G q) u) rm rp
        (realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp u)) M hB0 hB
    refine ⟨P, spurVerts Q V (classG Q.G q) (classH Q.G q)
      (realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp) M,
      fun u => (upAt Q (classG Q.G q) (classH Q.G q) u,
        realTgt Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp u),
      hne, ?_, hhead, ?_, ?_, ?_⟩
    · rw [hM, show Q.w - 1 + M + 1 = Q.w + M by omega]
      exact hperm
    · rw [hKM]
      exact hlast
    · intro u hu
      obtain ⟨m, hm, hs, rfl⟩ := (mem_spurVerts Q V).mp hu
      obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨-, -, -, hJ⟩ := runSpur_some Q V hf'
      have hqual := qualAt_realTgt Q hJ
      obtain ⟨hb1, hb2, -⟩ := qualAt_bounds Q q hq0 _ hqual
      dsimp only
      rw [tgtPt_fst]
      exact ⟨hb1, hb2.trans (hmono (show Q.w + m - Q.P.d + Q.P.d ≤ K by omega))⟩
    · rw [hKM]
      exact hlen
  · have hK' : K + 1 - Q.w = 0 := by omega
    have hw2 : 2 ≤ Q.w := by omega
    refine ⟨List.range (K + 1), [], fun _ => (false, 0), by simp, by simp, by simp, ?_,
      by simp, ?_⟩
    · rw [hK']
      exact Nat.zero_le _
    · rw [hK', Finset.range_zero, Finset.sum_empty, listPathLen_range, iPoint_fst_zero]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_add, sub_zero]
      have hstep : ∀ i ∈ range K, euclidDist (iPoint q i) (iPoint q (i + 1)) ≤
          ((iPoint q (i + 1)).1 - (iPoint q i).1) + Q.G.h := by
        intro i _
        have h1 := hmono (Nat.le_succ i)
        dsimp only at h1
        exact euclidDist_le_of_strip ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ (hyI _) (hyI _)
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => (iPoint q i).1),
        iPoint_fst_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hXK := iPoint_fst_nonneg hq0 K
      have hKw : (K : ℝ) + 1 ≤ (Q.w : ℝ) - 1 := by
        have : K + 2 ≤ Q.w := by omega
        have : ((K + 2 : ℕ) : ℝ) ≤ Q.w := by exact_mod_cast this
        push_cast at this
        linarith
      nlinarith

/-! ## Dependence on finitely many classes and spur classes -/

theorem rowAt_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {u : ℕ}
    (hg : ∀ l < u + Q.P.d, gs l = gs' l) (hy : ∀ l < u + Q.P.d, ys l = ys' l) :
    rowAt Q gs ys u = rowAt Q gs' ys' u := by
  have hd1 := Q.P.d_pos
  have htc : WP_U3.timeConfig Q gs ys (u + Q.P.d - 1) =
      WP_U3.timeConfig Q gs' ys' (u + Q.P.d - 1) := by
    unfold WP_U3.timeConfig
    exact Prod.ext (funext fun k => hg _ (by omega)) (funext fun i => hy _ (by omega))
  unfold rowAt
  rw [htc, hg _ (by omega)]

theorem upAt_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {u : ℕ}
    (hg : ∀ l < u + Q.P.d, gs l = gs' l) (hy : ∀ l < u + Q.P.d, ys l = ys' l) :
    upAt Q gs ys u = upAt Q gs' ys' u := by
  unfold upAt
  rw [rowAt_congr Q hg hy]

theorem qualAt_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} (pt : ℕ → Pt)
    {u : ℕ} (hg : ∀ l < u + Q.P.d, gs l = gs' l) (hy : ∀ l < u + Q.P.d, ys l = ys' l)
    (j : ℕ) (z : Pt) : qualAt Q gs ys pt u j z ↔ qualAt Q gs' ys' pt u j z := by
  unfold qualAt
  rw [rowAt_congr Q hg hy]

theorem runState_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {Js Js' : ℕ → ℕ}
    {N : ℕ} (hg : ∀ l < Q.w - 1 + N, gs l = gs' l) (hy : ∀ l < Q.w + N, ys l = ys' l)
    (hJ : ∀ m < N, Js (Q.w + m - Q.P.d) = Js' (Q.w + m - Q.P.d)) :
    ∀ n ≤ N, runState Q V gs ys Js n = runState Q V gs' ys' Js' n
  | 0, _ => by
    change (Q.A.start, WP_U3.timeConfig Q gs ys (Q.w - 1)) =
      (Q.A.start, WP_U3.timeConfig Q gs' ys' (Q.w - 1))
    congr 1
    unfold WP_U3.timeConfig
    refine Prod.ext (funext fun k => hg _ ?_) (funext fun i => hy _ ?_)
    · have := k.isLt
      omega
    · have := i.isLt
      omega
  | n + 1, hn => by
    change WP_U6a.spurStep Q V (runState Q V gs ys Js n) (innov Q gs ys Js n) =
      WP_U6a.spurStep Q V (runState Q V gs' ys' Js' n) (innov Q gs' ys' Js' n)
    rw [runState_congr hg hy hJ n (by omega)]
    congr 1
    unfold innov
    rw [hg _ (by omega), hy _ (by omega), hJ n (by omega)]

theorem step_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {Js Js' : ℕ → ℕ}
    {n : ℕ} (hg : ∀ l < Q.w + n, gs l = gs' l) (hy : ∀ l < Q.w + n + 1, ys l = ys' l)
    (hJ : ∀ m ≤ n, Js (Q.w + m - Q.P.d) = Js' (Q.w + m - Q.P.d)) :
    runState Q V gs ys Js n = runState Q V gs' ys' Js' n ∧
      innov Q gs ys Js n = innov Q gs' ys' Js' n := by
  have hw := Q.w_pos
  refine ⟨runState_congr Q V (N := n) (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega))
    (fun m hm => hJ m (by omega)) n le_rfl, ?_⟩
  unfold innov
  rw [hg _ (by omega), hy _ (by omega), hJ n le_rfl]

theorem lenStep_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {Js Js' : ℕ → ℕ}
    (pt : ℕ → Pt) (z : Pt) {n : ℕ} (hg : ∀ l < Q.w + n, gs l = gs' l)
    (hy : ∀ l < Q.w + n + 1, ys l = ys' l)
    (hJ : ∀ m ≤ n, Js (Q.w + m - Q.P.d) = Js' (Q.w + m - Q.P.d)) :
    lenStep Q V gs ys Js pt z n = lenStep Q V gs' ys' Js' pt z n := by
  have hw := Q.w_pos
  obtain ⟨h1, h2⟩ := step_congr Q V hg hy hJ
  have hs : runSpur Q V gs ys Js n = runSpur Q V gs' ys' Js' n := by
    unfold runSpur
    rw [h1, h2]
  have hc : runChoice Q V gs ys Js n = runChoice Q V gs' ys' Js' n := by
    unfold runChoice
    rw [hs, h1, hg _ (by omega), hy _ (by omega)]
  unfold lenStep
  rw [hs, hc]

/-! ## Measurability of the step cost -/

/-- The first `k` letters of a sequence. -/
def truncW {α : Type*} (f : ℕ → α) (k : ℕ) : Fin k → α := fun i => f i.val

/-- A finite word of naturals as a sequence, continued by `0`. -/
def extN {k : ℕ} (f : Fin k → ℕ) : ℕ → ℕ := fun l => if h : l < k then f ⟨l, h⟩ else 0

theorem ext_truncW {N : ℕ} (hN : 0 < N) (f : ℕ → Fin N) {k l : ℕ} (hl : l < k) :
    WP_U3.ext hN (truncW f k) l = f l := by
  unfold WP_U3.ext truncW
  rw [dite_eq_left hl]

theorem extN_truncW (f : ℕ → ℕ) {k l : ℕ} (hl : l < k) : extN (truncW f k) l = f l := by
  unfold extN truncW
  rw [dite_eq_left hl]

theorem measurable_classG (G : StripGrid) (l : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => classG G q l :=
  (WP_U3.measurable_classOf G.Ng_pos (WP_U1.measurableSet_gapSet G)
    (WP_U1.gapSet_disjoint G)).comp ((measurable_pi_apply l).comp measurable_fst)

theorem measurable_classH (G : StripGrid) (l : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => classH G q l :=
  (WP_U3.measurable_classOf G.Ny_pos (WP_U3.measurableSet_heightSet G)
    (WP_U1.heightSet_disjoint G)).comp ((measurable_pi_apply l).comp measurable_snd)

theorem measurable_truncW_classG (G : StripGrid) (k : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => truncW (classG G q) k :=
  measurable_pi_iff.mpr fun i => measurable_classG G i.val

theorem measurable_truncW_classH (G : StripGrid) (k : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => truncW (classH G q) k :=
  measurable_pi_iff.mpr fun i => measurable_classH G i.val

theorem continuous_psiRel (ρ : Row Q.G) (p : Fin (ρ.e + 1)) :
    Continuous fun z : ℝ × ℝ => psiRel Q ρ p z.1 z.2 := by
  unfold psiRel
  fun_prop

theorem measurableSet_pieceSet (ρ : Row Q.G) (p : Fin (ρ.e + 1)) (θ : ℝ) :
    MeasurableSet (pieceSet Q ρ p θ) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc 0 (Q.G.q (ρ.gaps p))} :=
    measurable_fst measurableSet_Ioc
  have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Icc 0 Q.G.h} := measurable_snd measurableSet_Icc
  have h3 : MeasurableSet {z : ℝ × ℝ | psiRel Q ρ p z.1 z.2 ≤ θ} :=
    measurableSet_le (continuous_psiRel Q ρ p).measurable measurable_const
  exact h1.inter (h2.inter h3)

/-- The samples of three strips in which a neighbour vertex qualifies for a vertex `u` at the
level `j` form a measurable set. -/
theorem measurableSet_qualAt (u j i : ℕ) :
    MeasurableSet {ω : Samp3 |
      qualAt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) u j
        (iPoint (pick (upAt Q (classG Q.G ω.1) (classH Q.G ω.1) u) ω.2.1 ω.2.2) i)} := by
  obtain ⟨D, hD⟩ : ∃ D : Samp3 → (Fin (u + Q.P.d) → Fin Q.G.Ng) × (Fin (u + Q.P.d) → Fin Q.G.Ny),
      D = fun ω => (truncW (classG Q.G ω.1) (u + Q.P.d), truncW (classH Q.G ω.1) (u + Q.P.d)) :=
    ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin (u + Q.P.d) → Fin Q.G.Ng) × (Fin (u + Q.P.d) → Fin Q.G.Ny) →
      Samp3 → Prop, P = fun b ω =>
        qualAt Q (WP_U3.ext Q.G.Ng_pos b.1) (WP_U3.ext Q.G.Ny_pos b.2) (iPoint ω.1) u j
          (iPoint (pick (upAt Q (WP_U3.ext Q.G.Ng_pos b.1) (WP_U3.ext Q.G.Ny_pos b.2) u)
            ω.2.1 ω.2.2) i) := ⟨_, rfl⟩
  have hDm : Measurable D := by
    rw [hD]
    exact ((measurable_truncW_classG Q.G _).comp measurable_fst).prodMk
      ((measurable_truncW_classH Q.G _).comp measurable_fst)
  have heq : {ω : Samp3 | qualAt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) u j
        (iPoint (pick (upAt Q (classG Q.G ω.1) (classH Q.G ω.1) u) ω.2.1 ω.2.2) i)} =
      {ω | P (D ω) ω} := by
    ext ω
    rw [hP, hD]
    simp only [Set.mem_ofPred_eq]
    have hg : ∀ l < u + Q.P.d, classG Q.G ω.1 l =
        WP_U3.ext Q.G.Ng_pos (truncW (classG Q.G ω.1) (u + Q.P.d)) l :=
      fun l hl => (ext_truncW _ _ hl).symm
    have hy : ∀ l < u + Q.P.d, classH Q.G ω.1 l =
        WP_U3.ext Q.G.Ny_pos (truncW (classH Q.G ω.1) (u + Q.P.d)) l :=
      fun l hl => (ext_truncW _ _ hl).symm
    rw [upAt_congr Q hg hy, qualAt_congr Q _ hg hy]
  rw [heq]
  refine measurableSet_of_data hDm fun b => ?_
  rw [hP]
  dsimp only
  unfold qualAt upAt
  rcases rowAt Q (WP_U3.ext Q.G.Ng_pos b.1) (WP_U3.ext Q.G.Ny_pos b.2) u with _ | ρ
  · exact MeasurableSet.empty
  · dsimp only
    unfold QualPt
    have : {ω : Samp3 |
        ∃ p, ((iPoint (pick (upOf Q ρ) ω.2.1 ω.2.2) i).1 - (iPoint ω.1 (u + p.val)).1,
          lamOf Q.G (upOf Q ρ) (iPoint (pick (upOf Q ρ) ω.2.1 ω.2.2) i).2) ∈
            pieceSet Q ρ p (Q.P.θ j)} =
        ⋃ p : Fin (ρ.e + 1), (fun ω : Samp3 =>
            ((iPoint (pick (upOf Q ρ) ω.2.1 ω.2.2) i).1 - (iPoint ω.1 (u + p.val)).1,
              lamOf Q.G (upOf Q ρ) (iPoint (pick (upOf Q ρ) ω.2.1 ω.2.2) i).2)) ⁻¹'
            pieceSet Q ρ p (Q.P.θ j) := by
      ext ω
      simp
    rw [this]
    refine MeasurableSet.iUnion fun p => ?_
    refine measurableSet_preimage ?_ (measurableSet_pieceSet Q ρ p _)
    have hpick : Continuous fun ω : Samp3 => iPoint (pick (upOf Q ρ) ω.2.1 ω.2.2) i := by
      unfold pick
      split_ifs
      · exact (WP_U6a.continuous_iPoint i).comp (continuous_snd.comp continuous_snd)
      · exact (WP_U6a.continuous_iPoint i).comp (continuous_fst.comp continuous_snd)
    have hX : Continuous fun ω : Samp3 => iPoint ω.1 (u + p.val) :=
      (WP_U6a.continuous_iPoint _).comp continuous_fst
    refine Continuous.measurable ?_
    refine (hpick.fst.sub hX.fst).prodMk ?_
    unfold lamOf
    split_ifs
    · exact hpick.snd
    · exact continuous_const.sub hpick.snd

theorem measurable_realJ (u : ℕ) :
    Measurable fun ω : Samp3 =>
      realJ Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 u := by
  unfold realJ spurClass
  refine measurable_natFindD _ (fun j => ?_) _
  have : {ω : Samp3 |
      (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) u j
        (iPoint (pick (upAt Q (classG Q.G ω.1) (classH Q.G ω.1) u) ω.2.1 ω.2.2) i)} =
      {_ω | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, {ω | qualAt Q (classG Q.G ω.1) (classH Q.G ω.1)
        (iPoint ω.1) u j (iPoint (pick (upAt Q (classG Q.G ω.1) (classH Q.G ω.1) u)
          ω.2.1 ω.2.2) i)} := by
    ext ω
    simp
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i => measurableSet_qualAt Q u j i)

theorem measurable_realTgt (u : ℕ) :
    Measurable fun ω : Samp3 =>
      realTgt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 u := by
  unfold realTgt tgtIdx
  refine measurable_natFindD _ (fun i => ?_) _
  exact measurableSet_of_data (measurable_realJ Q u) (P := fun j ω =>
    qualAt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) u j
      (iPoint (pick (upAt Q (classG Q.G ω.1) (classH Q.G ω.1) u) ω.2.1 ω.2.2) i))
    fun j => measurableSet_qualAt Q u j i

theorem continuous_choiceLen_iPoint {w : ℕ} (t : ℕ) (ch : List (Edge w)) :
    Continuous fun q : (ℕ → ℝ) × (ℕ → ℝ) => WP_U3.choiceLen (iPoint q) t ch := by
  unfold WP_U3.choiceLen
  refine continuous_list_sum _ fun e _ => ?_
  have h1 := WP_U6a.continuous_iPoint (t + 1 - e.1.1.val)
  have h2 := WP_U6a.continuous_iPoint (t + 1 - e.1.2.val)
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  fun_prop

theorem continuous_tgtPt (G : StripGrid) (up : Bool) (i : ℕ) :
    Continuous fun r : ((ℕ → ℝ) × (ℕ → ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ)) => tgtPt G up r.1 r.2 i := by
  have h1 := (WP_U6a.continuous_iPoint i).comp
    (continuous_snd : Continuous fun r : ((ℕ → ℝ) × (ℕ → ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ)) => r.2)
  have h2 := (WP_U6a.continuous_iPoint i).comp
    (continuous_fst : Continuous fun r : ((ℕ → ℝ) × (ℕ → ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ)) => r.1)
  cases up
  · exact h2.fst.prodMk (h2.snd.sub continuous_const)
  · exact h1.fst.prodMk (continuous_const.add h1.snd)

/-- The cost of a step is a measurable function of the sample of three strips (the field
`measurable_len` of `WP_U6s.StripSpurBound`). -/
theorem measurable_lenR (n : ℕ) :
    Measurable fun ω : Samp3 => lenR Q V ω.1 ω.2.1 ω.2.2 n := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  obtain ⟨k, hk⟩ : ∃ k, k = Q.w + n + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Samp3 → (Fin k → Fin Q.G.Ng) × (Fin k → Fin Q.G.Ny) × (Fin k → ℕ) × ℕ,
      D = fun ω => (truncW (classG Q.G ω.1) k, truncW (classH Q.G ω.1) k,
        truncW (fun u => realJ Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 u) k,
        realTgt Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2
          (Q.w + n - Q.P.d)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin k → Fin Q.G.Ng) × (Fin k → Fin Q.G.Ny) × (Fin k → ℕ) × ℕ →
      Samp3 → ℝ, F = fun b ω =>
        lenStep Q V (WP_U3.ext Q.G.Ng_pos b.1) (WP_U3.ext Q.G.Ny_pos b.2.1) (extN b.2.2.1)
          (iPoint ω.1) (tgtPt Q.G (upAt Q (WP_U3.ext Q.G.Ng_pos b.1)
            (WP_U3.ext Q.G.Ny_pos b.2.1) (Q.w + n - Q.P.d)) ω.2.1 ω.2.2 b.2.2.2) n := ⟨_, rfl⟩
  have hJm : Measurable fun ω : Samp3 =>
      truncW (fun u => realJ Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 u) k := by
    have h : (fun ω : Samp3 =>
        truncW (fun u => realJ Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 u) k) =
        fun ω (i : Fin k) =>
          realJ Q (classG Q.G ω.1) (classH Q.G ω.1) (iPoint ω.1) ω.2.1 ω.2.2 i.val := rfl
    rw [h]
    exact measurable_pi_iff.mpr fun i => measurable_realJ Q i.val
  have hDm : Measurable D := by
    rw [hD]
    exact ((measurable_truncW_classG Q.G k).comp measurable_fst).prodMk
      (((measurable_truncW_classH Q.G k).comp measurable_fst).prodMk
        (hJm.prodMk (measurable_realTgt Q _)))
  have hFm : ∀ b, Measurable (F b) := by
    intro b
    rw [hF]
    dsimp only
    unfold lenStep
    refine Continuous.measurable ?_
    refine ((continuous_choiceLen_iPoint _ _).comp continuous_fst).add ?_
    split_ifs
    · refine continuous_const.mul ?_
      have h1 := (WP_U6a.continuous_iPoint (Q.w + n - Q.P.d)).comp
        (continuous_fst : Continuous fun ω : Samp3 => ω.1)
      have h2 := (continuous_tgtPt Q.G (upAt Q (WP_U3.ext Q.G.Ng_pos b.1)
        (WP_U3.ext Q.G.Ny_pos b.2.1) (Q.w + n - Q.P.d)) b.2.2.2).comp
          (continuous_snd : Continuous fun ω : Samp3 => ω.2)
      simp only [BHHBounds.sqDist]
      exact Real.continuous_sqrt.comp
        (((h1.fst.sub h2.fst).pow 2).add ((h1.snd.sub h2.snd).pow 2))
    · exact continuous_const
  have heq : ∀ ω : Samp3, lenR Q V ω.1 ω.2.1 ω.2.2 n = F (D ω) ω := by
    intro ω
    rw [hF, hD]
    dsimp only
    unfold lenR
    rw [upAt_congr Q (gs' := WP_U3.ext Q.G.Ng_pos (truncW (classG Q.G ω.1) k))
      (ys' := WP_U3.ext Q.G.Ny_pos (truncW (classH Q.G ω.1) k))
      (fun l hl => (ext_truncW _ _ (by omega)).symm)
      (fun l hl => (ext_truncW _ _ (by omega)).symm)]
    exact lenStep_congr Q V _ _ (fun l hl => (ext_truncW _ _ (by omega)).symm)
      (fun l hl => (ext_truncW _ _ (by omega)).symm)
      (fun m hm => (extN_truncW _ (by omega)).symm)
  have hfun : (fun ω : Samp3 => lenR Q V ω.1 ω.2.1 ω.2.2 n) = fun ω => F (D ω) ω :=
    funext heq
  rw [hfun]
  exact measurable_of_data hDm hFm

end

end TSPConstant.WP_U6c
