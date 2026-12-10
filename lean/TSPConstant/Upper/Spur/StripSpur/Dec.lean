/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Summary

/-!
# The side of the decoupled windows

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Lemma 9.12 `ub:lem:pieces` and Lemma 9.13
`ub:lem:spurclass`). After the decoupling of a neighbour (file `Compact`), its points near the
strip are independent families `y v` of points in the windows `(0, c_v] × [0, h)` of the gaps
`v`, moved to the start of the gap `v` (`famPts`). This file reads the side of this set of
points (`setSide`) from the families:

* `relQual u j p`: the points of the family of the piece `p` of the vertex `u` that qualify at
  the level `j`, in the coordinates of the window;
* `decJ`, `decP`, `decSide`: the spur class (least level with a qualifying point), the first
  piece with a qualifying point, and the target (the least qualifying point of this piece);
* `decSide_agree`: for a strip whose gaps contain the windows, the side of `famPts` and
  `decSide` agree at every designated vertex of the direction of the windows;
* measurability of `decJ` and of the target.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt)

noncomputable section

/-! ## The least point in the lexicographic order -/

/-- `z₀` is the least point of `S` in the lexicographic order. -/
def LexLeast (S : Set Pt) (z₀ : Pt) : Prop :=
  z₀ ∈ S ∧ ∀ z ∈ S, z₀.1 < z.1 ∨ (z₀.1 = z.1 ∧ z₀.2 ≤ z.2)

theorem lexMin_eq_of_lexLeast {S : Set Pt} {z₀ : Pt} (h : LexLeast S z₀) : lexMin S = z₀ := by
  have hx : sInf (Prod.fst '' S) = z₀.1 := by
    refine IsLeast.csInf_eq ⟨⟨z₀, h.1, rfl⟩, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    rcases h.2 z hz with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hy : sInf (Prod.snd '' (S ∩ {z | z.1 = sInf (Prod.fst '' S)})) = z₀.2 := by
    refine IsLeast.csInf_eq ⟨⟨z₀, ⟨h.1, hx.symm⟩, rfl⟩, ?_⟩
    rintro x ⟨z, ⟨hz, hz1⟩, rfl⟩
    have hz1' : z.1 = z₀.1 := by
      rw [← hx]
      exact hz1
    rcases h.2 z hz with h1 | h1
    · exact absurd hz1' (ne_of_gt h1)
    · exact h1.2
  unfold lexMin
  rw [hy, hx]

theorem exists_lexLeast {S : Set Pt} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ z₀, LexLeast S z₀ := by
  obtain ⟨a, ha, hamin⟩ := Set.exists_min_image S Prod.fst hS hne
  have hS' : (S ∩ {z | z.1 = a.1}).Finite := hS.subset Set.inter_subset_left
  obtain ⟨b, hb, hbmin⟩ := Set.exists_min_image (S ∩ {z | z.1 = a.1}) Prod.snd hS'
    ⟨a, ha, rfl⟩
  have hb1 : b.1 = a.1 := hb.2
  refine ⟨b, hb.1, fun z hz => ?_⟩
  rcases lt_or_eq_of_le (hamin z hz) with h | h
  · left
    rw [hb1]
    exact h
  · right
    exact ⟨hb1.trans h, hbmin z ⟨hz, h.symm⟩⟩

theorem lexLeast_lexMin {S : Set Pt} (hS : S.Finite) (hne : S.Nonempty) :
    LexLeast S (lexMin S) := by
  obtain ⟨z₀, h⟩ := exists_lexLeast hS hne
  rw [lexMin_eq_of_lexLeast h]
  exact h

/-- A point moved by `c` along the first coordinate. -/
def trX (c : ℝ) (z : Pt) : Pt := (c + z.1, z.2)

/-! ## The families of the windows -/

variable (Q : SpurProblem)

variable {K : ℕ}

/-- The points of the family of the window `v` (none if `v ≥ K`). -/
def winPts (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (v : ℕ) : Set Pt :=
  {z | ∃ (h : v < K) (l : Fin (k ⟨v, h⟩)), y ⟨v, h⟩ l = z}

/-- The points, in the coordinates of the window of the piece `p` of the vertex `u`, that
qualify for `u` at the level `j`. -/
def cset (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u j p : ℕ) : Set Pt :=
  match rowAt Q gs ys u with
  | some ρ => {z | ∃ hp : p < ρ.e + 1,
      (z.1, lamOf Q.G (upOf Q ρ) z.2) ∈ pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j)}
  | none => ∅

/-- The points of the family of the piece `p` of the vertex `u` that qualify at the level `j`. -/
def relQual (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u j p : ℕ) : Set Pt :=
  winPts k y (u + p) ∩ cset Q gs ys u j p

/-- The spur class of the vertex `u` read in the families. -/
def decJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty)
    (Q.P.Nθ + 1)

/-- The first piece of the vertex `u` with a point that qualifies at the spur class. -/
def decP (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : ℕ :=
  natFindD (fun p => (relQual Q gs ys k y u (decJ Q gs ys k y u) p).Nonempty) 0

/-- The side read in the families: the spur classes, and as target the least qualifying point
of the first piece with one, moved to the start of its gap. -/
def decSide (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) : Side :=
  ⟨decJ Q gs ys k y, fun u => trX (pt (u + decP Q gs ys k y u)).1
    (lexMin (relQual Q gs ys k y u (decJ Q gs ys k y u) (decP Q gs ys k y u)))⟩

/-- The points of the families, each moved to the start of its gap. -/
def famPts (pt : ℕ → Pt) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) : Set Pt :=
  range fun σ : (Σ v, Fin (k v)) => ((pt σ.1.val).1 + (y σ.1 σ.2).1, (y σ.1 σ.2).2)

theorem winPts_finite (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (v : ℕ) :
    (winPts k y v).Finite := by
  by_cases h : v < K
  · refine (Set.finite_range (y ⟨v, h⟩)).subset ?_
    rintro z ⟨h', l, hl⟩
    exact ⟨l, hl⟩
  · convert Set.finite_empty
    ext z
    simp only [winPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h', _⟩
    exact h h'

/-- No point qualifies for a vertex without a row. -/
theorem relQual_of_none {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u : ℕ}
    (hr : rowAt Q gs ys u = none) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt)
    (j p : ℕ) : relQual Q gs ys k y u j p = ∅ := by
  ext z
  simp only [relQual, cset, hr, Set.mem_inter_iff, Set.mem_empty_iff_false, and_false]

theorem decJ_of_none {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {u : ℕ}
    (hr : rowAt Q gs ys u = none) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) :
    decJ Q gs ys k y u = Q.P.Nθ + 1 := by
  unfold decJ
  refine natFindD_of_not ?_
  rintro ⟨j, -, p, hp⟩
  rw [relQual_of_none Q hr] at hp
  exact Set.not_nonempty_empty hp

/-! ## The agreement with the side of the set of points -/

/-- **The side of the decoupled windows**: if the gaps of the strip contain the windows of
their classes, the side of the points of the families (`setSide` of `famPts`) agrees with
`decSide` at every designated vertex of the direction of the windows. -/
theorem decSide_agree {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt} {up : Bool}
    {m : ℕ} {k : Fin (Q.w - 1 + m) → ℕ} {y : (v : Fin (Q.w - 1 + m)) → Fin (k v) → Pt}
    (hgap : ∀ v < Q.w - 1 + m, (pt v).1 + Q.G.q (gs v) ≤ (pt (v + 1)).1)
    (hy : ∀ v l, (y v l).1 ∈ Ioc 0 (winCl Q gs ys up m v.val))
    {n : ℕ} (hn : n < m) (hup : upAt Q gs ys (Q.w + n - Q.P.d) = up) :
    SideAgree Q (setSide Q gs ys pt (famPts pt k y)) (decSide Q gs ys pt k y)
      (Q.w + n - Q.P.d) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨u, hu⟩ : ∃ u, u = Q.w + n - Q.P.d := ⟨_, rfl⟩
  rw [← hu] at hup ⊢
  have hX : ∀ i j, i ≤ j → j ≤ Q.w - 1 + m → (pt i).1 ≤ (pt j).1 := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (by linarith [hgap j (by omega), q_nonneg Q.G (gs j)])
  rcases hr : rowAt Q gs ys u with _ | ρ
  · have h1 : ¬∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ (qualSet Q gs ys pt (famPts pt k y) u j).Nonempty := by
      rintro ⟨j, -, z, -, hz⟩
      unfold qualAt at hz
      rw [hr] at hz
      exact hz
    have hJ1 : setJ Q gs ys pt (famPts pt k y) u = Q.P.Nθ + 1 := natFindD_of_not h1
    have hJ2 : decJ Q gs ys k y u = Q.P.Nθ + 1 := decJ_of_none Q hr k y
    refine ⟨hJ1.trans hJ2.symm, fun hle => ?_⟩
    change setJ Q gs ys pt (famPts pt k y) u ≤ Q.P.Nθ at hle
    omega
  obtain ⟨-, hgaps, hE, -, -⟩ := rowAt_spec Q hr
  have hupρ : upOf Q ρ = up := by
    unfold upAt at hup
    rw [hr] at hup
    exact hup
  have huK : u + ρ.e < Q.w - 1 + m := by omega
  -- the windows of the pieces are the windows of their classes
  have hcl : ∀ v (l : Fin (k v)), (y v l).1 ≤ Q.G.q (gs v.val) := fun v l =>
    (hy v l).2.trans (winCl_le Q gs ys up m v.val)
  -- a point of the window `v` lies in the gap `v`
  have hwin : ∀ (v v' : ℕ), v < Q.w - 1 + m → v' < Q.w - 1 + m → ∀ x : ℝ,
      (pt v).1 < x → x ≤ (pt v).1 + Q.G.q (gs v) → (pt v').1 < x →
      x ≤ (pt v').1 + Q.G.q (gs v') → v = v' := by
    intro v v' hv hv' x h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hX (v + 1) v' (by omega) (by omega)
      linarith [hgap v hv]
    · have := hX (v' + 1) v (by omega) (by omega)
      linarith [hgap v' hv']
  have hchar : ∀ j z, z ∈ qualSet Q gs ys pt (famPts pt k y) u j ↔
      ∃ p, ∃ z' ∈ relQual Q gs ys k y u j p, z = trX (pt (u + p)).1 z' := by
    intro j z
    constructor
    · rintro ⟨⟨⟨⟨v, hvK⟩, l⟩, rfl⟩, hq⟩
      unfold qualAt at hq
      rw [hr] at hq
      obtain ⟨p, hp⟩ := hq
      have hp' := hp.1
      have hpe : p.val ≤ ρ.e := Nat.lt_succ_iff.mp p.isLt
      have hqp : Q.G.q (ρ.gaps p) = Q.G.q (gs (u + p.val)) := by rw [hgaps p]
      dsimp only at hp'
      rw [hqp] at hp'
      have hv : v = u + p.val := by
        refine hwin v (u + p.val) hvK (by omega) ((pt v).1 + (y ⟨v, hvK⟩ l).1) ?_ ?_ ?_ ?_
        · linarith [(hy ⟨v, hvK⟩ l).1]
        · linarith [hcl ⟨v, hvK⟩ l]
        · linarith [hp'.1]
        · linarith [hp'.2]
      subst hv
      refine ⟨p.val, y ⟨u + p.val, hvK⟩ l, ⟨⟨hvK, l, rfl⟩, ?_⟩, ?_⟩
      · unfold cset
        rw [hr]
        refine ⟨p.isLt, ?_⟩
        have hz : ((pt (u + p.val)).1 + (y ⟨u + p.val, hvK⟩ l).1 - (pt (u + p.val)).1,
            lamOf Q.G (upOf Q ρ) (y ⟨u + p.val, hvK⟩ l).2) =
            ((y ⟨u + p.val, hvK⟩ l).1, lamOf Q.G (upOf Q ρ) (y ⟨u + p.val, hvK⟩ l).2) := by
          congr 1
          ring
        rw [← hz]
        exact hp
      · rfl
    · rintro ⟨p, z', ⟨⟨hvK, l, rfl⟩, hc⟩, rfl⟩
      unfold cset at hc
      rw [hr] at hc
      obtain ⟨hp, hc⟩ := hc
      refine ⟨⟨⟨⟨u + p, hvK⟩, l⟩, rfl⟩, ?_⟩
      unfold qualAt
      rw [hr]
      refine ⟨⟨p, hp⟩, ?_⟩
      have hz : ((trX (pt (u + p)).1 (y ⟨u + p, hvK⟩ l)).1 - (pt (u + (⟨p, hp⟩ :
          Fin (ρ.e + 1)).val)).1, lamOf Q.G (upOf Q ρ) (trX (pt (u + p)).1
            (y ⟨u + p, hvK⟩ l)).2) =
          ((y ⟨u + p, hvK⟩ l).1, lamOf Q.G (upOf Q ρ) (y ⟨u + p, hvK⟩ l).2) := by
        simp only [trX]
        congr 1
        ring
      rw [hz]
      exact hc
  have hne : ∀ j, (qualSet Q gs ys pt (famPts pt k y) u j).Nonempty ↔
      ∃ p, (relQual Q gs ys k y u j p).Nonempty := by
    intro j
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨p, z', hz', -⟩ := (hchar j z).mp hz
      exact ⟨p, z', hz'⟩
    · rintro ⟨p, z', hz'⟩
      exact ⟨_, (hchar j _).mpr ⟨p, z', hz', rfl⟩⟩
  have hJ : setJ Q gs ys pt (famPts pt k y) u = decJ Q gs ys k y u := by
    unfold setJ decJ
    exact natFindD_congr (fun j => and_congr Iff.rfl (hne j)) _
  refine ⟨hJ, fun hle => ?_⟩
  change setJ Q gs ys pt (famPts pt k y) u ≤ Q.P.Nθ at hle
  change lexMin (qualSet Q gs ys pt (famPts pt k y) u (setJ Q gs ys pt (famPts pt k y) u)) =
    trX (pt (u + decP Q gs ys k y u)).1
      (lexMin (relQual Q gs ys k y u (decJ Q gs ys k y u) (decP Q gs ys k y u)))
  rw [hJ]
  rw [hJ] at hle
  obtain ⟨J, hJdef⟩ : ∃ J, J = decJ Q gs ys k y u := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀, p₀ = decP Q gs ys k y u := ⟨_, rfl⟩
  rw [← hJdef, ← hp₀def]
  rw [← hJdef] at hle
  have hexJ : ∃ p, (relQual Q gs ys k y u J p).Nonempty := by
    have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty := by
      by_contra hno
      have : decJ Q gs ys k y u = Q.P.Nθ + 1 := natFindD_of_not hno
      omega
    rw [hJdef]
    exact (natFindD_spec hex).2
  have hp₀ : (relQual Q gs ys k y u J p₀).Nonempty := by
    rw [hp₀def, hJdef]
    unfold decP
    rw [← hJdef]
    exact natFindD_spec hexJ
  have hp₀min : ∀ p, (relQual Q gs ys k y u J p).Nonempty → p₀ ≤ p := by
    intro p hp
    rw [hp₀def]
    unfold decP
    rw [← hJdef]
    exact natFindD_le hp
  have hfin : (relQual Q gs ys k y u J p₀).Finite :=
    (winPts_finite k y (u + p₀)).subset Set.inter_subset_left
  have hL := lexLeast_lexMin hfin hp₀
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = lexMin (relQual Q gs ys k y u J p₀) := ⟨_, rfl⟩
  rw [← hz₀] at hL ⊢
  refine lexMin_eq_of_lexLeast ⟨(hchar J _).mpr ⟨p₀, z₀, hL.1, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨p, z', hz', rfl⟩ := (hchar J z).mp hz
  have hpp : p₀ ≤ p := hp₀min p ⟨z', hz'⟩
  rcases lt_or_eq_of_le hpp with hlt | heq
  · left
    obtain ⟨⟨hvK, l, hl⟩, -⟩ := hz'
    obtain ⟨⟨hvK₀, l₀, hl₀⟩, -⟩ := hL.1
    have h1 : 0 < z'.1 := by
      rw [← hl]
      exact (hy _ l).1
    have h2 : z₀.1 ≤ Q.G.q (gs (u + p₀)) := by
      rw [← hl₀]
      exact hcl _ l₀
    have h3 := hgap (u + p₀) hvK₀
    have h4 := hX (u + p₀ + 1) (u + p) (by omega) (by omega)
    simp only [trX]
    linarith
  · subst heq
    simp only [trX]
    rcases hL.2 z' hz' with h | h
    · left
      linarith
    · right
      exact ⟨by rw [h.1], h.2⟩

/-! ## Measurability -/

theorem measurableSet_cset (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (u j p : ℕ) :
    MeasurableSet (cset Q gs ys u j p) := by
  unfold cset
  rcases rowAt Q gs ys u with _ | ρ
  · exact MeasurableSet.empty
  · dsimp only
    by_cases hp : p < ρ.e + 1
    · have : {z : Pt | ∃ hp : p < ρ.e + 1,
          (z.1, lamOf Q.G (upOf Q ρ) z.2) ∈ pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j)} =
          (fun z : Pt => (z.1, lamOf Q.G (upOf Q ρ) z.2)) ⁻¹' pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
      rw [this]
      refine measurableSet_preimage ?_ (measurableSet_pieceSet Q ρ _ _)
      refine Continuous.measurable (continuous_fst.prodMk ?_)
      unfold lamOf
      split_ifs
      · exact continuous_snd
      · exact continuous_const.sub continuous_snd
    · have : {z : Pt | ∃ hp : p < ρ.e + 1,
          (z.1, lamOf Q.G (upOf Q ρ) z.2) ∈ pieceSet Q ρ ⟨p, hp⟩ (Q.P.θ j)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩
        exact hp h
      rw [this]
      exact MeasurableSet.empty

theorem relQual_eq_image (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u j p : ℕ) (h : u + p < K) :
    relQual Q gs ys k y u j p =
      y ⟨u + p, h⟩ '' {l | y ⟨u + p, h⟩ l ∈ cset Q gs ys u j p} := by
  ext z
  constructor
  · rintro ⟨⟨h', l, rfl⟩, hc⟩
    exact ⟨l, hc, rfl⟩
  · rintro ⟨l, hc, rfl⟩
    exact ⟨⟨h, l, rfl⟩, hc⟩

theorem relQual_of_ge (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u j p : ℕ) (h : ¬u + p < K) :
    relQual Q gs ys k y u j p = ∅ := by
  ext z
  simp only [relQual, winPts, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨h', -⟩, -⟩
  exact h h'

theorem measurableSet_relQual_nonempty (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny)
    (k : Fin K → ℕ) (u j p : ℕ) :
    MeasurableSet {y : (v : Fin K) → Fin (k v) → Pt | (relQual Q gs ys k y u j p).Nonempty} := by
  by_cases h : u + p < K
  · have : {y : (v : Fin K) → Fin (k v) → Pt | (relQual Q gs ys k y u j p).Nonempty} =
        ⋃ l : Fin (k ⟨u + p, h⟩), (fun y : (v : Fin K) → Fin (k v) → Pt => y ⟨u + p, h⟩ l) ⁻¹'
          cset Q gs ys u j p := by
      ext y
      simp only [relQual_eq_image Q gs ys k y u j p h, Set.image_nonempty, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_preimage]
      rfl
    rw [this]
    refine MeasurableSet.iUnion fun l =>
      measurableSet_preimage ?_ (measurableSet_cset Q gs ys u j p)
    exact (measurable_pi_apply l).comp (measurable_pi_apply _)
  · have : {y : (v : Fin K) → Fin (k v) → Pt | (relQual Q gs ys k y u j p).Nonempty} = ∅ := by
      ext y
      simp [relQual_of_ge Q gs ys k y u j p h]
    rw [this]
    exact MeasurableSet.empty

theorem measurable_decJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ) (u : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => decJ Q gs ys k y u := by
  unfold decJ
  refine measurable_natFindD _ (fun j => ?_) _
  have : {y : (v : Fin K) → Fin (k v) → Pt |
      (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty} =
      {_y | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ p, {y | (relQual Q gs ys k y u j p).Nonempty} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [this]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun p => measurableSet_relQual_nonempty Q gs ys k u j p)

theorem measurable_decP (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ) (u : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => decP Q gs ys k y u := by
  unfold decP
  refine measurable_natFindD _ (fun p => ?_) _
  exact measurableSet_of_data (measurable_decJ Q gs ys k u)
    (P := fun j y => (relQual Q gs ys k y u j p).Nonempty)
    fun j => measurableSet_relQual_nonempty Q gs ys k u j p

/-- The least point of the points of a finite family in a measurable set is measurable in the
family. -/
theorem measurable_lexMin_image {ι : Type*} [Finite ι] {C : Set Pt} (hC : MeasurableSet C) :
    Measurable fun P : ι → Pt => lexMin (P '' {i | P i ∈ C}) := by
  classical
  obtain ⟨bq, hbq⟩ : ∃ bq : (ι → Pt) → ι → Bool,
      bq = fun (P : ι → Pt) (i : ι) => decide (P i ∈ C) := ⟨_, rfl⟩
  have hbqm : Measurable bq := by
    rw [hbq]
    exact measurable_pi_iff.mpr fun i => measurable_bool_of_set
      (measurableSet_preimage (t := C) (measurable_pi_apply i) hC)
  obtain ⟨xs, hxs⟩ : ∃ xs : (ι → Pt) → ℝ,
      xs = fun (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | bq P i = true}) := ⟨_, rfl⟩
  have hxsm : Measurable xs := by
    rw [hxs]
    exact measurable_of_data hbqm
      (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | b i = true}))
      fun b => measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).1)
        (fun i => measurable_fst.comp (measurable_pi_apply i)) b
  obtain ⟨by', hby'⟩ : ∃ by' : (ι → Pt) → ι → Bool,
      by' = fun (P : ι → Pt) (i : ι) => decide (bq P i = true ∧ (P i).1 = xs P) := ⟨_, rfl⟩
  have hby'm : Measurable by' := by
    rw [hby']
    refine measurable_pi_iff.mpr fun i => measurable_bool_of_set ?_
    change MeasurableSet ({P | bq P i = true} ∩ {P | (P i).1 = xs P})
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply i |>.comp hbqm) (measurableSet_singleton true)
    · exact measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) hxsm
  have heq : ∀ P : ι → Pt, lexMin (P '' {i | P i ∈ C}) =
      (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := by
    intro P
    rw [lexMin_image]
    have hs : {i | P i ∈ C} = {i | bq P i = true} := by
      ext i
      rw [hbq]
      simp
    have hx : xs P = sInf ((fun i => (P i).1) '' {i | bq P i = true}) := by rw [hxs]
    rw [hs, ← hx]
    congr 2
    ext i
    rw [hby']
    simp
  have hfun : (fun P : ι → Pt => lexMin (P '' {i | P i ∈ C})) =
      fun P => (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := funext heq
  rw [hfun]
  refine hxsm.prodMk ?_
  exact measurable_of_data hby'm
    (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).2) '' {i | b i = true}))
    fun b => measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).2)
      (fun i => measurable_snd.comp (measurable_pi_apply i)) b

theorem measurable_lexMin_relQual (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    (u j p : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQual Q gs ys k y u j p) := by
  by_cases h : u + p < K
  · have hfun : (fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQual Q gs ys k y u j p)) =
        (fun P : Fin (k ⟨u + p, h⟩) → Pt => lexMin (P '' {i | P i ∈ cset Q gs ys u j p})) ∘
          fun y => y ⟨u + p, h⟩ := by
      funext y
      simp only [Function.comp, relQual_eq_image Q gs ys k y u j p h]
    rw [hfun]
    exact (measurable_lexMin_image (measurableSet_cset Q gs ys u j p)).comp
      (measurable_pi_apply _)
  · have hfun : (fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQual Q gs ys k y u j p)) =
        fun _ => lexMin ∅ := by
      funext y
      rw [relQual_of_ge Q gs ys k y u j p h]
    rw [hfun]
    exact measurable_const

/-- The target of `decSide` is measurable in the points of the strip and the families. -/
theorem measurable_decZ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (k : Fin K → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {pt : Ω → ℕ → Pt} (hpt : Measurable pt)
    {y : Ω → (v : Fin K) → Fin (k v) → Pt} (hy : Measurable y) (u : ℕ) :
    Measurable fun ω => (decSide Q gs ys (pt ω) k (y ω)).z u := by
  have hD : Measurable fun ω => (decJ Q gs ys k (y ω) u, decP Q gs ys k (y ω) u) :=
    ((measurable_decJ Q gs ys k u).comp hy).prodMk ((measurable_decP Q gs ys k u).comp hy)
  refine measurable_of_data hD
    (F := fun (b : ℕ × ℕ) ω => trX (pt ω (u + b.2)).1 (lexMin (relQual Q gs ys k (y ω) u b.1 b.2)))
    fun b => ?_
  have h1 : Measurable fun ω => (pt ω (u + b.2)).1 :=
    measurable_fst.comp ((measurable_pi_apply _).comp hpt)
  have h2 : Measurable fun ω => lexMin (relQual Q gs ys k (y ω) u b.1 b.2) :=
    (measurable_lexMin_relQual Q gs ys k u b.1 b.2).comp hy
  exact (h1.add h2.fst).prodMk h2.snd

end

end TSPConstant.WP_U6c
