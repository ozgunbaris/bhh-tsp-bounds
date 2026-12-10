/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Squares


/-!
# The cell family of the checked ranges (Proposition 8.32)

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`. The check
`Mbar.rangeSum` takes, for each first square `a` of a range, the pairs `(a, a)` and `(a, b)` for
the later squares `b` of `Mbar.squares`, each with `b` and with its reflection, and weights the
bound of `Mbar.pairVal` with the size of the class of the pair (paper:2338, :2391): `2` for
`(a, a)`, `4` otherwise. This module turns the cells of `pairVal_sound` into the cells of all
members of the classes: the members are the pair, the swapped pair (`MCell.exists_swap`), the
reflected pair (`MCell.exists_reflect`) and the swapped reflected pair, of which the class of
`(a, a)` uses the pair and the reflected pair.

* `orbit_pos`: the integer indices of the two squares of a member determine its two squares of
  the upper half-plane up to order; with `squares_pairwise` (the squares of `Mbar.squares` are
  distinct) the members of all checked pairs have distinct pairs of squares (`tupR_pairwise`).
* `flat_disj`: cells with different pairs of squares, or with the same pair and disjoint levels
  and sizes, are disjoint.
* `lo_rangeVal`: the value of the check bounds `(π κ / 2)` times the part of the sum (8.23) of
  the cells with first square in the range from below.
* `mcells_of_ranges`: the statement of `TSPConstant.MCells_of_ranges`.
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Mbar DirArithModel

/-! ## Members of a class -/

/-- An entry `(ix, iy, count)` of `Mbar.squares`. -/
abbrev Ent := ℤ × ℕ × ℕ

/-- The integer indices `(ix, iy)` of the square of an entry. -/
def ek (e : Ent) : ℤ × ℤ := (e.1, e.2.1)

/-- A pair of the check with a member of its class: first square `a`, second square `b`, the sign
`s` (`b` reflected when `s`) and the member `m`. -/
structure Tup where
  a : Ent
  b : Ent
  s : Bool
  m : ℕ

/-- The `y` index of the second square of a pair. -/
def cy (b : Ent) (s : Bool) : ℤ := if s then -(b.2.1 : ℤ) - 1 else b.2.1

/-- The member `m` of the class of the pair of squares `(xa, ya)`, `(xc, yc)`: `0` the pair, `1`
the swapped pair, `2` the reflected pair, `3` the swapped reflected pair. -/
def mkey (xa ya xc yc : ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((xa, ya), (xc, yc))
  | 1 => ((xc, yc), (xa, ya))
  | 2 => ((xa, -ya - 1), (xc, -yc - 1))
  | _ => ((xc, -yc - 1), (xa, -ya - 1))

/-- The integer indices of the two squares of a member. -/
def tkey (τ : Tup) : (ℤ × ℤ) × (ℤ × ℤ) := mkey τ.a.1 τ.a.2.1 τ.b.1 (cy τ.b τ.s) τ.m

/-- The squares of a member determine its pair of squares of the upper half-plane up to order. -/
theorem orbit_pos {τ τ' : Tup} (hm : τ.m < 4) (hm' : τ'.m < 4) (h : tkey τ = tkey τ') :
    (ek τ.a = ek τ'.a ∧ ek τ.b = ek τ'.b) ∨ (ek τ.a = ek τ'.b ∧ ek τ.b = ek τ'.a) := by
  obtain ⟨⟨xa, ya, ca⟩, ⟨xb, yb, cb⟩, s, m⟩ := τ
  obtain ⟨⟨xa', ya', ca'⟩, ⟨xb', yb', cb'⟩, s', m'⟩ := τ'
  simp only at hm hm'
  simp only [ek, Prod.mk.injEq]
  interval_cases m <;> interval_cases m' <;> cases s <;> cases s' <;>
    simp only [tkey, mkey, cy, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-! ## The pairs of the check -/

/-- The members of the pairs `(a, b)` with both signs. -/
def tupsOf (a b : Ent) (ms : List ℕ) : List Tup :=
  [false, true].flatMap fun s => ms.map fun m => ⟨a, b, s, m⟩

/-- The members of the pairs with first square the head of `l`: the class of `(a, a)` has two
members, that of `(a, b)` for a later `b` four. -/
def tupP : List Ent → List Tup
  | [] => []
  | a :: rest => tupsOf a a [0, 2] ++ rest.flatMap fun b => tupsOf a b [0, 1, 2, 3]

/-- The members of the pairs with first square at the positions `k₀ ≤ p < k₀ + n` of `sq`. -/
def tupR (sq : List Ent) (k₀ n : ℕ) : List Tup :=
  (List.range' k₀ n).flatMap fun p => tupP (sq.drop p)

theorem mem_tupsOf {a b : Ent} {ms : List ℕ} {τ : Tup} (h : τ ∈ tupsOf a b ms) :
    τ.a = a ∧ τ.b = b ∧ τ.m ∈ ms := by
  simp only [tupsOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s, _, m, hm, rfl⟩ := h
  exact ⟨rfl, rfl, hm⟩

theorem mem_tupP {l : List Ent} {τ : Tup} (h : τ ∈ tupP l) :
    ∃ a rest, l = a :: rest ∧ τ.a = a ∧ τ.b ∈ l ∧ τ.m < 4 := by
  cases l with
  | nil => simp [tupP] at h
  | cons a rest =>
    refine ⟨a, rest, rfl, ?_⟩
    simp only [tupP, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨b, hb, h⟩
    · obtain ⟨h1, h2, h3⟩ := mem_tupsOf h
      refine ⟨h1, by simp [h2], ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      omega
    · obtain ⟨h1, h2, h3⟩ := mem_tupsOf h
      refine ⟨h1, by simp [h2, hb], ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      omega

theorem tupsOf_pairwise_same (a : Ent) :
    (tupsOf a a [0, 2]).Pairwise fun τ τ' => tkey τ ≠ tkey τ' := by
  obtain ⟨xa, ya, ca⟩ := a
  simp [tupsOf, tkey, mkey, cy]
  omega

theorem tupsOf_pairwise_ne (a b : Ent) (hab : ek a ≠ ek b) :
    (tupsOf a b [0, 1, 2, 3]).Pairwise fun τ τ' => tkey τ ≠ tkey τ' := by
  obtain ⟨xa, ya, ca⟩ := a
  obtain ⟨xb, yb, cb⟩ := b
  simp only [ek, ne_eq, Prod.mk.injEq] at hab
  simp [tupsOf, tkey, mkey, cy]
  omega

theorem tupP_pairwise {l : List Ent} (hl : l.Pairwise fun e e' => ek e ≠ ek e') :
    (tupP l).Pairwise fun τ τ' => tkey τ ≠ tkey τ' := by
  cases l with
  | nil => simp [tupP]
  | cons a rest =>
    rw [List.pairwise_cons] at hl
    obtain ⟨ha, hrest⟩ := hl
    simp only [tupP]
    rw [List.pairwise_append, List.pairwise_flatMap]
    refine ⟨tupsOf_pairwise_same a, ⟨fun b hb => tupsOf_pairwise_ne a b (ha b hb), ?_⟩, ?_⟩
    · refine hrest.imp_of_mem fun {b b'} _ hb' hne x hx y hy hxy => ?_
      obtain ⟨xa, xb, xm⟩ := mem_tupsOf hx
      obtain ⟨ya, yb, ym⟩ := mem_tupsOf hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at xm ym
      rcases orbit_pos (by omega) (by omega) hxy with ⟨_, e⟩ | ⟨e, _⟩
      · rw [xb, yb] at e
        exact hne e
      · rw [xa, yb] at e
        exact ha _ hb' e
    · intro x hx y hy hxy
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hy⟩ := hy
      obtain ⟨xa, xb, xm⟩ := mem_tupsOf hx
      obtain ⟨ya, yb, ym⟩ := mem_tupsOf hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at xm ym
      rcases orbit_pos (by omega) (by omega) hxy with ⟨_, e⟩ | ⟨e, _⟩
      · rw [xb, yb] at e
        exact ha _ hb e
      · rw [xa, yb] at e
        exact ha _ hb e

theorem tupR_pairwise {sq : List Ent} (hsq : sq.Pairwise fun e e' => ek e ≠ ek e') (k₀ n : ℕ) :
    (tupR sq k₀ n).Pairwise fun τ τ' => tkey τ ≠ tkey τ' := by
  rw [tupR, List.pairwise_flatMap]
  refine ⟨fun p _ => tupP_pairwise (hsq.sublist (List.drop_sublist _ _)), ?_⟩
  refine (List.pairwise_lt_range' (s := k₀) (n := n)).imp_of_mem
    fun {p p'} _ _ hpp x hx y hy hxy => ?_
  obtain ⟨a, rest, hd, xa, -, xm⟩ := mem_tupP hx
  obtain ⟨a', rest', hd', ya, yb, ym⟩ := mem_tupP hy
  have hrest : rest = sq.drop (p + 1) := by
    rw [← List.tail_drop, hd]
    rfl
  have hsub : ∀ z ∈ sq.drop p', z ∈ rest := by
    intro z hz
    rw [hrest]
    have e : sq.drop p' = (sq.drop (p + 1)).drop (p' - (p + 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e] at hz
    exact List.mem_of_mem_drop hz
  have hpw : (sq.drop p).Pairwise fun e e' => ek e ≠ ek e' :=
    hsq.sublist (List.drop_sublist _ _)
  rw [hd, List.pairwise_cons] at hpw
  rcases orbit_pos xm ym hxy with ⟨e, _⟩ | ⟨e, _⟩
  · rw [xa] at e
    refine hpw.1 _ (hsub _ ?_) e
    rw [hd', ya]
    exact List.mem_cons_self ..
  · rw [xa] at e
    exact hpw.1 _ (hsub _ yb) e

/-! ## The cells of the members -/

noncomputable section

section Copies

variable {κ c : ℝ}

/-- The value `μ₁ μ₂ (η_hi - η_lo) Ψ` of a cell in the sum (8.23). -/
def cval (D : MCell κ c) : ℝ := D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ

/-- The swapped cell of `MCell.exists_swap`. -/
def swapC (C : MCell κ c) : MCell κ c := Classical.choose (MCell.exists_swap C)

/-- The reflected cell of `MCell.exists_reflect`. -/
def reflC (C : MCell κ c) : MCell κ c := Classical.choose (MCell.exists_reflect C)

theorem swapC_spec (C : MCell κ c) :
    (swapC C).x1 = C.x2 ∧ (swapC C).y1 = C.y2 ∧ (swapC C).x2 = C.x1 ∧ (swapC C).y2 = C.y1 ∧
      (swapC C).h = C.h ∧ (swapC C).μ1 = C.μ2 ∧ (swapC C).μ2 = C.μ1 ∧ (swapC C).ηlo = C.ηlo ∧
      (swapC C).ηhi = C.ηhi ∧ (swapC C).Dlo = C.Dlo ∧ (swapC C).Dhi = C.Dhi ∧
      (swapC C).Ψ = C.Ψ :=
  Classical.choose_spec (MCell.exists_swap C)

theorem reflC_spec (C : MCell κ c) :
    (reflC C).x1 = C.x1 ∧ (reflC C).y1 = -C.y1 - C.h ∧ (reflC C).x2 = C.x2 ∧
      (reflC C).y2 = -C.y2 - C.h ∧ (reflC C).h = C.h ∧ (reflC C).μ1 = C.μ1 ∧
      (reflC C).μ2 = C.μ2 ∧ (reflC C).ηlo = C.ηlo ∧ (reflC C).ηhi = C.ηhi ∧
      (reflC C).Dlo = C.Dlo ∧ (reflC C).Dhi = C.Dhi ∧ (reflC C).Ψ = C.Ψ :=
  Classical.choose_spec (MCell.exists_reflect C)

/-- The cell of the member `m` made from a cell of the pair (member `0`). -/
def copyC (m : ℕ) (C : MCell κ c) : MCell κ c :=
  match m with
  | 0 => C
  | 1 => swapC C
  | 2 => reflC C
  | _ => swapC (reflC C)

theorem cval_swapC (C : MCell κ c) : cval (swapC C) = cval C := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -, -, h5⟩ := swapC_spec C
  simp only [cval, h1, h2, h3, h4, h5]
  ring

theorem cval_reflC (C : MCell κ c) : cval (reflC C) = cval C := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -, -, h5⟩ := reflC_spec C
  simp only [cval, h1, h2, h3, h4, h5]

theorem cval_copyC (m : ℕ) (C : MCell κ c) : cval (copyC m C) = cval C := by
  rcases m with _ | _ | _ | m
  · rfl
  · exact cval_swapC C
  · exact cval_reflC C
  · exact (cval_swapC _).trans (cval_reflC C)

theorem etaD_swapC (C : MCell κ c) : etaD (swapC C) = etaD C := by
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h6, h7, -⟩ := swapC_spec C
  simp only [etaD, h3, h4, h6, h7]

theorem etaD_reflC (C : MCell κ c) : etaD (reflC C) = etaD C := by
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h6, h7, -⟩ := reflC_spec C
  simp only [etaD, h3, h4, h6, h7]

theorem etaD_copyC (m : ℕ) (C : MCell κ c) : etaD (copyC m C) = etaD C := by
  rcases m with _ | _ | _ | m
  · rfl
  · exact etaD_swapC C
  · exact etaD_reflC C
  · exact (etaD_swapC _).trans (etaD_reflC C)

/-- The squares of `C` are the grid squares of side `h` with the integer indices `K`. -/
def Keyed (h : ℝ) (K : (ℤ × ℤ) × (ℤ × ℤ)) (C : MCell κ c) : Prop :=
  C.h = h ∧ C.x1 = K.1.1 * h ∧ C.y1 = K.1.2 * h ∧ C.x2 = K.2.1 * h ∧ C.y2 = K.2.2 * h

theorem keyed_swapC {h : ℝ} {K : (ℤ × ℤ) × (ℤ × ℤ)} {C : MCell κ c} (hC : Keyed h K C) :
    Keyed h (K.2, K.1) (swapC C) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := swapC_spec C
  obtain ⟨k0, k1, k2, k3, k4⟩ := hC
  exact ⟨e5.trans k0, e1.trans k3, e2.trans k4, e3.trans k1, e4.trans k2⟩

theorem keyed_reflC {h : ℝ} {xa ya xc yc : ℤ} {C : MCell κ c}
    (hC : Keyed h ((xa, ya), (xc, yc)) C) :
    Keyed h ((xa, -ya - 1), (xc, -yc - 1)) (reflC C) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := reflC_spec C
  obtain ⟨k0, k1, k2, k3, k4⟩ := hC
  refine ⟨e5.trans k0, e1.trans k1, ?_, e3.trans k3, ?_⟩
  · rw [e2, k2, k0]
    push_cast
    ring
  · rw [e4, k4, k0]
    push_cast
    ring

theorem keyed_copyC {h : ℝ} {xa ya xc yc : ℤ} {C : MCell κ c}
    (hC : Keyed h ((xa, ya), (xc, yc)) C) (m : ℕ) :
    Keyed h (mkey xa ya xc yc m) (copyC m C) := by
  rcases m with _ | _ | _ | m
  · exact hC
  · exact keyed_swapC hC
  · exact keyed_reflC hC
  · exact keyed_swapC (keyed_reflC hC)

theorem disj_of_key_ne {h : ℝ} (hh : 0 < h) {K K' : (ℤ × ℤ) × (ℤ × ℤ)} {C C' : MCell κ c}
    (hC : Keyed h K C) (hC' : Keyed h K' C') (hne : K ≠ K') : Disjoint C.region C'.region := by
  rw [region_eq, region_eq]
  refine Set.disjoint_prod.2 (Or.inl (Set.disjoint_prod.2 ?_))
  obtain ⟨h0, x1, y1, x2, y2⟩ := hC
  obtain ⟨h0', x1', y1', x2', y2'⟩ := hC'
  rw [h0, x1, y1, x2, y2, h0', x1', y1', x2', y2']
  by_cases e1 : K.1 = K'.1
  · right
    refine sqr_disj hh fun e2 => hne (Prod.ext e1 ?_)
    simpa using e2
  · left
    exact sqr_disj hh (by simpa using e1)

/-- Cells with different pairs of squares, or with disjoint levels and sizes, are disjoint. -/
theorem flat_disj {h : ℝ} (hh : 0 < h) {β : Type} (T : List β) (key : β → (ℤ × ℤ) × (ℤ × ℤ))
    (F : β → List (MCell κ c)) (hT : T.Pairwise fun τ τ' => key τ ≠ key τ')
    (hK : ∀ τ ∈ T, ∀ C ∈ F τ, Keyed h (key τ) C)
    (hE : ∀ τ ∈ T, (F τ).Pairwise fun C C' => Disjoint (etaD C) (etaD C')) :
    (T.flatMap F).Pairwise fun C C' => Disjoint C.region C'.region := by
  rw [List.pairwise_flatMap]
  refine ⟨fun τ hτ => (hE τ hτ).imp fun hd => ?_,
    hT.imp_of_mem fun hτ hτ' hne C hC C' hC' =>
      disj_of_key_ne hh (hK _ hτ C hC) (hK _ hτ' C' hC') hne⟩
  rw [region_eq, region_eq]
  exact Set.disjoint_prod.2 (Or.inr hd)

end Copies

/-! ## The cells of the pairs -/

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `μ_Z` of the square `(ix, iy)` from the count of `Mbar.subCount` (paper:2310). -/
def muZ (g : Cfg) (ix : ℤ) (iy : ℕ) : ℝ :=
  (subCount g.hExp g.subExp ix iy : ℝ) / 2 ^ (2 * (g.hExp + g.subExp))

theorem muZ_nonneg (g : Cfg) (ix : ℤ) (iy : ℕ) : 0 ≤ muZ g ix iy := by
  unfold muZ
  positivity

theorem hR_pos (g : Cfg) : 0 < hR g := by
  unfold hR
  positivity

/-- What `pairVal_sound` gives for the pair of the squares `(ixa, iya)` and `(ixb, iyb)`, the
second reflected when `s`, with the weights `μ_Z` of `Mbar.subCount`. -/
def LSpec (κ c : α) (g : Cfg) (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) : Prop :=
  ∀ ixa iya ixb iyb s,
    (∀ C ∈ L ixa iya ixb iyb s, PairCell (ixa * hR g) (iya * hR g) (ixb * hR g)
      ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
      (muZ g ixb iyb) C) ∧
    (L ixa iya ixb iyb s).Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
    Elem.Lo (pairVal κ c g ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb))
      (pairSum (L ixa iya ixb iyb s))

theorem muZ_le (g : Cfg) (ix : ℤ) (iy : ℕ) :
    muZ g ix iy ≤ area (sqr (ix * hR g) (iy * hR g) (hR g) ∩ cdisk (0, 0) 1) :=
  mu_le g.hExp g.subExp ix iy

theorem muZ_le_sgn (g : Cfg) (ix : ℤ) (iy : ℕ) (s : Bool) :
    muZ g ix iy ≤ area (sqr (ix * hR g) (((if s then -(iy : ℤ) - 1 else (iy : ℤ)) : ℤ) * hR g)
      (hR g) ∩ cdisk (0, 0) 1) := by
  cases s
  · simpa using muZ_le g ix iy
  · have e : (((if true = true then -(iy : ℤ) - 1 else (iy : ℤ)) : ℤ) : ℝ) * hR g =
        -((iy : ℝ) * hR g) - hR g := by
      simp only [↓reduceIte]
      push_cast
      ring
    rw [e]
    exact (muZ_le g ix iy).trans (WP_N8.area_sqr_inter_le_refl _ _ _)

theorem exists_LSpec {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg) :
    ∃ L, LSpec κ c g L := by
  have : ∀ (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ) (s : Bool),
      ∃ L' : List (MCell kappa0 c0),
        (∀ C ∈ L', PairCell (ixa * hR g) (iya * hR g) (ixb * hR g)
          ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
          (muZ g ixb iyb) C) ∧
        L'.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (pairVal κ c g ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)) (pairSum L') :=
    fun ixa iya ixb iyb s =>
      (pairVal_sound hκ hc g ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)
        ⟨muZ_nonneg g ixa iya, muZ_le g ixa iya⟩
        ⟨muZ_nonneg g ixb iyb, muZ_le_sgn g ixb iyb s⟩).imp
        fun _ hL' => ⟨fun C hC => (hL'.1 C hC).1, hL'.2.1, hL'.2.2⟩
  choose L hL using this
  exact ⟨L, hL⟩

/-- The cells of the member `τ`. -/
def cellsOf (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) (τ : Tup) :
    List (MCell kappa0 c0) :=
  (L τ.a.1 τ.a.2.1 τ.b.1 τ.b.2.1 τ.s).map (copyC τ.m)

/-- The part of the sum (8.23) of the cells of the member `τ`. -/
def gsum (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) (τ : Tup) : ℝ :=
  ((cellsOf L τ).map cval).sum

theorem pairSum_nonneg {κ c : ℝ} {L : List (MCell κ c)} (hL : ∀ C ∈ L, 0 < C.Ψ) :
    0 ≤ pairSum L := by
  unfold pairSum
  refine List.sum_nonneg fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨C, hC, rfl⟩ := hx
  exact mul_nonneg (by linarith [C.η_le.2]) (hL C hC).le

section Spec

variable {κ c : α} {g : Cfg} {L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)}

theorem pairSum_L_nonneg (hL : LSpec κ c g L) (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ)
    (s : Bool) : 0 ≤ pairSum (L ixa iya ixb iyb s) :=
  pairSum_nonneg fun C hC => ((hL ixa iya ixb iyb s).1 C hC).2.2.2.2.2.2.2

theorem gsum_eq (hL : LSpec κ c g L) (τ : Tup) :
    gsum L τ = muZ g τ.a.1 τ.a.2.1 * muZ g τ.b.1 τ.b.2.1 *
      pairSum (L τ.a.1 τ.a.2.1 τ.b.1 τ.b.2.1 τ.s) := by
  unfold gsum cellsOf pairSum
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun C hC => ?_
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := (hL _ _ _ _ _).1 C hC
  rw [Function.comp_apply, cval_copyC, cval, h1, h2]
  ring

theorem keyed_cellsOf (hL : LSpec κ c g L) (τ : Tup) :
    ∀ C ∈ cellsOf L τ, Keyed (hR g) (tkey τ) C := by
  intro C hC
  rw [cellsOf, List.mem_map] at hC
  obtain ⟨C0, hC0, rfl⟩ := hC
  obtain ⟨x1, y1, x2, y2, h0, -⟩ := (hL _ _ _ _ _).1 C0 hC0
  refine keyed_copyC ⟨h0, x1, ?_, x2, y2⟩ τ.m
  rw [y1]
  push_cast
  rfl

theorem etaD_cellsOf (hL : LSpec κ c g L) (τ : Tup) :
    (cellsOf L τ).Pairwise fun C C' => Disjoint (etaD C) (etaD C') := by
  rw [cellsOf, List.pairwise_map]
  refine (hL _ _ _ _ _).2.1.imp fun hd => ?_
  rwa [etaD_copyC, etaD_copyC]

end Spec

/-! ## The squares of the check -/

theorem squares_count (g : Cfg) :
    ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1 := by
  intro e he
  simp only [squares, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨iy, _, t, _, h⟩ := he
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

theorem squares_pairwise (g : Cfg) : (squares g).Pairwise fun e e' => ek e ≠ ek e' := by
  unfold squares
  rw [List.pairwise_flatMap]
  constructor
  · intro iy _
    rw [List.pairwise_filterMap]
    refine List.pairwise_lt_range.imp fun {t t'} htt => ?_
    intro e he e' he' hee
    dsimp only at he he'
    split at he <;> split at he' <;> simp only [Option.some.injEq, reduceCtorEq] at he he'
    subst he he'
    simp only [ek, Prod.mk.injEq] at hee
    omega
  · refine List.pairwise_lt_range.imp fun {iy iy'} hlt => ?_
    intro e he e' he' hee
    simp only [List.mem_filterMap, List.mem_range] at he he'
    obtain ⟨t, _, he⟩ := he
    obtain ⟨t', _, he'⟩ := he'
    split at he <;> split at he' <;> simp only [Option.some.injEq, reduceCtorEq] at he he'
    subst he he'
    simp only [ek, Prod.mk.injEq] at hee
    omega

/-! ## The sum of a range -/

theorem lo_foldl {β : Type} (step : α × Bool → β → α × Bool) (F : β → ℝ) (l : List β)
    (hstep : ∀ x ∈ l, ∀ acc r, Elem.Lo acc r → Elem.Lo (step acc x) (r + F x)) :
    ∀ acc r, Elem.Lo acc r → Elem.Lo (l.foldl step acc) (r + (l.map F).sum) := by
  induction l with
  | nil =>
    intro acc r h
    simpa using h
  | cons x l ih =>
    intro acc r h
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := ih (fun y hy => hstep y (List.mem_cons_of_mem _ hy)) _ _
      (hstep x (by simp) acc r h)
    rwa [add_assoc] at this

theorem sum_flatMap_map {β γ : Type} (f : β → List γ) (G : γ → ℝ) (l : List β) :
    ((l.flatMap f).map G).sum = (l.map fun x => ((f x).map G).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- The pairs of the first square `(ixa, iya)` with the square `(ixb, iyb)`, both signs, in
`Mbar.rangeSum`. -/
def oneF (κ c : α) (g : Cfg) (ixa : ℤ) (iya ca : ℕ) (ib : ℕ) (ixb : ℤ) (iyb cb : ℕ)
    (acc : α × Bool) : α × Bool :=
  [false, true].foldl (fun acc sgn =>
    let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
    let v := pairVal κ c g ixa iya ixb iyb'
    let sym : Nat := if ib == 0 then 2 else 4
    let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * (2 * (g.hExp + g.subExp)))
    if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc

/-- One first square of `Mbar.rangeSum`. -/
def stepF (κ c : α) (g : Cfg) (k₀ : ℕ) (acc : α × Bool) (t : ℕ) : α × Bool :=
  match (squares g).drop (k₀ + t) with
  | [] => acc
  | (ixa, iya, ca) :: rest =>
    (rest.zip (List.range rest.length)).foldl (fun acc q =>
      oneF κ c g ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (oneF κ c g ixa iya ca 0 ixa iya ca acc)

omit [DirArithModel α] in
theorem rangeSum_eq (κ c : α) (g : Cfg) (k₀ k₁ : ℕ) :
    rangeSum κ c g k₀ k₁ = (List.range (k₁ - k₀)).foldl (stepF κ c g k₀) Elem.zLo := rfl

/-- The part of the sum (8.23) of the cells with first square at the position `p` of `sq`. -/
def Tp (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) (sq : List Ent) (p : ℕ) : ℝ :=
  ((tupP (sq.drop p)).map (gsum L)).sum

/-- The part of the sum (8.23) of the cells with first square at the positions `k₀ ≤ p < k₁`. -/
def Ssum (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) (sq : List Ent) (k₀ k₁ : ℕ) : ℝ :=
  ((List.range' k₀ (k₁ - k₀)).map (Tp L sq)).sum

theorem Ssum_split {L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)} {sq : List Ent}
    {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) : Ssum L sq a b + Ssum L sq b d = Ssum L sq a d := by
  unfold Ssum
  rw [← List.sum_append, ← List.map_append,
    show List.range' b (d - b) = List.range' (a + (b - a)) (d - b) by congr 1; omega,
    List.range'_append_1, show b - a + (d - b) = d - a by omega]

theorem value_eq (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) (sq : List Ent)
    (k₀ k₁ : ℕ) :
    (((tupR sq k₀ (k₁ - k₀)).flatMap (cellsOf L)).map cval).sum = Ssum L sq k₀ k₁ := by
  rw [sum_flatMap_map, tupR, sum_flatMap_map]
  rfl

section Spec

variable {κ c : α} {g : Cfg} {L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)}

theorem gsum_nonneg (hL : LSpec κ c g L) (τ : Tup) : 0 ≤ gsum L τ := by
  rw [gsum_eq hL]
  exact mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSum_L_nonneg hL ..)

theorem Ssum_nonneg (hL : LSpec κ c g L) (sq : List Ent) (k₀ k₁ : ℕ) : 0 ≤ Ssum L sq k₀ k₁ :=
  List.sum_nonneg fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy
      obtain ⟨τ, -, rfl⟩ := hy
      exact gsum_nonneg hL τ

theorem lo_oneF (hL : LSpec κ c g L) {ixa : ℤ} {iya ca : ℕ} (ib : ℕ) {ixb : ℤ} {iyb cb : ℕ}
    (hca : ca = subCount g.hExp g.subExp ixa iya) (hcb : cb = subCount g.hExp g.subExp ixb iyb)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (oneF κ c g ixa iya ca ib ixb iyb cb acc) (r + ([false, true].map fun s =>
      ((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb *
        pairSum (L ixa iya ixb iyb s))).sum) := by
  unfold oneF
  refine lo_foldl _ _ _ (fun s _ acc r h => ?_) acc r h
  have hv := (hL ixa iya ixb iyb s).2.2
  have hw : Elem.Lo (Elem.cDn ((((if ib == 0 then 2 else 4 : ℕ) * ca * cb : ℕ)) : ℤ)
      (2 * (2 * (g.hExp + g.subExp))) : α × Bool)
      (((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb)) := by
    refine (Elem.lo_cDn _ _).mono (le_of_eq ?_)
    rw [hca, hcb]
    unfold muZ
    push_cast
    ring
  have hsym : (0 : ℝ) ≤ ((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _))
  dsimp only
  generalize pairVal κ c g ixa iya ixb (if s = true then -(iyb : ℤ) - 1 else iyb) = v at hv ⊢
  by_cases hc : (v.2 && Elem.pos v.1) = true
  · simp only [hc, ↓reduceIte]
    refine (Elem.lo_add h (Elem.lo_mul hw hv hsym (pairSum_L_nonneg hL ..))).mono (le_of_eq ?_)
    ring
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact h.mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSum_L_nonneg hL ..))))

theorem lo_stepF (hL : LSpec κ c g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ t : ℕ)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (stepF κ c g k₀ acc t) (r + Tp L (squares g) (k₀ + t)) := by
  unfold stepF Tp
  rcases hd : (squares g).drop (k₀ + t) with _ | ⟨⟨ixa, iya, ca⟩, rest⟩
  · simpa [tupP] using h
  · have hmem : ∀ e ∈ (ixa, iya, ca) :: rest, e ∈ squares g := fun e he =>
      List.mem_of_mem_drop (hd ▸ he)
    have hca : ca = subCount g.hExp g.subExp ixa iya := hcnt _ (hmem (ixa, iya, ca) (by simp))
    have h1 := lo_oneF hL 0 hca hca h
    have h2 := lo_foldl (fun acc q => oneF κ c g ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (fun q => ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsum L)).sum)
      (rest.zip (List.range rest.length)) ?_ _ _ h1
    · refine h2.mono (le_of_eq ?_)
      have hz : ((rest.zip (List.range rest.length)).map fun q =>
          ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsum L)).sum) =
          rest.map fun b => ((tupsOf (ixa, iya, ca) b [0, 1, 2, 3]).map (gsum L)).sum := by
        conv_rhs => rw [← List.map_fst_zip (l₁ := rest) (l₂ := List.range rest.length) (by simp)]
        rw [List.map_map]
        rfl
      rw [hz, tupP, List.map_append, List.sum_append, sum_flatMap_map, add_assoc]
      congr 2
      simp [tupsOf, gsum_eq hL]
      ring
    · rintro ⟨⟨ixb, iyb, cb⟩, i⟩ hq acc' r' h'
      have hb : (ixb, iyb, cb) ∈ rest := (List.of_mem_zip hq).1
      have hcb : cb = subCount g.hExp g.subExp ixb iyb :=
        hcnt _ (hmem (ixb, iyb, cb) (by simp [hb]))
      refine (lo_oneF hL (i + 1) hca hcb h').mono (le_of_eq ?_)
      simp [tupsOf, gsum_eq hL]
      ring

theorem lo_rangeSum (hL : LSpec κ c g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeSum κ c g k₀ k₁) (Ssum L (squares g) k₀ k₁) := by
  rw [rangeSum_eq, Ssum, List.range'_eq_map_range, List.map_map]
  have := lo_foldl (stepF κ c g k₀) (fun t => Tp L (squares g) (k₀ + t)) (List.range (k₁ - k₀))
    (fun t _ acc r h => lo_stepF hL hcnt k₀ t h) Elem.zLo 0 (Elem.lo_zLo le_rfl)
  rw [zero_add] at this
  exact this

theorem lo_rangeVal (hκ : val κ = kappa0) (hL : LSpec κ c g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeVal κ c g k₀ k₁) (Real.pi * kappa0 / 2 * Ssum L (squares g) k₀ k₁) := by
  have hpi : Elem.Lo (Elem.divNatLo Elem.piLo 2 : α × Bool) (Real.pi / ((2 : ℕ) : ℝ)) :=
    Elem.lo_divNat Elem.piLo_sound Real.pi_pos.le (by norm_num)
  have hk : Elem.Lo (Elem.chk κ) kappa0 := hκ ▸ Elem.lo_chk κ
  have h1 := Elem.lo_mul hpi hk (by positivity) kappa0_pos.le
  have h2 := Elem.lo_mul h1 (lo_rangeSum hL hcnt k₀ k₁)
    (mul_nonneg (by positivity) kappa0_pos.le) (Ssum_nonneg hL _ k₀ k₁)
  refine h2.mono (le_of_eq ?_)
  push_cast
  ring

end Spec

/-- **Proposition 8.32** from the checked ranges: the cells of the members of all classes of
pairs of squares whose first square lies in a checked range form one family of disjoint cells. -/
theorem mcells_of_ranges {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : MbarGrid)
    (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α) (hmono : Monotone cut)
    (hchk : ∀ k < K, Mbar.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  obtain ⟨L, hL⟩ := exists_LSpec hκ hc (cfgOf g)
  have hcnt := squares_count (cfgOf g)
  have hT := tupR_pairwise (squares_pairwise (cfgOf g)) (cut 0) (cut K - cut 0)
  refine ⟨⟨(tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOf L),
    flat_disj (hR_pos (cfgOf g)) _ tkey (cellsOf L) hT (fun τ _ => keyed_cellsOf hL τ)
      (fun τ _ => etaD_cellsOf hL τ)⟩, ?_⟩
  change _ ≤ Real.pi * kappa0 / 2 *
    (((tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOf L)).map cval).sum
  rw [value_eq]
  have shard : ∀ k < K, val (b k) ≤
      Real.pi * kappa0 / 2 * Ssum L (squares (cfgOf g)) (cut k) (cut (k + 1)) := by
    intro k hk
    have h := hchk k hk
    simp only [Mbar.range, Bool.and_eq_true] at h
    obtain ⟨hv, hle⟩ := h
    obtain ⟨-, -, hle⟩ := Elem.leC_spec hle
    exact hle.trans ((lo_rangeVal hκ hL hcnt _ _) hv).2
  have key : ∀ K' ≤ K, ∑ k ∈ Finset.range K', val (b k) ≤
      Real.pi * kappa0 / 2 * Ssum L (squares (cfgOf g)) (cut 0) (cut K') := by
    intro K' hK'
    induction K' with
    | zero => simp [Ssum]
    | succ K' ih =>
      rw [Finset.sum_range_succ, ← Ssum_split (hmono (Nat.zero_le K')) (hmono (Nat.le_succ K')),
        mul_add]
      exact add_le_add (ih (by omega)) (shard K' (by omega))
  exact key K le_rfl

end

end WP_N8b

end TSPConstant
