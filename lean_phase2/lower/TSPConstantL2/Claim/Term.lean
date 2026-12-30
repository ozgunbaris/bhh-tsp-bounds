/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Support

/-!
# The claim Mfc.5t of a point (Definition 5.1 of the phase-2 proof note)

Phase-2 definitions (package `TSPLower2`, `lean_lower2/PLAN.md` Section 3.4, label C1) on the
phase-1 structure `TSPConstant.NearData` of a finite point set `Fin n`. They live in the namespace
`TSPConstant.NearData` so that dot notation works (`N.claimTerm w u`); every name below is new in
phase 2.

For a point `u` with three nearest points `N₃(u) = {p₁, p₂, p₃}` (`N.n3 u`; `N.n2 u = {p₁, p₂}`):
* `N.share u p`: the share `s_u(p)`; it is `1` when `u ∉ N₃(p)` (one-sided pair), and otherwise
  `1/2 + 1/2 ([p is the third nearest point of u] - [u is the third nearest point of p])`, which
  takes the values `0`, `1/2` and `1`;
* `N.partners u p`: the partners of `p` at `u`, the points `p' ∈ N₃(u)`, `p' ≠ p`, with
  `{u, p, p'} ∈ 𝓕⁺`, and, when `p ∈ N₂(u)`, the other point of `N₂(u)` (the letter t of Mfc.5t);
* `N.tauC w u p`: `τ_u(p) = max {min (w u p) (w p p') : p' a partner}`, and `0` without partner;
* `N.claimTerm w u`: `C(u) = min_{p ∈ N₃(u)} s_u(p) (w u p - τ_u(p))` (`0` when `N₃(u)` is empty).

Results: `share_nonneg`, `share_le_one`, `share_add_share` (the shares of a mutual pair add up to
`1`), `tauC_le` and `claimTerm_nonneg`, `claimTerm_le_share_mul` (Lemma 5.3(a)),
`claimTerm_le_of_famPlus` (Lemma 5.3(b)).

Sources: `paper/proof_note_lower_06690_v2.md` Definition 5.1 and Lemma 5.3; `mft/design/DESIGN_MFT.md`
Section 1.
-/

namespace TSPConstant

open Finset

variable {n : ℕ}

/-- The largest value of `f` on `s`, and `0` when `s` is empty. -/
noncomputable def maxOn {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else 0

theorem le_maxOn {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ maxOn s f := by
  unfold maxOn
  split_ifs with h
  · exact le_sup' f ha
  · exact absurd ⟨a, ha⟩ h

theorem maxOn_le {α : Type*} {s : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ a ∈ s, f a ≤ b) : maxOn s f ≤ b := by
  unfold maxOn
  split_ifs with h
  · exact sup'_le h f hf
  · exact hb

theorem maxOn_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ maxOn s f := by
  unfold maxOn
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (hf a ha).trans (le_sup' f ha)
  · exact le_rfl

namespace NearData

variable (N : NearData n)

/-- The share `s_u(p)` of Definition 5.1: `1` when `u ∉ N₃(p)`, else
`1/2 + 1/2 ([p ∉ N₂(u)] - [u ∉ N₂(p)])`; for `p ∈ N₃(u)` the bracket `[p ∉ N₂(u)]` says that `p` is
the third nearest point of `u`, and for `u ∈ N₃(p)` the bracket `[u ∉ N₂(p)]` says that `u` is the
third nearest point of `p`. -/
noncomputable def share (u p : Fin n) : ℝ :=
  if u ∈ N.n3 p then
    1 / 2 + 1 / 2 * ((if p ∈ N.n2 u then 0 else 1) - (if u ∈ N.n2 p then 0 else 1))
  else 1

/-- The partners of `p` at `u` (Definition 5.1, item 2). -/
def partners (u p : Fin n) : Finset (Fin n) :=
  (N.n3 u).filter fun p' => p' ≠ p ∧
    ((({u, p, p'} : Finset (Fin n)) ∈ N.famPlus) ∨ (p ∈ N.n2 u ∧ p' ∈ N.n2 u))

/-- `τ_u(p)` (Definition 5.1, item 3). -/
noncomputable def tauC (w : Fin n → Fin n → ℝ) (u p : Fin n) : ℝ :=
  maxOn (N.partners u p) fun p' => min (w u p) (w p p')

/-- **The claim `C(u)` of Mfc.5t** (Definition 5.1, item 4). -/
noncomputable def claimTerm (w : Fin n → Fin n → ℝ) (u : Fin n) : ℝ :=
  minOn (N.n3 u) fun p => N.share u p * (w u p - N.tauC w u p)

variable {N}

theorem share_nonneg (u p : Fin n) : 0 ≤ N.share u p := by
  unfold share
  split_ifs <;> norm_num

theorem share_le_one (u p : Fin n) : N.share u p ≤ 1 := by
  unfold share
  split_ifs <;> norm_num

/-- The shares of a mutual pair add up to `1`. -/
theorem share_add_share {u p : Fin n} (hup : u ∈ N.n3 p) (hpu : p ∈ N.n3 u) :
    N.share u p + N.share p u = 1 := by
  simp only [share, hup, hpu, ↓reduceIte]
  split_ifs <;> norm_num

theorem mem_partners {u p p' : Fin n} :
    p' ∈ N.partners u p ↔ p' ∈ N.n3 u ∧ p' ≠ p ∧
      ((({u, p, p'} : Finset (Fin n)) ∈ N.famPlus) ∨ (p ∈ N.n2 u ∧ p' ∈ N.n2 u)) := by
  simp only [partners, mem_filter]

theorem tauC_nonneg {w : Fin n → Fin n → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) (u p : Fin n) :
    0 ≤ N.tauC w u p :=
  maxOn_nonneg _ _ fun p' _ => le_min (hw0 u p) (hw0 p p')

theorem tauC_le {w : Fin n → Fin n → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) (u p : Fin n) :
    N.tauC w u p ≤ w u p :=
  maxOn_le (hw0 u p) fun _ _ => min_le_left _ _

/-- Lemma 5.3(a), first inequality: `C(u) ≥ 0`. -/
theorem claimTerm_nonneg {w : Fin n → Fin n → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) (u : Fin n) :
    0 ≤ N.claimTerm w u :=
  minOn_nonneg fun p _ =>
    mul_nonneg (share_nonneg u p) (by linarith [tauC_le (N := N) hw0 u p])

/-- Lemma 5.3(a): `C(u) ≤ s_u(p) w(u, p)` for every `p ∈ N₃(u)`. -/
theorem claimTerm_le_share_mul {w : Fin n → Fin n → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) {u p : Fin n}
    (hp : p ∈ N.n3 u) : N.claimTerm w u ≤ N.share u p * w u p := by
  have h1 : N.claimTerm w u ≤ N.share u p * (w u p - N.tauC w u p) :=
    minOn_le (f := fun p => N.share u p * (w u p - N.tauC w u p)) hp
  have h2 := tauC_nonneg (N := N) hw0 u p
  have h3 := share_nonneg (N := N) u p
  nlinarith

/-- Lemma 5.3(a), last inequality: `C(u) ≤ w(u, p)` for every `p ∈ N₃(u)`. -/
theorem claimTerm_le {w : Fin n → Fin n → ℝ} (hw0 : ∀ a b, 0 ≤ w a b) {u p : Fin n}
    (hp : p ∈ N.n3 u) : N.claimTerm w u ≤ w u p := by
  have h1 := claimTerm_le_share_mul (N := N) hw0 hp
  have h2 := share_le_one (N := N) u p
  have h3 := hw0 u p
  nlinarith

/-- Lemma 5.3(b): for `S = {u, p, p'} ∈ 𝓕⁺` with `p, p' ∈ N₃(u)` and a number `g` that is at most
`w u p` and `w p p'` (for instance `γ_S`), `C(u) ≤ s_u(p) (w(u, p) - g)`. -/
theorem claimTerm_le_of_famPlus {w : Fin n → Fin n → ℝ} {u p p' : Fin n} (hp : p ∈ N.n3 u)
    (hp' : p' ∈ N.n3 u) (hpp : p' ≠ p) (hS : ({u, p, p'} : Finset (Fin n)) ∈ N.famPlus) {g : ℝ}
    (hg1 : g ≤ w u p) (hg2 : g ≤ w p p') : N.claimTerm w u ≤ N.share u p * (w u p - g) := by
  have h1 : N.claimTerm w u ≤ N.share u p * (w u p - N.tauC w u p) :=
    minOn_le (f := fun p => N.share u p * (w u p - N.tauC w u p)) hp
  have hmem : p' ∈ N.partners u p := mem_partners.mpr ⟨hp', hpp, Or.inl hS⟩
  have h2 : min (w u p) (w p p') ≤ N.tauC w u p :=
    le_maxOn (f := fun p' => min (w u p) (w p p')) hmem
  have h3 : g ≤ N.tauC w u p := (le_min hg1 hg2).trans h2
  have h4 := share_nonneg (N := N) u p
  nlinarith

end NearData

end TSPConstant
