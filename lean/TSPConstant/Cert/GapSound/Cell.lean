/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Bounds
import TSPConstant.Geom.GapRegions
import TSPCheck.Lower.Gap

/-!
# Soundness of the gap check: one cell at one level

Helper module of WP-N7 (BLUEPRINT.md Section 5.6): the real cell `cellOf g x` of a grid cell,
the exact thresholds (`thrR_spec`, paper:2120-2121), the data `nbData` of Proposition 8.24
(`prop:gapcells`, paper:2075-2108) with the checker's rings, bins and thresholds, and the
enclosures of `P^o(C)` (`plowIv_sound`) and of `N̄_ξ(C)` of (8.14) (`nbarIv_sound`).
-/

namespace TSPConstant

namespace WP_N7

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions DirArithModel

-- The elaboration of `NbarData` over the reals of `cellOf` needs a deeper recursion.
set_option maxRecDepth 4000

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Units -/

/-- The length `n · 2^-E`. -/
noncomputable def ud (E : ℕ) (n : ℤ) : ℝ := n / 2 ^ E

theorem ud_nonneg (E : ℕ) {n : ℤ} (h : 0 ≤ n) : 0 ≤ ud E n := by
  unfold ud
  have : (0 : ℝ) ≤ n := by exact_mod_cast h
  positivity

theorem ud_le_iff (E : ℕ) {m n : ℤ} : ud E m ≤ ud E n ↔ m ≤ n := by
  unfold ud
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

theorem ud_lt_iff (E : ℕ) {m n : ℤ} : ud E m < ud E n ↔ m < n := by
  unfold ud
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Int.cast_lt

theorem ud_max (E : ℕ) (m n : ℤ) : ud E (max m n) = max (ud E m) (ud E n) := by
  unfold ud
  rw [Int.cast_max, max_div_div_right (by positivity)]

theorem ud_add (E : ℕ) (m n : ℤ) : ud E (m + n) = ud E m + ud E n := by
  unfold ud
  push_cast
  ring

theorem ud_mul_nat (E : ℕ) (k : ℕ) (n : ℤ) : ud E ((k : ℤ) * n) = (k : ℝ) * ud E n := by
  unfold ud
  push_cast
  ring

theorem encl_rad (E : ℕ) (n : ℤ) : Encl (radIv E n : Ival α) (ud E n) := Encl.ofDyadic n E

theorem uC_pos (g : GapGrid) : 0 < uC g := by unfold uC; positivity

theorem hN_pos (g : GapGrid) : 0 < hN g := by unfold hN; positivity

theorem edge_nonneg (g : GapGrid) (i : ℕ) : 0 ≤ edge g i := by
  unfold edge
  have := uC_pos g
  positivity

theorem edge_succ (g : GapGrid) (i : ℕ) : edge g (i + 1) = edge g i + uC g := by
  unfold edge
  push_cast
  ring

/-- The conditions of `gridOk`. -/
theorem gridOk_spec {g : GapGrid} (hg : gridOk g = true) :
    g.cellExp ≤ g.hExp ∧ g.hExp < g.epsExp ∧ ∀ p ∈ g.levels, p.1 ≤ g.epsExp := by
  simp only [gridOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  exact ⟨hg.1.1, hg.1.2, hg.2⟩

/-- The cell width is `2^(hExp-cellExp)` ring widths. -/
theorem uC_eq {g : GapGrid} (hg : gridOk g = true) :
    uC g = ((nBins g : ℕ) : ℤ) * hN g := by
  obtain ⟨h1, h2, -⟩ := gridOk_spec hg
  unfold uC nBins hN
  push_cast
  rw [← pow_add]
  congr 1
  omega

/-! ## The real cell and the levels -/

/-- The cell `x` of the grid as a `GapCell` (edges `i · 2^-cellExp`). -/
noncomputable def cellOf (g : GapGrid) (x : Cell) : GapCell where
  a := ud g.epsExp (edge g x.1)
  a' := ud g.epsExp (edge g (x.1 + 1))
  b := ud g.epsExp (edge g x.2.1)
  b' := ud g.epsExp (edge g (x.2.1 + 1))
  s := ud g.epsExp (edge g x.2.2)
  s' := ud g.epsExp (edge g (x.2.2 + 1))

theorem cellOf_ok (g : GapGrid) (x : Cell) :
    0 ≤ (cellOf g x).a ∧ (cellOf g x).a < (cellOf g x).a' ∧ 0 ≤ (cellOf g x).b ∧
      (cellOf g x).b < (cellOf g x).b' ∧ 0 ≤ (cellOf g x).s ∧ (cellOf g x).s < (cellOf g x).s' := by
  have hu := uC_pos g
  simp only [cellOf, ud_lt_iff, edge_succ]
  refine ⟨ud_nonneg _ (edge_nonneg g _), by omega, ud_nonneg _ (edge_nonneg g _), by omega,
    ud_nonneg _ (edge_nonneg g _), by omega⟩

/-- The level `ξ_j` (0-based). -/
noncomputable def xi (g : GapGrid) (j : ℕ) : ℝ := ud g.epsExp (xiNum g j)

/-! ## The exact thresholds -/

/-- The threshold `τ` of the checker as a real number. -/
noncomputable def thrR (g : GapGrid) (xN ξN sN : ℤ) : ℝ := (thrN g xN ξN sN : ℝ) / 2 ^ g.thrExp

/-- **The exact thresholds** (paper:2120-2121): `0 ≤ τ ≤ max 0 ((x - c₀ - ξ)/κ₀ - ε - σ')`. -/
theorem thrR_spec (g : GapGrid) (xN ξN sN : ℤ) :
    0 ≤ thrR g xN ξN sN ∧ thrR g xN ξN sN ≤
      max 0 ((ud g.epsExp xN - c0 - ud g.epsExp ξN) / kappa0 - ud g.epsExp 1 -
        ud g.epsExp sN) := by
  unfold thrR thrN
  set E := g.epsExp
  set num : ℤ := (((xN - ξN) * 2 ^ 56 - cNum * 2 ^ E) - (1 + sN) * kNum * 2 ^ 6) *
    2 ^ g.thrExp with hnum
  set den : ℤ := kNum * 2 ^ (E + 6) with hden
  have hd : 0 < den := by rw [hden]; unfold kNum; positivity
  refine ⟨by
    have : (0 : ℝ) ≤ ((max 0 (num / den) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
    positivity, ?_⟩
  rcases le_total (num / den) 0 with h | h
  · rw [max_eq_left h]
    simp
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : ((num / den : ℤ) : ℝ) * den ≤ num := by exact_mod_cast Int.ediv_mul_le num hd.ne'
    have hdR : (0 : ℝ) < den := by exact_mod_cast hd
    have h2 : ((num / den : ℤ) : ℝ) ≤ num / den := (le_div_iff₀ hdR).mpr h1
    have h3 : (num : ℝ) / den / 2 ^ g.thrExp = (ud E xN - c0 - ud E ξN) / kappa0 - ud E 1 -
        ud E sN := by
      rw [hnum, hden]
      unfold ud kappa0 c0 kNum cNum
      push_cast
      rw [pow_add]
      field_simp
      ring
    rw [← h3]
    exact div_le_div_of_nonneg_right h2 (by positivity)

/-! ## The data of Proposition 8.24 -/

/-- The `NbarData` of the checker for the cell `x` at the level `j` with `L` rings. -/
noncomputable def nbData (g : GapGrid) (hg : gridOk g = true) (x : Cell) (j L : ℕ)
    (hgp : 0 < ((cellOf g x).a + L * ud g.epsExp (hN g) - c0 - xi g j) / kappa0 -
      (cellOf g x).s') :
    NbarData kappa0 c0 (xi g j) (cellOf g x) where
  h := ud g.epsExp (hN g)
  ε := ud g.epsExp 1
  L := L
  m := nBins g
  σ i := ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g)
  τ l i := thrR g (edge g x.1 + (l : ℤ) * hN g) (xiNum g j) (edge g x.2.2 + ((i : ℤ) + 1) * hN g)
  h_pos := ud_nonneg _ (hN_pos g).le |>.lt_of_ne' (by unfold ud; have := hN_pos g; positivity)
  ε_pos := by unfold ud; positivity
  ε_lt := by
    rw [ud_lt_iff]
    obtain ⟨-, h2, -⟩ := gridOk_spec hg
    unfold hN
    have : (1 : ℤ) < 2 ^ (g.epsExp - g.hExp) := by
      have : 1 ≤ g.epsExp - g.hExp := by omega
      calc (1 : ℤ) < 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) this
    exact this
  edges_mult := by
    have hu := uC_eq hg
    refine ⟨![x.1 * nBins g, (x.1 + 1) * nBins g, x.2.1 * nBins g, (x.2.1 + 1) * nBins g,
      x.2.2 * nBins g, (x.2.2 + 1) * nBins g], ?_⟩
    simp only [cellOf, edge, hu]
    unfold ud
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  σ_mult i _ := ⟨x.2.2 * nBins g + i, by
    unfold edge ud
    rw [uC_eq hg]
    push_cast
    ring⟩
  σ_zero := by simp [cellOf]
  σ_last := by
    simp only [cellOf, edge_succ, uC_eq hg]
  σ_lt i _ := by
    rw [ud_lt_iff]
    have := hN_pos g
    push_cast
    linarith
  g_pos := hgp
  τ_le l _ i _ := by
    have h := thrR_spec g (edge g x.1 + (l : ℤ) * hN g) (xiNum g j)
      (edge g x.2.2 + ((i : ℤ) + 1) * hN g)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [cellOf, xi, ud_add, ud_mul_nat]
    congr 3
    · unfold ud; push_cast; ring

/-! ## The enclosures of one cell -/

theorem selMax_fst {β : Type} (x y : ℤ × β) : (selMax x y).1 = max x.1 y.1 := by
  unfold selMax
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

theorem selMax_prop {β : Type} (P : ℤ × β → Prop) {x y : ℤ × β} (hx : P x) (hy : P y) :
    P (selMax x y) := by
  unfold selMax
  split_ifs
  · exact hy
  · exact hx

/-- **The enclosure of `P^o(C)`**: the corner sum (8.12) of `G0`. -/
theorem plowIv_sound (g : GapGrid) (x : Cell) :
    Encl (plowIv g x : Ival α) (cornerSum (cellOf g x) G0) := by
  rw [cornerSum_eq]
  unfold plowIv
  refine cornerIv_sound (F := fun e0 e1 e2 => G0 ![(if e0 then (cellOf g x).a' else (cellOf g x).a),
    (if e1 then (cellOf g x).b' else (cellOf g x).b),
    (if e2 then (cellOf g x).s' else (cellOf g x).s)]) fun e0 e1 e2 => ?_
  refine g0Iv_sound _ _ _ _ _ ?_
  have e : ∀ (b : Bool) (i : ℕ),
      (if b then ud g.epsExp (edge g (i + 1)) else ud g.epsExp (edge g i))
      = ud g.epsExp (edge g (if b then i + 1 else i)) := by
    intro b i; cases b <;> rfl
  simp only [cellOf, e]
  change runMax _ = ![ud _ _, ud _ _, ud _ _]
  rw [ud_max, ud_max, ud_max]
  rfl

/-- The real `g` of Proposition 8.24 with `L` rings. -/
noncomputable def gReal (g : GapGrid) (x : Cell) (j L : ℕ) : ℝ :=
  ((cellOf g x).a + L * ud g.epsExp (hN g) - c0 - xi g j) / kappa0 - (cellOf g x).s'

theorem exists_L (g : GapGrid) (x : Cell) (j : ℕ) : ∃ L : ℕ, 0 < gReal g x j L := by
  have hh : 0 < ud g.epsExp (hN g) := by unfold ud; have := hN_pos g; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((c0 + xi g j + kappa0 * (cellOf g x).s' + 1 -
    (cellOf g x).a) / ud g.epsExp (hN g))
  refine ⟨L, ?_⟩
  have h1 := (div_lt_iff₀ hh).mp hL
  unfold gReal
  rw [sub_pos, lt_div_iff₀ kappa0_pos]
  linarith

/-- The enclosures of `g` and of the last term of (8.14). -/
theorem tailIv_sound (κ c : α) (g : GapGrid) (rN ξN sN : ℤ) :
    Encl (tailIv κ c g rN ξN sN).1
        ((ud g.epsExp rN - val c - ud g.epsExp ξN) / val κ - ud g.epsExp sN) ∧
      Encl (tailIv κ c g rN ξN sN).2
        (val κ * max (val κ) (ud g.epsExp rN /
            ((ud g.epsExp rN - val c - ud g.epsExp ξN) / val κ - ud g.epsExp sN)) *
          Real.exp (-(Real.pi *
            ((ud g.epsExp rN - val c - ud g.epsExp ξN) / val κ - ud g.epsExp sN) ^ 2)) *
          (Real.pi ^ 2 *
              ((ud g.epsExp rN - val c - ud g.epsExp ξN) / val κ - ud g.epsExp sN) ^ 4 / 2 +
            2 * Real.pi *
              ((ud g.epsExp rN - val c - ud g.epsExp ξN) / val κ - ud g.epsExp sN) ^ 2 + 3)) := by
  have hpi := Lens.piIv_sound (α := α)
  have hk := Encl.point κ
  have hr := encl_rad (α := α) g.epsExp rN
  have hgv := (((hr.sub (Encl.point c)).sub (encl_rad (α := α) g.epsExp ξN)).div hk).sub
    (encl_rad (α := α) g.epsExp sN)
  refine ⟨hgv, ?_⟩
  have hpg := hpi.mul hgv.sqr
  have hex := expIv_sound hpg (by positivity)
  have hpoly := (((hpi.sqr.mul (hgv.npow 4)).mul halfIv_sound).add
    ((Encl.ofNat (α := α) 2).mul hpg)).add (Encl.ofNat (α := α) 3)
  refine (((hk.mul (hk.max (hr.div hgv))).mul hex).mul hpoly).congr ?_
  push_cast
  ring

theorem gpos_of_nbar {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (x : Cell)
    (j L : ℕ) (h : (nbarIv κ c g x (xiNum g j) L).2 = true) : 0 < gReal g x j L := by
  unfold nbarIv at h
  have := ((tailIv_sound κ c g (edge g x.1 + (L : ℤ) * hN g) (xiNum g j)
    (edge g (x.2.2 + 1))).1).pos_of_certPos h
  rw [hκ, hc] at this
  have e : gReal g x j L = (ud g.epsExp (edge g x.1 + (L : ℤ) * hN g) - c0 -
      ud g.epsExp (xiNum g j)) / kappa0 - ud g.epsExp (edge g (x.2.2 + 1)) := by
    unfold gReal
    simp only [cellOf, xi, ud_add, ud_mul_nat]
  rw [e]
  exact this

theorem encl_lens (E thr : ℕ) (τN ρN n : ℤ) :
    Encl (Lens.lensIv (radIv E n) (Ival.ofDyadic τN thr) (radIv E ρN) : Ival α)
      (lens (ud E n) ((τN : ℝ) / 2 ^ thr) (ud E ρN)) :=
  Lens.lensIv_sound (encl_rad E n) (Encl.ofDyadic τN thr) (encl_rad E ρN)

theorem corner_gu (E thr : ℕ) (ρN τN : ℤ) (hτ : 0 ≤ τN) (cA cB cS : ℤ × Ival α)
    (hA : Encl cA.2 (lens (ud E cA.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN)))
    (hB : Encl cB.2 (lens (ud E cB.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN)))
    (hS : Encl cS.2 (lens (ud E cS.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN))) (hS0 : 0 ≤ cS.1) :
    Encl (guIv E thr ρN τN cA (selMax cA cB) (selMax (selMax cA cB) cS))
      (Gu ![ud E cA.1, ud E cB.1, ud E cS.1] ((τN : ℝ) / 2 ^ thr) (ud E ρN)) := by
  have P := fun (z : ℤ × Ival α) =>
    Encl z.2 (lens (ud E z.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN))
  have h1 : Encl (selMax cA cB).2 (lens (ud E (selMax cA cB).1) ((τN : ℝ) / 2 ^ thr) (ud E ρN)) :=
    selMax_prop (fun z : ℤ × Ival α =>
      Encl z.2 (lens (ud E z.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN))) hA hB
  have h2 : Encl (selMax (selMax cA cB) cS).2
      (lens (ud E (selMax (selMax cA cB) cS).1) ((τN : ℝ) / 2 ^ thr) (ud E ρN)) :=
    selMax_prop (fun z : ℤ × Ival α =>
      Encl z.2 (lens (ud E z.1) ((τN : ℝ) / 2 ^ thr) (ud E ρN))) h1 hS
  clear P
  refine guIv_sound E thr ρN τN _ _ _ _ ?_ hτ ?_ hA h1 h2
  · simp only [selMax_fst]
    change runMax _ = ![ud _ _, ud _ _, ud _ _]
    rw [ud_max, ud_max, ud_max]
    rfl
  · rw [selMax_fst]
    exact hS0.trans (le_max_right _ _)

/-- **One bin of one ring**: `binIv` encloses the corner sum of `Gu` of the sub-cell. -/
theorem binIv_sound (g : GapGrid) (x : Cell) (ξN : ℤ) (l i : ℕ) :
    Encl (binIv g x ξN l i : Ival α)
      (cornerSum { cellOf g x with
          s := ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g)
          s' := ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g) }
        (fun r => Gu r (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN
            (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
          (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1)))) := by
  rw [cornerSum_eq]
  unfold binIv
  have hτ : 0 ≤ thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g) :=
    le_max_left _ _
  have hL := fun n : ℤ => encl_lens (α := α) g.epsExp g.thrExp
    (thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (edge g x.1 + (l : ℤ) * hN g + 1) n
  have hs0 : 0 ≤ edge g x.2.2 + (i : ℤ) * hN g := by
    have := edge_nonneg g x.2.2; have := hN_pos g; positivity
  have hs1 : 0 ≤ edge g x.2.2 + ((i : ℤ) + 1) * hN g := by
    have := edge_nonneg g x.2.2; have := hN_pos g; positivity
  refine cornerIv_sound (F := fun e0 e1 e2 => Gu ![(if e0 then (cellOf g x).a' else (cellOf g x).a),
    (if e1 then (cellOf g x).b' else (cellOf g x).b),
    (if e2 then ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g)
      else ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g))]
    (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1))) fun e0 e1 e2 => ?_
  cases e0 <;> cases e1 <;> cases e2 <;>
    exact corner_gu _ _ _ _ hτ _ _ _ (hL _) (hL _) (hL _) (by assumption)

/-- The weight `π((l + h)² - l²)` of a ring. -/
theorem ringW_sound (g : GapGrid) (xl : ℤ) :
    Encl (ringW g xl : Ival α)
      (Real.pi * ((ud g.epsExp xl + ud g.epsExp (hN g)) ^ 2 - ud g.epsExp xl ^ 2)) := by
  unfold ringW
  refine (Lens.piIv_sound.mul ((encl_rad g.epsExp (xl + hN g)).sqr.sub
    (encl_rad g.epsExp xl).sqr)).congr ?_
  rw [ud_add]

/-- The finite part of `N̄_ξ(C)` in the form of the checker. -/
noncomputable def finR (g : GapGrid) (x : Cell) (ξN : ℤ) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.range L,
    Real.pi * ((ud g.epsExp (edge g x.1 + (l : ℤ) * hN g) + ud g.epsExp (hN g)) ^ 2 -
      ud g.epsExp (edge g x.1 + (l : ℤ) * hN g) ^ 2) *
    ∑ i ∈ Finset.range (nBins g),
      cornerSum { cellOf g x with
          s := ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g)
          s' := ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g) }
        (fun r => Gu r (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN
            (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
          (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1)))

theorem finIv_sound (g : GapGrid) (x : Cell) (ξN : ℤ) (L : ℕ) :
    Encl (Ival.sum (fun l => (ringW g (edge g x.1 + (l : ℤ) * hN g) : Ival α).mul
      (Ival.sum (fun i => binIv g x ξN l i) 0 (nBins g))) 0 L) (finR g x ξN L) := by
  have h := Encl.sum (α := α) (fun l => (ringW g (edge g x.1 + (l : ℤ) * hN g) : Ival α).mul
      (Ival.sum (fun i => binIv g x ξN l i) 0 (nBins g)))
    (fun l => Real.pi * ((ud g.epsExp (edge g x.1 + (l : ℤ) * hN g) + ud g.epsExp (hN g)) ^ 2 -
      ud g.epsExp (edge g x.1 + (l : ℤ) * hN g) ^ 2) *
    ∑ i ∈ Finset.range (nBins g),
      cornerSum { cellOf g x with
          s := ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g)
          s' := ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g) }
        (fun r => Gu r (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN
            (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
          (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1)))) 0 L fun l _ _ =>
    (ringW_sound g _).mul ((Encl.sum _ _ 0 (nBins g) fun i _ _ =>
      binIv_sound g x ξN l i).congr (by simp only [zero_add]))
  exact h.congr (by simp only [zero_add, finR])

/-- The tail term of (8.14) at `ρ̄ = rN · 2^-E` with `κ₀` and `c₀`. -/
noncomputable def tailR (g : GapGrid) (rN ξN sN : ℤ) : ℝ :=
  kappa0 * max kappa0 (ud g.epsExp rN /
      ((ud g.epsExp rN - c0 - ud g.epsExp ξN) / kappa0 - ud g.epsExp sN)) *
    Real.exp (-(Real.pi * ((ud g.epsExp rN - c0 - ud g.epsExp ξN) / kappa0 -
      ud g.epsExp sN) ^ 2)) *
    (Real.pi ^ 2 * ((ud g.epsExp rN - c0 - ud g.epsExp ξN) / kappa0 - ud g.epsExp sN) ^ 4 / 2 +
      2 * Real.pi * ((ud g.epsExp rN - c0 - ud g.epsExp ξN) / kappa0 - ud g.epsExp sN) ^ 2 + 3)

theorem nbData_value (g : GapGrid) (hg : gridOk g = true) (x : Cell) (j L : ℕ)
    (hgp : 0 < gReal g x j L) :
    (nbData g hg x j L hgp).value = finR g x (xiNum g j) L +
      tailR g (edge g x.1 + (L : ℤ) * hN g) (xiNum g j) (edge g (x.2.2 + 1)) := by
  have hρ : ∀ l : ℕ, ud g.epsExp (edge g x.1 + (l : ℤ) * hN g) =
      (cellOf g x).a + l * ud g.epsExp (hN g) := fun l => by rw [ud_add, ud_mul_nat]; rfl
  have hρ1 : ∀ l : ℕ, ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1) =
      (cellOf g x).a + l * ud g.epsExp (hN g) + ud g.epsExp 1 := fun l => by rw [ud_add, hρ]
  unfold NbarData.value finR tailR
  dsimp only [nbData]
  simp only [Nat.cast_add, Nat.cast_one, hρ, hρ1]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

/-- **The bound `N̄_ξ(C)` of (8.14)** (Proposition 8.24): `nbarIv` encloses the value of the
checker's `NbarData`. -/
theorem nbarIv_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid)
    (hg : gridOk g = true) (x : Cell) (j L : ℕ) (hgp : 0 < gReal g x j L) :
    Encl (nbarIv κ c g x (xiNum g j) L).1 (nbData g hg x j L hgp).value := by
  have ht := (tailIv_sound κ c g (edge g x.1 + (L : ℤ) * hN g) (xiNum g j)
    (edge g (x.2.2 + 1))).2
  rw [hκ, hc] at ht
  rw [nbData_value]
  exact (finIv_sound g x (xiNum g j) L).add ht

end WP_N7

end TSPConstant
