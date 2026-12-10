/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapSound.Family
import TSPConstant.Cert.GapFastSound.Poly

/-!
# Soundness of the fast gap check: one cell

Helper module of WP-N7b: the data `Ent` of a radius carry valid enclosures (`EntOk`,
`mkEnt_ok`); `guIvF` encloses `Gu` of Lemma 8.23 (`guIvF_sound`); the reference forms `binIvF`,
`nbarIvF` and `contribF` of `TSPCheck/Lower/GapFast.lean` enclose the corner sums, the value of the
same `NbarData` of Proposition 8.24 (`prop:gapcells`, paper:2075-2108) as WP-N7's `nbarIv`
(`nbarIvF_sound`), and bound the same term `WP_N7.termC` of (8.15) (`contribF_lo`).
-/

namespace TSPConstant

namespace WP_N7b

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions TSPCheck.GapFast DirArithModel WP_N7

-- The elaboration of `NbarData` over the reals of `cellOf` needs a deeper recursion (as WP-N7).
set_option maxRecDepth 4000

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Radii with their areas -/


/-- The enclosures that the data `e` of a radius carries, for `τ = τN · 2^-thr` and
`ρ = ρN · 2^-E`. -/
def EntOk (E thr : ℕ) (τN ρN : ℤ) (e : Ent α) : Prop :=
  Encl e.lam (lens ((e.n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) ∧
  Encl e.psq (Real.pi * ((e.n : ℝ) / 2 ^ E) ^ 2) ∧
  Encl e.top.get.1 (Real.pi * ((τN : ℝ) / 2 ^ thr) ^ 2 -
    lens ((e.n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) ∧
  Encl e.top.get.2 (Real.exp (-(Real.pi * ((e.n : ℝ) / 2 ^ E) ^ 2 +
    (Real.pi * ((τN : ℝ) / 2 ^ thr) ^ 2 -
      lens ((e.n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)))))

theorem mkEnt_ok (E thr : ℕ) (τN ρN n : ℤ) (hτ : 0 ≤ τN) (hn : 0 ≤ n) :
    EntOk E thr τN ρN
      (mkEnt E (Ival.ofDyadic τN thr) (radIv E ρN) (Lens.piIv.mul (Ival.ofDyadic τN thr).sqr) n :
        Ent α) := by
  have hpi := Lens.piIv_sound (α := α)
  have hl := Lens.lensIv_sound (encl_rad (α := α) E n) (Encl.ofDyadic (α := α) τN thr)
    (encl_rad (α := α) E ρN)
  have hp := hpi.mul (encl_rad (α := α) E n).sqr
  have hz := (hpi.mul (Encl.ofDyadic (α := α) τN thr).sqr).sub hl
  refine ⟨hl, hp, hz, ?_⟩
  have hτ0 : (0 : ℝ) ≤ (τN : ℝ) / 2 ^ thr := by
    have : (0 : ℝ) ≤ τN := by exact_mod_cast hτ
    positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 ^ E := by
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hlam4 : lens ((n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E) ≤
      Real.pi * ((τN : ℝ) / 2 ^ thr) ^ 2 := by
    refine (lens_le_pi_mul_sq_min _ _ _).trans ?_
    have hm : min ((n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ≤ (τN : ℝ) / 2 ^ thr := min_le_right _ _
    have hm0 : 0 ≤ min ((n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) := le_min hn0 hτ0
    have : min ((n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ^ 2 ≤ ((τN : ℝ) / 2 ^ thr) ^ 2 :=
      pow_le_pow_left₀ hm0 hm 2
    nlinarith [Real.pi_pos]
  have hU : (0 : ℝ) ≤ Real.pi * ((n : ℝ) / 2 ^ E) ^ 2 +
      (Real.pi * ((τN : ℝ) / 2 ^ thr) ^ 2 -
        lens ((n : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) := by
    have := Real.pi_pos
    nlinarith
  exact expIv_sound (hp.add hz) hU

omit [DirArith α] [DirArithModel α] in
theorem selMaxE_n (x y : Ent α) : (selMaxE x y).n = max x.n y.n := by
  unfold selMaxE
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

theorem selMaxE_ok {E thr : ℕ} {τN ρN : ℤ} {x y : Ent α} (hx : EntOk E thr τN ρN x)
    (hy : EntOk E thr τN ρN y) : EntOk E thr τN ρN (selMaxE x y) := by
  unfold selMaxE
  split_ifs
  · exact hy
  · exact hx

/-! ## The enclosure of `Gu` -/

/-- **Lemma 8.23 (`lem:Gform`) in the fast checker**: `guIvF` encloses `Gu r τ ρ` when its three
radii are the running maxima of `r` and their data are valid. -/
theorem guIvF_sound (E thr : ℕ) (ρN τN : ℤ) (bt : Bool)
    (hbt : bt = decide (ρN * 2 ^ thr ≤ τN * 2 ^ E)) (R0 R1 R2 : Ent α) (r : Fin 3 → ℝ)
    (hR : runMax r = ![(R0.n : ℝ) / 2 ^ E, (R1.n : ℝ) / 2 ^ E, (R2.n : ℝ) / 2 ^ E])
    (h0 : EntOk E thr τN ρN R0) (h1 : EntOk E thr τN ρN R1) (h2 : EntOk E thr τN ρN R2) :
    Encl (guIvF ρN bt R0 R1 R2) (Gu r ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) := by
  set τ : ℝ := (τN : ℝ) / 2 ^ thr with hτdef
  set ρ : ℝ := (ρN : ℝ) / 2 ^ E with hρdef
  have hb : ∀ n : ℤ, (ρ ≤ (n : ℝ) / 2 ^ E ↔ ρN ≤ n) := fun n => by
    rw [hρdef, div_le_div_iff_of_pos_right (by positivity)]
    exact Int.cast_le
  have hbt' : (ρ ≤ τ ↔ ρN * 2 ^ thr ≤ τN * 2 ^ E) := by
    rw [hρdef, hτdef, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [Gu_eq, hR]
  have e1 : (fun i : Fin 3 => if ρ ≤ ![(R0.n : ℝ) / 2 ^ E, (R1.n : ℝ) / 2 ^ E,
      (R2.n : ℝ) / 2 ^ E] i then 1 else 0) =
      ![ind (decide (ρN ≤ R0.n)), ind (decide (ρN ≤ R1.n)), ind (decide (ρN ≤ R2.n))] := by
    funext i
    fin_cases i <;> simp [ind, hb]
  have e2 : (if ρ ≤ τ then 1 else 0) = ind (decide (ρN * 2 ^ thr ≤ τN * 2 ^ E)) := by
    simp [ind, hbt']
  rw [e1, e2, guSum_eq]
  unfold guIvF
  split_ifs with hb0
  · rw [hb0, filter_true_nil]
    exact Encl.zero.congr (by simp)
  · rw [Bool.not_eq_true] at hb0
    rw [hb0, ← adm_eq, ← hbt, polyR_eq]
    have hx1 := h1.1.sub h0.1
    have hx2 := h2.1.sub h1.1
    have hy1 := (h1.2.1.sub h0.2.1).sub hx1
    have hy2 := (h2.2.1.sub h1.2.1).sub hx2
    refine (h2.2.2.2.mul (polyIv_sound hx1 hy1 hx2 hy2 h2.2.2.1 _ _ _)).congr ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hτdef, hρdef]
    congr 2 <;> ring

/-- The corner `(A, B, S)` of a sub-cell: `guIvF` at the running maxima encloses `Gu`. -/
theorem cornerF_gu (E thr : ℕ) (ρN τN : ℤ) (bt : Bool)
    (hbt : bt = decide (ρN * 2 ^ thr ≤ τN * 2 ^ E)) (A B S : Ent α)
    (hA : EntOk E thr τN ρN A) (hB : EntOk E thr τN ρN B) (hS : EntOk E thr τN ρN S) :
    Encl (guIvF ρN bt A (selMaxE A B) (selMaxE (selMaxE A B) S))
      (Gu ![ud E A.n, ud E B.n, ud E S.n] ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) := by
  refine guIvF_sound E thr ρN τN bt hbt _ _ _ _ ?_ hA (selMaxE_ok hA hB)
    (selMaxE_ok (selMaxE_ok hA hB) hS)
  simp only [selMaxE_n]
  change runMax _ = ![ud _ _, ud _ _, ud _ _]
  rw [ud_max, ud_max, ud_max]
  rfl

/-! ## One bin, one cell -/

/-- **One bin of one ring** (reference form): `binIvF` encloses the corner sum of `Gu` of the
sub-cell, the same number as `Gap.binIv` (`WP_N7.binIv_sound`). -/
theorem binIvF_sound (g : GapGrid) (x : Cell) (ξN : ℤ) (l i : ℕ) :
    Encl (binIvF g x ξN l i : Ival α)
      (cornerSum { cellOf g x with
          s := ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g)
          s' := ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g) }
        (fun r => Gu r (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN
            (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
          (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1)))) := by
  rw [cornerSum_eq]
  unfold binIvF cornerOfPairs
  have hτ : 0 ≤ thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g) :=
    le_max_left _ _
  have hE := fun e : ℕ => mkEnt_ok (α := α) g.epsExp g.thrExp
    (thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (edge g x.1 + (l : ℤ) * hN g + 1) (edge g e) hτ (edge_nonneg g e)
  have hs0 : 0 ≤ edge g x.2.2 + (i : ℤ) * hN g := by
    have := edge_nonneg g x.2.2; have := hN_pos g; positivity
  have hs1 : 0 ≤ edge g x.2.2 + ((i : ℤ) + 1) * hN g := by
    have := edge_nonneg g x.2.2; have := hN_pos g; positivity
  have hS0 := mkEnt_ok (α := α) g.epsExp g.thrExp
    (thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (edge g x.1 + (l : ℤ) * hN g + 1) _ hτ hs0
  have hS1 := mkEnt_ok (α := α) g.epsExp g.thrExp
    (thrN g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (edge g x.1 + (l : ℤ) * hN g + 1) _ hτ hs1
  refine cornerIv_sound (F := fun e0 e1 e2 => Gu ![(if e0 then (cellOf g x).a' else (cellOf g x).a),
    (if e1 then (cellOf g x).b' else (cellOf g x).b),
    (if e2 then ud g.epsExp (edge g x.2.2 + ((i : ℤ) + 1) * hN g)
      else ud g.epsExp (edge g x.2.2 + (i : ℤ) * hN g))]
    (thrR g (edge g x.1 + (l : ℤ) * hN g) ξN (edge g x.2.2 + ((i : ℤ) + 1) * hN g))
    (ud g.epsExp (edge g x.1 + (l : ℤ) * hN g + 1))) fun e0 e1 e2 => ?_
  cases e0 <;> cases e1 <;> cases e2
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS0
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS1
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS0
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS1
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS0
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS1
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS0
  · exact cornerF_gu _ _ _ _ _ rfl _ _ _ (hE _) (hE _) hS1

theorem finIvF_sound (g : GapGrid) (x : Cell) (ξN : ℤ) (L : ℕ) :
    Encl (Ival.sum (fun l => (ringW g (edge g x.1 + (l : ℤ) * hN g) : Ival α).mul
      (Ival.sum (fun i => binIvF g x ξN l i) 0 (nBins g))) 0 L) (finR g x ξN L) := by
  have h := Encl.sum (α := α) (fun l => (ringW g (edge g x.1 + (l : ℤ) * hN g) : Ival α).mul
      (Ival.sum (fun i => binIvF g x ξN l i) 0 (nBins g)))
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
      binIvF_sound g x ξN l i).congr (by simp only [zero_add]))
  exact h.congr (by simp only [zero_add, finR])

/-- **The bound `N̄_ξ(C)` of (8.14)** (Proposition 8.24, reference form): `nbarIvF` encloses the
value of the checker's `NbarData`, as `WP_N7.nbarIv_sound`. -/
theorem nbarIvF_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid)
    (hg : gridOk g = true) (x : Cell) (j L : ℕ) (hgp : 0 < gReal g x j L) :
    Encl (nbarIvF κ c g x (xiNum g j) L).1 (nbData g hg x j L hgp).value := by
  have ht := (tailIv_sound κ c g (edge g x.1 + (L : ℤ) * hN g) (xiNum g j)
    (edge g (x.2.2 + 1))).2
  rw [hκ, hc] at ht
  rw [nbData_value]
  exact (finIvF_sound g x (xiNum g j) L).add ht

/-- The contribution of a cell (reference form) is a lower bound of its term of (8.15), the same
term `WP_N7.termC` as for `Gap.contrib`. -/
theorem contribF_lo {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid)
    (hg : gridOk g = true) (x : Cell) (hx : x ∈ initCells α g) (j : ℕ) :
    Elem.Lo (contribF κ c g x (xiNum g j)).1 (termC hκ hc g hg x j) := by
  unfold contribF contribOf
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have h1 : (nbarIv κ c g x (xiNum g j) (Lof κ c g x j)).2 = true := h.1
    have hN := nbarIvF_sound hκ hc g hg x j (Lof κ c g x j) (gpos_of_nbar hκ hc g x j _ h1)
    have hv := (Encl.point (plowIv g x : Ival α).lo).sub (hN.mul halfIv_sound)
    have hok : ((Ival.point (plowIv g x : Ival α).lo).sub
        ((nbarIvF κ c g x (xiNum g j) (Lof κ c g x j)).1.mul halfIv)).ok = true := by
      have := h.2
      simp only [Ival.certPos, Bool.and_eq_true] at this
      exact this.1
    intro _
    refine ⟨hv.fin_lo hok, ?_⟩
    refine (hv.lo_le hok).trans (le_trans (le_of_eq ?_) (le_max_left _ _))
    unfold nbOf
    simp only [h1, ↓reduceDIte]
    rw [plowR_eq g x hx]
    ring
  · exact Elem.lo_zLo (termC_nonneg hκ hc g hg x j)

end WP_N7b

end TSPConstant
