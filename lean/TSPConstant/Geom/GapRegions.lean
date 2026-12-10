/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Gap
import TSPConstant.Geom.Lens
import TSPConstant.Num.ElemSound
import TSPCheck.Geom.GapRegions

/-!
# Regions of the gap term

Owned by WP-N7 (BLUEPRINT.md Section 4.2): soundness of the enclosures of
`TSPCheck/Geom/GapRegions.lean`. `guIv_sound` proves that `guIv` encloses `Gu` of Lemma 8.23
(`lem:Gform`, paper:2055-2073, the seven regions with the areas `Λᵢ`, `Δᵢ`, `Λ₄`), `g0Iv_sound`
that `g0Iv` encloses `G0`, and `cornerIv_sound` that `cornerIv` encloses the alternating corner
sum (8.12) (paper:2050-2052). The sum of Lemma 8.23 over all exponent tuples is rewritten as the
sum over the admissible tuples of the checker (`guSum_eq`).
-/

namespace TSPConstant

namespace WP_N7

open TSPCheck TSPCheck.GapRegions DirArithModel Finset

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Sums over tuples -/

theorem sum_pi_succ {β : Type} [Fintype β] {n : ℕ} (f : (Fin (n + 1) → β) → ℝ) :
    ∑ x, f x = ∑ a : β, ∑ t : Fin n → β, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_pi_zero {β : Type} [Fintype β] (f : (Fin 0 → β) → ℝ) : ∑ x, f x = f ![] := by
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin3_list (f : Fin 3 → ℝ) : ∑ a, f a = (l3.map f).sum := by
  simp only [Fin.sum_univ_three, l3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem sum_map_flatMap {β γ : Type} (L : List β) (g : β → List γ) (F : γ → ℝ) :
    ((L.flatMap g).map F).sum = (L.map fun a => ((g a).map F).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The exponents `p` of a tuple. -/
def pOf (t : Tup) : Fin 4 → Fin 3 := ![t.p0, t.p1, t.p2, t.p3]
/-- The exponents `q` of a tuple. -/
def qOf (t : Tup) : Fin 3 → Fin 3 := ![t.q0, t.q1, t.q2]

theorem sum_p4 (G : (Fin 4 → Fin 3) → ℝ) :
    ∑ p, G p = ∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ a3 : Fin 3, G ![a0, a1, a2, a3] := by
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a3 _ => ?_
  rw [sum_pi_zero]; rfl

theorem sum_q3 (G : (Fin 3 → Fin 3) → ℝ) :
    ∑ q, G q = ∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, G ![a0, a1, a2] := by
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [sum_pi_succ]; refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [sum_pi_zero]; rfl

theorem sum_pq (F : (Fin 4 → Fin 3) → (Fin 3 → Fin 3) → ℝ) :
    ∑ p, ∑ q, F p q = (allTup.map fun t => F (pOf t) (qOf t)).sum := by
  rw [sum_p4]
  simp only [sum_q3]
  unfold allTup
  simp only [sum_map_flatMap, List.map_map, ← sum_fin3_list]
  rfl

/-! ## Interval building blocks -/

theorem expIv_sound {U : Ival α} {x : ℝ} (hU : Encl U x) (hx : 0 ≤ x) :
    Encl (expIv U) (Real.exp (-x)) := by
  unfold expIv
  have hl := Elem.expNegLo_sound (α := α) (x := (U.hi, U.ok)) (X := x)
    (fun h => ⟨hU.fin_hi h, hU.le_hi h⟩)
  have hh := Elem.expNegHi_sound (α := α) (x := (U.lo, U.ok)) (X := x)
    (fun h => ⟨hU.fin_lo h, hU.lo_le h⟩) hx
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  exact ⟨(hl hok.1).2, (hh hok.2).2⟩

theorem halfIv_sound : Encl (halfIv : Ival α) (1 / 2) :=
  (Encl.ofDyadic (α := α) 1 1).congr (by norm_num)

theorem fac_sound {I : Ival α} {x : ℝ} (h : Encl I x) :
    Encl (fac I).1 x ∧ Encl (fac I).2 (x ^ 2 / 2) :=
  ⟨h, (h.sqr.mul halfIv_sound).congr (by ring)⟩

theorem mulPw_sound {acc : Ival α} {F : Ival α × Ival α} {y x : ℝ} (hacc : Encl acc y)
    (hF : Encl F.1 x ∧ Encl F.2 (x ^ 2 / 2)) (k : Fin 3) :
    Encl (mulPw acc F k) (y * (x ^ (k : ℕ) / ((k : ℕ).factorial : ℝ))) := by
  unfold mulPw
  fin_cases k
  · simpa using hacc
  · simpa using hacc.mul hF.1
  · simpa using hacc.mul hF.2

theorem listSum_sound (f : Tup → Ival α) (F : Tup → ℝ) :
    ∀ (l : List Tup) (acc : Ival α) (s : ℝ), Encl acc s → (∀ t ∈ l, Encl (f t) (F t)) →
      Encl (listSum f l acc) (s + (l.map F).sum)
  | [], acc, s, h, _ => by simpa [listSum] using h
  | t :: ts, acc, s, h, hf => by
    simp only [listSum, List.map_cons, List.sum_cons]
    have := listSum_sound f F ts (acc.add (f t)) (s + F t) (h.add (hf t (by simp)))
      (fun u hu => hf u (by simp [hu]))
    exact this.congr (by ring)

/-- The real term of a tuple, in the order of `termIv`. -/
noncomputable def termR (lam del : Fin 3 → ℝ) (lam4 : ℝ) (t : Tup) : ℝ :=
  1 * (lam 0 ^ (t.p0 : ℕ) / ((t.p0 : ℕ).factorial : ℝ)) *
    (lam 1 ^ (t.p1 : ℕ) / ((t.p1 : ℕ).factorial : ℝ)) *
    (lam 2 ^ (t.p2 : ℕ) / ((t.p2 : ℕ).factorial : ℝ)) *
    (lam4 ^ (t.p3 : ℕ) / ((t.p3 : ℕ).factorial : ℝ)) *
    (del 0 ^ (t.q0 : ℕ) / ((t.q0 : ℕ).factorial : ℝ)) *
    (del 1 ^ (t.q1 : ℕ) / ((t.q1 : ℕ).factorial : ℝ)) *
    (del 2 ^ (t.q2 : ℕ) / ((t.q2 : ℕ).factorial : ℝ))

theorem termIv_sound {L0 L1 L2 L4 D0 D1 D2 : Ival α} {lam del : Fin 3 → ℝ} {lam4 : ℝ}
    (h0 : Encl L0 (lam 0)) (h1 : Encl L1 (lam 1)) (h2 : Encl L2 (lam 2)) (h4 : Encl L4 lam4)
    (g0 : Encl D0 (del 0)) (g1 : Encl D1 (del 1)) (g2 : Encl D2 (del 2)) (t : Tup) :
    Encl (termIv (fac L0) (fac L1) (fac L2) (fac L4) (fac D0) (fac D1) (fac D2) t)
      (termR lam del lam4 t) := by
  unfold termIv termR
  exact mulPw_sound (mulPw_sound (mulPw_sound (mulPw_sound (mulPw_sound (mulPw_sound
    (mulPw_sound Encl.one (fac_sound h0) _) (fac_sound h1) _) (fac_sound h2) _)
    (fac_sound h4) _) (fac_sound g0) _) (fac_sound g1) _) (fac_sound g2) _

/-! ## The sum of Lemma 8.23 -/

open Classical in
/-- The sum of Lemma 8.23 in the form of `Gu`, for given areas and indicator values. -/
noncomputable def guSumR (lam del : Fin 3 → ℝ) (lam4 : ℝ) (cR : Fin 3 → ℕ) (cτ : ℕ) : ℝ :=
  ∑ p : Fin 4 → Fin 3, ∑ q : Fin 3 → Fin 3,
    if (∀ i : Fin 3, (∑ j ∈ Finset.univ.filter (· ≤ i),
          ((p (Fin.castSucc j) : ℕ) + (q j : ℕ))) + cR i ≤ (i : ℕ)) ∧
        (∑ j, (p j : ℕ)) + cτ ≤ 2
    then (∏ i : Fin 3, lam i ^ (p (Fin.castSucc i) : ℕ) /
            ((p (Fin.castSucc i) : ℕ).factorial : ℝ)) *
          (lam4 ^ (p 3 : ℕ) / ((p 3 : ℕ).factorial : ℝ)) *
          ∏ i : Fin 3, del i ^ (q i : ℕ) / ((q i : ℕ).factorial : ℝ)
    else 0

open Classical in
theorem Gu_eq (r : Fin 3 → ℝ) (τ ρ : ℝ) :
    Gu r τ ρ =
      Real.exp (-(Real.pi * runMax r 2 ^ 2 + (Real.pi * τ ^ 2 - lens (runMax r 2) τ ρ))) *
        guSumR (fun i => lens (runMax r i) τ ρ - lens (![0, runMax r 0, runMax r 1] i) τ ρ)
          (fun i => Real.pi * (runMax r i ^ 2 - (![0, runMax r 0, runMax r 1] i) ^ 2) -
            (lens (runMax r i) τ ρ - lens (![0, runMax r 0, runMax r 1] i) τ ρ))
          (Real.pi * τ ^ 2 - lens (runMax r 2) τ ρ)
          (fun i => if ρ ≤ runMax r i then 1 else 0) (if ρ ≤ τ then 1 else 0) := rfl

theorem cond_iff (b0 b1 b2 bt : Bool) (t : Tup) :
    ((∀ i : Fin 3, (∑ j ∈ Finset.univ.filter (· ≤ i),
          ((pOf t (Fin.castSucc j) : ℕ) + (qOf t j : ℕ))) + ![ind b0, ind b1, ind b2] i ≤
          (i : ℕ)) ∧
        (∑ j, (pOf t j : ℕ)) + ind bt ≤ 2) ↔ condT b0 b1 b2 bt t = true := by
  simp only [condT, Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ, IsEmpty.forall_iff,
    Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_four, pOf, qOf]
  simp
  omega

theorem sum_map_ite_filter (l : List Tup) (p : Tup → Bool) (f : Tup → ℝ) :
    (l.map fun t => if p t = true then f t else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp [h, ih]

theorem guSum_eq (lam del : Fin 3 → ℝ) (lam4 : ℝ) (b0 b1 b2 bt : Bool) :
    guSumR lam del lam4 ![ind b0, ind b1, ind b2] (ind bt) =
      ((allTup.filter (condT b0 b1 b2 bt)).map (termR lam del lam4)).sum := by
  unfold guSumR
  rw [sum_pq, ← sum_map_ite_filter]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have hc := cond_iff b0 b1 b2 bt t
  split_ifs with h1 h2 h2
  · simp only [Fin.prod_univ_three, termR, pOf, qOf]
    simp
    ring
  · exact absurd (hc.mp h1) h2
  · exact absurd (hc.mpr h2) h1
  · rfl

theorem adm_eq (b1 b2 bt : Bool) : adm b1 b2 bt = allTup.filter (condT false b1 b2 bt) := by
  cases b1 <;> cases b2 <;> cases bt <;> rfl

theorem filter_true_nil (b1 b2 bt : Bool) : allTup.filter (condT true b1 b2 bt) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t _
  simp [condT, ind]

/-! ## The enclosure of `Gu` -/

/-- **Lemma 8.23 (`lem:Gform`) in the checker**: `guIv` encloses `Gu r τ ρ` when its three radii
are the running maxima of `r`, the lens enclosures belong to them, and `τ ≥ 0`, `R₂ ≥ 0`. -/
theorem guIv_sound (E thr : ℕ) (ρN τN : ℤ) (R0 R1 R2 : ℤ × Ival α) (r : Fin 3 → ℝ)
    (hR : runMax r = ![(R0.1 : ℝ) / 2 ^ E, (R1.1 : ℝ) / 2 ^ E, (R2.1 : ℝ) / 2 ^ E])
    (hτ : 0 ≤ τN) (hR2 : 0 ≤ R2.1)
    (h0 : Encl R0.2 (lens ((R0.1 : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)))
    (h1 : Encl R1.2 (lens ((R1.1 : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)))
    (h2 : Encl R2.2 (lens ((R2.1 : ℝ) / 2 ^ E) ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E))) :
    Encl (guIv E thr ρN τN R0 R1 R2) (Gu r ((τN : ℝ) / 2 ^ thr) ((ρN : ℝ) / 2 ^ E)) := by
  set τ : ℝ := (τN : ℝ) / 2 ^ thr with hτdef
  set ρ : ℝ := (ρN : ℝ) / 2 ^ E with hρdef
  have hb : ∀ n : ℤ, (ρ ≤ (n : ℝ) / 2 ^ E ↔ ρN ≤ n) := fun n => by
    rw [hρdef, div_le_div_iff_of_pos_right (by positivity)]
    exact Int.cast_le
  have hbt : (ρ ≤ τ ↔ ρN * 2 ^ thr ≤ τN * 2 ^ E) := by
    rw [hρdef, hτdef, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [Gu_eq, hR]
  have e1 : (fun i : Fin 3 => if ρ ≤ ![(R0.1 : ℝ) / 2 ^ E, (R1.1 : ℝ) / 2 ^ E,
      (R2.1 : ℝ) / 2 ^ E] i then 1 else 0) =
      ![ind (decide (ρN ≤ R0.1)), ind (decide (ρN ≤ R1.1)), ind (decide (ρN ≤ R2.1))] := by
    funext i
    fin_cases i <;> simp [ind, hb]
  have e2 : (if ρ ≤ τ then 1 else 0) = ind (decide (ρN * 2 ^ thr ≤ τN * 2 ^ E)) := by
    simp [ind, hbt]
  rw [e1, e2, guSum_eq]
  unfold guIv
  split_ifs with hb0
  · rw [hb0, filter_true_nil]
    exact Encl.zero.congr (by simp)
  · rw [Bool.not_eq_true] at hb0
    rw [hb0, ← adm_eq]
    have hτ0 : (0 : ℝ) ≤ τ := by positivity
    have hx2 : (0 : ℝ) ≤ (R2.1 : ℝ) / 2 ^ E := by
      have : (0 : ℝ) ≤ R2.1 := by exact_mod_cast hR2
      positivity
    have hlam4 : lens ((R2.1 : ℝ) / 2 ^ E) τ ρ ≤ Real.pi * τ ^ 2 := by
      refine (lens_le_pi_mul_sq_min _ _ _).trans ?_
      have hm : min ((R2.1 : ℝ) / 2 ^ E) τ ≤ τ := min_le_right _ _
      have hm0 : 0 ≤ min ((R2.1 : ℝ) / 2 ^ E) τ := le_min hx2 hτ0
      have : min ((R2.1 : ℝ) / 2 ^ E) τ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hm0 hm 2
      nlinarith [Real.pi_pos]
    have hU : (0 : ℝ) ≤ Real.pi * ((R2.1 : ℝ) / 2 ^ E) ^ 2 +
        (Real.pi * τ ^ 2 - lens ((R2.1 : ℝ) / 2 ^ E) τ ρ) := by
      have := Real.pi_pos
      nlinarith
    have hpi := Lens.piIv_sound (α := α)
    have r0 := (Encl.ofDyadic (α := α) R0.1 E).sqr
    have r1 := (Encl.ofDyadic (α := α) R1.1 E).sqr
    have r2 := (Encl.ofDyadic (α := α) R2.1 E).sqr
    have l4 := (hpi.mul (Encl.ofDyadic (α := α) τN thr).sqr).sub h2
    have hex := expIv_sound ((hpi.mul r2).add l4) hU
    have hl0 : lens 0 τ ρ = 0 := lens_of_nonpos_left le_rfl τ ρ
    refine hex.mul ((listSum_sound _ _ _ _ 0 Encl.zero fun t _ => ?_).congr (zero_add _))
    refine termIv_sound (h0.congr (by simp [hl0])) (h1.sub h0) (h2.sub h1) l4
      (((hpi.mul r0).sub h0).congr (by simp [hl0])) ((hpi.mul (r1.sub r0)).sub (h1.sub h0))
      ((hpi.mul (r2.sub r1)).sub (h2.sub h1)) t

/-! ## The enclosure of `G0` -/

/-- `g0Iv` encloses `G0 r` when its radii are the running maxima of `r` and `R₂ ≥ 0`. -/
theorem g0Iv_sound (E : ℕ) (R0 R1 R2 : ℤ) (r : Fin 3 → ℝ)
    (hR : runMax r = ![(R0 : ℝ) / 2 ^ E, (R1 : ℝ) / 2 ^ E, (R2 : ℝ) / 2 ^ E]) :
    Encl (g0Iv E R0 R1 R2 : Ival α) (G0 r) := by
  have hpi := Lens.piIv_sound (α := α)
  have r0 := (Encl.ofDyadic (α := α) R0 E).sqr
  have r1 := (Encl.ofDyadic (α := α) R1 E).sqr
  have r2 := (Encl.ofDyadic (α := α) R2 E).sqr
  have d2 := hpi.mul (r1.sub r0)
  have d3 := hpi.mul (r2.sub r1)
  have hex := expIv_sound (hpi.mul r2) (by positivity)
  unfold g0Iv G0
  rw [hR]
  refine (hex.mul ((((Encl.one.add d2).add d3).add (d2.mul d3)).add
    (d3.sqr.mul halfIv_sound))).congr ?_
  simp
  ring

/-! ## Corner sums -/

theorem cornerSum_eq (C : GapCell) (f : (Fin 3 → ℝ) → ℝ) :
    cornerSum C f =
      f ![C.a, C.b, C.s] - f ![C.a', C.b, C.s] - f ![C.a, C.b', C.s] - f ![C.a, C.b, C.s'] +
        f ![C.a', C.b', C.s] + f ![C.a', C.b, C.s'] + f ![C.a, C.b', C.s'] -
        f ![C.a', C.b', C.s'] := by
  unfold cornerSum GapCell.corner
  simp only [sum_pi_succ, sum_pi_zero, Fintype.sum_bool, Finset.card_filter, Fin.sum_univ_three]
  simp
  ring

theorem cornerIv_sound {f : Bool → Bool → Bool → Ival α} {F : Bool → Bool → Bool → ℝ}
    (h : ∀ e0 e1 e2, Encl (f e0 e1 e2) (F e0 e1 e2)) :
    Encl (cornerIv f)
      (F false false false - F true false false - F false true false - F false false true +
        F true true false + F true false true + F false true true - F true true true) := by
  unfold cornerIv
  exact ((((((((h _ _ _).sub (h _ _ _)).sub (h _ _ _)).sub (h _ _ _)).add (h _ _ _)).add
    (h _ _ _)).add (h _ _ _)).sub (h _ _ _))

end WP_N7

end TSPConstant
