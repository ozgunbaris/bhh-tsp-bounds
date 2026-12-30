/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriHessReal

/-!
# G12 (iii): the gradient of the three-disc area as a function, and its derivative

* `gT`: the gradient in the turned frame written without the angle choice `ψ` of `cert_identity`:
  `Σₘ κₘᵢ (Xₘ - cᵢ)` turned, and `rᵢ (Σₘ κₘᵢ θₘᵢ + 2π [i = I₀])`;
* `deriv_sum_eqT`: the derivative of `hasDerivAt_tri3_of_cert` is `Σ gT · velocity`;
* `gR_eq_gT`: on a certified box, `gT` is the gradient enclosed by `gradCertQ`;
* **`hasDerivAt_gT`**: along a curve, the derivative of `gT` is the raw Hessian `hR` applied to the
  velocity.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 rotQ crPair crSign ArrData arrCertQ arrCert allPairB allPairG coefI
  vPartner vSign pairIs vOk gradCertQ nxt prv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The polar angle about `cᵢ` of breakpoint `m + 1`. -/
def thM (X : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (m : ℕ) (i : Fin 3) : ℝ :=
  thR X zx zy i (brkFun X (zx, zy) D.brk (m + 1))

/-- **The gradient in the turned frame, without the angle choice.** -/
def gT (X : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (i c : Fin 3) : ℝ :=
  if c = 0 then
    ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * ((crossOf X (D.brk.getD m 0)).2 - X.cy i)
  else if c = 1 then
    -∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * ((crossOf X (D.brk.getD m 0)).1 - X.cx i)
  else
    X.rr i * (∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * thM X zx zy D m i +
      (if D.idx.getD 0 0 = i then 2 * Real.pi else 0))

/-- The term of breakpoint `m + 1` for disc `i`. -/
def FrT (X V : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (m : ℕ) (i : Fin 3) : ℝ :=
  X.rr i * V.rr i * thM X zx zy D m i +
    V.cx i * ((crossOf X (D.brk.getD m 0)).2 - zy) - V.cy i * ((crossOf X (D.brk.getD m 0)).1 - zx)

theorem coef_Fr_eqT {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hz : ∀ i, (zx - X.cx i) ^ 2 + (zy - X.cy i) ^ 2 < X.rr i ^ 2)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    {m : ℕ} (hm : m < D.brk.length)
    (hpair : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (i : Fin 3) :
    (coefI D m i : ℝ) * Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)) =
      (coefI D m i : ℝ) * FrT X V zx zy D m i := by
  by_cases h0 : coefI D m i = 0
  · rw [h0]; simp
  suffices h : Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)) = FrT X V zx zy D m i by rw [h]
  set c := D.brk.getD m 0 with hcdef
  have hab : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 := by
    intro e; apply h0; unfold coefI; rw [if_pos e]
  have hi : i = D.idx.getD m 0 ∨ i = D.idx.getD (m + 1) 0 := by
    by_contra hn; push_neg at hn; apply h0; unfold coefI; rw [if_neg hab, if_neg hn.1, if_neg hn.2]
  have hp := hpair hab
  have hic : i = (crPair c).1 ∨ i = (crPair c).2 := by
    unfold pairIs at hp
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.ext_iff] at hp
    rcases hi with e | e <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (e.trans h1.symm)
    · exact Or.inr (e.trans h2.symm)
    · exact Or.inr (e.trans h2.symm)
    · exact Or.inl (e.trans h1.symm)
  have hΦ : brkFun X (zx, zy) D.brk (m + 1) = dirArg (zx, zy) (crossOf X c) := by
    unfold brkFun; rw [if_neg (by omega), if_pos (by omega), show m + 1 - 1 = m by omega]
  have hs2 : sgnOf c ^ 2 = 1 := by rcases sgnOf_cases c with e | e <;> rw [e] <;> norm_num
  have hcp : Cross (pdist (csOf X (crPair c).1) (csOf X (crPair c).2)) (X.rr (crPair c).1)
      (X.rr (crPair c).2) := hcr c
  have hon := crossPt_on_circles (s := sgnOf c) hcp hs2
  have hVi : ((crossOf X c).1 - (csOf X i).1) ^ 2 + ((crossOf X c).2 - (csOf X i).2) ^ 2 =
      X.rr i ^ 2 := by
    rcases hic with e | e <;> rw [e]
    · exact hon.1
    · exact hon.2
  obtain ⟨ec, es⟩ := radOf_vert (z := (zx, zy)) (c := csOf X i) (hz i) hVi
  unfold FrT thM
  rw [hΦ] at ⊢
  unfold radOf at ec es
  simp only [csOf] at ec es
  unfold Fr thR
  simp only [V9.cx, V9.cy, V9.rr] at ec es ⊢
  linear_combination V.ent i 0 * es - V.ent i 1 * ec

/-- The sum over breakpoints of one disc is the gradient `gT` applied to the velocity. -/
theorem disc_sum_eqT {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0) (i : Fin 3) :
    ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * FrT X V zx zy D m i +
        (if D.idx.getD 0 0 = i then X.ent i 2 * V.ent i 2 * (2 * Real.pi) else 0) =
      ∑ c, gT X zx zy D i c * V.ent i c := by
  have hk := sum_coef D i hI
  have expand : ∀ m, (coefI D m i : ℝ) * FrT X V zx zy D m i =
      X.ent i 2 * V.ent i 2 * ((coefI D m i : ℝ) * thM X zx zy D m i) +
      V.ent i 0 * ((coefI D m i : ℝ) * ((crossOf X (D.brk.getD m 0)).2 - X.cy i)) -
      V.ent i 1 * ((coefI D m i : ℝ) * ((crossOf X (D.brk.getD m 0)).1 - X.cx i)) +
      (V.ent i 0 * (X.cy i - zy) - V.ent i 1 * (X.cx i - zx)) * (coefI D m i : ℝ) := by
    intro m; unfold FrT; simp only [V9.cx, V9.cy, V9.rr]; ring
  rw [Finset.sum_congr rfl (fun m _ => expand m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hk, mul_zero,
    add_zero]
  simp only [Fin.sum_univ_three, gT]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
  simp only [V9.rr]
  by_cases hii : D.idx.getD 0 0 = i
  · simp only [if_pos hii]; ring
  · simp only [if_neg hii]; ring

/-- **The derivative of `hasDerivAt_tri3_of_cert` is `Σ gT · velocity`.** -/
theorem deriv_sum_eqT {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0)
    (hz : ∀ i, (zx - X.cx i) ^ 2 + (zy - X.cy i) ^ 2 < X.rr i ^ 2)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) :
    ∑ k ∈ Finset.range (D.brk.length + 1),
        (dsecG0 (zx - X.ent (D.idx.getD k 0) 0) (zy - X.ent (D.idx.getD k 0) 1)
            (X.ent (D.idx.getD k 0) 2) (brkFun X (zx, zy) D.brk (k + 1))
            (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1) (V.ent (D.idx.getD k 0) 2) -
          dsecG0 (zx - X.ent (D.idx.getD k 0) 0) (zy - X.ent (D.idx.getD k 0) 1)
            (X.ent (D.idx.getD k 0) 2) (brkFun X (zx, zy) D.brk k)
            (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1)
            (V.ent (D.idx.getD k 0) 2)) =
      ∑ i, ∑ c, gT X zx zy D i c * V.ent i c := by
  rw [Finset.sum_congr rfl (fun k _ => dsecG0_sub_Fr X V zx zy (D.idx.getD k 0) _ _)]
  have hp := sum_by_parts (fun k j => Fr X V zx zy (D.idx.getD k 0) (brkFun X (zx, zy) D.brk j))
    D.brk.length
  try simp only at hp
  have hend : Fr X V zx zy (D.idx.getD D.brk.length 0) (brkFun X (zx, zy) D.brk (D.brk.length + 1)) -
      Fr X V zx zy (D.idx.getD 0 0) (brkFun X (zx, zy) D.brk 0) =
      X.ent (D.idx.getD 0 0) 2 * V.ent (D.idx.getD 0 0) 2 * (2 * Real.pi) := by
    rw [brkFun_zero, brkFun_last, ← hI, Fr_ends]
  rw [hp, add_sub_assoc, hend]
  have hb : ∀ m ∈ Finset.range D.brk.length,
      Fr X V zx zy (D.idx.getD m 0) (brkFun X (zx, zy) D.brk (m + 1)) -
        Fr X V zx zy (D.idx.getD (m + 1) 0) (brkFun X (zx, zy) D.brk (m + 1)) =
      ∑ i, (coefI D m i : ℝ) * FrT X V zx zy D m i := by
    intro m hm
    rw [Finset.mem_range] at hm
    refine (sub_eq_sum_ind (D.idx.getD m 0) (D.idx.getD (m + 1) 0)
      (fun i => Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coefI_eq]
    exact coef_Fr_eqT hz hcr hm (hpair m hm) i
  rw [Finset.sum_congr rfl hb, Finset.sum_comm]
  rw [show X.ent (D.idx.getD 0 0) 2 * V.ent (D.idx.getD 0 0) 2 * (2 * Real.pi) =
      ∑ i, (if D.idx.getD 0 0 = i then X.ent i 2 * V.ent i 2 * (2 * Real.pi) else 0) by
    rw [Finset.sum_ite_eq]; simp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => disc_sum_eqT hI i

/-! ## The gradient of the certificate is `gT` -/

theorem basis_dot (g : Fin 3 → Fin 3 → ℝ) (i c : Fin 3) :
    ∑ i', ∑ c', g i' c' * (V9.ofFn fun a b => if a = i ∧ b = c then (1 : ℝ) else 0).ent i' c' =
      g i c := by
  simp only [ent_ofFn]
  fin_cases i <;> fin_cases c <;> simp [Fin.sum_univ_three]

/-- The facts of the certificate at a configuration of the box (turned frame). -/
theorem cert_pt {B0 : V9 (Ival α)} {D : ArrData α} (hD : arrCert B0 = some D) {G' : V9 (Ival α)}
    (hG' : gradCertQ (rotQ D.q B0) D = some G') {x : V9 ℝ} (hx : InBox B0 x) :
    D.idx.getD 0 0 = D.idx.getD D.brk.length 0 ∧
      (∀ i, (val D.zx - (rotRQ D.q x).cx i) ^ 2 + (val D.zy - (rotRQ D.q x).cy i) ^ 2 <
        (rotRQ D.q x).rr i ^ 2) ∧
      (∀ c : Fin 6, Cross (cdist (rotRQ D.q x) (crPair c).1 (crPair c).2)
        ((rotRQ D.q x).rr (crPair c).1) ((rotRQ D.q x).rr (crPair c).2)) ∧
      (∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
        pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) := by
  obtain ⟨hvok, hI, -⟩ := gradCertQ_spec hG'
  refine ⟨hI, (arrCert_sound hD hx).2.1, fun c => (arrCert_facts hD hx).1 _ _ (crPair_lt c), ?_⟩
  intro m hm hab
  have := hvok m hm
  unfold vOk at this
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
  rcases this with h | h
  · exact absurd h hab
  · exact h.1.1

/-- **The certificate gradient encloses `gT`.** -/
theorem gradCertQ_encl_gT {B0 : V9 (Ival α)} {D : ArrData α} (hD : arrCert B0 = some D)
    {G' : V9 (Ival α)} (hG' : gradCertQ (rotQ D.q B0) D = some G') {x : V9 ℝ} (hx : InBox B0 x)
    (i c : Fin 3) : Encl (G'.ent i c) (gT (rotRQ D.q x) (val D.zx) (val D.zy) D i c) := by
  obtain ⟨ψ, hE, hId⟩ := cert_identity hD hG' hx
  obtain ⟨hI, hz, hcr, hpair⟩ := cert_pt hD hG' hx
  have key := (hId (V9.ofFn fun a b => if a = i ∧ b = c then (1 : ℝ) else 0)).symm.trans
    (deriv_sum_eqT hI hz hcr hpair)
  rw [basis_dot (fun i c => gR (rotRQ D.q x) D ψ (Mof B0 D) i c),
    basis_dot (fun i c => gT (rotRQ D.q x) (val D.zx) (val D.zy) D i c)] at key
  rw [← key]
  exact hE i c

/-! ## The derivative of `gT` along a curve -/

theorem pair_of_coef {D : ArrData α} {m : ℕ} {i : Fin 3} (h0 : coefI D m i ≠ 0)
    (hpair : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) :
    i = (crPair (D.brk.getD m 0)).1 ∨ i = (crPair (D.brk.getD m 0)).2 := by
  have hab : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 := by
    intro e; apply h0; unfold coefI; rw [if_pos e]
  have hi : i = D.idx.getD m 0 ∨ i = D.idx.getD (m + 1) 0 := by
    by_contra hn; push_neg at hn; apply h0; unfold coefI; rw [if_neg hab, if_neg hn.1, if_neg hn.2]
  have hp := hpair hab
  unfold pairIs at hp
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.ext_iff] at hp
  rcases hi with e | e <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (e.trans h1.symm)
  · exact Or.inr (e.trans h2.symm)
  · exact Or.inr (e.trans h2.symm)
  · exact Or.inl (e.trans h1.symm)

theorem cross_ij {X : V9 ℝ} {c : Fin 6}
    (hy : Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    {i : Fin 3} (hi : i = (crPair c).1 ∨ i = (crPair c).2) :
    Cross (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) := by
  rcases hi with e | e
  · have hp : vPartner c i = (crPair c).2 := by subst e; simp [vPartner]
    rw [hp, e]; exact hy
  · have hne : i ≠ (crPair c).1 := by rw [e]; exact (ne_of_lt (crPair_lt c)).symm
    have hp : vPartner c i = (crPair c).1 := by simp [vPartner, hne]
    rw [hp, e, cdist_comm]; exact hy.symm

/-- The weight of the vertex term in row `(i, c)`: `cos α`, `sin α` or `1`. -/
def wR (X : V9 ℝ) (D : ArrData α) (m : ℕ) (i c : Fin 3) : ℝ :=
  if c = 0 then pvx X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) / X.rr i
  else if c = 1 then pvy X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) / X.rr i
  else 1

/-- **The raw Hessian in the turned frame**: row `(i, c)` (the derivative of `gT i c`), column
`(i', c')`. -/
def hR (X : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (i c i' c' : Fin 3) : ℝ :=
  X.rr i * ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
      (wR X D m i c * (dvR X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i)).ent i' c') +
    (if i' = i ∧ c' = 2 then gT X zx zy D i c / X.rr i else 0)

theorem hR_dot (X : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (i c : Fin 3) (v : V9 ℝ) :
    ∑ i', ∑ c', hR X zx zy D i c i' c' * v.ent i' c' =
      X.rr i * ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
        (wR X D m i c * dlin X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) v) +
      gT X zx zy D i c / X.rr i * v.rr i := by
  have h1 : ∀ i' c', hR X zx zy D i c i' c' * v.ent i' c' =
      ∑ m ∈ Finset.range D.brk.length, X.rr i * (coefI D m i : ℝ) * wR X D m i c *
        ((dvR X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i)).ent i' c' * v.ent i' c') +
      (if i' = i ∧ c' = 2 then gT X zx zy D i c / X.rr i else 0) * v.ent i' c' := by
    intro i' c'
    unfold hR
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · simp only [Fin.sum_univ_three, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← dvR_dot X v (vPartner_ne (D.brk.getD m 0) i).symm (vSign (D.brk.getD m 0) i : ℝ)]
    simp only [Fin.sum_univ_three]
    ring
  · simp [Fin.sum_univ_three, V9.rr]

theorem hasDerivAt_coef {F : ℝ → ℝ} {F' τ : ℝ} (κ : ℝ) (h : κ ≠ 0 → HasDerivAt F F' τ) :
    HasDerivAt (fun y => κ * F y) (κ * F') τ := by
  by_cases h0 : κ = 0
  · subst h0; simp only [zero_mul]; exact hasDerivAt_const τ 0
  · exact (h h0).const_mul κ

/-- The facts of one breakpoint along a curve. -/
theorem brk_facts {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ} {zx zy : ℝ} {D : ArrData α}
    (hd : ∀ i c, HasDerivAt (fun y => (f y).ent i c) (v.ent i c) τ)
    (hz : ∀ᶠ y in 𝓝 τ, ∀ i, (zx - (f y).cx i) ^ 2 + (zy - (f y).cy i) ^ 2 < (f y).rr i ^ 2)
    (hcr : ∀ᶠ y in 𝓝 τ, ∀ c : Fin 6, Cross (cdist (f y) (crPair c).1 (crPair c).2)
      ((f y).rr (crPair c).1) ((f y).rr (crPair c).2))
    {m : ℕ} (hm : m < D.brk.length) {i : Fin 3}
    (hi : i = (crPair (D.brk.getD m 0)).1 ∨ i = (crPair (D.brk.getD m 0)).2)
    (hs : (⟨(crossOf (f τ) (D.brk.getD m 0)).1 - zx,
      (crossOf (f τ) (D.brk.getD m 0)).2 - zy⟩ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun y => (crossOf (f y) (D.brk.getD m 0)).1 - (f y).cx i)
        (v.rr i / (f τ).rr i * pvx (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) -
          pvy (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) *
            dlin (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) v) τ ∧
      HasDerivAt (fun y => (crossOf (f y) (D.brk.getD m 0)).2 - (f y).cy i)
        (v.rr i / (f τ).rr i * pvy (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) +
          pvx (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) *
            dlin (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) v) τ ∧
      HasDerivAt (fun y => thM (f y) zx zy D m i)
        (dlin (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) v) τ ∧
      (crossOf (f τ) (D.brk.getD m 0)).1 - (f τ).cx i =
        pvx (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) ∧
      (crossOf (f τ) (D.brk.getD m 0)).2 - (f τ).cy i =
        pvy (f τ) i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) := by
  set c := D.brk.getD m 0 with hc
  have hσ : (vSign c i : ℝ) ^ 2 = 1 := by rcases vSign_cases c i with e | e <;> rw [e] <;> norm_num
  have hcij := hcr.mono fun y hy => cross_ij (hy c) hi
  obtain ⟨hPx, hPy⟩ := hasDerivAt_pv hd hσ hcij
  have hrel : ∀ᶠ y in 𝓝 τ, (crossOf (f y) c).1 - (f y).cx i = pvx (f y) i (vPartner c i) (vSign c i) ∧
      (crossOf (f y) c).2 - (f y).cy i = pvy (f y) i (vPartner c i) (vSign c i) :=
    hcr.mono fun y hy => vert_rel (hy c) hi
  have hth : (fun y => thM (f y) zx zy D m i) =
      fun y => thR (f y) zx zy i (dirArg (zx, zy) (crossOf (f y) c)) := by
    funext y; unfold thM brkFun; rw [if_neg (by omega), if_pos (by omega), show m + 1 - 1 = m by omega]
  refine ⟨hPx.congr_of_eventuallyEq (hrel.mono fun y hy => hy.1),
    hPy.congr_of_eventuallyEq (hrel.mono fun y hy => hy.2), ?_, hrel.self_of_nhds.1,
    hrel.self_of_nhds.2⟩
  rw [hth]
  exact hasDerivAt_thR hd (hcr.mono fun y hy => hy c) hi (hz.mono fun y hy => hy i) hs

/-- The hypotheses on a curve of turned configurations near `τ`. -/
structure CurveOK (f : ℝ → V9 ℝ) (v : V9 ℝ) (τ zx zy : ℝ) (D : ArrData α) : Prop where
  hd : ∀ i c, HasDerivAt (fun y => (f y).ent i c) (v.ent i c) τ
  hz : ∀ᶠ y in 𝓝 τ, ∀ i, (zx - (f y).cx i) ^ 2 + (zy - (f y).cy i) ^ 2 < (f y).rr i ^ 2
  hcr : ∀ᶠ y in 𝓝 τ, ∀ c : Fin 6, Cross (cdist (f y) (crPair c).1 (crPair c).2)
    ((f y).rr (crPair c).1) ((f y).rr (crPair c).2)
  hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
    pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true
  hs : ∀ m < D.brk.length, (⟨(crossOf (f τ) (D.brk.getD m 0)).1 - zx,
    (crossOf (f τ) (D.brk.getD m 0)).2 - zy⟩ : ℂ) ∈ Complex.slitPlane

theorem CurveOK.rr_ne {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ zx zy : ℝ} {D : ArrData α}
    (h : CurveOK f v τ zx zy D) (i : Fin 3) : (f τ).rr i ≠ 0 := by
  intro h0; have := h.hz.self_of_nhds i; rw [h0] at this
  nlinarith [sq_nonneg (zx - (f τ).cx i), sq_nonneg (zy - (f τ).cy i)]

theorem hasDerivAt_gT0 {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ zx zy : ℝ} {D : ArrData α}
    (h : CurveOK f v τ zx zy D) (i : Fin 3) :
    HasDerivAt (fun y => gT (f y) zx zy D i 0)
      (∑ i', ∑ c', hR (f τ) zx zy D i 0 i' c' * v.ent i' c') τ := by
  rw [hR_dot]
  have hri := h.rr_ne i
  have F := fun m (hm : m ∈ Finset.range D.brk.length) (h0 : coefI D m i ≠ 0) =>
    brk_facts h.hd h.hz h.hcr (Finset.mem_range.mp hm)
      (pair_of_coef h0 (h.hpair m (Finset.mem_range.mp hm))) (h.hs m (Finset.mem_range.mp hm))
  have e : (fun y => gT (f y) zx zy D i 0) = fun y => ∑ m ∈ Finset.range D.brk.length,
      (coefI D m i : ℝ) * ((crossOf (f y) (D.brk.getD m 0)).2 - (f y).cy i) := by
    funext y; simp [gT]
  rw [e]
  refine (HasDerivAt.fun_sum fun m hm => hasDerivAt_coef (coefI D m i : ℝ) fun h0 =>
    (F m hm (Int.cast_ne_zero.mp h0)).2.1).congr_deriv ?_
  simp only [gT, if_true, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases h0 : coefI D m i = 0
  · simp [h0]
  · rw [(F m hm h0).2.2.2.2]
    unfold wR; simp only [if_true]
    field_simp
    ring

theorem hasDerivAt_gT1 {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ zx zy : ℝ} {D : ArrData α}
    (h : CurveOK f v τ zx zy D) (i : Fin 3) :
    HasDerivAt (fun y => gT (f y) zx zy D i 1)
      (∑ i', ∑ c', hR (f τ) zx zy D i 1 i' c' * v.ent i' c') τ := by
  rw [hR_dot]
  have hri := h.rr_ne i
  have F := fun m (hm : m ∈ Finset.range D.brk.length) (h0 : coefI D m i ≠ 0) =>
    brk_facts h.hd h.hz h.hcr (Finset.mem_range.mp hm)
      (pair_of_coef h0 (h.hpair m (Finset.mem_range.mp hm))) (h.hs m (Finset.mem_range.mp hm))
  have e : (fun y => gT (f y) zx zy D i 1) = fun y => ∑ m ∈ Finset.range D.brk.length,
      (-(coefI D m i : ℝ)) * ((crossOf (f y) (D.brk.getD m 0)).1 - (f y).cx i) := by
    funext y; simp [gT, Finset.sum_neg_distrib]
  rw [e]
  refine (HasDerivAt.fun_sum fun m hm => hasDerivAt_coef (-(coefI D m i : ℝ)) fun h0 =>
    (F m hm (Int.cast_ne_zero.mp (neg_ne_zero.mp h0))).1).congr_deriv ?_
  simp only [gT, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul, neg_div, Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases h0 : coefI D m i = 0
  · simp [h0]
  · rw [(F m hm h0).2.2.2.1]
    unfold wR; simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
    field_simp
    ring

theorem hasDerivAt_gT2 {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ zx zy : ℝ} {D : ArrData α}
    (h : CurveOK f v τ zx zy D) (i : Fin 3) :
    HasDerivAt (fun y => gT (f y) zx zy D i 2)
      (∑ i', ∑ c', hR (f τ) zx zy D i 2 i' c' * v.ent i' c') τ := by
  rw [hR_dot]
  have hri := h.rr_ne i
  have F := fun m (hm : m ∈ Finset.range D.brk.length) (h0 : coefI D m i ≠ 0) =>
    brk_facts h.hd h.hz h.hcr (Finset.mem_range.mp hm)
      (pair_of_coef h0 (h.hpair m (Finset.mem_range.mp hm))) (h.hs m (Finset.mem_range.mp hm))
  have e : (fun y => gT (f y) zx zy D i 2) = fun y => (f y).ent i 2 *
      (∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * thM (f y) zx zy D m i +
        (if D.idx.getD 0 0 = i then 2 * Real.pi else 0)) := by
    funext y; simp [gT, V9.rr]
  rw [e]
  refine ((h.hd i 2).fun_mul ((HasDerivAt.fun_sum fun m hm => hasDerivAt_coef (coefI D m i : ℝ) fun h0 =>
    (F m hm (Int.cast_ne_zero.mp h0)).2.2.1).add_const _)).congr_deriv ?_
  simp only [gT, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false]
  unfold wR
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, one_mul]
  simp only [V9.rr] at hri ⊢
  field_simp
  ring

/-- **The derivative of `gT` along a curve is the raw Hessian `hR` applied to the velocity.** -/
theorem hasDerivAt_gT {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ zx zy : ℝ} {D : ArrData α}
    (h : CurveOK f v τ zx zy D) (i c : Fin 3) :
    HasDerivAt (fun y => gT (f y) zx zy D i c)
      (∑ i', ∑ c', hR (f τ) zx zy D i c i' c' * v.ent i' c') τ := by
  fin_cases c
  · exact hasDerivAt_gT0 h i
  · exact hasDerivAt_gT1 h i
  · exact hasDerivAt_gT2 h i

end T3

end Gap2

end

end TSPConstantL2
