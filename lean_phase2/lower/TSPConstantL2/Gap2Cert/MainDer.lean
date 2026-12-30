/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBase

/-!
# G12 (iv): second-order rules for the Peano branch

`JDerH J F a b`: for every coordinate `i` whose second-derivative row is certified, `F` has first
and second derivatives along every line in direction `i` at the interior points, enclosed by the
rows `J.g.get i` and `J.h.get i`. It gives `JLine2` (`JDerH.line2`), the hypothesis of the Peano
branch of `l12Bounds`. The first-order semantics stays `JSem1` (slopes), which does not need
differentiability (lens tangencies).

* Rules: `jConst_derH`, `jAdd_derH`, `jSub_derH`, `jScale_derH`, `jMul_derH`, `jRecip_derH`,
  rows unchanged by `jTighten`, `capLo0`, `cap01`, `raise0` (`derH_of_rows`).
* `OuterD2 V g H Φ`: along curves that stay in the box of the value rows `V`, the first and second
  derivatives of `Φ` are given by a gradient and a symmetric Hessian enclosed by `g`, `H`
  (`OuterFun.d2` from the function form). `jCompose_derH`: the second-order chain rule
  (`hSum_encl`).
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jConst jAdd jSub jScale jMul jZip jRecip jCompose gSum hSum
  hSumIn raise0 capLo0 cap01 jTighten twoI zero3 bad3 isZeroI divZ)
open TSPCheckL2.Gap2 (badIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The semantics -/

/-- Second derivatives along lines for the certified second-derivative rows. -/
def JDerH (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, (J.h.get i).ok = true → ∀ q ∈ cbox a b, ∃ D1 D2 : ℝ → ℝ, ∀ t ∈ Ioo (a i) (b i),
    HasDerivAt (fun x => F (upd q i x)) (D1 t) t ∧ HasDerivAt D1 (D2 t) t ∧
      Encl (J.g.get i) (D1 t) ∧ Encl (J.h.get i) (D2 t)

theorem JSem2.derH {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem2 J F a b) :
    JDerH J F a b := fun i hi q hq => h.2.2 i (Or.inr hi) q hq

theorem JDerH.line2 {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JDerH J F a b) :
    JLine2 J F a b := by
  intro i hok q hq
  obtain ⟨D1, D2, hD⟩ := h i hok q hq
  refine ⟨D1, D2, fun t ht => ⟨(hD t ht).1, (hD t ht).2.1, ?_⟩⟩
  obtain ⟨-, -, l, u⟩ := (hD t ht).2.2.2 hok
  exact ⟨l, u⟩

theorem JDerH.of_bad {J : Jet α} (F : P3 → ℝ) (a b : Fin 3 → ℝ)
    (h : ∀ i, (J.h.get i).ok = false) : JDerH J F a b := fun i hi => by
  rw [h i] at hi; exact absurd hi (by decide)

theorem JDerH.of_bad3 {J : Jet α} (F : P3 → ℝ) (a b : Fin 3 → ℝ) (h : J.h = bad3) :
    JDerH J F a b := JDerH.of_bad F a b fun i => by rw [h, bad3_get]; rfl

theorem JDerH.congr {J : Jet α} {F G : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JDerH J F a b)
    (e : ∀ q, F q = G q) : JDerH J G a b := by
  have : F = G := funext e
  exact this ▸ h

/-- A jet with the same derivative rows. -/
theorem derH_of_rows {J K : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JDerH J F a b)
    (hg : K.g = J.g) (hh : K.h = J.h) : JDerH K F a b := by
  intro i hi q hq
  rw [hh] at hi
  obtain ⟨D1, D2, hD⟩ := h i hi q hq
  exact ⟨D1, D2, fun t ht => by rw [hg, hh]; exact hD t ht⟩

omit [DirArithModel α] in
theorem jTighten_h (o : Jet α) (c : Ival α) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (jTighten o c hw).h = o.h := by
  unfold jTighten; dsimp only; split_ifs <;> rfl

omit [DirArithModel α] in
theorem capLo0_h (o : Jet α) : (capLo0 o).h = o.h := by
  unfold capLo0; split_ifs <;> rfl

omit [DirArithModel α] in
theorem div_ok {I J : Ival α} (h : (I.div J).ok = true) : I.ok = true ∧ J.ok = true := by
  unfold Ival.div at h
  split_ifs at h <;> simp_all [Ival.mkChk]

omit [DirArithModel α] in
theorem divZ_ok {I J : Ival α} (h : (divZ I J).ok = true) : I.ok = true := by
  unfold divZ at h
  dsimp only at h
  split_ifs at h with hz <;> first
    | (unfold isZeroI at hz; simp only [Bool.and_eq_true] at hz; exact hz.1.1)
    | (have h3 := (div_ok h).1
       simp only [Ival.mkChk, Bool.and_eq_true] at h3
       exact h3.1.1.1)

/-! ## Arithmetic -/

theorem jConst_derH {I : Ival α} (c : ℝ) (a b : Fin 3 → ℝ) :
    JDerH (jConst I) (fun _ => c) a b := by
  intro i _ q _
  refine ⟨fun _ => 0, fun _ => 0, fun t _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩⟩
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero

theorem jAdd_derH {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JDerH A f a b)
    (hB : JDerH B g a b) : JDerH (jAdd A B) (fun q => f q + g q) a b := by
  intro i hi q hq
  have hi' : ((jZip Ival.add A B).h.get i).ok = true := hi
  rw [jZip_h] at hi'
  obtain ⟨D1, D2, hD⟩ := hA i (add_ok hi').1 q hq
  obtain ⟨E1, E2, hE⟩ := hB i (add_ok hi').2 q hq
  refine ⟨fun t => D1 t + E1 t, fun t => D2 t + E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  refine ⟨a1.add b1, a2.add b2, ?_, ?_⟩
  · show Encl ((jZip Ival.add A B).g.get i) _
    rw [jZip_g]; exact a3.add b3
  · show Encl ((jZip Ival.add A B).h.get i) _
    rw [jZip_h]; exact a4.add b4

theorem jSub_derH {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JDerH A f a b)
    (hB : JDerH B g a b) : JDerH (jSub A B) (fun q => f q - g q) a b := by
  intro i hi q hq
  have hi' : ((jZip Ival.sub A B).h.get i).ok = true := hi
  rw [jZip_h] at hi'
  obtain ⟨D1, D2, hD⟩ := hA i (sub_ok hi').1 q hq
  obtain ⟨E1, E2, hE⟩ := hB i (sub_ok hi').2 q hq
  refine ⟨fun t => D1 t - E1 t, fun t => D2 t - E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  refine ⟨a1.sub b1, a2.sub b2, ?_, ?_⟩
  · show Encl ((jZip Ival.sub A B).g.get i) _
    rw [jZip_g]; exact a3.sub b3
  · show Encl ((jZip Ival.sub A B).h.get i) _
    rw [jZip_h]; exact a4.sub b4

theorem jScale_derH {c : Ival α} {κ : ℝ} (hc : Encl c κ) {A : Jet α} {f : P3 → ℝ}
    {a b : Fin 3 → ℝ} (hA : JDerH A f a b) : JDerH (jScale c A) (fun q => κ * f q) a b := by
  intro i hi q hq
  have hi' := hi
  rw [jScale_h] at hi'
  obtain ⟨D1, D2, hD⟩ := hA i (mul_ok hi').2 q hq
  refine ⟨fun t => κ * D1 t, fun t => κ * D2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  refine ⟨a1.const_mul κ, a2.const_mul κ, ?_, ?_⟩
  · rw [jScale_g]; exact hc.mul a3
  · rw [jScale_h]; exact hc.mul a4

omit [DirArithModel α] in
theorem jMul_h_ge (o : Nat) (A B : Jet α) (ho : ¬ o < 2) (i : Fin 3) :
    (jMul o A B).h.get i = (((A.h.get i).mul B.v).add (twoI.mul ((A.g.get i).mul (B.g.get i)))).add
      (A.v.mul (B.h.get i)) := by
  unfold jMul
  simp only [show ¬ o < 1 by omega, ho, ↓reduceIte]
  exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jMul_h_lt (o : Nat) (A B : Jet α) (ho : o < 2) : (jMul o A B).h = bad3 := by
  unfold jMul; split_ifs <;> rfl

/-- **Product rule, second order.** -/
theorem jMul_derH (o : Nat) {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ}
    (vA : JVal A f a b) (vB : JVal B g a b) (hA : JDerH A f a b) (hB : JDerH B g a b) :
    JDerH (jMul o A B) (fun q => f q * g q) a b := by
  by_cases ho : o < 2
  · exact JDerH.of_bad3 _ a b (jMul_h_lt o A B ho)
  intro i hi q hq
  have hi' := hi
  rw [jMul_h_ge o A B ho] at hi'
  obtain ⟨h1, h2⟩ := add_ok hi'
  obtain ⟨h3, -⟩ := add_ok h1
  obtain ⟨D1, D2, hD⟩ := hA i (mul_ok h3).1 q hq
  obtain ⟨E1, E2, hE⟩ := hB i (mul_ok h2).2 q hq
  refine ⟨fun t => D1 t * g (upd q i t) + f (upd q i t) * E1 t,
    fun t => D2 t * g (upd q i t) + 2 * (D1 t * E1 t) + f (upd q i t) * E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  have hu : upd q i t ∈ cbox a b := upd_mem_cbox hq (Ioo_subset_Icc_self ht)
  refine ⟨a1.mul b1, ?_, ?_, ?_⟩
  · have := (a2.mul b1).add (a1.mul b2)
    convert this using 1; ring
  · rw [jMul_g o A B (by omega)]
    exact (a3.mul (vB _ hu)).add ((vA _ hu).mul b3)
  · rw [jMul_h_ge o A B ho]
    refine (((a4.mul (vB _ hu)).add ((Encl.ofInt (α := α) 2).mul (a3.mul b3))).add
      ((vA _ hu).mul b4)).congr ?_
    push_cast; ring

omit [DirArithModel α] in
theorem jRecip_h_ge (o : Nat) (A : Jet α) (ho : ¬ o < 2) (i : Fin 3) :
    (jRecip o A).h.get i =
      (twoI.mul (divZ (A.g.get i).sqr (A.v.sqr.mul A.v))).sub (divZ (A.h.get i) A.v.sqr) := by
  unfold jRecip
  simp only [show ¬ o < 1 by omega, ho, ↓reduceIte]
  exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jRecip_g_ge (o : Nat) (A : Jet α) (ho : ¬ o < 1) (i : Fin 3) :
    (jRecip o A).g.get i = (divZ (A.g.get i) A.v.sqr).neg := by
  unfold jRecip
  simp only [ho, ↓reduceIte]
  split_ifs <;> exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jRecip_h_lt (o : Nat) (A : Jet α) (ho : o < 2) : (jRecip o A).h = bad3 := by
  unfold jRecip; split_ifs <;> rfl

/-- **`1/F`, second order**, for `F > 0` on the box. -/
theorem jRecip_derH (o : Nat) {A : Jet α} {f : P3 → ℝ} {a b : Fin 3 → ℝ} (vA : JVal A f a b)
    (hA : JDerH A f a b) (hpos : ∀ q ∈ cbox a b, 0 < f q) :
    JDerH (jRecip o A) (fun q => 1 / f q) a b := by
  by_cases ho : o < 2
  · exact JDerH.of_bad3 _ a b (jRecip_h_lt o A ho)
  intro i hi q hq
  have hi' := hi
  rw [jRecip_h_ge o A ho] at hi'
  obtain ⟨-, h2⟩ := sub_ok hi'
  have h2' : (A.h.get i).ok = true := divZ_ok h2
  obtain ⟨D1, D2, hD⟩ := hA i h2' q hq
  refine ⟨fun t => -D1 t / f (upd q i t) ^ 2,
    fun t => 2 * D1 t ^ 2 / f (upd q i t) ^ 3 - D2 t / f (upd q i t) ^ 2, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  have hu : upd q i t ∈ cbox a b := upd_mem_cbox hq (Ioo_subset_Icc_self ht)
  have hf := hpos _ hu
  have hv := vA _ hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hasDerivAt_const t (1 : ℝ)).div a1 hf.ne'
    convert this using 1; field_simp; ring
  · have := a2.neg.div (a1.pow 2) (pow_pos hf 2).ne'
    convert this using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    ring
  · rw [jRecip_g_ge o A (by omega)]
    exact (divZ_encl a3 hv.sqr).neg.congr (by ring)
  · rw [jRecip_h_ge o A ho]
    refine (((Encl.ofInt (α := α) 2).mul (divZ_encl a3.sqr (hv.sqr.mul hv))).sub
      (divZ_encl a4 hv.sqr)).congr ?_
    push_cast; ring

/-! ## The second-order chain rule -/

theorem sym_quad {n : Nat} (η : Fin n → Fin n → ℝ) (hs : ∀ k m, η k m = η m k) (x : Fin n → ℝ) :
    ∑ k, ∑ m, η k m * x k * x m =
      ∑ k, (η k k * x k ^ 2 + ∑ m, if k < m then 2 * (η k m * (x k * x m)) else 0) := by
  have split : ∀ k m, η k m * x k * x m = (if k < m then η k m * x k * x m else 0) +
      (if k = m then η k m * x k * x m else 0) + (if m < k then η k m * x k * x m else 0) := by
    intro k m
    rcases lt_trichotomy k m with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have e1 : ∑ k, ∑ m, (if m < k then η k m * x k * x m else 0) =
      ∑ k, ∑ m, (if k < m then η k m * x k * x m else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hs]; split_ifs <;> ring
  have e2 : ∀ k, ∑ m, (if k = m then η k m * x k * x m else 0) = η k k * x k ^ 2 := by
    intro k; rw [Finset.sum_ite_eq]; simp; ring
  have e3 : ∀ k, (∑ m, if k < m then 2 * (η k m * (x k * x m)) else 0) =
      2 * ∑ m, (if k < m then η k m * x k * x m else 0) := by
    intro k; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  calc ∑ k, ∑ m, η k m * x k * x m
      = ∑ k, ∑ m, ((if k < m then η k m * x k * x m else 0) +
        (if k = m then η k m * x k * x m else 0) + (if m < k then η k m * x k * x m else 0)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => split k m
    _ = ∑ k, ∑ m, (if k < m then η k m * x k * x m else 0) +
        ∑ k, ∑ m, (if k = m then η k m * x k * x m else 0) +
        ∑ k, ∑ m, (if m < k then η k m * x k * x m else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        rw [e1, Finset.sum_add_distrib]
        simp only [e2, e3, ← Finset.mul_sum]
        ring

theorem hSumIn_foldl {n : Nat} (X : Fin n → Jet α) (H : Fin n → Fin n → Ival α) (i : Fin 3)
    (k : Fin n) {d : Ival α} {η : Fin n → Fin n → ℝ} {φ : Fin n → ℝ}
    (hη : ∀ k m, Encl (H k m) (η k m)) (hφ : ∀ m, Encl ((X m).g.get i) (φ m))
    (hd : Encl d (φ k)) (l : List (Fin n)) {acc : Ival α} {s : ℝ} (hacc : Encl acc s) :
    Encl (l.foldl (fun acc m =>
      if k < m then
        let e := (X m).g.get i
        if isZeroI e then acc else acc.add (twoI.mul ((H k m).mul (d.mul e)))
      else acc) acc)
      (s + (l.map fun m => if k < m then 2 * (η k m * (φ k * φ m)) else 0).sum) := by
  induction l generalizing acc s with
  | nil => simpa using hacc
  | cons m l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hkm : k < m
    · by_cases hz : isZeroI ((X m).g.get i) = true
      · simp only [hkm, hz, ↓reduceIte]
        have e := isZeroI_eq (hφ m) hz
        exact (ih hacc).congr (by rw [e]; ring)
      · simp only [hkm, hz, ↓reduceIte, Bool.false_eq_true]
        exact (ih (hacc.add ((Encl.ofInt (α := α) 2).mul ((hη k m).mul (hd.mul (hφ m)))))).congr
          (by push_cast; ring)
    · simp only [hkm, ↓reduceIte]
      exact (ih hacc).congr (by ring)

theorem hSum_foldl {n : Nat} (X : Fin n → Jet α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (i : Fin 3) {θ φ φ2 : Fin n → ℝ} {η : Fin n → Fin n → ℝ}
    (hθ : ∀ k, Encl (g k) (θ k)) (hη : ∀ k m, Encl (H k m) (η k m))
    (hφ : ∀ k, Encl ((X k).g.get i) (φ k)) (hφ2 : ∀ k, Encl ((X k).h.get i) (φ2 k))
    (l : List (Fin n)) {acc : Ival α} {s : ℝ} (hacc : Encl acc s) :
    Encl (l.foldl (fun acc k =>
      let a := (X k).h.get i
      let acc := if isZeroI a then acc else acc.add ((g k).mul a)
      let d := (X k).g.get i
      if isZeroI d then acc else
      hSumIn n X H i k d (acc.add ((H k k).mul d.sqr))) acc)
      (s + (l.map fun k => θ k * φ2 k + η k k * φ k ^ 2 +
        ((List.finRange n).map fun m => if k < m then 2 * (η k m * (φ k * φ m)) else 0).sum).sum) := by
  induction l generalizing acc s with
  | nil => simpa using hacc
  | cons k l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hA : Encl (if isZeroI ((X k).h.get i) = true then acc
        else acc.add ((g k).mul ((X k).h.get i))) (s + θ k * φ2 k) := by
      split_ifs with hz
      · have e := isZeroI_eq (hφ2 k) hz
        exact hacc.congr (by rw [e]; ring)
      · exact hacc.add ((hθ k).mul (hφ2 k))
    by_cases hd : isZeroI ((X k).g.get i) = true
    · simp only [hd, ↓reduceIte]
      have e := isZeroI_eq (hφ k) hd
      have hz : ((List.finRange n).map fun m => if k < m then 2 * (η k m * (φ k * φ m)) else 0).sum
          = 0 := by rw [e]; simp
      exact (ih hA).congr (by rw [hz, e]; ring)
    · simp only [hd, ↓reduceIte, Bool.false_eq_true]
      have h1 := hSumIn_foldl X H i k hη hφ (hφ k) (List.finRange n)
        (hA.add ((hη k k).mul (hφ k).sqr))
      unfold hSumIn
      exact (ih h1).congr (by ring)

/-- **The second-order chain-rule sum** encloses `Σ_k θ_k φ''_k + Σ_k Σ_m η_km φ'_k φ'_m`. -/
theorem hSum_encl {n : Nat} (X : Fin n → Jet α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (i : Fin 3) {θ φ φ2 : Fin n → ℝ} {η : Fin n → Fin n → ℝ}
    (hθ : ∀ k, Encl (g k) (θ k)) (hη : ∀ k m, Encl (H k m) (η k m))
    (hs : ∀ k m, η k m = η m k)
    (hφ : ∀ k, Encl ((X k).g.get i) (φ k)) (hφ2 : ∀ k, Encl ((X k).h.get i) (φ2 k)) :
    Encl (hSum n X g H i) (∑ k, θ k * φ2 k + ∑ k, ∑ m, η k m * φ k * φ m) := by
  have h := hSum_foldl X g H i hθ hη hφ hφ2 (List.finRange n) (Encl.zero (α := α))
  unfold hSum
  refine h.congr ?_
  rw [sym_quad η hs φ, ← Finset.sum_add_distrib, Fin.sum_univ_def, zero_add]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [Fin.sum_univ_def]
  ring

omit [DirArithModel α] in
theorem hSumIn_ok {n : Nat} (X : Fin n → Jet α) (H : Fin n → Fin n → Ival α) (i : Fin 3)
    (k : Fin n) (d : Ival α) (l : List (Fin n)) {acc : Ival α}
    (h : (l.foldl (fun acc m =>
      if k < m then
        let e := (X m).g.get i
        if isZeroI e then acc else acc.add (twoI.mul ((H k m).mul (d.mul e)))
      else acc) acc).ok = true) : acc.ok = true := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons m l ih =>
    simp only [List.foldl_cons] at h
    have := ih h
    split_ifs at this
    · exact this
    · exact (add_ok this).1
    · exact this

omit [DirArithModel α] in
theorem hSum_ok_foldl {n : Nat} (X : Fin n → Jet α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (i : Fin 3) (l : List (Fin n)) {acc : Ival α}
    (h : (l.foldl (fun acc k =>
      let a := (X k).h.get i
      let acc := if isZeroI a then acc else acc.add ((g k).mul a)
      let d := (X k).g.get i
      if isZeroI d then acc else
      hSumIn n X H i k d (acc.add ((H k k).mul d.sqr))) acc).ok = true) :
    acc.ok = true ∧ ∀ k ∈ l, ((X k).h.get i).ok = true := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons k l ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih h
    have hA : (if isZeroI ((X k).h.get i) = true then acc
        else acc.add ((g k).mul ((X k).h.get i))).ok = true := by
      by_cases hd : isZeroI ((X k).g.get i) = true
      · simpa only [hd, ↓reduceIte] using h1
      · simp only [hd, ↓reduceIte, Bool.false_eq_true] at h1
        unfold hSumIn at h1
        exact (add_ok (hSumIn_ok X H i k _ _ h1)).1
    have hB : acc.ok = true ∧ ((X k).h.get i).ok = true := by
      by_cases hz : isZeroI ((X k).h.get i) = true
      · simp only [hz, ↓reduceIte] at hA
        unfold isZeroI at hz; simp only [Bool.and_eq_true] at hz; exact ⟨hA, hz.1.1⟩
      · simp only [hz, ↓reduceIte, Bool.false_eq_true] at hA
        exact ⟨(add_ok hA).1, (mul_ok (add_ok hA).2).2⟩
    refine ⟨hB.1, fun k' hk' => ?_⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact hB.2
    · exact h2 k' hk'

omit [DirArithModel α] in
theorem hSum_ok {n : Nat} {X : Fin n → Jet α} {g : Fin n → Ival α} {H : Fin n → Fin n → Ival α}
    {i : Fin 3} (h : (hSum n X g H i).ok = true) (k : Fin n) : ((X k).h.get i).ok = true := by
  unfold hSum at h
  exact (hSum_ok_foldl X g H i _ h).2 k (List.mem_finRange k)

/-- **An outer function with certified first and second derivatives** on the box of the value
rows `V`: along every curve `c` that stays in the box near `τ`, with velocity `v` near `τ` and
acceleration `w` at `τ`, the first and second derivatives of `Φ ∘ c` at `τ` are
`Σ θ v` and `Σ θ₂ w + Σ Σ η v v`, with `θ`, `θ₂` enclosed by `g` and `η` symmetric, enclosed by `H`. -/
def OuterD2 {n : Nat} (V g : Fin n → Ival α) (H : Fin n → Fin n → Ival α)
    (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (c v : ℝ → Fin n → ℝ) (w : Fin n → ℝ) (τ : ℝ),
    (∀ᶠ s in 𝓝 τ, ∀ k, Encl (V k) (c s k)) →
    (∀ᶠ s in 𝓝 τ, ∀ k, HasDerivAt (fun r => c r k) (v s k) s) →
    (∀ k, HasDerivAt (fun r => v r k) (w k) τ) →
    ∃ (θ θ2 : Fin n → ℝ) (η : Fin n → Fin n → ℝ),
      (∀ k, Encl (g k) (θ k)) ∧ (∀ k, Encl (g k) (θ2 k)) ∧ (∀ k m, Encl (H k m) (η k m)) ∧
      (∀ k m, η k m = η m k) ∧
      HasDerivAt (fun r => Φ (c r)) (∑ k, θ k * v τ k) τ ∧
      HasDerivAt (fun r => deriv (fun s => Φ (c s)) r)
        (∑ k, θ2 k * w k + ∑ k, ∑ m, η k m * v τ k * v τ m) τ

/-- The function form: a gradient `G` and a symmetric Hessian `Hf` enclosed by `g`, `H` on the box,
with the chain rule of first order near `τ` and of second order at `τ`. -/
def OuterFun {n : Nat} (V g : Fin n → Ival α) (H : Fin n → Fin n → Ival α)
    (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (G : (Fin n → ℝ) → Fin n → ℝ) (Hf : (Fin n → ℝ) → Fin n → Fin n → ℝ),
    (∀ x : Fin n → ℝ, (∀ k, Encl (V k) (x k)) →
      (∀ k, Encl (g k) (G x k)) ∧ (∀ k m, Encl (H k m) (Hf x k m)) ∧
        ∀ k m, Hf x k m = Hf x m k) ∧
    ∀ (c v : ℝ → Fin n → ℝ) (w : Fin n → ℝ) (τ : ℝ),
      (∀ᶠ s in 𝓝 τ, ∀ k, Encl (V k) (c s k)) →
      (∀ᶠ s in 𝓝 τ, ∀ k, HasDerivAt (fun r => c r k) (v s k) s) →
      (∀ k, HasDerivAt (fun r => v r k) (w k) τ) →
      (∀ᶠ s in 𝓝 τ, HasDerivAt (fun r => Φ (c r)) (∑ k, G (c s) k * v s k) s) ∧
      HasDerivAt (fun r => ∑ k, G (c r) k * v r k)
        (∑ k, G (c τ) k * w k + ∑ k, ∑ m, Hf (c τ) k m * v τ k * v τ m) τ

theorem OuterFun.d2 {n : Nat} {V g : Fin n → Ival α} {H : Fin n → Fin n → Ival α}
    {Φ : (Fin n → ℝ) → ℝ} (h : OuterFun V g H Φ) : OuterD2 V g H Φ := by
  obtain ⟨G, Hf, hGH, hch⟩ := h
  intro c v w τ hc hv hw
  obtain ⟨d1, d2⟩ := hch c v w τ hc hv hw
  obtain ⟨eG, eH, eS⟩ := hGH _ hc.self_of_nhds
  refine ⟨G (c τ), G (c τ), Hf (c τ), eG, eG, eH, eS, d1.self_of_nhds, ?_⟩
  refine d2.congr_of_eventuallyEq ?_
  filter_upwards [d1] with s hs
  exact hs.deriv

omit [DirArithModel α] in
theorem jCompose_h_lt (o n : Nat) (X : Fin n → Jet α) (val : Ival α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (ho : o < 2) : (jCompose o n X val g H).h = bad3 := by
  unfold jCompose; split_ifs <;> rfl

omit [DirArithModel α] in
theorem jCompose_h_ge (o n : Nat) (X : Fin n → Jet α) (val : Ival α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (ho : ¬ o < 2) (i : Fin 3) :
    (jCompose o n X val g H).h.get i = hSum n X g H i := by
  unfold jCompose
  simp only [show ¬ o < 1 by omega, ho, ↓reduceIte]
  exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jCompose_g_ge (o n : Nat) (X : Fin n → Jet α) (val : Ival α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (ho : ¬ o < 1) (i : Fin 3) :
    (jCompose o n X val g H).g.get i = gSum n X g i := by
  unfold jCompose; split_ifs <;> exact T3.get_ofFn _ i

/-- **Chain rule, second order** (`j_compose` with `hSum`). -/
theorem jCompose_derH (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → P3 → ℝ} {a b : Fin 3 → ℝ}
    (vX : ∀ k, JVal (X k) (Fs k) a b) (hX : ∀ k, JDerH (X k) (Fs k) a b) {val : Ival α}
    {g : Fin n → Ival α} {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : OuterD2 (fun k => (X k).v) g H Φ) :
    JDerH (jCompose o n X val g H) (fun q => Φ fun k => Fs k q) a b := by
  by_cases ho : o < 2
  · exact JDerH.of_bad3 _ a b (jCompose_h_lt o n X val g H ho)
  intro i hi q hq
  rw [jCompose_h_ge o n X val g H ho] at hi
  have hk := hSum_ok hi
  choose D1 D2 hD using fun k => hX k i (hk k) q hq
  set L : ℝ → ℝ := fun t => Φ fun k => Fs k (upd q i t) with hL
  refine ⟨deriv L, deriv (deriv L), fun t ht => ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo (a i) (b i) := Ioo_mem_nhds ht.1 ht.2
  have hin : ∀ s ∈ Ioo (a i) (b i), ∀ k, Encl (X k).v (Fs k (upd q i s)) := fun s hs k =>
    vX k _ (upd_mem_cbox hq (Ioo_subset_Icc_self hs))
  obtain ⟨θ, θ2, η, eθ, eθ2, eη, eS, d1, d2⟩ := hΦ (fun s k => Fs k (upd q i s))
    (fun s k => D1 k s) (fun k => D2 k t) t (hev.mono fun s hs => hin s hs)
    (hev.mono fun s hs k => (hD k s hs).1) (fun k => (hD k t ht).2.1)
  have e1 : deriv L t = ∑ k, θ k * D1 k t := d1.deriv
  have e2 : deriv (deriv L) t = ∑ k, θ2 k * D2 k t + ∑ k, ∑ m, η k m * D1 k t * D1 m t := d2.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact d1
  · rw [e2]; exact d2
  · rw [jCompose_g_ge o n X val g H (by omega), e1]
    exact gSum_encl X g i eθ (fun k => (hD k t ht).2.2.1)
  · rw [jCompose_h_ge o n X val g H ho, e2]
    exact hSum_encl X g H i eθ2 eη eS (fun k => (hD k t ht).2.2.1) (fun k => (hD k t ht).2.2.2)

end MainCell

end

end Gap2

end TSPConstantL2
