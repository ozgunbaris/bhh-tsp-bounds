/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainDer
import TSPConstantL2.Gap2Cert.TriHessCert
import TSPConstantL2.Gap2Cert.TriMeanCert
import TSPConstantL2.Gap2Cert.TriUnivSlope

/-!
# G12 (iv): the three-disc jets

`triJet` composes the three-disc area `triΦ y = triArea (toV9 y)` with nine input jets.

* `GradFun.boxSlopes`: a gradient with the chain rule along curves in the box gives slopes on the
  box (mean value theorem on a segment; continuity at the ends from curves `y ↦ p(y²)`).
* Code 4 (certificate): `tri_gradFun` (from `gradCert_sound`), `triD2_cert` (from
  `gradCert_sound` and `hessCertSym_sound`), values from `valMV_sound`, `valCert_sound`.
* Code 5 slopes: `univG_slopes` through `CoordSlopes.boxSlopes` (one coordinate at a time).
* The other codes are two named hypotheses: `TriAGHyp` (the value of `triAreaGrad`, all codes,
  and its slopes, codes other than 5) and `TriHessHyp` (the derivatives of `triHess` when it
  certifies its Hessian).
* `triJet_sem1`, `triJet_derH`: the jet semantics.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jCompose triJet triVG v9Of raise0)
open TSPCheckL2.Gap2 (badIv)
open TSPCheckL2.Gap2.Tri (V9)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Slopes from a gradient with the chain rule -/

/-- A gradient enclosed by `g` at every point of the box, with the chain rule along curves that
stay in the box near `τ`. -/
def GradFun {n : Nat} (V g : Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ k, Encl (V k) (x k)) → ∃ θ : Fin n → ℝ, (∀ k, Encl (g k) (θ k)) ∧
    ∀ (c : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (τ : ℝ), c τ = x →
      (∀ᶠ y in 𝓝 τ, ∀ k, Encl (V k) (c y k)) → (∀ k, HasDerivAt (fun y => c y k) (v k) τ) →
      HasDerivAt (fun y => Φ (c y)) (∑ k, θ k * v k) τ

theorem Encl.segment {I : Ival α} {a b s : ℝ} (ha : Encl I a) (hb : Encl I b) (hs : s ∈ Icc (0 : ℝ) 1) :
    Encl I (a + s * (b - a)) := by
  intro hok
  obtain ⟨f1, f2, l1, u1⟩ := ha hok
  obtain ⟨-, -, l2, u2⟩ := hb hok
  refine ⟨f1, f2, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 l1), mul_nonneg hs.1 (sub_nonneg.2 l2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 u1), mul_nonneg hs.1 (sub_nonneg.2 u2)]

/-- **Slopes from a gradient**: the mean value theorem on the segment from `y` to `y'`. -/
theorem GradFun.boxSlopes {n : Nat} {V g : Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (h : GradFun V g Φ) : BoxSlopes V g Φ := by
  intro y y' hy hy'
  set p : ℝ → Fin n → ℝ := fun s k => y k + s * (y' k - y k) with hp
  have pin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Encl (V k) (p s k) := fun s hs k =>
    Encl.segment (hy k) (hy' k) hs
  have hθ : ∀ x : Fin n → ℝ, ∃ θ : Fin n → ℝ, (∀ k, Encl (V k) (x k)) →
      (∀ k, Encl (g k) (θ k)) ∧ ∀ (c : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (τ : ℝ), c τ = x →
        (∀ᶠ y in 𝓝 τ, ∀ k, Encl (V k) (c y k)) → (∀ k, HasDerivAt (fun y => c y k) (v k) τ) →
        HasDerivAt (fun y => Φ (c y)) (∑ k, θ k * v k) τ := by
    intro x
    by_cases hx : ∀ k, Encl (V k) (x k)
    · obtain ⟨θ, h1, h2⟩ := h x hx
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose θf hθf using hθ
  set f : ℝ → ℝ := fun s => Φ (p s) with hf
  set f' : ℝ → ℝ := fun s => ∑ k, θf (p s) k * (y' k - y k) with hf'
  have hlin : ∀ s k, HasDerivAt (fun r => p r k) (y' k - y k) s := fun s k => by
    have := ((hasDerivAt_id s).mul_const (y' k - y k)).const_add (y k)
    rw [one_mul] at this
    exact this
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s := by
    intro s hs
    refine (hθf (p s) (pin s (Ioo_subset_Icc_self hs))).2 p (fun k => y' k - y k) s rfl ?_
      (hlin s)
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using pin r (Ioo_subset_Icc_self hr)
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), r ^ 2 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with r hr
    exact ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  -- continuity at `0`
  have hc0 : ContinuousWithinAt f (Icc 0 1) 0 := by
    have hd := (hθf (p 0) (pin 0 ⟨le_refl _, zero_le_one⟩)).2 (fun r => p (r ^ 2))
      (fun k => 2 * 0 * (y' k - y k)) 0 (by simp)
      (hnear.mono fun r hr => pin _ hr)
      (fun k => by
        have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (y' k - y k)).const_add (y k))
        simpa [hp] using this)
    have hh : ContinuousAt (fun s => Φ (p (√s ^ 2))) 0 := by
      have h1 : ContinuousAt (fun r => Φ (p (r ^ 2))) (√0) := by
        rw [Real.sqrt_zero]; exact hd.continuousAt
      exact h1.comp Real.continuous_sqrt.continuousAt
    refine hh.continuousWithinAt.congr (fun s hs => ?_) ?_
    · simp only [hf, Real.sq_sqrt hs.1]
    · simp only [hf, Real.sqrt_zero]; norm_num
  -- continuity at `1`
  have hc1 : ContinuousWithinAt f (Icc 0 1) 1 := by
    have hd := (hθf (p 1) (pin 1 ⟨zero_le_one, le_refl _⟩)).2 (fun r => p (1 - r ^ 2))
      (fun k => -(2 * 0) * (y' k - y k)) 0 (by simp)
      (hnear.mono fun r hr => pin _ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (fun k => by
        have := ((((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).mul_const (y' k - y k)).const_add
          (y k))
        simpa [hp] using this)
    have hh : ContinuousAt (fun s => Φ (p (1 - √(1 - s) ^ 2))) 1 := by
      have h1 : ContinuousAt (fun r => Φ (p (1 - r ^ 2))) (√(1 - 1)) := by
        rw [sub_self, Real.sqrt_zero]; exact hd.continuousAt
      have h2 : ContinuousAt (fun s : ℝ => √(1 - s)) 1 :=
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => √(1 - s)) (x := 1) h1 h2
    refine hh.continuousWithinAt.congr (fun s hs => ?_) ?_
    · simp only [hf, Real.sq_sqrt (sub_nonneg.2 hs.2), sub_sub_cancel]
    · simp only [hf, sub_self, Real.sqrt_zero]; norm_num
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; exact hc0
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hc1
    exact (hder s ⟨h0, h1⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hcont hder
  refine ⟨θf (p c), (hθf _ (pin c (Ioo_subset_Icc_self hc))).1, ?_⟩
  have e0 : p 0 = y := by funext k; simp [hp]
  have e1 : p 1 = y' := by funext k; simp [hp]
  have : f 1 - f 0 = f' c := by rw [hfc]; ring
  simp only [hf, hf', e0, e1] at this
  exact this

/-! ## Nine coordinates -/

/-- The configuration of nine coordinates `(x₀, y₀, r₀, x₁, …, r₂)`. -/
def toV9 (y : Fin 9 → ℝ) : V9 ℝ := ⟨y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8⟩

/-- The three-disc area in nine coordinates. -/
def triΦ (y : Fin 9 → ℝ) : ℝ := T3.triArea (toV9 y)

theorem get_toV9 (y : Fin 9 → ℝ) (m : Fin 9) : (toV9 y).get m = y m := by
  fin_cases m <;> rfl

omit [DirArithModel α] in
theorem get_v9Of (X : Fin 9 → Jet α) (m : Fin 9) : (v9Of X).get m = (X m).v := by
  fin_cases m <;> rfl

theorem ent_eq_get {β : Type} (v : V9 β) (i c : Fin 3) :
    v.ent i c = v.get ⟨3 * i.val + c.val, by omega⟩ := by
  fin_cases i <;> fin_cases c <;> rfl

theorem inBox_iff (X : Fin 9 → Jet α) (y : Fin 9 → ℝ) :
    T3.InBox (v9Of X) (toV9 y) ↔ ∀ m, Encl (X m).v (y m) := by
  constructor
  · intro h m
    have := h ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩
    have e1 := get_v9Of X m
    have e2 := get_toV9 y m
    unfold V9.get at e1 e2
    rw [e1, e2] at this
    exact this
  · intro h i c
    rw [ent_eq_get, ent_eq_get, get_v9Of, get_toV9]
    exact h _

theorem sum33 (F : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ c, F i c = ∑ m : Fin 9, F ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩ := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun x => ?_
  congr 1 <;> ext <;> simp [finProdFinEquiv] <;> omega

theorem sum_ent {u w : V9 ℝ} :
    ∑ i, ∑ c, u.ent i c * w.ent i c = ∑ m : Fin 9, u.get m * w.get m := by
  rw [sum33]; rfl

theorem quad_eq (Hr : V9 (V9 ℝ)) (w : V9 ℝ) :
    T3.quad Hr w = ∑ m : Fin 9, ∑ n : Fin 9, (Hr.get m).get n * w.get m * w.get n := by
  unfold T3.quad
  simp_rw [sum33]
  rfl

theorem hasDerivAt_ent {c : ℝ → Fin 9 → ℝ} {v : Fin 9 → ℝ} {τ : ℝ}
    (h : ∀ k, HasDerivAt (fun y => c y k) (v k) τ) (i j : Fin 3) :
    HasDerivAt (fun y => (toV9 (c y)).ent i j) ((toV9 v).ent i j) τ := by
  simp only [ent_eq_get, get_toV9]
  exact h _

/-! ## Code 4: the certificate -/

/-- **The certificate gradient in nine coordinates** (`gradCert_sound`). -/
theorem tri_gradFun {X : Fin 9 → Jet α} {G : V9 (Ival α)}
    (hG : TSPCheckL2.Gap2.Tri.gradCert (v9Of X) = some G) :
    GradFun (fun k => (X k).v) (fun m => G.get m) triΦ := by
  intro x hx
  obtain ⟨g, hg, hd⟩ := T3.gradCert_sound hG ((inBox_iff X x).2 hx)
  refine ⟨fun m => g.get m, fun m => hg _ _, fun c v τ hτ hbox hdv => ?_⟩
  have := hd (cfg := fun y => toV9 (c y)) (v := toV9 v) (τ := τ) (by rw [hτ])
    (hbox.mono fun y hy => (inBox_iff X _).2 hy) (hasDerivAt_ent hdv)
  rw [sum_ent] at this
  simp only [get_toV9] at this
  exact this

/-- First and second derivatives along curves in the box of `B`, with gradient rows `G` and
Hessian rows `H` (the form of `hessCertSym_sound`). -/
def TriD2 (B : V9 (Ival α)) (G : V9 (Ival α)) (H : V9 (V9 (Ival α))) : Prop :=
  ∀ (cfg vf : ℝ → V9 ℝ) (a : V9 ℝ) (τ : ℝ),
    (∀ᶠ y in 𝓝 τ, T3.InBox B (cfg y)) →
    (∀ᶠ y in 𝓝 τ, ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y) →
    (∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ) →
    ∃ (g1 g2 : V9 ℝ) (Hr : V9 (V9 ℝ)),
      (∀ i c, Encl (G.ent i c) (g1.ent i c)) ∧ (∀ i c, Encl (G.ent i c) (g2.ent i c)) ∧
      (∀ i c i' c', Encl ((H.ent i c).ent i' c') ((Hr.ent i c).ent i' c')) ∧
      (∀ i c i' c', (Hr.ent i c).ent i' c' = (Hr.ent i' c').ent i c) ∧
      HasDerivAt (fun y => T3.triArea (cfg y)) (∑ i, ∑ c, g1.ent i c * (vf τ).ent i c) τ ∧
      HasDerivAt (fun y => deriv (fun s => T3.triArea (cfg s)) y)
        (T3.quad Hr (vf τ) + ∑ i, ∑ c, g2.ent i c * a.ent i c) τ

/-- **Code 4**: `TriD2` from `gradCert_sound` and `hessCertSym_sound`. -/
theorem triD2_cert {B : V9 (Ival α)} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (hG : TSPCheckL2.Gap2.Tri.gradCert B = some G)
    (hH : TSPCheckL2.Gap2.Tri.hessCertSym B = some H) : TriD2 B G H := by
  intro cfg vf a τ hbox hv ha
  have hx := hbox.self_of_nhds
  obtain ⟨g1, hg1, hd1⟩ := T3.gradCert_sound hG hx
  obtain ⟨g2, Hr, hg2, hHr, hS, hd2⟩ := T3.hessCertSym_sound hG hH hx
  exact ⟨g1, g2, Hr, hg1, hg2, hHr, hS, hd1 rfl hbox (fun i c => hv.self_of_nhds i c),
    hd2 rfl hbox hv ha⟩

/-- `TriD2` gives `OuterD2` in nine coordinates. -/
theorem TriD2.outerD2 {X : Fin 9 → Jet α} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (h : TriD2 (v9Of X) G H) :
    OuterD2 (fun k => (X k).v) (fun m => G.get m) (fun m n => (H.get m).get n) triΦ := by
  intro c v w τ hc hv hw
  obtain ⟨g1, g2, Hr, hg1, hg2, hHr, hS, d1, d2⟩ := h (fun y => toV9 (c y)) (fun y => toV9 (v y))
    (toV9 w) τ (hc.mono fun y hy => (inBox_iff X _).2 hy)
    (hv.mono fun y hy => hasDerivAt_ent hy) (hasDerivAt_ent hw)
  refine ⟨fun m => g1.get m, fun m => g2.get m, fun m n => (Hr.get m).get n,
    fun m => hg1 _ _, fun m => hg2 _ _, fun m n => hHr _ _ _ _, fun m n => hS _ _ _ _, ?_, ?_⟩
  · rw [sum_ent] at d1
    simp only [get_toV9] at d1
    exact d1
  · rw [sum_ent, quad_eq] at d2
    simp only [get_toV9] at d2
    refine d2.congr_deriv ?_
    ring

/-! ## The named hypotheses for the other codes -/

/-- **Named hypothesis** (`tri_area_grad_iv`): `triAreaGrad B` encloses the area on the box
(all codes), and for codes other than 5 its gradient rows are slopes of the area along each
coordinate (the form of `T3.TriSlopes`; code 5 is `T3.univG_slopes`). -/
def TriAGHyp (α : Type) [DirArith α] [DirArithModel α] : Prop :=
  (∀ B : V9 (Ival α), ∀ x, T3.InBox B x →
    Encl (TSPCheckL2.Gap2.Tri.triAreaGrad B).1 (T3.triArea x)) ∧
  ∀ B : V9 (Ival α), (TSPCheckL2.Gap2.Tri.triAreaGrad B).2.2 ≠ 5 →
    T3.TriSlopes B (TSPCheckL2.Gap2.Tri.triAreaGrad B).2.1

/-- **Named hypothesis** (`tri_hess_iv` when the certificate Hessian is missing): when `triHess`
certifies its Hessian, the gradient rows of `triVG` and the Hessian rows of `triHess` give the
derivatives of the area along curves in the box. -/
def TriHessHyp (α : Type) [DirArith α] [DirArithModel α] : Prop :=
  ∀ B : V9 (Ival α), (TSPCheckL2.Gap2.Tri.triHess B).2.2.2 = true →
    TriD2 B (triVG B).2.1 (TSPCheckL2.Gap2.Tri.triHess B).2.1

/-- Slopes along one coordinate at a time. -/
def CoordSlopes {n : Nat} (V g : Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ k, Encl (V k) (x k)) → ∀ (k : Fin n) (t : ℝ),
    (∀ j, Encl (V j) (Function.update x k (x k + t) j)) →
    ∃ θ, Encl (g k) θ ∧ Φ (Function.update x k (x k + t)) - Φ x = θ * t

/-- **Slopes along the coordinates give slopes on the box** (a path through the corners). -/
theorem CoordSlopes.boxSlopes {n : Nat} {V g : Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (h : CoordSlopes V g Φ) : BoxSlopes V g Φ := by
  intro y y' hy hy'
  set z : ℕ → Fin n → ℝ := fun j k => if k.val < j then y' k else y k with hzdef
  have hz : ∀ j k, Encl (V k) (z j k) := by
    intro j k; simp only [hzdef]; split_ifs
    · exact hy' k
    · exact hy k
  have step : ∀ k : Fin n, z (k.val + 1) = Function.update (z k.val) k (z k.val k + (y' k - y k)) := by
    intro k; funext j
    rw [Function.update_apply]
    by_cases hj : j = k
    · subst hj; simp [hzdef]
    · have hv : j.val ≠ k.val := Fin.val_ne_of_ne hj
      simp only [hzdef, hj, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  have hθ : ∀ k : Fin n, ∃ θ, Encl (g k) θ ∧
      Φ (z (k.val + 1)) - Φ (z k.val) = θ * (y' k - y k) := by
    intro k
    have hk : z k.val k = y k := by simp [hzdef]
    have := h (z k.val) (hz _) k (y' k - y k) (by rw [← step k]; exact hz _)
    rw [← step k] at this
    exact this
  choose θ hθe hθd using hθ
  refine ⟨θ, hθe, ?_⟩
  have z0 : z 0 = y := by funext k; simp [hzdef]
  have zn : z n = y' := by funext k; simp [hzdef, k.isLt]
  calc Φ y' - Φ y = Φ (z n) - Φ (z 0) := by rw [z0, zn]
    _ = ∑ j ∈ Finset.range n, (Φ (z (j + 1)) - Φ (z j)) :=
        (Finset.sum_range_sub (fun j => Φ (z j)) n).symm
    _ = ∑ k : Fin n, (Φ (z (k.val + 1)) - Φ (z k.val)) :=
        (Fin.sum_univ_eq_sum_range (fun j => Φ (z (j + 1)) - Φ (z j)) n).symm
    _ = ∑ k, θ k * (y' k - y k) := Finset.sum_congr rfl fun k _ => hθd k

theorem toV9_update (x : Fin 9 → ℝ) (m : Fin 9) (t : ℝ) :
    toV9 (Function.update x m (x m + t)) =
      T3.addE (toV9 x) ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩ t := by
  fin_cases m <;> rfl

/-- `T3.TriSlopes` in nine coordinates. -/
theorem triSlopes_coord {X : Fin 9 → Jet α} {G : V9 (Ival α)} (h : T3.TriSlopes (v9Of X) G) :
    CoordSlopes (fun k => (X k).v) (fun m => G.get m) triΦ := by
  intro x hx m t hxt
  obtain ⟨θ, h1, h2⟩ := h (toV9 x) ((inBox_iff X x).2 hx) _ _ t
    (by rw [← toV9_update]; exact (inBox_iff X _).2 hxt)
  refine ⟨θ, h1, ?_⟩
  unfold triΦ
  rw [toV9_update]
  exact h2

/-- Rows that are not valid are slopes of any function. -/
theorem CoordSlopes.of_bad {n : Nat} (V g : Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ)
    (hg : ∀ k, (g k).ok = false) : CoordSlopes V g Φ := by
  intro x _ k t _
  refine ⟨(Φ (Function.update x k (x k + t)) - Φ x) / t, fun h => by rw [hg k] at h; simp at h, ?_⟩
  by_cases ht : t = 0
  · subst ht; simp
  · field_simp

theorem triAG_boxSlopes (hAG : TriAGHyp α) (X : Fin 9 → Jet α)
    (h5 : (TSPCheckL2.Gap2.Tri.triAreaGrad (v9Of X)).2.2 ≠ 5) :
    BoxSlopes (fun k => (X k).v)
      (fun m => (TSPCheckL2.Gap2.Tri.triAreaGrad (v9Of X)).2.1.get m) triΦ :=
  CoordSlopes.boxSlopes (triSlopes_coord (hAG.2 _ h5))

/-! ## The value and the gradient of `triVG` -/

omit [DirArithModel α] in
theorem triVG_grad_of_cert {B : V9 (Ival α)} {G : V9 (Ival α)}
    (hG : TSPCheckL2.Gap2.Tri.gradCert B = some G) : (triVG B).2.1 = G := by
  cases h : TSPCheckL2.Gap2.Tri.valMV B <;> cases h' : TSPCheckL2.Gap2.Tri.valCert B <;>
    simp [triVG, hG, h, h']

theorem triVG_val (hAG : TriAGHyp α) (B : V9 (Ival α)) {x : V9 ℝ} (hx : T3.InBox B x) :
    Encl (triVG B).1 (T3.triArea x) := by
  unfold triVG
  split
  · split
    · rename_i A hA
      exact T3.valMV_sound hA hx
    · split
      · rename_i A hA
        exact T3.valCert_sound hA hx
      · exact hAG.1 B x hx
  · dsimp only
    split_ifs
    · split
      · exact hAG.1 B x hx
      · exact hAG.1 B x hx
    · exact hAG.1 B x hx

theorem triVG_boxSlopes (hAG : TriAGHyp α) (X : Fin 9 → Jet α) :
    BoxSlopes (fun k => (X k).v) (fun m => (triVG (v9Of X)).2.1.get m) triΦ := by
  rcases h : TSPCheckL2.Gap2.Tri.gradCert (v9Of X) with _ | G
  · unfold triVG
    rw [h]
    dsimp only
    by_cases h5 : ((TSPCheckL2.Gap2.Tri.triAreaGrad (v9Of X)).2.2 == 5) = true
    · simp only [h5, ↓reduceIte]
      cases hU : TSPCheckL2.Gap2.Tri.univG (v9Of X) with
      | some G => exact CoordSlopes.boxSlopes (triSlopes_coord (T3.univG_slopes hU))
      | none =>
        refine CoordSlopes.boxSlopes (CoordSlopes.of_bad _ _ _ fun m => ?_)
        show ((TSPCheckL2.Gap2.Tri.V9.ofFn fun _ _ => badIv).get m).ok = false
        fin_cases m <;> rfl
    · simp only [h5, Bool.false_eq_true, ↓reduceIte]
      exact triAG_boxSlopes hAG X (by simpa using h5)
  · rw [triVG_grad_of_cert h]
    exact (tri_gradFun h).boxSlopes

theorem triArea_nonneg (x : V9 ℝ) : 0 ≤ T3.triArea x := by
  unfold T3.triArea
  exact tri3_nonneg _ _ _ _ _ _

/-! ## The jet -/

/-- **First-order semantics of the three-disc jet.** -/
theorem triJet_sem1 (order : Nat) (hAG : TriAGHyp α) {X : Fin 9 → Jet α}
    {Fs : Fin 9 → P3 → ℝ} {lo hi : Fin 3 → ℝ} (hX : ∀ k, JSem1 (X k) (Fs k) lo hi) :
    JSem1 (triJet order X).1 (fun q => triΦ fun k => Fs k q) lo hi := by
  have hin : ∀ q ∈ cbox lo hi, T3.InBox (v9Of X) (toV9 fun k => Fs k q) := fun q hq =>
    (inBox_iff X _).2 fun k => (hX k).1 q hq
  have hval : ∀ q ∈ cbox lo hi, Encl (raise0 (triVG (v9Of X)).1) (triΦ fun k => Fs k q) :=
    fun q hq => raise0_encl (triVG_val hAG _ (hin q hq)) (triArea_nonneg _)
  unfold triJet
  dsimp only
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    refine ⟨fun q hq => ?_, JSlopes.of_bad3 _ _ _ (by unfold jCompose; simp [h1])⟩
    rw [jCompose_v]
    refine raise0_encl ?_ (triArea_nonneg _)
    split
    · split
      · rename_i A hA
        exact T3.valMV_sound hA (hin q hq)
      · exact hAG.1 _ _ (hin q hq)
    · exact hAG.1 _ _ (hin q hq)
  simp only [h1, ↓reduceIte]
  have hS := triVG_boxSlopes hAG X
  by_cases h2 : order < 2
  · simp only [h2, ↓reduceIte]
    exact jCompose_sem _ _ hX hval hS
  simp only [h2, ↓reduceIte]
  split
  · exact jCompose_sem _ _ hX hval hS
  · split
    · exact jCompose_sem _ _ hX hval hS
    · exact jCompose_sem _ _ hX hval hS

/-- **Second-order semantics of the three-disc jet.** -/
theorem triJet_derH (order : Nat) (hH : TriHessHyp α) {X : Fin 9 → Jet α}
    {Fs : Fin 9 → P3 → ℝ} {lo hi : Fin 3 → ℝ} (vX : ∀ k, JVal (X k) (Fs k) lo hi)
    (dX : ∀ k, JDerH (X k) (Fs k) lo hi) :
    JDerH (triJet order X).1 (fun q => triΦ fun k => Fs k q) lo hi := by
  unfold triJet
  dsimp only
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by omega))
  simp only [h1, ↓reduceIte]
  by_cases h2 : order < 2
  · simp only [h2, ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ h2)
  simp only [h2, ↓reduceIte]
  split
  · rename_i Hc hc
    split at hc
    · rename_i G hG
      have hD := triD2_cert hG hc
      rw [← triVG_grad_of_cert hG] at hD
      exact jCompose_derH _ _ vX dX hD.outerD2
    · simp at hc
  · split
    · rename_i hok
      exact jCompose_derH _ _ vX dX (hH _ hok).outerD2
    · exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by norm_num))

end MainCell

end

end Gap2

end TSPConstantL2
