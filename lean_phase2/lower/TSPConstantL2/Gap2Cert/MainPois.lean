/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainTri
import TSPConstantL2.Gap2Cert.PoisTabSound
import TSPConstantL2.Gap2.PoissonJ

/-!
# G12 (iv): the Poisson jets

`jOne` composes `vT 0 0 0 e₂ e₃ m₂ m₃` (the function `J` for `e₂ = e₃ = false`, the masses
`v₁₀, v₀₁, v₁₁` otherwise) with the jets of `(a₂, a₃, U)`; the rows are the table enclosures of the
partial derivatives `vT iU ia ib` (`ivJF_encl`, `ivvT_encl`) on the box of the value rows, which
are valid at nonnegative means only. The rules therefore carry a predicate `S` on the inputs
(`BoxSlopesOn`, `OuterD2On`, with `S = nonneg3`).

* `pP_deriv`, `pG_deriv`: the chain rule of first and second order (`hasDerivAt_Jexp_comp`,
  `hasDerivAt_Jexp_comp_two`, `hasDerivAt_mob_comp`, `mob_JF`).
* `jOne_sem1`, `jOne_derH`: the semantics of one `J` jet; `jpart_J_sem1`, `jpart_v_sem1`, … for
  `jpartJets` with the tables `fillTabs`.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jCompose jOne jpartJets fillTabs tightenO gOrd hOrd mIdx patOf
  cap01 Geo Tabs JPartC)
open TSPCheckL2.Gap2 (badIv MTab mTab ivJF ivvT)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Rules with a predicate on the inputs -/

/-- Slopes of `Φ` on the points of the box that satisfy `S`. -/
def BoxSlopesOn {n : Nat} (S : (Fin n → ℝ) → Prop) (V g : Fin n → Ival α)
    (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y y' : Fin n → ℝ, (∀ k, Encl (V k) (y k)) → (∀ k, Encl (V k) (y' k)) → S y → S y' →
    ∃ θ : Fin n → ℝ, (∀ k, Encl (g k) (θ k)) ∧ Φ y' - Φ y = ∑ k, θ k * (y' k - y k)

/-- **Chain rule, first order**, for inputs with values in `S`. -/
theorem jCompose_semOn (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → P3 → ℝ} {a b : Fin 3 → ℝ}
    (hX : ∀ k, JSem1 (X k) (Fs k) a b) {S : (Fin n → ℝ) → Prop}
    (hS : ∀ q ∈ cbox a b, S fun k => Fs k q) {val : Ival α} {g : Fin n → Ival α}
    {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (hval : ∀ q ∈ cbox a b, Encl val (Φ fun k => Fs k q))
    (hΦ : BoxSlopesOn S (fun k => (X k).v) g Φ) :
    JSem1 (jCompose o n X val g H) (fun q => Φ fun k => Fs k q) a b := by
  refine ⟨fun q hq => by rw [jCompose_v]; exact hval q hq, ?_⟩
  by_cases ho : o < 1
  · exact JSlopes.of_bad3 _ a b (by unfold jCompose; simp [ho])
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hΦ (fun k => Fs k q) (fun k => Fs k (upd q i v))
    (fun k => (hX k).1 q hq) (fun k => (hX k).1 _ hv) (hS q hq) (hS _ hv)
  have hφ : ∀ k, ∃ φ, Encl ((X k).g.get i) φ ∧
      Fs k (upd q i v) - Fs k q = φ * (v - crd q i) := fun k => (hX k).2 q hq i v hv
  choose φ hφe hφd using hφ
  refine ⟨∑ k, θ k * φ k, ?_, ?_⟩
  · rw [jCompose_g_ge o n X val g H ho]; exact gSum_encl X g i hθ hφe
  · show (Φ fun k => Fs k (upd q i v)) - (Φ fun k => Fs k q) = _
    rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hφd k]; ring

/-- `OuterD2` for curves with values in `S`. -/
def OuterD2On {n : Nat} (S : (Fin n → ℝ) → Prop) (V g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (c v : ℝ → Fin n → ℝ) (w : Fin n → ℝ) (τ : ℝ),
    (∀ᶠ s in 𝓝 τ, (∀ k, Encl (V k) (c s k)) ∧ S (c s)) →
    (∀ᶠ s in 𝓝 τ, ∀ k, HasDerivAt (fun r => c r k) (v s k) s) →
    (∀ k, HasDerivAt (fun r => v r k) (w k) τ) →
    ∃ (θ θ2 : Fin n → ℝ) (η : Fin n → Fin n → ℝ),
      (∀ k, Encl (g k) (θ k)) ∧ (∀ k, Encl (g k) (θ2 k)) ∧ (∀ k m, Encl (H k m) (η k m)) ∧
      (∀ k m, η k m = η m k) ∧
      HasDerivAt (fun r => Φ (c r)) (∑ k, θ k * v τ k) τ ∧
      HasDerivAt (fun r => deriv (fun s => Φ (c s)) r)
        (∑ k, θ2 k * w k + ∑ k, ∑ m, η k m * v τ k * v τ m) τ

/-- **Chain rule, second order**, for inputs with values in `S`. -/
theorem jCompose_derHOn (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → P3 → ℝ} {a b : Fin 3 → ℝ}
    (vX : ∀ k, JVal (X k) (Fs k) a b) (hX : ∀ k, JDerH (X k) (Fs k) a b)
    {S : (Fin n → ℝ) → Prop} (hS : ∀ q ∈ cbox a b, S fun k => Fs k q) {val : Ival α}
    {g : Fin n → Ival α} {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : OuterD2On S (fun k => (X k).v) g H Φ) :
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
  have hin : ∀ s ∈ Ioo (a i) (b i), (∀ k, Encl (X k).v (Fs k (upd q i s))) ∧
      S fun k => Fs k (upd q i s) := fun s hs =>
    ⟨fun k => vX k _ (upd_mem_cbox hq (Ioo_subset_Icc_self hs)),
      hS _ (upd_mem_cbox hq (Ioo_subset_Icc_self hs))⟩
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

/-- Slopes of a function differentiable along every line, with a gradient enclosed on the points
of the box in a set `S` that contains the segments between its points. -/
theorem boxSlopesOn_of_deriv {n : Nat} {S : (Fin n → ℝ) → Prop} {V g : Fin n → Ival α}
    {Φ : (Fin n → ℝ) → ℝ} (G : (Fin n → ℝ) → Fin n → ℝ)
    (hconv : ∀ y y', S y → S y' → ∀ s ∈ Icc (0 : ℝ) 1, S fun k => y k + s * (y' k - y k))
    (hd : ∀ (c : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (τ : ℝ),
      (∀ k, HasDerivAt (fun r => c r k) (v k) τ) →
      HasDerivAt (fun r => Φ (c r)) (∑ k, G (c τ) k * v k) τ)
    (he : ∀ y, (∀ k, Encl (V k) (y k)) → S y → ∀ k, Encl (g k) (G y k)) :
    BoxSlopesOn S V g Φ := by
  intro y y' hy hy' sy sy'
  set p : ℝ → Fin n → ℝ := fun s k => y k + s * (y' k - y k) with hp
  have hlin : ∀ s k, HasDerivAt (fun r => p r k) (y' k - y k) s := fun s k => by
    have := ((hasDerivAt_id s).mul_const (y' k - y k)).const_add (y k)
    rw [one_mul] at this
    exact this
  have hder : ∀ s, HasDerivAt (fun s => Φ (p s)) (∑ k, G (p s) k * (y' k - y k)) s :=
    fun s => hd p _ s (hlin s)
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope (fun s => Φ (p s))
    (fun s => ∑ k, G (p s) k * (y' k - y k)) zero_lt_one
    (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  refine ⟨G (p c), he _ (fun k => Encl.segment (hy k) (hy' k) hcI) (hconv y y' sy sy' c hcI), ?_⟩
  have e0 : p 0 = y := by funext k; simp [hp]
  have e1 : p 1 = y' := by funext k; simp [hp]
  rw [hfc, e0, e1]
  ring

theorem OuterD2On.of_outer {n : Nat} {S : (Fin n → ℝ) → Prop} {V g : Fin n → Ival α}
    {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ} (h : OuterD2 V g H Φ) :
    OuterD2On S V g H Φ := fun c v w τ hc hv hw =>
  h c v w τ (hc.mono fun _ hs => hs.1) hv hw

/-! ## The Poisson functions -/

/-- Nonnegative means. -/
def nonneg3 (y : Fin 3 → ℝ) : Prop := ∀ k, 0 ≤ y k

theorem nonneg3_segment (y y' : Fin 3 → ℝ) (hy : nonneg3 y) (hy' : nonneg3 y') (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) : nonneg3 fun k => y k + s * (y' k - y k) := fun k => by
  nlinarith [hy k, hy' k, hs.1, hs.2, mul_nonneg hs.1 (hy' k), mul_nonneg (sub_nonneg.2 hs.2) (hy k)]

section Pois

variable (e2 e3 : Bool) (m2 m3 : ℕ)

/-- The partial derivative of orders `o = (iU, ia, ib)` of `vT 0 0 0 e₂ e₃ m₂ m₃` at the means
`(y₀, y₁, y₂) = (a, b, U)`. -/
def pP (o : ℕ × ℕ × ℕ) (y : Fin 3 → ℝ) : ℝ := vT o.1 o.2.1 o.2.2 e2 e3 m2 m3 (y 0) (y 1) (y 2)

/-- The gradient (orders `gOrd`). -/
def pG (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => pP e2 e3 m2 m3 (gOrd k) y

/-- The Hessian (orders `hOrd`). -/
def pH (y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun k m => pP e2 e3 m2 m3 (hOrd k m) y

theorem pP_mob (hm2 : m2 ≤ 3) (hm3 : m3 ≤ 3) (o : ℕ × ℕ × ℕ) (y : Fin 3 → ℝ) :
    pP e2 e3 m2 m3 o y =
      mob (fun n2 n3 => JF o.1 o.2.1 o.2.2 (3 - n2) (3 - n3) (y 0) (y 1) (y 2)) (3 - m2) (3 - m3)
        e2 e3 := by
  unfold pP
  rw [mob_JF, Nat.sub_sub_self hm2, Nat.sub_sub_self hm3]

theorem pH_symm (y : Fin 3 → ℝ) (k m : Fin 3) : pH e2 e3 m2 m3 y k m = pH e2 e3 m2 m3 y m k := by
  unfold pH; fin_cases k <;> fin_cases m <;> rfl

/-- **The chain rule of first order** for `vT 0 0 0` along a curve of means. -/
theorem pP_deriv (hm2 : m2 ≤ 3) (hm3 : m3 ≤ 3) {c : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {τ : ℝ}
    (hc : ∀ k, HasDerivAt (fun r => c r k) (v k) τ) :
    HasDerivAt (fun r => pP e2 e3 m2 m3 (0, 0, 0) (c r)) (∑ k, pG e2 e3 m2 m3 (c τ) k * v k) τ := by
  have h := hasDerivAt_mob_comp
    (F := fun r n2 n3 => Jexp (3 - n2) (3 - n3) (c r 0) (c r 1) (c r 2))
    (fun n2 n3 => hasDerivAt_Jexp_comp (hc 0) (hc 1) (hc 2) _ _) (3 - m2) (3 - m3) e2 e3
  convert h using 1
  · funext r
    rw [pP_mob e2 e3 m2 m3 hm2 hm3]
    simp only [Jexp_eq_JF]
  · rw [Fin.sum_univ_three]
    simp only [pG, pP_mob e2 e3 m2 m3 hm2 hm3, gOrd, Jda_eq_JF, Jdb_eq_JF, JdU_eq_JF]
    cases e2 <;> cases e3 <;> simp only [mob] <;> ring

/-- **The chain rule of second order** for `vT 0 0 0` along a curve of means. -/
theorem pG_deriv (hm2 : m2 ≤ 3) (hm3 : m3 ≤ 3) {c v : ℝ → Fin 3 → ℝ} {w : Fin 3 → ℝ} {τ : ℝ}
    (hc : ∀ k, HasDerivAt (fun r => c r k) (v τ k) τ)
    (hv : ∀ k, HasDerivAt (fun r => v r k) (w k) τ) :
    HasDerivAt (fun r => ∑ k, pG e2 e3 m2 m3 (c r) k * v r k)
      (∑ k, pG e2 e3 m2 m3 (c τ) k * w k +
        ∑ k, ∑ m, pH e2 e3 m2 m3 (c τ) k m * v τ k * v τ m) τ := by
  have h := hasDerivAt_mob_comp
    (F := fun r n2 n3 => Jda (3 - n2) (3 - n3) (c r 0) (c r 1) (c r 2) * v r 0 +
      Jdb (3 - n2) (3 - n3) (c r 0) (c r 1) (c r 2) * v r 1 +
      JdU (3 - n2) (3 - n3) (c r 0) (c r 1) (c r 2) * v r 2)
    (fun n2 n3 => hasDerivAt_Jexp_comp_two (a1 := fun r => v r 0) (b1 := fun r => v r 1)
      (U1 := fun r => v r 2) (hc 0) (hc 1) (hc 2) (hv 0) (hv 1) (hv 2) _ _) (3 - m2) (3 - m3) e2 e3
  convert h using 1
  · funext r
    simp only [Fin.sum_univ_three, pG, pP_mob e2 e3 m2 m3 hm2 hm3, gOrd, Jda_eq_JF, Jdb_eq_JF,
      JdU_eq_JF]
    cases e2 <;> cases e3 <;> simp only [mob] <;> ring
  · simp only [Fin.sum_univ_three, pG, pH, pP_mob e2 e3 m2 m3 hm2 hm3, gOrd, hOrd, Jda_eq_JF,
      Jdb_eq_JF, JdU_eq_JF, Jaa_eq_JF, Jab_eq_JF, JaU_eq_JF, Jbb_eq_JF, JbU_eq_JF, JUU_eq_JF]
    cases e2 <;> cases e3 <;> simp only [mob] <;> ring

/-- The value lies in `[0, 1]` at nonnegative means. -/
theorem pP_unit {y : Fin 3 → ℝ} (hy : nonneg3 y) :
    0 ≤ pP e2 e3 m2 m3 (0, 0, 0) y ∧ pP e2 e3 m2 m3 (0, 0, 0) y ≤ 1 := by
  have a0 := hy 0
  have b0 := hy 1
  have u0 := hy 2
  unfold pP
  cases e2 <;> cases e3
  · show 0 ≤ JF 0 0 0 m2 m3 _ _ _ ∧ JF 0 0 0 m2 m3 _ _ _ ≤ 1
    rw [← Jexp_eq_JF]
    exact ⟨Jexp_nonneg a0 b0 u0 _ _, Jexp_le_one a0 b0 u0 _ _⟩
  · exact ⟨T01_nonneg a0 b0 u0, T01_le_one a0 b0 u0 _ _⟩
  · exact ⟨T10_nonneg a0 b0 u0, T10_le_one a0 b0 u0 _ _⟩
  · exact ⟨T11_nonneg a0 b0 u0, T11_le_one a0 b0 u0 _ _⟩

/-- **`OuterD2On` of the Poisson function** with the rows `g`, `H` enclosing the gradient and the
Hessian at nonnegative means of the box. -/
theorem pois_outerD2 (hm2 : m2 ≤ 3) (hm3 : m3 ≤ 3) {V g : Fin 3 → Ival α}
    {H : Fin 3 → Fin 3 → Ival α}
    (hg : ∀ y, (∀ k, Encl (V k) (y k)) → nonneg3 y → ∀ k, Encl (g k) (pG e2 e3 m2 m3 y k))
    (hH : ∀ y, (∀ k, Encl (V k) (y k)) → nonneg3 y → ∀ k m,
      Encl (H k m) (pH e2 e3 m2 m3 y k m)) :
    OuterD2On nonneg3 V g H (pP e2 e3 m2 m3 (0, 0, 0)) := by
  intro c v w τ hc hv hw
  obtain ⟨hb, hs⟩ := hc.self_of_nhds
  refine ⟨pG e2 e3 m2 m3 (c τ), pG e2 e3 m2 m3 (c τ), pH e2 e3 m2 m3 (c τ), hg _ hb hs,
    hg _ hb hs, hH _ hb hs, pH_symm e2 e3 m2 m3 _, pP_deriv e2 e3 m2 m3 hm2 hm3 hv.self_of_nhds,
    ?_⟩
  refine (pG_deriv e2 e3 m2 m3 hm2 hm3 hv.self_of_nhds hw).congr_of_eventuallyEq ?_
  filter_upwards [hv] with s hs
  exact (pP_deriv e2 e3 m2 m3 hm2 hm3 hs).deriv

theorem pois_boxSlopes (hm2 : m2 ≤ 3) (hm3 : m3 ≤ 3) {V g : Fin 3 → Ival α}
    (hg : ∀ y, (∀ k, Encl (V k) (y k)) → nonneg3 y → ∀ k, Encl (g k) (pG e2 e3 m2 m3 y k)) :
    BoxSlopesOn nonneg3 V g (pP e2 e3 m2 m3 (0, 0, 0)) :=
  boxSlopesOn_of_deriv (pG e2 e3 m2 m3) (fun y y' hy hy' s hs => nonneg3_segment y y' hy hy' s hs)
    (fun _ _ _ hc => pP_deriv e2 e3 m2 m3 hm2 hm3 hc) hg

end Pois

/-! ## Tightening about a centre -/

/-- The centre data of `tightenO`: a point of the box whose value the centre row encloses, within
the finite half-widths `hw` of every point of the box. -/
def CentreOK (c : Option (Ival α)) (F : P3 → ℝ) (lo hi : Fin 3 → ℝ)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Prop :=
  ∀ cv, c = some cv → ∃ m ∈ cbox lo hi, Encl cv (F m) ∧
    ∀ q ∈ cbox lo hi, ∀ i, isFin (hw.get i) = true → |crd q i - crd m i| ≤ val (hw.get i)

theorem tightenO_sem {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JSem1 o F lo hi)
    {c : Option (Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α} (hc : CentreOK c F lo hi hw) :
    JSem1 (tightenO o c hw) F lo hi := by
  unfold tightenO
  split
  · rename_i cv
    obtain ⟨m, hm, hcv, hd⟩ := hc cv rfl
    exact jTighten_sem ho hm hcv hd
  · exact ho

omit [DirArithModel α] in
theorem tightenO_g (o : Jet α) (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (tightenO o c hw).g = o.g := by
  unfold tightenO; split
  · exact jTighten_g _ _ _
  · rfl

omit [DirArithModel α] in
theorem tightenO_h (o : Jet α) (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (tightenO o c hw).h = o.h := by
  unfold tightenO; split
  · exact jTighten_h _ _ _
  · rfl

/-! ## One `J` jet -/

/-- The input jets `(a₂, a₃, U)` of `jOne`. -/
def poisY (X : Geo α) : Fin 3 → Jet α := fun k => match k with | 0 => X.a2 | 1 => X.a3 | 2 => X.U

/-- The input functions. -/
def poisF (A2 A3 Uf : P3 → ℝ) : Fin 3 → P3 → ℝ := fun k => match k with
  | 0 => A2 | 1 => A3 | 2 => Uf

omit [DirArith α] [DirArithModel α] in
theorem getD3 (a b c d : Ival α) (k : Fin 3) : #[a, b, c].getD k.val d = ![a, b, c] k := by
  fin_cases k <;> rfl

/-- The hypotheses of the `J` jet: the input jets, nonnegative means, the table rows. -/
structure PoisIn (X : Geo α) (F : ℕ × ℕ × ℕ → Ival α) (e2 e3 : Bool) (m2 m3 : ℕ)
    (A2 A3 Uf : P3 → ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  m2le : m2 ≤ 3
  m3le : m3 ≤ 3
  sem : ∀ k, JSem1 (poisY X k) (poisF A2 A3 Uf k) lo hi
  nonneg : ∀ q ∈ cbox lo hi, nonneg3 fun k => poisF A2 A3 Uf k q
  tab : ∀ o y, (∀ k, Encl (poisY X k).v (y k)) → nonneg3 y → Encl (F o) (pP e2 e3 m2 m3 o y)

/-- **First-order semantics of `jOne`.** -/
theorem jOne_sem1 (order : Nat) {X : Geo α} {F : ℕ × ℕ × ℕ → Ival α} {c : Option (Ival α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {e2 e3 : Bool} {m2 m3 : ℕ} {A2 A3 Uf : P3 → ℝ}
    {lo hi : Fin 3 → ℝ} (P : PoisIn X F e2 e3 m2 m3 A2 A3 Uf lo hi)
    (hc : CentreOK c (fun q => pP e2 e3 m2 m3 (0, 0, 0) fun k => poisF A2 A3 Uf k q) lo hi hw) :
    JSem1 (jOne order X F c hw) (fun q => pP e2 e3 m2 m3 (0, 0, 0) fun k => poisF A2 A3 Uf k q)
      lo hi := by
  have hval : ∀ q ∈ cbox lo hi, Encl (F (0, 0, 0)) (pP e2 e3 m2 m3 (0, 0, 0)
      fun k => poisF A2 A3 Uf k q) := fun q hq =>
    P.tab _ _ (fun k => (P.sem k).1 q hq) (P.nonneg q hq)
  have hg : ∀ y, (∀ k, Encl (poisY X k).v (y k)) → nonneg3 y → ∀ k,
      Encl (![F (gOrd 0), F (gOrd 1), F (gOrd 2)] k) (pG e2 e3 m2 m3 y k) := by
    intro y hy hn k
    fin_cases k <;> exact P.tab _ _ hy hn
  unfold jOne
  dsimp only
  refine cap01_sem (tightenO_sem ?_ hc) fun q hq => pP_unit e2 e3 m2 m3 (P.nonneg q hq)
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    exact ⟨fun q hq => by rw [jCompose_v]; exact hval q hq,
      JSlopes.of_bad3 _ _ _ (by unfold jCompose; simp [h1])⟩
  simp only [h1, ↓reduceIte, getD3]
  have hS := pois_boxSlopes e2 e3 m2 m3 P.m2le P.m3le hg
  split_ifs
  · exact jCompose_semOn _ _ P.sem P.nonneg hval hS
  · exact jCompose_semOn _ _ P.sem P.nonneg hval hS

omit [DirArith α] [DirArithModel α] in
theorem getD9 (a : Fin 9 → Ival α) (d : Ival α) (k m : Fin 3) :
    #[a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8].getD (3 * k.val + m.val) d =
      a ⟨3 * k.val + m.val, by omega⟩ := by
  fin_cases k <;> fin_cases m <;> rfl

/-- **Second-order semantics of `jOne`.** -/
theorem jOne_derH (order : Nat) {X : Geo α} {F : ℕ × ℕ × ℕ → Ival α} {c : Option (Ival α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {e2 e3 : Bool} {m2 m3 : ℕ} {A2 A3 Uf : P3 → ℝ}
    {lo hi : Fin 3 → ℝ} (P : PoisIn X F e2 e3 m2 m3 A2 A3 Uf lo hi)
    (dY : ∀ k, JDerH (poisY X k) (poisF A2 A3 Uf k) lo hi) :
    JDerH (jOne order X F c hw) (fun q => pP e2 e3 m2 m3 (0, 0, 0) fun k => poisF A2 A3 Uf k q)
      lo hi := by
  have wrap : ∀ o : Jet α, JDerH o (fun q => pP e2 e3 m2 m3 (0, 0, 0) fun k => poisF A2 A3 Uf k q)
      lo hi → JDerH (cap01 (tightenO o c hw))
        (fun q => pP e2 e3 m2 m3 (0, 0, 0) fun k => poisF A2 A3 Uf k q) lo hi := fun o ho =>
    derH_of_rows (derH_of_rows ho (tightenO_g o c hw) (tightenO_h o c hw)) rfl rfl
  unfold jOne
  dsimp only
  apply wrap
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ (by omega))
  by_cases h2 : order < 2
  · simp only [h1, h2, ↓reduceIte]
    exact JDerH.of_bad3 _ _ _ (jCompose_h_lt _ _ _ _ _ _ h2)
  simp only [h1, h2, ↓reduceIte, getD3]
  have hg : ∀ y, (∀ k, Encl (poisY X k).v (y k)) → nonneg3 y → ∀ k,
      Encl (![F (gOrd 0), F (gOrd 1), F (gOrd 2)] k) (pG e2 e3 m2 m3 y k) := by
    intro y hy hn k
    fin_cases k <;> exact P.tab _ _ hy hn
  have hH : ∀ y, (∀ k, Encl (poisY X k).v (y k)) → nonneg3 y → ∀ k m,
      Encl (#[F (hOrd 0 0), F (hOrd 0 1), F (hOrd 0 2), F (hOrd 1 0), F (hOrd 1 1), F (hOrd 1 2),
        F (hOrd 2 0), F (hOrd 2 1), F (hOrd 2 2)].getD (3 * k.val + m.val) badIv)
        (pH e2 e3 m2 m3 y k m) := by
    intro y hy hn k m
    fin_cases k <;> fin_cases m <;> exact P.tab _ _ hy hn
  exact jCompose_derHOn _ _ (fun k => (P.sem k).1) dY P.nonneg
    (pois_outerD2 e2 e3 m2 m3 P.m2le P.m3le hg hH)

/-! ## The tables -/

theorem fillTabs_A {X : Geo α} {y : ℝ} (hy : Encl X.a2.v y) (h0 : 0 ≤ y) :
    MSpec (fillTabs X).A y := by
  show MSpec (if X.a2.v.ok then mTab X.a2.v.lo X.a2.v.hi else MTab.bad) y
  split_ifs with hok
  · obtain ⟨-, -, l, u⟩ := hy hok
    exact mTab_spec ⟨l, u⟩ h0
  · exact mTab_bad_spec h0

theorem fillTabs_B {X : Geo α} {y : ℝ} (hy : Encl X.a3.v y) (h0 : 0 ≤ y) :
    MSpec (fillTabs X).B y := by
  show MSpec (if X.a3.v.ok then mTab X.a3.v.lo X.a3.v.hi else MTab.bad) y
  split_ifs with hok
  · obtain ⟨-, -, l, u⟩ := hy hok
    exact mTab_spec ⟨l, u⟩ h0
  · exact mTab_bad_spec h0

theorem fillTabs_U {X : Geo α} {y : ℝ} (hy : Encl X.U.v y) (h0 : 0 ≤ y) :
    MSpec (fillTabs X).U y := by
  show MSpec (if X.U.v.ok then mTab X.U.v.lo X.U.v.hi else MTab.bad) y
  split_ifs with hok
  · obtain ⟨-, -, l, u⟩ := hy hok
    exact mTab_spec ⟨l, u⟩ h0
  · exact mTab_bad_spec h0

/-- The `J` table rows of `jpartJets` are valid. -/
theorem tab_J (X : Geo α) (m2 m3 : ℕ) (o : ℕ × ℕ × ℕ) (y : Fin 3 → ℝ)
    (hy : ∀ k, Encl (poisY X k).v (y k)) (hn : nonneg3 y) :
    Encl (ivJF (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2 m2 m3)
      (pP false false m2 m3 o y) :=
  ivJF_encl (fillTabs_A (hy 0) (hn 0)) (fillTabs_B (hy 1) (hn 1)) (fillTabs_U (hy 2) (hn 2)) _ _ _
    _ _

/-- The mass table rows of `jpartJets` are valid. -/
theorem tab_v (X : Geo α) (e2 e3 : Bool) (m2 m3 : ℕ) (o : ℕ × ℕ × ℕ) (y : Fin 3 → ℝ)
    (hy : ∀ k, Encl (poisY X k).v (y k)) (hn : nonneg3 y) :
    Encl (ivvT (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2 e2 e3 m2 m3)
      (pP e2 e3 m2 m3 o y) :=
  ivvT_encl (fillTabs_A (hy 0) (hn 0)) (fillTabs_B (hy 1) (hn 1)) (fillTabs_U (hy 2) (hn 2)) _ _ _
    _ _ _ _

/-! ## `jpartJets` -/

/-- The thresholds of row `ii` of `jpartJets` for the counts `(k₂, k₃)`. -/
def nT2 (k2 : Nat) (ii : Fin 4) : Nat := 3 - k2 - (patOf ii).1
def nT3 (k3 : Nat) (ii : Fin 4) : Nat := 3 - k3 - (patOf ii).2

omit [DirArithModel α] in
theorem jpart_J (order : Nat) (X : Geo α) (k2 k3 : Nat) (C : Option (JPartC α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (ii : Fin 4) :
    (jpartJets order X (fillTabs X) k2 k3 C hw).J ii =
      jOne order X (fun o => ivJF (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2
        (nT2 k2 ii) (nT3 k3 ii)) (C.map (·.J ii)) hw := by
  fin_cases ii <;> rfl

omit [DirArithModel α] in
theorem jpart_v (order : Nat) (X : Geo α) (k2 k3 : Nat) (C : Option (JPartC α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (ii : Fin 4) (iv : Fin 3) :
    (jpartJets order X (fillTabs X) k2 k3 C hw).v ii iv =
      jOne order X (fun o => ivvT (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2
        (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii)) (C.map (·.v ii iv)) hw := by
  fin_cases ii <;> fin_cases iv <;> rfl

/-- The input facts of the Poisson jets of a cell box. -/
structure PoisBase (X : Geo α) (A2 A3 Uf : P3 → ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  sem : ∀ k, JSem1 (poisY X k) (poisF A2 A3 Uf k) lo hi
  nonneg : ∀ q ∈ cbox lo hi, nonneg3 fun k => poisF A2 A3 Uf k q

theorem PoisBase.inJ {X : Geo α} {A2 A3 Uf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (B : PoisBase X A2 A3 Uf lo hi) (m2 m3 : ℕ) (h2 : m2 ≤ 3) (h3 : m3 ≤ 3) :
    PoisIn X (fun o => ivJF (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2 m2 m3)
      false false m2 m3 A2 A3 Uf lo hi :=
  ⟨h2, h3, B.sem, B.nonneg, fun o y hy hn => tab_J X m2 m3 o y hy hn⟩

theorem PoisBase.inV {X : Geo α} {A2 A3 Uf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (B : PoisBase X A2 A3 Uf lo hi) (e2 e3 : Bool) (m2 m3 : ℕ) (h2 : m2 ≤ 3) (h3 : m3 ≤ 3) :
    PoisIn X (fun o => ivvT (fillTabs X).A (fillTabs X).B (fillTabs X).U o.1 o.2.1 o.2.2 e2 e3
      m2 m3) e2 e3 m2 m3 A2 A3 Uf lo hi :=
  ⟨h2, h3, B.sem, B.nonneg, fun o y hy hn => tab_v X e2 e3 m2 m3 o y hy hn⟩

/-- The function of the `J` jet of row `ii`. -/
def fJ (k2 k3 : Nat) (ii : Fin 4) (A2 A3 Uf : P3 → ℝ) : P3 → ℝ :=
  fun q => pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) fun k => poisF A2 A3 Uf k q

/-- The function of the mass jet `iv` of row `ii`. -/
def fV (k2 k3 : Nat) (ii : Fin 4) (iv : Fin 3) (A2 A3 Uf : P3 → ℝ) : P3 → ℝ :=
  fun q => pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) fun k => poisF A2 A3 Uf k q

/-- **The `J` parts of a count state, first order.** -/
theorem jpart_sem1 (order : Nat) {X : Geo α} {A2 A3 Uf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (B : PoisBase X A2 A3 Uf lo hi) (k2 k3 : Nat) (C : Option (JPartC α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    (hCJ : ∀ ii, CentreOK (C.map (·.J ii)) (fJ k2 k3 ii A2 A3 Uf) lo hi hw)
    (hCv : ∀ ii iv, CentreOK (C.map (·.v ii iv)) (fV k2 k3 ii iv A2 A3 Uf) lo hi hw) :
    (∀ ii, JSem1 ((jpartJets order X (fillTabs X) k2 k3 C hw).J ii) (fJ k2 k3 ii A2 A3 Uf) lo hi) ∧
    ∀ ii iv, JSem1 ((jpartJets order X (fillTabs X) k2 k3 C hw).v ii iv)
      (fV k2 k3 ii iv A2 A3 Uf) lo hi := by
  refine ⟨fun ii => ?_, fun ii iv => ?_⟩
  · rw [jpart_J]
    exact jOne_sem1 order (B.inJ _ _ (by unfold nT2; omega) (by unfold nT3; omega)) (hCJ ii)
  · rw [jpart_v]
    exact jOne_sem1 order (B.inV _ _ _ _ (by unfold nT2; omega) (by unfold nT3; omega)) (hCv ii iv)

/-- **The `J` parts of a count state, second order.** -/
theorem jpart_derH (order : Nat) {X : Geo α} {A2 A3 Uf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (B : PoisBase X A2 A3 Uf lo hi) (dY : ∀ k, JDerH (poisY X k) (poisF A2 A3 Uf k) lo hi)
    (k2 k3 : Nat) (C : Option (JPartC α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (∀ ii, JDerH ((jpartJets order X (fillTabs X) k2 k3 C hw).J ii) (fJ k2 k3 ii A2 A3 Uf) lo hi) ∧
    ∀ ii iv, JDerH ((jpartJets order X (fillTabs X) k2 k3 C hw).v ii iv)
      (fV k2 k3 ii iv A2 A3 Uf) lo hi := by
  refine ⟨fun ii => ?_, fun ii iv => ?_⟩
  · rw [jpart_J]
    exact jOne_derH order (B.inJ _ _ (by unfold nT2; omega) (by unfold nT3; omega)) dY
  · rw [jpart_v]
    exact jOne_derH order (B.inV _ _ _ _ (by unfold nT2; omega) (by unfold nT3; omega)) dY

end MainCell

end

end Gap2

end TSPConstantL2
