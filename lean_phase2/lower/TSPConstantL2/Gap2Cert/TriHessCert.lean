/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriHessEncl
import TSPConstantL2.Gap2Cert.TriHessSym

/-!
# G12 (iii): soundness of the certificate Hessian of the three-disc area

**`hessCert_sound`**: for a code-4 box with `gradCert0 B0 = some G` and `hessCert B0 = some H`, every
configuration `x` of the box has a gradient `g` enclosed by `G` and a matrix `Hr` enclosed entrywise by
`H` such that along every curve through `x` that stays in the box, with velocity field `vf`
differentiable at `τ` with derivative `a`, the derivative of `y ↦ (d/dy) area` at `τ` is
`Σ Hr v v + Σ g a` (`v = vf τ`); `Hr` is symmetric.

**`hessCertSym0_sound`**: the same for `hessCertSym0 B0 = some H`, the meet of the certificate Hessian
with its transpose.

**`gradCert_sound`**, **`hessCertSym_sound`**: the same for `gradCert`, `hessCertSym`, which take the
certificates of the whole box or the hulls over overlapping pieces (`certSplit`).
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 rotQ crPair ArrData arrCert arrCertQ gradCertQ gradCert0 gradCert hessCert
  hessCertQ unrot1 unrotQ unrotH1 unrotHQ symEnt hessCertSym0 hessCertSym setE widest halves hullI hullGH certLeaf certSplit
  splitDepth core codeArcs midOf)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The direction of a breakpoint is off the cut -/

theorem slit_of_cert {B0 : V9 (Ival α)} {D : ArrData α} (hD : arrCert B0 = some D) {x : V9 ℝ}
    (hx : InBox B0 x) {c : Fin 6} (hcm : c ∈ D.brk) :
    (⟨(crossOf (rotRQ D.q x) c).1 - val D.zx, (crossOf (rotRQ D.q x) c).2 - val D.zy⟩ : ℂ) ∈
      Complex.slitPlane := by
  set z : Pt := (val D.zx, val D.zy) with hz
  have h := (arrCert_facts hD hx).2 c hcm
  have hs : (⟨(crossOf (rotRQ D.q x) c).1 - z.1, (crossOf (rotRQ D.q x) c).2 - z.2⟩ : ℂ) ∈
      Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨h.2.ne, fun h0' => ?_⟩
    have hs2 : sgnOf c ^ 2 = 1 := by
      rcases sgnOf_cases c with e | e <;> rw [e] <;> norm_num
    have hon := (crossPt_on_circles ((arrCert_facts hD hx).1 _ _ (crPair_lt c)) hs2).1
    have hin := (arrCert_sound hD hx).2.1 (crPair c).1
    have e1 : (crossOf (rotRQ D.q x) c).1 = z.1 := by
      have := congrArg Complex.re h0'; simp at this; linarith
    have e2 : (crossOf (rotRQ D.q x) c).2 = z.2 := by
      have := congrArg Complex.im h0'; simp at this; linarith
    unfold crossOf at e1 e2
    rw [e1, e2] at hon
    have : (z.1 - (csOf (rotRQ D.q x) (crPair c).1).1) ^ 2 +
        (z.2 - (csOf (rotRQ D.q x) (crPair c).1).2) ^ 2 =
        (rotRQ D.q x).rr (crPair c).1 ^ 2 := by
      rw [← hon]
    simp only at hin
    linarith
  exact hs

/-! ## Turning the Hessian back -/

/-- One inverse quarter turn of a real Hessian (mirrors `unrotH1`). -/
def unrotH1R (H : V9 (V9 ℝ)) : V9 (V9 ℝ) :=
  let H' := H.map unrotR1
  let ng (v : V9 ℝ) : V9 ℝ := v.map fun t => -t
  ⟨H'.y0, ng H'.x0, H'.r0, H'.y1, ng H'.x1, H'.r1, H'.y2, ng H'.x2, H'.r2⟩

/-- `q` inverse quarter turns of a real Hessian. -/
def unrotHQR : ℕ → V9 (V9 ℝ) → V9 (V9 ℝ)
  | 0, H => H
  | q + 1, H => unrotHQR q (unrotH1R H)

/-- The quadratic form of a Hessian. -/
def quad (H : V9 (V9 ℝ)) (v : V9 ℝ) : ℝ :=
  ∑ i, ∑ c, ∑ i', ∑ c', (H.ent i c).ent i' c' * v.ent i c * v.ent i' c'

theorem ent_map {β γ : Type} (f : β → γ) (v : V9 β) (i c : Fin 3) :
    (v.map f).ent i c = f (v.ent i c) := by
  fin_cases i <;> fin_cases c <;> rfl

/-- The products of the rows with a vector. -/
def rowdot (H : V9 (V9 ℝ)) (w : V9 ℝ) : V9 ℝ :=
  V9.ofFn fun i c => ∑ i', ∑ c', (H.ent i c).ent i' c' * w.ent i' c'

theorem quad_eq (H : V9 (V9 ℝ)) (w : V9 ℝ) :
    quad H w = ∑ i, ∑ c, (rowdot H w).ent i c * w.ent i c := by
  unfold quad rowdot
  simp only [ent_ofFn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun c' _ => by ring

theorem unrotR1_ent0 (g : V9 ℝ) (i : Fin 3) : (unrotR1 g).ent i 0 = g.ent i 1 := by
  fin_cases i <;> rfl
theorem unrotR1_ent1 (g : V9 ℝ) (i : Fin 3) : (unrotR1 g).ent i 1 = -g.ent i 0 := by
  fin_cases i <;> rfl
theorem unrotR1_ent2 (g : V9 ℝ) (i : Fin 3) : (unrotR1 g).ent i 2 = g.ent i 2 := by
  fin_cases i <;> rfl
theorem unrotH1R_ent0 (H : V9 (V9 ℝ)) (i : Fin 3) :
    (unrotH1R H).ent i 0 = unrotR1 (H.ent i 1) := by
  fin_cases i <;> rfl
theorem unrotH1R_ent1 (H : V9 (V9 ℝ)) (i : Fin 3) :
    (unrotH1R H).ent i 1 = (unrotR1 (H.ent i 0)).map fun t => -t := by
  fin_cases i <;> rfl
theorem unrotH1R_ent2 (H : V9 (V9 ℝ)) (i : Fin 3) :
    (unrotH1R H).ent i 2 = unrotR1 (H.ent i 2) := by
  fin_cases i <;> rfl

theorem quad_rotR1 (H : V9 (V9 ℝ)) (v : V9 ℝ) : quad H (rotR1 v) = quad (unrotH1R H) v := by
  rw [quad_eq, quad_eq, dot_rotR1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_three, unrotR1_ent0, unrotR1_ent1, unrotR1_ent2, rowdot, ent_ofFn,
    unrotH1R_ent0, unrotH1R_ent1, unrotH1R_ent2]
  simp only [ent_rotR1_0, ent_rotR1_1, ent_rotR1_2, ent_map, unrotR1_ent0, unrotR1_ent1,
    unrotR1_ent2]
  ring

theorem quad_rotRQ (v : V9 ℝ) : ∀ (q : ℕ) (H : V9 (V9 ℝ)),
    quad H (rotRQ q v) = quad (unrotHQR q H) v
  | 0, H => rfl
  | q + 1, H => by
    show quad H (rotR1 (rotRQ q v)) = _
    rw [quad_rotR1, quad_rotRQ v q]
    rfl

theorem encl_unrotH1 {H : V9 (V9 (Ival α))} {h : V9 (V9 ℝ)}
    (hH : ∀ i c i' c', Encl ((H.ent i c).ent i' c') ((h.ent i c).ent i' c')) :
    ∀ i c i' c', Encl (((unrotH1 H).ent i c).ent i' c') (((unrotH1R h).ent i c).ent i' c') := by
  have r : ∀ i c, ∀ i' c', Encl ((unrot1 (H.ent i c)).ent i' c') ((unrotR1 (h.ent i c)).ent i' c') :=
    fun i c => encl_unrot1 (hH i c)
  have rn : ∀ i c, ∀ i' c', Encl (((unrot1 (H.ent i c)).map Ival.neg).ent i' c')
      (((unrotR1 (h.ent i c)).map fun t => -t).ent i' c') := by
    intro i c i' c'; rw [ent_map, ent_map]; exact (r i c i' c').neg
  intro i c
  fin_cases i <;> fin_cases c
  · exact r 0 1
  · exact rn 0 0
  · exact r 0 2
  · exact r 1 1
  · exact rn 1 0
  · exact r 1 2
  · exact r 2 1
  · exact rn 2 0
  · exact r 2 2

theorem encl_unrotHQ : ∀ (q : ℕ) {H : V9 (V9 (Ival α))} {h : V9 (V9 ℝ)},
    (∀ i c i' c', Encl ((H.ent i c).ent i' c') ((h.ent i c).ent i' c')) →
    ∀ i c i' c', Encl (((unrotHQ q H).ent i c).ent i' c') (((unrotHQR q h).ent i c).ent i' c')
  | 0, _, _, hH => hH
  | q + 1, _, _, hH => encl_unrotHQ q (encl_unrotH1 hH)

/-- A symmetric matrix stays symmetric under an inverse quarter turn. -/
theorem unrotH1R_symm {H : V9 (V9 ℝ)} (hH : ∀ i c i' c', (H.ent i c).ent i' c' = (H.ent i' c').ent i c)
    (i c i' c' : Fin 3) :
    ((unrotH1R H).ent i c).ent i' c' = ((unrotH1R H).ent i' c').ent i c := by
  fin_cases c <;> fin_cases c' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unrotH1R_ent0, unrotH1R_ent1,
      unrotH1R_ent2, ent_map, unrotR1_ent0, unrotR1_ent1, unrotR1_ent2, neg_neg] <;>
    rw [hH]

theorem unrotHQR_symm : ∀ (q : ℕ) {H : V9 (V9 ℝ)},
    (∀ i c i' c', (H.ent i c).ent i' c' = (H.ent i' c').ent i c) →
    ∀ i c i' c', ((unrotHQR q H).ent i c).ent i' c' = ((unrotHQR q H).ent i' c').ent i c
  | 0, _, hH => hH
  | q + 1, _, hH => unrotHQR_symm q (unrotH1R_symm hH)

/-! ## Soundness of the certificate Hessian -/

/-- **Soundness of the certificate Hessian.** For a configuration `x` of the box there are `g`, enclosed
by the certificate gradient, and `Hr`, enclosed entrywise by `hessCert`, such that along every curve
`cfg` through `x` that stays in the box near `τ`, with velocities `vf y` near `τ` and `vf`
differentiable at `τ` with derivative `a`, the derivative at `τ` of `y ↦ (d/dy) area (cfg y)` is
`quad Hr (vf τ) + Σ g · a`; `Hr` is symmetric. -/
theorem hessCert_sound {B0 : V9 (Ival α)} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (hG : gradCert0 B0 = some G) (hH : hessCert B0 = some H) {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ (g : V9 ℝ) (Hr : V9 (V9 ℝ)),
      (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
      (∀ i c i' c', Encl ((H.ent i c).ent i' c') ((Hr.ent i c).ent i' c')) ∧
      (∀ i c i' c', (Hr.ent i c).ent i' c' = (Hr.ent i' c').ent i c) ∧
      ∀ {cfg vf : ℝ → V9 ℝ} {a : V9 ℝ} {τ : ℝ}, cfg τ = x →
        (∀ᶠ y in 𝓝 τ, InBox B0 (cfg y)) →
        (∀ᶠ y in 𝓝 τ, ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y) →
        (∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ) →
        HasDerivAt (fun y => deriv (fun s => triArea (cfg s)) y)
          (quad Hr (vf τ) + ∑ i, ∑ c, g.ent i c * a.ent i c) τ := by
  unfold hessCert at hH
  split at hH
  · simp at hH
  rename_i D hD
  split at hH
  · simp at hH
  rename_i G' hG'
  obtain ⟨H', hH', hHH⟩ := Option.map_eq_some_iff.mp hH
  subst hHH
  have hGG : G = unrotQ D.q G' := by
    unfold gradCert0 at hG
    rw [hD] at hG
    simp only [hG', Option.map_some, Option.some.injEq] at hG
    exact hG.symm
  subst hGG
  obtain ⟨q, hq⟩ := arrCert_eq hD
  have hDq := arrCertQ_q hq
  obtain ⟨hcrB, -, -⟩ := arrCertQ_facts hq
  rw [← hDq] at hcrB
  have hX : InBox (rotQ D.q B0) (rotRQ D.q x) := inBox_rotQ hx D.q
  have hgT := gradCertQ_encl_gT hD hG' hx
  refine ⟨unrotRQ D.q (V9.ofFn fun i c => gT (rotRQ D.q x) (val D.zx) (val D.zy) D i c),
    unrotHQR D.q (V9.ofFn fun i c => V9.ofFn fun i' c' =>
      hR (rotRQ D.q x) (val D.zx) (val D.zy) D i c i' c'), ?_, ?_, ?_, ?_⟩
  · exact encl_unrotQ D.q (fun i c => by rw [ent_ofFn]; exact hgT i c)
  · exact encl_unrotHQ D.q (fun i c i' c' => by
      rw [ent_ofFn, ent_ofFn]; exact hessCertQ_encl hH' hX hcrB hgT i c i' c')
  · obtain ⟨hI, -, hcr, hpair⟩ := cert_pt hD hG' hx
    exact unrotHQR_symm D.q fun i c i' c' => by
      simp only [ent_ofFn]; exact hR_symm hI hcr hpair i c i' c'
  · intro cfg vf a τ hτ hbox hvel hacc
    have hfacts := hbox.mono fun y hy => cert_pt hD hG' hy
    have hderiv : ∀ᶠ y in 𝓝 τ, deriv (fun s => triArea (cfg s)) y =
        ∑ i, ∑ c, gT (rotRQ D.q (cfg y)) (val D.zx) (val D.zy) D i c * (rotRQ D.q (vf y)).ent i c := by
      filter_upwards [hbox.eventually_nhds, hvel, hbox] with y hy1 hy2 hy3
      obtain ⟨hI, hz, hcr, hpair⟩ := cert_pt hD hG' hy3
      rw [(hasDerivAt_tri3_of_cert hD hy1 hy2).deriv]
      exact deriv_sum_eqT hI hz hcr hpair
    have hvτ := hvel.self_of_nhds
    have hcurve : CurveOK (fun y => rotRQ D.q (cfg y)) (rotRQ D.q (vf τ)) τ (val D.zx) (val D.zy) D :=
      { hd := hasDerivAt_rotRQ hvτ D.q
        hz := hfacts.mono fun y hy => hy.2.1
        hcr := hfacts.mono fun y hy => hy.2.2.1
        hpair := (cert_pt hD hG' hx).2.2.2
        hs := fun m hm => by rw [hτ]; exact slit_of_cert hD hx (getD_mem hm) }
    have hRa := hasDerivAt_rotRQ hacc D.q
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ)
      fun c _ => (hasDerivAt_gT hcurve i c).mul (hRa i c)
    refine (hsum.congr_of_eventuallyEq hderiv).congr_deriv ?_
    rw [hτ]
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [← quad_rotRQ]
      unfold quad
      simp only [ent_ofFn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun c' _ => by ring
    · rw [← dot_rotRQ]
      simp only [ent_ofFn]

/-! ## The meet with the transpose -/

theorem symEnt_encl {a b : Ival α} {x : ℝ} (ha : Encl a x) (hb : Encl b x) : Encl (symEnt a b) x := by
  unfold symEnt
  split_ifs
  · exact Encl.meet ha hb
  · exact ha
  · exact hb

/-- **Soundness of the symmetric certificate Hessian** (the form of `hessCert_sound`). -/
theorem hessCertSym0_sound {B0 : V9 (Ival α)} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (hG : gradCert0 B0 = some G) (hH : hessCertSym0 B0 = some H) {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ (g : V9 ℝ) (Hr : V9 (V9 ℝ)),
      (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
      (∀ i c i' c', Encl ((H.ent i c).ent i' c') ((Hr.ent i c).ent i' c')) ∧
      (∀ i c i' c', (Hr.ent i c).ent i' c' = (Hr.ent i' c').ent i c) ∧
      ∀ {cfg vf : ℝ → V9 ℝ} {a : V9 ℝ} {τ : ℝ}, cfg τ = x →
        (∀ᶠ y in 𝓝 τ, InBox B0 (cfg y)) →
        (∀ᶠ y in 𝓝 τ, ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y) →
        (∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ) →
        HasDerivAt (fun y => deriv (fun s => triArea (cfg s)) y)
          (quad Hr (vf τ) + ∑ i, ∑ c, g.ent i c * a.ent i c) τ := by
  unfold hessCertSym0 at hH
  obtain ⟨H0, hH0, rfl⟩ := Option.map_eq_some_iff.mp hH
  obtain ⟨g, Hr, hg, hE, hS, hD⟩ := hessCert_sound hG hH0 hx
  refine ⟨g, Hr, hg, fun i c i' c' => ?_, hS, hD⟩
  rw [ent_ofFn, ent_ofFn]
  exact symEnt_encl (hE i c i' c') (by rw [hS]; exact hE i' c' i c)

/-! ## Certificates on pieces of the box -/

theorem ent_setE (B : V9 (Ival α)) (i c : Fin 3) (I : Ival α) (i' c' : Fin 3) :
    (setE B i c I).ent i' c' = if i' = i ∧ c' = c then I else B.ent i' c' := by
  unfold setE; rw [ent_ofFn]

theorem hullI_left {a b : Ival α} {y : ℝ} (ha : Encl a y) : Encl (hullI a b) y := by
  unfold hullI
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hao, -⟩, hl⟩, -⟩ := hok
  obtain ⟨-, -, l1, h1⟩ := ha hao
  constructor
  · split_ifs with c1
    · exact l1
    · rcases hl with c | c
      · exact absurd c c1
      · exact (leFin_sound c).2.2.trans l1
  · split_ifs with c1
    · exact h1.trans (leFin_sound c1).2.2
    · exact h1

theorem hullI_right {a b : Ival α} {y : ℝ} (hb : Encl b y) : Encl (hullI a b) y := by
  unfold hullI
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨-, hbo⟩, -⟩, hh⟩ := hok
  obtain ⟨-, -, l1, h1⟩ := hb hbo
  constructor
  · split_ifs with c1
    · exact (leFin_sound c1).2.2.trans l1
    · exact l1
  · split_ifs with c1
    · exact h1
    · rcases hh with c | c
      · exact absurd c c1
      · exact h1.trans (leFin_sound c).2.2

/-- `R` encloses everything `r` encloses (gradient and Hessian entries). -/
def Covers (R r : V9 (Ival α) × V9 (V9 (Ival α))) : Prop :=
  (∀ i c y, Encl (r.1.ent i c) y → Encl (R.1.ent i c) y) ∧
    ∀ i c i' c' y, Encl ((r.2.ent i c).ent i' c') y → Encl ((R.2.ent i c).ent i' c') y

theorem Covers.refl (R : V9 (Ival α) × V9 (V9 (Ival α))) : Covers R R :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem Covers.trans {R r s : V9 (Ival α) × V9 (V9 (Ival α))} (h1 : Covers R r) (h2 : Covers r s) :
    Covers R s :=
  ⟨fun i c y h => h1.1 i c y (h2.1 i c y h), fun i c i' c' y h => h1.2 i c i' c' y (h2.2 i c i' c' y h)⟩

theorem covers_hull_left (P Q : V9 (Ival α) × V9 (V9 (Ival α))) : Covers (hullGH P Q) P :=
  ⟨fun i c y h => by unfold hullGH; rw [ent_ofFn]; exact hullI_left h,
    fun i c i' c' y h => by unfold hullGH; rw [ent_ofFn, ent_ofFn]; exact hullI_left h⟩

theorem covers_hull_right (P Q : V9 (Ival α) × V9 (V9 (Ival α))) : Covers (hullGH P Q) Q :=
  ⟨fun i c y h => by unfold hullGH; rw [ent_ofFn]; exact hullI_right h,
    fun i c i' c' y h => by unfold hullGH; rw [ent_ofFn, ent_ofFn]; exact hullI_right h⟩

/-- Curves through `x` that stay in `B` stay in `S`. -/
def Follows (B S : V9 (Ival α)) (x : V9 ℝ) : Prop :=
  ∀ (cfg : ℝ → V9 ℝ) (τ : ℝ), cfg τ = x → (∀ i c, ContinuousAt (fun y => (cfg y).ent i c) τ) →
    (∀ᶠ y in 𝓝 τ, InBox B (cfg y)) → ∀ᶠ y in 𝓝 τ, InBox S (cfg y)

theorem Follows.refl (B : V9 (Ival α)) (x : V9 ℝ) : Follows B B x := fun _ _ _ _ h => h

theorem Follows.trans {B S T : V9 (Ival α)} {x : V9 ℝ} (h1 : Follows B S x) (h2 : Follows S T x) :
    Follows B T x := fun cfg τ hτ hc hb => h2 cfg τ hτ hc (h1 cfg τ hτ hc hb)

/-- A point of the box `B` lies in one of the two halves, and curves through it follow that half. -/
theorem halves_pick {B B1 B2 : V9 (Ival α)} {k : Fin 3 × Fin 3} (h : halves B k = some (B1, B2))
    {x : V9 ℝ} (hx : InBox B x) :
    (InBox B1 x ∧ Follows B B1 x) ∨ (InBox B2 x ∧ Follows B B2 x) := by
  unfold halves at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hIo, hlt⟩ := hc
  obtain ⟨-, -, hq⟩ := ltC_sound hlt
  set I := B.ent k.1 k.2
  set q1 := addUp (midOf I) (mulUp (subUp I.hi I.lo) (ofDyadicUp 1 6))
  set q2 := subDn (midOf I) (mulUp (subUp I.hi I.lo) (ofDyadicUp 1 6))
  have in1 : ∀ z : V9 ℝ, InBox B z → z.ent k.1 k.2 ≤ val q1 →
      InBox (setE B k.1 k.2 (Ival.mkChk I.lo q1 true)) z := by
    intro z hz hk i' c'
    rw [ent_setE]
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := he
      exact Encl.mkChk fun _ _ _ => ⟨(hz k.1 k.2 hIo).2.2.1, hk⟩
    · exact hz i' c'
  have in2 : ∀ z : V9 ℝ, InBox B z → val q2 ≤ z.ent k.1 k.2 →
      InBox (setE B k.1 k.2 (Ival.mkChk q2 I.hi true)) z := by
    intro z hz hk i' c'
    rw [ent_setE]
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := he
      exact Encl.mkChk fun _ _ _ => ⟨hk, (hz k.1 k.2 hIo).2.2.2⟩
    · exact hz i' c'
  rcases lt_or_ge (x.ent k.1 k.2) (val q1) with h1 | h1
  · refine Or.inl ⟨in1 x hx h1.le, fun cfg τ hτ hc hb => ?_⟩
    have hev : ∀ᶠ y in 𝓝 τ, (cfg y).ent k.1 k.2 < val q1 :=
      (hc k.1 k.2).eventually (gt_mem_nhds (by show (cfg τ).ent k.1 k.2 < _; rw [hτ]; exact h1))
    filter_upwards [hb, hev] with y hy1 hy2
    exact in1 _ hy1 hy2.le
  · have h2 : val q2 < x.ent k.1 k.2 := hq.trans_le h1
    refine Or.inr ⟨in2 x hx h2.le, fun cfg τ hτ hc hb => ?_⟩
    have hev : ∀ᶠ y in 𝓝 τ, val q2 < (cfg y).ent k.1 k.2 :=
      (hc k.1 k.2).eventually (lt_mem_nhds (by show _ < (cfg τ).ent k.1 k.2; rw [hτ]; exact h2))
    filter_upwards [hb, hev] with y hy1 hy2
    exact in2 _ hy1 hy2.le

/-- A certificate of a piece `S` containing `x`, covered by `R`, with curves through `x` following
`S`. -/
def LeafOf (B : V9 (Ival α)) (R : V9 (Ival α) × V9 (V9 (Ival α))) (x : V9 ℝ) : Prop :=
  ∃ S r, certLeaf S = some r ∧ InBox S x ∧ Covers R r ∧ Follows B S x

theorem LeafOf.lift {B S : V9 (Ival α)} {R r : V9 (Ival α) × V9 (V9 (Ival α))} {x : V9 ℝ}
    (h : LeafOf S r x) (hc : Covers R r) (hf : Follows B S x) : LeafOf B R x := by
  obtain ⟨T, t, h1, h2, h3, h4⟩ := h
  exact ⟨T, t, h1, h2, hc.trans h3, hf.trans h4⟩

theorem certSplit_leaf : ∀ (d : Nat) {B : V9 (Ival α)} {R : V9 (Ival α) × V9 (V9 (Ival α))},
    certSplit d B = some R → ∀ {x : V9 ℝ}, InBox B x → LeafOf B R x
  | 0, B, R, h, x, _ => by simp [certSplit] at h
  | d + 1, B, R, h, x, hx => by
    have tr : ∀ {S : V9 (Ival α)} {r}, (match certLeaf S with
        | some r => some r
        | none => certSplit d S) = some r → InBox S x → LeafOf S r x := by
      intro S r hr hxS
      split at hr
      · rename_i r' hl
        obtain rfl := Option.some.inj hr
        exact ⟨S, r', hl, hxS, Covers.refl _, Follows.refl _ _⟩
      · exact certSplit_leaf d hr hxS
    unfold certSplit at h
    split at h
    · simp at h
    rename_i B1 B2 hhalf
    dsimp only at h
    split at h
    · simp at h
    rename_i r1 h1
    obtain ⟨r2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases halves_pick hhalf hx with ⟨hx1, hf1⟩ | ⟨hx2, hf2⟩
    · exact (tr h1 hx1).lift (covers_hull_left r1 r2) hf1
    · exact (tr h2 hx2).lift (covers_hull_right r1 r2) hf2

theorem certLeaf_spec {S : V9 (Ival α)} {r : V9 (Ival α) × V9 (V9 (Ival α))}
    (h : certLeaf S = some r) :
    ∃ G H, gradCert0 S = some G ∧ hessCertSym0 S = some H ∧ r = (G, H) := by
  unfold certLeaf at h
  split at h
  · rename_i G H hG hH
    exact ⟨G, H, hG, hH, (Option.some.inj h).symm⟩
  · simp at h

/-- **Soundness of the certificate gradient** (`gradCert`: the certificate of the box, else the hull
over pieces). -/
theorem gradCert_sound {B0 : V9 (Ival α)} {G : V9 (Ival α)} (hG : gradCert B0 = some G)
    {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ g : V9 ℝ, (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
      ∀ {cfg : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ}, cfg τ = x → (∀ᶠ y in 𝓝 τ, InBox B0 (cfg y)) →
        (∀ i c, HasDerivAt (fun y => (cfg y).ent i c) (v.ent i c) τ) →
        HasDerivAt (fun y => triArea (cfg y)) (∑ i, ∑ c, g.ent i c * v.ent i c) τ := by
  unfold gradCert at hG
  split at hG
  · rename_i G0 h0
    obtain rfl := Option.some.inj hG
    exact gradCert0_sound h0 hx
  split_ifs at hG
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨S, r, hl, hxS, hcov, hf⟩ := certSplit_leaf _ hR hx
  obtain ⟨G', H', hG', -, rfl⟩ := certLeaf_spec hl
  obtain ⟨g, hg, hd⟩ := gradCert0_sound hG' hxS
  refine ⟨g, fun i c => hcov.1 i c _ (hg i c), fun {cfg v τ} hτ hb hv => ?_⟩
  exact hd hτ (hf cfg τ hτ (fun i c => (hv i c).continuousAt) hb) hv

/-- **Soundness of the symmetric certificate Hessian** (`hessCertSym`: the certificate of the box, else
the hull over pieces), in the form of `hessCert_sound`. -/
theorem hessCertSym_sound {B0 : V9 (Ival α)} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (hG : gradCert B0 = some G) (hH : hessCertSym B0 = some H) {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ (g : V9 ℝ) (Hr : V9 (V9 ℝ)),
      (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
      (∀ i c i' c', Encl ((H.ent i c).ent i' c') ((Hr.ent i c).ent i' c')) ∧
      (∀ i c i' c', (Hr.ent i c).ent i' c' = (Hr.ent i' c').ent i c) ∧
      ∀ {cfg vf : ℝ → V9 ℝ} {a : V9 ℝ} {τ : ℝ}, cfg τ = x →
        (∀ᶠ y in 𝓝 τ, InBox B0 (cfg y)) →
        (∀ᶠ y in 𝓝 τ, ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y) →
        (∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ) →
        HasDerivAt (fun y => deriv (fun s => triArea (cfg s)) y)
          (quad Hr (vf τ) + ∑ i, ∑ c, g.ent i c * a.ent i c) τ := by
  unfold gradCert at hG
  unfold hessCertSym at hH
  split at hG
  · rename_i G0 h0
    obtain rfl := Option.some.inj hG
    rw [h0] at hH
    exact hessCertSym0_sound h0 hH hx
  rename_i h0
  rw [h0] at hH
  dsimp only at hH
  split_ifs at hG hH
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hG
  rw [hR] at hH
  obtain rfl := Option.some.inj hH
  obtain ⟨S, r, hl, hxS, hcov, hf⟩ := certSplit_leaf _ hR hx
  obtain ⟨G', H', hG', hH', rfl⟩ := certLeaf_spec hl
  obtain ⟨g, Hr, hg, hE, hS, hd⟩ := hessCertSym0_sound hG' hH' hxS
  refine ⟨g, Hr, fun i c => hcov.1 i c _ (hg i c), fun i c i' c' => hcov.2 i c i' c' _ (hE i c i' c'),
    hS, fun {cfg vf a τ} hτ hb hvel hacc => ?_⟩
  exact hd hτ (hf cfg τ hτ (fun i c => (hvel.self_of_nhds i c).continuousAt) hb) hvel hacc

end T3

end Gap2

end

end TSPConstantL2
