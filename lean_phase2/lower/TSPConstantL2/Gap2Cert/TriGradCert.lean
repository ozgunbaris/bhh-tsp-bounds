/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriDerivCert

/-!
# G12 (iii): soundness of the gradient from the arrangement certificate

* `orEncl_of`: the oriented pair data `wOf`, `uOf`, `aOf`, `hOf`, `delOf` enclose `cⱼ - cᵢ`, the unit
  vector, `aᵢⱼ`, the half chord and the half-angle `arccos γᵢⱼ`;
* `vert_rel`, `vert_polar`: a crossing point seen from either of its two discs is
  `cᵢ + aᵢⱼ u + σ h u⊥ = cᵢ + rᵢ (cos, sin)(arg(cⱼ - cᵢ) + σ δᵢⱼ)`;
* `radOf_vert`: from a point strictly inside a disc, the exit point in the direction of a point of the
  circle is that point;
* `lift_sound`: the window test of `liftK` fixes the multiple of `2π`.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 ltC PairB PairG Pairs pairB pairG allPairB allPairG relCross
  halfPiIv twoPiIv badI rotQ crPair crSign ArrData crossX dirT arrCertQ arrCert pt wOf uOf aOf hOf
  delOf liftShift liftOk liftK coefI vPartner vSign argW vAngle pairIs vShift vOk isum scaleI cntA
  cntS cntM gPart gradCertQ unrot1 unrotQ gradCert0 nxt prv valCertQ valCert halfIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Oriented pair data -/

theorem cdist_comm (x : V9 ℝ) (i j : Fin 3) : cdist x i j = cdist x j i := by
  unfold cdist; ring_nf

/-- The seven oriented enclosures of the pair `(i, j)`. -/
def OrEncl (B : V9 (Ival α)) (x : V9 ℝ) (i j : Fin 3) : Prop :=
  Encl (wOf (allPairB B) i j).1 (x.cx j - x.cx i) ∧ Encl (wOf (allPairB B) i j).2 (x.cy j - x.cy i) ∧
    Encl (uOf (allPairG B (allPairB B)) i j).1 ((x.cx j - x.cx i) / cdist x i j) ∧
    Encl (uOf (allPairG B (allPairB B)) i j).2 ((x.cy j - x.cy i) / cdist x i j) ∧
    Encl (aOf (allPairG B (allPairB B)) i j) (trA (cdist x i j) (x.rr i) (x.rr j)) ∧
    Encl (hOf (allPairG B (allPairB B)) i j) (trH (cdist x i j) (x.rr i) (x.rr j)) ∧
    Encl (delOf (allPairG B (allPairB B)) i j) (Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j)))

theorem orEncl_fwd {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (h : (pairB B i j).rel = relCross)
    (hw : (wOf (allPairB B) i j) = ((pairB B i j).wx, (pairB B i j).wy))
    (hu : (uOf (allPairG B (allPairB B)) i j) =
      ((pairG (B.rr i) (B.rr j) (pairB B i j)).ux, (pairG (B.rr i) (B.rr j) (pairB B i j)).uy))
    (ha : aOf (allPairG B (allPairB B)) i j = (pairG (B.rr i) (B.rr j) (pairB B i j)).aij)
    (hh : hOf (allPairG B (allPairB B)) i j = (pairG (B.rr i) (B.rr j) (pairB B i j)).h)
    (hd : delOf (allPairG B (allPairB B)) i j = (pairG (B.rr i) (B.rr j) (pairB B i j)).dij) :
    OrEncl B x i j := by
  obtain ⟨e1, e2, e3, e4, -, e6, -⟩ := pairG_sound hx h
  obtain ⟨w1, w2, -⟩ := pairB_sound hx i j
  unfold OrEncl; rw [hw, hu, ha, hh, hd]
  exact ⟨w1, w2, e1, e2, e4, e3, e6⟩

theorem orEncl_bwd {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (h : (pairB B j i).rel = relCross)
    (hw : (wOf (allPairB B) i j) = ((pairB B j i).wx.neg, (pairB B j i).wy.neg))
    (hu : (uOf (allPairG B (allPairB B)) i j) =
      ((pairG (B.rr j) (B.rr i) (pairB B j i)).ux.neg, (pairG (B.rr j) (B.rr i) (pairB B j i)).uy.neg))
    (ha : aOf (allPairG B (allPairB B)) i j = (pairG (B.rr j) (B.rr i) (pairB B j i)).aji)
    (hh : hOf (allPairG B (allPairB B)) i j = (pairG (B.rr j) (B.rr i) (pairB B j i)).h)
    (hd : delOf (allPairG B (allPairB B)) i j = (pairG (B.rr j) (B.rr i) (pairB B j i)).dji) :
    OrEncl B x i j := by
  obtain ⟨e1, e2, e3, -, e5, -, e7⟩ := pairG_sound hx h
  obtain ⟨w1, w2, -⟩ := pairB_sound hx j i
  unfold OrEncl; rw [hw, hu, ha, hh, hd]
  rw [cdist_comm x i j]
  refine ⟨w1.neg.congr (by ring), w2.neg.congr (by ring), e1.neg.congr (by ring),
    e2.neg.congr (by ring), e5, e3.congr (trH_symm _ _ _), e7⟩

/-- **The oriented pair data are enclosed** when the three pairs cross on the box. -/
theorem orEncl_of {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x)
    (hcr : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) {i j : Fin 3}
    (hij : i ≠ j) : OrEncl B x i j := by
  have r01 := hcr 0
  have r02 := hcr 2
  have r12 := hcr 4
  simp only [crPair] at r01 r02 r12
  norm_num at r01 r02 r12
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply orEncl_fwd hx (by assumption) <;> rfl)
    | (apply orEncl_bwd hx (by assumption) <;> rfl)

/-! ## A crossing point seen from one of its discs -/

theorem vPartner_ne (c : Fin 6) (i : Fin 3) : vPartner c i ≠ i := by
  unfold vPartner
  split_ifs with h
  · rw [h]; exact (ne_of_lt (crPair_lt c)).symm
  · exact fun e => h e.symm

theorem vSign_cases (c : Fin 6) (i : Fin 3) : (vSign c i : ℝ) = 1 ∨ (vSign c i : ℝ) = -1 := by
  unfold vSign; split_ifs <;> norm_num

/-- `X - cᵢ = aᵢⱼ u + σ h u⊥` for the vertex `X` of the crossing `c` and its disc `i`. -/
theorem vert_rel {X : V9 ℝ} {c : Fin 6}
    (hc : Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2)) {i : Fin 3}
    (hi : i = (crPair c).1 ∨ i = (crPair c).2) :
    (crossOf X c).1 - X.cx i =
        trA (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) *
          ((X.cx (vPartner c i) - X.cx i) / cdist X i (vPartner c i)) -
        (vSign c i : ℝ) * trH (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) *
          ((X.cy (vPartner c i) - X.cy i) / cdist X i (vPartner c i)) ∧
      (crossOf X c).2 - X.cy i =
        trA (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) *
          ((X.cy (vPartner c i) - X.cy i) / cdist X i (vPartner c i)) +
        (vSign c i : ℝ) * trH (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) *
          ((X.cx (vPartner c i) - X.cx i) / cdist X i (vPartner c i)) := by
  have hd0 : cdist X (crPair c).1 (crPair c).2 ≠ 0 := hc.1.ne'
  have hpd : pdist (csOf X (crPair c).1) (csOf X (crPair c).2) = cdist X (crPair c).1 (crPair c).2 :=
    rfl
  have hsg : sgnOf c = (if crSign c then 1 else -1 : ℝ) := rfl
  rcases hi with rfl | hq
  · have hp : vPartner c (crPair c).1 = (crPair c).2 := by simp [vPartner]
    have hs : (vSign c (crPair c).1 : ℝ) = sgnOf c := by
      unfold vSign; rw [hsg]; split_ifs <;> simp_all
    rw [hp, hs]
    unfold crossOf crossPt
    rw [hpd]
    simp only [csOf]
    constructor <;> ring
  · have hne : i ≠ (crPair c).1 := by rw [hq]; exact (ne_of_lt (crPair_lt c)).symm
    have hp : vPartner c i = (crPair c).1 := by simp [vPartner, hne]
    have hs : (vSign c i : ℝ) = -sgnOf c := by
      unfold vSign; rw [hsg]; simp only [hne, if_false]; split_ifs <;> norm_num
    subst hq
    rw [hp, hs, cdist_comm X (crPair c).2 (crPair c).1,
      ← trH_symm (cdist X (crPair c).1 (crPair c).2)]
    have ha := trA_add (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2) hd0
    have hA : trA (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).2) (X.rr (crPair c).1) =
        cdist X (crPair c).1 (crPair c).2 -
          trA (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2) := by
      linarith
    rw [hA]
    unfold crossOf crossPt
    rw [hpd]
    simp only [csOf]
    constructor <;> field_simp <;> ring

/-- The vertex in polar form about the centre: `aᵢⱼ u + σ h u⊥ = rᵢ (cos, sin)(ψ + σ arccos γᵢⱼ)` where
`cⱼ - cᵢ = d (cos ψ, sin ψ)`. -/
theorem vert_polar {d ri rj ψ σ wx wy : ℝ} (hc : Cross d ri rj) (hσ : σ = 1 ∨ σ = -1)
    (hx : wx = d * Real.cos ψ) (hy : wy = d * Real.sin ψ) :
    trA d ri rj * (wx / d) - σ * trH d ri rj * (wy / d) =
        ri * Real.cos (ψ + σ * Real.arccos (trGam d ri rj)) ∧
      trA d ri rj * (wy / d) + σ * trH d ri rj * (wx / d) =
        ri * Real.sin (ψ + σ * Real.arccos (trGam d ri rj)) := by
  have hd : d ≠ 0 := hc.1.ne'
  have hri := hc.ri_pos
  have hg := abs_trGam_lt hc
  have hg1 : -1 ≤ trGam d ri rj := by linarith [(abs_lt.mp hg).1]
  have hg2 : trGam d ri rj ≤ 1 := by linarith [(abs_lt.mp hg).2]
  have hcos : Real.cos (Real.arccos (trGam d ri rj)) = trGam d ri rj := Real.cos_arccos hg1 hg2
  have hsin : Real.sin (Real.arccos (trGam d ri rj)) = √(1 - trGam d ri rj ^ 2) :=
    Real.sin_arccos _
  have hA : trA d ri rj = ri * trGam d ri rj := by
    rw [trGam_eq d ri rj hri.ne']; field_simp
  have hH : trH d ri rj = ri * √(1 - trGam d ri rj ^ 2) := by
    have h2 := trH_sq hc
    have hpos := (trH_pos hc).le
    have e : ri * √(1 - trGam d ri rj ^ 2) = √(trH d ri rj ^ 2) := by
      rw [h2, hA, show ri ^ 2 - (ri * trGam d ri rj) ^ 2 = ri ^ 2 * (1 - trGam d ri rj ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hri.le]
    rw [e, Real.sqrt_sq hpos]
  have ex : wx / d = Real.cos ψ := by rw [hx]; field_simp
  have ey : wy / d = Real.sin ψ := by rw [hy]; field_simp
  rw [ex, ey, hA, hH]
  rcases hσ with rfl | rfl
  · simp only [one_mul]; rw [Real.cos_add, Real.sin_add, hcos, hsin]; constructor <;> ring
  · rw [show ψ + -1 * Real.arccos (trGam d ri rj) = ψ - Real.arccos (trGam d ri rj) by ring,
      Real.cos_sub, Real.sin_sub, hcos, hsin]
    constructor <;> ring

/-! ## The exit point in the direction of a point of the circle -/

theorem ray_unique {w1 w2 r ρ0 ρ1 C S : ℝ} (hw : w1 ^ 2 + w2 ^ 2 < r ^ 2) (hu : C ^ 2 + S ^ 2 = 1)
    (h0 : 0 < ρ0) (h1 : 0 < ρ1) (e0 : (w1 + ρ0 * C) ^ 2 + (w2 + ρ0 * S) ^ 2 = r ^ 2)
    (e1 : (w1 + ρ1 * C) ^ 2 + (w2 + ρ1 * S) ^ 2 = r ^ 2) : ρ0 = ρ1 := by
  have q0 : ρ0 ^ 2 + 2 * ρ0 * (w1 * C + w2 * S) + (w1 ^ 2 + w2 ^ 2 - r ^ 2) = 0 := by
    linear_combination e0 - ρ0 ^ 2 * hu
  have q1 : ρ1 ^ 2 + 2 * ρ1 * (w1 * C + w2 * S) + (w1 ^ 2 + w2 ^ 2 - r ^ 2) = 0 := by
    linear_combination e1 - ρ1 ^ 2 * hu
  by_contra hne
  have hsum : ρ0 + ρ1 + 2 * (w1 * C + w2 * S) = 0 := by
    have : (ρ0 - ρ1) * (ρ0 + ρ1 + 2 * (w1 * C + w2 * S)) = 0 := by linear_combination q0 - q1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have : ρ0 * ρ1 = w1 ^ 2 + w2 ^ 2 - r ^ 2 := by
    have e : 2 * (w1 * C + w2 * S) = -(ρ0 + ρ1) := by linarith
    have q0' : ρ0 ^ 2 + ρ0 * (2 * (w1 * C + w2 * S)) + (w1 ^ 2 + w2 ^ 2 - r ^ 2) = 0 := by
      linear_combination q0
    rw [e] at q0'
    linarith
  nlinarith [mul_pos h0 h1]

/-- **From a point `z` strictly inside a disc, the exit point in the direction of a point `V` of the
circle is `V`.** -/
theorem radOf_vert {z c V : Pt} {r : ℝ} (hz : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < r ^ 2)
    (hV : (V.1 - c.1) ^ 2 + (V.2 - c.2) ^ 2 = r ^ 2) :
    radOf z c r (dirArg z V) * Real.cos (dirArg z V) = V.1 - z.1 ∧
      radOf z c r (dirArg z V) * Real.sin (dirArg z V) = V.2 - z.2 := by
  set ζ : ℂ := ⟨V.1 - z.1, V.2 - z.2⟩ with hζ
  have hne : ζ ≠ 0 := by
    intro h0
    have e1 : V.1 = z.1 := by have := congrArg Complex.re h0; simp [hζ] at this; linarith
    have e2 : V.2 = z.2 := by have := congrArg Complex.im h0; simp [hζ] at this; linarith
    rw [e1, e2] at hV; linarith
  have hρ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hne
  have hc := Complex.norm_mul_cos_arg ζ
  have hs := Complex.norm_mul_sin_arg ζ
  have hΦ : dirArg z V = Complex.arg ζ := rfl
  rw [hΦ]
  set Φ := Complex.arg ζ
  have hu : Real.cos Φ ^ 2 + Real.sin Φ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq Φ
  have hr1 : 0 < radOf z c r Φ := radR_pos hz Φ
  have hex := exitPt_on_circle hz Φ
  unfold exitPt rayPt at hex
  simp only at hex
  have e1 : ((z.1 - c.1) + radOf z c r Φ * Real.cos Φ) ^ 2 +
      ((z.2 - c.2) + radOf z c r Φ * Real.sin Φ) ^ 2 = r ^ 2 := by
    rw [← hex]; ring
  have e0 : ((z.1 - c.1) + ‖ζ‖ * Real.cos Φ) ^ 2 + ((z.2 - c.2) + ‖ζ‖ * Real.sin Φ) ^ 2 = r ^ 2 := by
    rw [hc, hs, ← hV]; simp only [hζ]; ring
  have := ray_unique hz hu hρ0 hr1 e0 e1
  rw [← this, hc, hs]
  simp [hζ]

/-! ## The multiple of `2π` -/

/-- **The window test fixes the multiple of `2π`.** -/
theorem lift_sound {T Φi : Ival α} {θ φ τ : ℝ} {k : ℤ} (hT : Encl T τ) (hΦ : Encl Φi φ)
    (hθ1 : φ - Real.pi / 2 ≤ θ) (hθ2 : θ ≤ φ + Real.pi / 2) (ht : ∃ t : ℤ, θ = τ + 2 * Real.pi * t)
    (hk : liftOk T Φi k = true) : θ = τ + 2 * Real.pi * k := by
  obtain ⟨t, rfl⟩ := ht
  unfold liftOk at hk
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hWl, hWh⟩, hSm⟩, hSp⟩, hlo⟩, hhi⟩ := hk
  obtain ⟨-, -, l1⟩ := ltC_sound hlo
  obtain ⟨-, -, l2⟩ := ltC_sound hhi
  have eWl : Encl (Φi.sub halfPiIv) (φ - Real.pi / 2) := hΦ.sub halfPiIv_encl
  have eWh : Encl (Φi.add halfPiIv) (φ + Real.pi / 2) := hΦ.add halfPiIv_encl
  have eSm : Encl (liftShift T (k - 1)) (τ + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi)) :=
    hT.add ((Encl.ofInt _).mul twoPiIv_encl)
  have eSp : Encl (liftShift T (k + 1)) (τ + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) :=
    hT.add ((Encl.ofInt _).mul twoPiIv_encl)
  have a1 := eSm.le_hi hSm
  have a2 := eWl.lo_le hWl
  have a3 := eWh.le_hi hWh
  have a4 := eSp.lo_le hSp
  have hpi := Real.pi_pos
  have c1 : 2 * Real.pi * ((k - 1 : ℤ) : ℝ) < 2 * Real.pi * (t : ℝ) := by nlinarith
  have c2 : 2 * Real.pi * (t : ℝ) < 2 * Real.pi * ((k + 1 : ℤ) : ℝ) := by nlinarith
  have d1 : ((k - 1 : ℤ) : ℝ) < (t : ℝ) := lt_of_mul_lt_mul_left c1 (by positivity)
  have d2 : (t : ℝ) < ((k + 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_left c2 (by positivity)
  have e1 : k - 1 < t := by exact_mod_cast d1
  have e2 : t < k + 1 := by exact_mod_cast d2
  have : t = k := by omega
  rw [this]

theorem liftK_ok {T Φi : Ival α} {k : ℤ} (h : liftK T Φi = some k) : liftOk T Φi k = true := by
  unfold liftK at h
  exact List.find?_some h

/-- The direction of a breakpoint is enclosed (`Encl`, not only `IIn`). -/
theorem dirT_encl {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {c : Fin 6}
    (hcr : (pairB B (crPair c).1 (crPair c).2).rel = relCross) {zx zy : α}
    (hr : TSPCheckL2.Gap2.Tri.inRangeOk B (allPairG B (allPairB B)) zx zy c = true) :
    Encl (dirT B (allPairG B (allPairB B)) zx zy c) (dirArg (val zx, val zy) (crossOf x c)) := by
  have hd := (dirT_sound hx hcr hr).2.2
  have hr' := hr
  unfold TSPCheckL2.Gap2.Tri.inRangeOk at hr'
  dsimp only at hr'
  simp only [Bool.and_eq_true] at hr'
  obtain ⟨⟨⟨-, hTo⟩, -⟩, -⟩ := hr'
  obtain ⟨cx, cy⟩ := crossX_sound hx hcr (c := c)
  obtain ⟨-, θ, hθ, -, -⟩ := atan2P_sound (cy.sub (encl_pt zy)) (cx.sub (encl_pt zx)) hTo
  exact encl_of_iin hθ fun _ => hd

/-! ## Bookkeeping lemmas -/

theorem coefI_eq (D : ArrData α) (m : ℕ) (i : Fin 3) :
    (coefI D m i : ℝ) =
      (if D.idx.getD m 0 = i then 1 else 0) - (if D.idx.getD (m + 1) 0 = i then 1 else 0) := by
  unfold coefI
  by_cases h1 : D.idx.getD m 0 = D.idx.getD (m + 1) 0
  · rw [if_pos h1, h1]; simp
  · rw [if_neg h1]
    by_cases h2 : i = D.idx.getD m 0
    · subst h2; rw [if_pos rfl, if_pos rfl, if_neg (Ne.symm h1)]; simp
    · rw [if_neg h2, if_neg (Ne.symm h2)]
      by_cases h3 : i = D.idx.getD (m + 1) 0
      · subst h3; simp
      · rw [if_neg h3, if_neg (Ne.symm h3)]; simp

theorem isum_cast (f : ℕ → ℤ) (n : ℕ) :
    ((isum f n : ℤ) : ℝ) = ∑ m ∈ Finset.range n, ((f m : ℤ) : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [isum]

theorem sum_by_parts (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (F k (k + 1) - F k k) =
      ∑ m ∈ Finset.range n, (F m (m + 1) - F (m + 1) (m + 1)) + F n (n + 1) - F 0 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem fin3_other : ∀ i j : Fin 3, j ≠ i → j = nxt i ∨ j = prv i := by decide

theorem nxt_ne_prv : ∀ i : Fin 3, nxt i ≠ prv i := by decide

theorem nxt_ne : ∀ i : Fin 3, nxt i ≠ i := by decide

theorem prv_ne : ∀ i : Fin 3, prv i ≠ i := by decide

/-- Grouping a sum over breakpoints by the partner disc. -/
theorem sum_group {i : Fin 3} (jm : ℕ → Fin 3) (hj : ∀ m, jm m ≠ i) (w : ℕ → ℝ) (f : Fin 3 → ℝ)
    (n : ℕ) :
    ∑ m ∈ Finset.range n, w m * f (jm m) =
      (∑ m ∈ Finset.range n, if jm m = nxt i then w m else 0) * f (nxt i) +
        (∑ m ∈ Finset.range n, if jm m = prv i then w m else 0) * f (prv i) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases fin3_other i (jm m) (hj m) with h | h
  · rw [if_pos h, if_neg (by rw [h]; exact nxt_ne_prv i), h]; ring
  · rw [if_neg (by rw [h]; exact (nxt_ne_prv i).symm), if_pos h, h]; ring

theorem sum_coef (D : ArrData α) (i : Fin 3) (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0) :
    ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) = 0 := by
  simp_rw [coefI_eq]
  rw [Finset.sum_range_sub' (fun m => if D.idx.getD m 0 = i then (1 : ℝ) else 0), hI]
  ring

theorem cntA_eq (D : ArrData α) (i j : Fin 3) :
    (cntA D i j : ℝ) = ∑ m ∈ Finset.range D.brk.length,
      if vPartner (D.brk.getD m 0) i = j then (coefI D m i : ℝ) else 0 := by
  unfold cntA; rw [isum_cast]; push_cast; rfl

theorem cntS_eq (D : ArrData α) (i j : Fin 3) :
    (cntS D i j : ℝ) = ∑ m ∈ Finset.range D.brk.length,
      if vPartner (D.brk.getD m 0) i = j then (coefI D m i : ℝ) * (vSign (D.brk.getD m 0) i : ℝ)
      else 0 := by
  unfold cntS; rw [isum_cast]; push_cast; rfl

/-! ## The derivative as a gradient -/

/-- The `φ`-dependent part of `dsecG0` for disc `i` of `X` with velocity `V` (see `dsecG0_eq`). -/
def Fr (X V : V9 ℝ) (zx zy : ℝ) (i : Fin 3) (φ : ℝ) : ℝ :=
  X.ent i 2 * V.ent i 2 * (φ - Real.arcsin (rayS (zx - X.ent i 0, zy - X.ent i 1) φ / X.ent i 2)) -
    (0 - V.ent i 0) * (radR (zx - X.ent i 0, zy - X.ent i 1) (X.ent i 2) φ * Real.sin φ) +
    (0 - V.ent i 1) * (radR (zx - X.ent i 0, zy - X.ent i 1) (X.ent i 2) φ * Real.cos φ)

theorem dsecG0_sub_Fr (X V : V9 ℝ) (zx zy : ℝ) (i : Fin 3) (φa φb : ℝ) :
    dsecG0 (zx - X.ent i 0) (zy - X.ent i 1) (X.ent i 2) φb (0 - V.ent i 0) (0 - V.ent i 1)
        (V.ent i 2) -
      dsecG0 (zx - X.ent i 0) (zy - X.ent i 1) (X.ent i 2) φa (0 - V.ent i 0) (0 - V.ent i 1)
        (V.ent i 2) =
      Fr X V zx zy i φb - Fr X V zx zy i φa := by
  rw [dsecG0_sub_eq]; unfold Fr; ring

theorem Fr_ends (X V : V9 ℝ) (zx zy : ℝ) (i : Fin 3) :
    Fr X V zx zy i Real.pi - Fr X V zx zy i (-Real.pi) = X.ent i 2 * V.ent i 2 * (2 * Real.pi) := by
  unfold Fr radR rayS rayP
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
  ring

/-- The six functions of the partner `j` that enter the gradient of disc `i`. -/
def fAy (X : V9 ℝ) (i j : Fin 3) : ℝ :=
  trA (cdist X i j) (X.rr i) (X.rr j) * ((X.cy j - X.cy i) / cdist X i j)
def fAx (X : V9 ℝ) (i j : Fin 3) : ℝ :=
  trA (cdist X i j) (X.rr i) (X.rr j) * ((X.cx j - X.cx i) / cdist X i j)
def fHy (X : V9 ℝ) (i j : Fin 3) : ℝ :=
  trH (cdist X i j) (X.rr i) (X.rr j) * ((X.cy j - X.cy i) / cdist X i j)
def fHx (X : V9 ℝ) (i j : Fin 3) : ℝ :=
  trH (cdist X i j) (X.rr i) (X.rr j) * ((X.cx j - X.cx i) / cdist X i j)
def fDel (X : V9 ℝ) (i j : Fin 3) : ℝ := Real.arccos (trGam (cdist X i j) (X.rr i) (X.rr j))

/-- The term of breakpoint `m + 1` for disc `i`, in vertex form. -/
def Gv (X V : V9 ℝ) (zx zy : ℝ) (D : ArrData α) (ψ : Fin 3 → Fin 3 → ℝ) (kk : ℕ → Fin 3 → ℤ)
    (m : ℕ) (i : Fin 3) : ℝ :=
  X.rr i * V.rr i * (ψ i (vPartner (D.brk.getD m 0) i) +
      (vSign (D.brk.getD m 0) i : ℝ) * fDel X i (vPartner (D.brk.getD m 0) i) + 2 * Real.pi * kk m i) +
    V.cx i * (fAy X i (vPartner (D.brk.getD m 0) i) +
      (vSign (D.brk.getD m 0) i : ℝ) * fHx X i (vPartner (D.brk.getD m 0) i) + (X.cy i - zy)) -
    V.cy i * (fAx X i (vPartner (D.brk.getD m 0) i) -
      (vSign (D.brk.getD m 0) i : ℝ) * fHy X i (vPartner (D.brk.getD m 0) i) + (X.cx i - zx))

/-- The real gradient in the turned frame, entry `(i, comp)` from the partner `j`. -/
def gPartR (X : V9 ℝ) (D : ArrData α) (ψ : Fin 3 → Fin 3 → ℝ) (i j comp : Fin 3) : ℝ :=
  if comp = 0 then (cntA D i j : ℝ) * fAy X i j + (cntS D i j : ℝ) * fHx X i j
  else if comp = 1 then -((cntA D i j : ℝ) * fAx X i j - (cntS D i j : ℝ) * fHy X i j)
  else (cntA D i j : ℝ) * ψ i j + (cntS D i j : ℝ) * fDel X i j

/-- **The real gradient in the turned frame** (mirrors `gradCertQ`). -/
def gR (X : V9 ℝ) (D : ArrData α) (ψ : Fin 3 → Fin 3 → ℝ) (M : Fin 3 → ℤ) (i comp : Fin 3) : ℝ :=
  if comp = 2 then
    X.rr i * (gPartR X D ψ i (nxt i) comp + gPartR X D ψ i (prv i) comp +
      ((M i + if i = D.idx.getD 0 0 then 1 else 0 : ℤ) : ℝ) * (2 * Real.pi))
  else gPartR X D ψ i (nxt i) comp + gPartR X D ψ i (prv i) comp

theorem coef_Fr_eq {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α} {ψ : Fin 3 → Fin 3 → ℝ}
    {kk : ℕ → Fin 3 → ℤ} (hz : ∀ i, (zx - X.cx i) ^ 2 + (zy - X.cy i) ^ 2 < X.rr i ^ 2)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    {m : ℕ} (hm : m < D.brk.length)
    (hpair : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (i : Fin 3)
    (hθ : coefI D m i ≠ 0 →
      brkFun X (zx, zy) D.brk (m + 1) - Real.arcsin (rayS (zx - X.ent i 0, zy - X.ent i 1)
          (brkFun X (zx, zy) D.brk (m + 1)) / X.ent i 2) =
        ψ i (vPartner (D.brk.getD m 0) i) +
          (vSign (D.brk.getD m 0) i : ℝ) * fDel X i (vPartner (D.brk.getD m 0) i) +
          2 * Real.pi * kk m i) :
    (coefI D m i : ℝ) * Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)) =
      (coefI D m i : ℝ) * Gv X V zx zy D ψ kk m i := by
  by_cases h0 : coefI D m i = 0
  · rw [h0]; simp
  suffices h : Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)) = Gv X V zx zy D ψ kk m i by rw [h]
  have eθ := hθ h0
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
  obtain ⟨v1, v2⟩ := vert_rel (hcr c) hic
  rw [hΦ] at eθ ⊢
  unfold radOf at ec es
  simp only [csOf] at ec es
  unfold Fr Gv fAy fAx fHy fHx
  simp only [V9.cx, V9.cy, V9.rr] at ec es v1 v2 eθ ⊢
  linear_combination (X.ent i 2 * V.ent i 2) * eθ + V.ent i 0 * es + V.ent i 0 * v2 -
    V.ent i 1 * ec - V.ent i 1 * v1

theorem sub_eq_sum_ind (a b : Fin 3) (f : Fin 3 → ℝ) :
    f a - f b = ∑ i, ((if a = i then 1 else 0) - (if b = i then 1 else 0)) * f i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem brkFun_zero (X : V9 ℝ) (z : Pt) (brk : List (Fin 6)) : brkFun X z brk 0 = -Real.pi := by
  simp [brkFun]

theorem brkFun_last (X : V9 ℝ) (z : Pt) (brk : List (Fin 6)) :
    brkFun X z brk (brk.length + 1) = Real.pi := by
  unfold brkFun; rw [if_neg (by omega), if_neg (by omega)]

/-- The sum over breakpoints of one disc, grouped by partner. -/
theorem disc_sum_eq {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α} {ψ : Fin 3 → Fin 3 → ℝ}
    {kk : ℕ → Fin 3 → ℤ} (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0) (i : Fin 3) :
    ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * Gv X V zx zy D ψ kk m i +
        (if D.idx.getD 0 0 = i then X.ent i 2 * V.ent i 2 * (2 * Real.pi) else 0) =
      ∑ c, gR X D ψ (fun i => isum (fun m => coefI D m i * kk m i) D.brk.length) i c * V.ent i c := by
  have hjm : ∀ m, vPartner (D.brk.getD m 0) i ≠ i := fun m => vPartner_ne _ _
  have expand : ∀ m, (coefI D m i : ℝ) * Gv X V zx zy D ψ kk m i =
      X.ent i 2 * V.ent i 2 * ((coefI D m i : ℝ) * ψ i (vPartner (D.brk.getD m 0) i)) +
      X.ent i 2 * V.ent i 2 * (((coefI D m i : ℝ) * (vSign (D.brk.getD m 0) i : ℝ)) *
        fDel X i (vPartner (D.brk.getD m 0) i)) +
      X.ent i 2 * V.ent i 2 * (2 * Real.pi) * ((coefI D m i : ℝ) * (kk m i : ℝ)) +
      V.ent i 0 * ((coefI D m i : ℝ) * fAy X i (vPartner (D.brk.getD m 0) i)) +
      V.ent i 0 * (((coefI D m i : ℝ) * (vSign (D.brk.getD m 0) i : ℝ)) *
        fHx X i (vPartner (D.brk.getD m 0) i)) +
      V.ent i 0 * (X.ent i 1 - zy) * (coefI D m i : ℝ) -
      V.ent i 1 * ((coefI D m i : ℝ) * fAx X i (vPartner (D.brk.getD m 0) i)) +
      V.ent i 1 * (((coefI D m i : ℝ) * (vSign (D.brk.getD m 0) i : ℝ)) *
        fHy X i (vPartner (D.brk.getD m 0) i)) -
      V.ent i 1 * (X.ent i 0 - zx) * (coefI D m i : ℝ) := by
    intro m; unfold Gv; simp only [V9.cx, V9.cy, V9.rr]; ring
  rw [Finset.sum_congr rfl (fun m _ => expand m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_group _ hjm _ (ψ i), sum_group _ hjm _ (fDel X i), sum_group _ hjm _ (fAy X i),
    sum_group _ hjm _ (fHx X i), sum_group _ hjm _ (fAx X i), sum_group _ hjm _ (fHy X i),
    sum_coef D i hI]
  have hM : (((isum (fun m => coefI D m i * kk m i) D.brk.length : ℤ)) : ℝ) =
      ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) * (kk m i : ℝ) := by
    rw [isum_cast]; push_cast; rfl
  simp only [Fin.sum_univ_three, gR, gPartR, cntA_eq, cntS_eq]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, if_true,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  push_cast
  rw [← hM]
  simp only [V9.rr]
  clear expand hM
  by_cases hii : i = D.idx.getD 0 0
  · simp only [if_pos hii.symm, if_pos hii]; ring
  · simp only [if_neg (Ne.symm hii), if_neg hii]; ring

/-- **The derivative of `hasDerivAt_tri3_of_cert` is the gradient `gR` applied to the velocity.** -/
theorem deriv_sum_eq {X V : V9 ℝ} {zx zy : ℝ} {D : ArrData α} {ψ : Fin 3 → Fin 3 → ℝ}
    {kk : ℕ → Fin 3 → ℤ} (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0)
    (hz : ∀ i, (zx - X.cx i) ^ 2 + (zy - X.cy i) ^ 2 < X.rr i ^ 2)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (hθ : ∀ m < D.brk.length, ∀ i, coefI D m i ≠ 0 →
      brkFun X (zx, zy) D.brk (m + 1) - Real.arcsin (rayS (zx - X.ent i 0, zy - X.ent i 1)
          (brkFun X (zx, zy) D.brk (m + 1)) / X.ent i 2) =
        ψ i (vPartner (D.brk.getD m 0) i) +
          (vSign (D.brk.getD m 0) i : ℝ) * fDel X i (vPartner (D.brk.getD m 0) i) +
          2 * Real.pi * kk m i) :
    ∑ k ∈ Finset.range (D.brk.length + 1),
        (dsecG0 (zx - X.ent (D.idx.getD k 0) 0) (zy - X.ent (D.idx.getD k 0) 1)
            (X.ent (D.idx.getD k 0) 2) (brkFun X (zx, zy) D.brk (k + 1))
            (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1) (V.ent (D.idx.getD k 0) 2) -
          dsecG0 (zx - X.ent (D.idx.getD k 0) 0) (zy - X.ent (D.idx.getD k 0) 1)
            (X.ent (D.idx.getD k 0) 2) (brkFun X (zx, zy) D.brk k)
            (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1)
            (V.ent (D.idx.getD k 0) 2)) =
      ∑ i, ∑ c, gR X D ψ (fun i => isum (fun m => coefI D m i * kk m i) D.brk.length) i c *
        V.ent i c := by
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
      ∑ i, (coefI D m i : ℝ) * Gv X V zx zy D ψ kk m i := by
    intro m hm
    rw [Finset.mem_range] at hm
    refine (sub_eq_sum_ind (D.idx.getD m 0) (D.idx.getD (m + 1) 0)
      (fun i => Fr X V zx zy i (brkFun X (zx, zy) D.brk (m + 1)))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coefI_eq]
    exact coef_Fr_eq hz hcr hm (hpair m hm) i (hθ m hm i)
  rw [Finset.sum_congr rfl hb, Finset.sum_comm]
  rw [show X.ent (D.idx.getD 0 0) 2 * V.ent (D.idx.getD 0 0) 2 * (2 * Real.pi) =
      ∑ i, (if D.idx.getD 0 0 = i then X.ent i 2 * V.ent i 2 * (2 * Real.pi) else 0) by
    rw [Finset.sum_ite_eq]; simp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => disc_sum_eq hI i

/-! ## Enclosure of the gradient -/

theorem ent_ofFn {β : Type} (f : Fin 3 → Fin 3 → β) (i c : Fin 3) : (V9.ofFn f).ent i c = f i c := by
  fin_cases i <;> fin_cases c <;> rfl

theorem scaleI_encl {X : Ival α} {x : ℝ} (hX : Encl X x) (n : ℤ) :
    Encl (scaleI n X) ((n : ℝ) * x) := by
  unfold scaleI
  split_ifs with h
  · subst h; exact Encl.zero.congr (by simp)
  · exact (Encl.ofInt n).mul hX

theorem gPart_encl {B : V9 (Ival α)} {x : V9 ℝ} {D : ArrData α} {ψ : Fin 3 → Fin 3 → ℝ} {i j : Fin 3}
    (ho : OrEncl B x i j) (hψ : Encl (argW (allPairB B) i j) (ψ i j)) (comp : Fin 3) :
    Encl (gPart (allPairB B) (allPairG B (allPairB B)) D i j comp) (gPartR x D ψ i j comp) := by
  obtain ⟨-, -, u1, u2, ea, eh, ed⟩ := ho
  unfold gPart gPartR fAy fAx fHy fHx fDel
  dsimp only
  split_ifs
  · exact (scaleI_encl (ea.mul u2) _).add (scaleI_encl (eh.mul u1) _)
  · exact ((scaleI_encl (ea.mul u1) _).sub (scaleI_encl (eh.mul u2) _)).neg
  · exact (scaleI_encl hψ _).add (scaleI_encl ed _)

/-! ## Turning the gradient back -/

/-- The real gradient turned back by one quarter turn. -/
def unrotR1 (g : V9 ℝ) : V9 ℝ := ⟨g.y0, -g.x0, g.r0, g.y1, -g.x1, g.r1, g.y2, -g.x2, g.r2⟩

/-- `q` inverse quarter turns. -/
def unrotRQ : ℕ → V9 ℝ → V9 ℝ
  | 0, g => g
  | q + 1, g => unrotRQ q (unrotR1 g)

theorem dot_rotR1 (g v : V9 ℝ) :
    ∑ i, ∑ c, g.ent i c * (rotR1 v).ent i c = ∑ i, ∑ c, (unrotR1 g).ent i c * v.ent i c := by
  simp only [Fin.sum_univ_three, V9.ent, rotR1, unrotR1]
  norm_num
  ring

theorem dot_rotRQ (v : V9 ℝ) : ∀ (q : ℕ) (g : V9 ℝ),
    ∑ i, ∑ c, g.ent i c * (rotRQ q v).ent i c = ∑ i, ∑ c, (unrotRQ q g).ent i c * v.ent i c
  | 0, g => rfl
  | q + 1, g => by
    show ∑ i, ∑ c, g.ent i c * (rotR1 (rotRQ q v)).ent i c = _
    rw [dot_rotR1, dot_rotRQ v q]
    rfl

theorem encl_unrot1 {G : V9 (Ival α)} {g : V9 ℝ} (h : ∀ i c, Encl (G.ent i c) (g.ent i c)) :
    ∀ i c, Encl ((unrot1 G).ent i c) ((unrotR1 g).ent i c) := by
  intro i c
  fin_cases i <;> fin_cases c
  · exact h 0 1
  · exact (h 0 0).neg
  · exact h 0 2
  · exact h 1 1
  · exact (h 1 0).neg
  · exact h 1 2
  · exact h 2 1
  · exact (h 2 0).neg
  · exact h 2 2

theorem encl_unrotQ : ∀ (q : ℕ) {G : V9 (Ival α)} {g : V9 ℝ}, (∀ i c, Encl (G.ent i c) (g.ent i c)) →
    ∀ i c, Encl ((unrotQ q G).ent i c) ((unrotRQ q g).ent i c)
  | 0, _, _, h => h
  | q + 1, _, _, h => encl_unrotQ q (encl_unrot1 h)

/-! ## Soundness of the certificate gradient -/

theorem ok_add_left {I J : Ival α} (h : (I.add J).ok = true) : I.ok = true := by
  simp only [Ival.add, Ival.mkChk, Bool.and_eq_true] at h; exact h.1.1.1

theorem ok_sub_left {I J : Ival α} (h : (I.sub J).ok = true) : I.ok = true := by
  simp only [Ival.sub, Ival.mkChk, Bool.and_eq_true] at h; exact h.1.1.1

theorem vSign_int (c : Fin 6) (i : Fin 3) : vSign c i = 1 ∨ vSign c i = -1 := by
  unfold vSign; split_ifs <;> decide

/-- The vertex angle of breakpoint `m + 1` seen from disc `i` (hypothesis `hθ` of `deriv_sum_eq`). -/
theorem theta_eq {B : V9 (Ival α)} {X : V9 ℝ} (hX : InBox B X) {D : ArrData α}
    (hcrB : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross)
    (hrange : ∀ c ∈ D.brk,
      TSPCheckL2.Gap2.Tri.inRangeOk B (allPairG B (allPairB B)) D.zx D.zy c = true)
    (hz : ∀ i, (val D.zx - X.cx i) ^ 2 + (val D.zy - X.cy i) ^ 2 < X.rr i ^ 2)
    {ψ : Fin 3 → Fin 3 → ℝ}
    (hψ : ∀ i j, j ≠ i → Encl (argW (allPairB B) i j) (ψ i j) ∧ ((argW (allPairB B) i j).ok = true →
      X.cx j - X.cx i = cdist X i j * Real.cos (ψ i j) ∧
        X.cy j - X.cy i = cdist X i j * Real.sin (ψ i j)))
    {m : ℕ} (hm : m < D.brk.length) {i : Fin 3} {k : ℤ}
    (hi : i = (crPair (D.brk.getD m 0)).1 ∨ i = (crPair (D.brk.getD m 0)).2)
    (hk : vShift B (allPairB B) (allPairG B (allPairB B)) D m i = some k) :
    brkFun X (val D.zx, val D.zy) D.brk (m + 1) -
        Real.arcsin (rayS (val D.zx - X.ent i 0, val D.zy - X.ent i 1)
          (brkFun X (val D.zx, val D.zy) D.brk (m + 1)) / X.ent i 2) =
      ψ i (vPartner (D.brk.getD m 0) i) +
        (vSign (D.brk.getD m 0) i : ℝ) * fDel X i (vPartner (D.brk.getD m 0) i) +
        2 * Real.pi * k := by
  have hcm : D.brk.getD m 0 ∈ D.brk := getD_mem hm
  have hcr : Cross (cdist X (crPair (D.brk.getD m 0)).1 (crPair (D.brk.getD m 0)).2)
      (X.rr (crPair (D.brk.getD m 0)).1) (X.rr (crPair (D.brk.getD m 0)).2) :=
    cross_of_rel hX (hcrB _)
  have hΦ : brkFun X (val D.zx, val D.zy) D.brk (m + 1) =
      dirArg (val D.zx, val D.zy) (crossOf X (D.brk.getD m 0)) := by
    unfold brkFun; rw [if_neg (by omega), if_pos (by omega), show m + 1 - 1 = m by omega]
  rw [hΦ]
  generalize hcg : D.brk.getD m 0 = c at hcm hcr hi hk ⊢
  have hs2 : sgnOf c ^ 2 = 1 := by rcases sgnOf_cases c with e | e <;> rw [e] <;> norm_num
  have hcp : Cross (pdist (csOf X (crPair c).1) (csOf X (crPair c).2)) (X.rr (crPair c).1)
      (X.rr (crPair c).2) := hcr
  have hon := crossPt_on_circles (s := sgnOf c) hcp hs2
  have hVi : ((crossOf X c).1 - (csOf X i).1) ^ 2 + ((crossOf X c).2 - (csOf X i).2) ^ 2 =
      X.rr i ^ 2 := by
    rcases hi with e | e <;> rw [e]
    · exact hon.1
    · exact hon.2
  have hr : 0 < X.rr i := by
    rcases hi with e | e <;> rw [e]
    · exact hcr.ri_pos
    · exact hcr.rj_pos
  obtain ⟨ec, es⟩ := radOf_vert (z := (val D.zx, val D.zy)) (c := csOf X i) (hz i) hVi
  unfold radOf at ec es
  simp only [csOf] at ec es
  set Φ := dirArg (val D.zx, val D.zy) (crossOf X c) with hΦdef
  set w : Pt := (val D.zx - X.ent i 0, val D.zy - X.ent i 1) with hwdef
  have hS : |rayS w Φ| ≤ X.ent i 2 := by
    have h1 := rayP_sq_add_rayS_sq w Φ
    have h2 : rayS w Φ ^ 2 < X.ent i 2 ^ 2 := by
      have := hz i
      simp only [V9.cx, V9.cy, V9.rr] at this
      nlinarith [sq_nonneg (rayP w Φ)]
    exact (abs_lt_of_sq_lt_sq h2 hr.le).le
  obtain ⟨p1, p2⟩ := exit_polar (w := w) hr hS
  set θ := Φ - Real.arcsin (rayS w Φ / X.ent i 2) with hθdef
  have q1 : (crossOf X c).1 - X.cx i = X.rr i * Real.cos θ := by
    simp only [hwdef, V9.cx, V9.cy, V9.rr] at p1 ec ⊢; linarith
  have q2 : (crossOf X c).2 - X.cy i = X.rr i * Real.sin θ := by
    simp only [hwdef, V9.cx, V9.cy, V9.rr] at p2 es ⊢; linarith
  obtain ⟨v1, v2⟩ := vert_rel hcr hi
  have hji : vPartner c i ≠ i := vPartner_ne c i
  obtain ⟨hψE, hψP⟩ := hψ i (vPartner c i) hji
  obtain ⟨-, -, -, -, -, -, ed⟩ := orEncl_of hX hcrB (Ne.symm hji)
  have hlo : liftOk (vAngle (allPairB B) (allPairG B (allPairB B)) i (vPartner c i) (vSign c i))
      (dirT B (allPairG B (allPairB B)) D.zx D.zy c) k = true := by
    unfold vShift at hk; rw [hcg] at hk; exact liftK_ok hk
  have hTok : (vAngle (allPairB B) (allPairG B (allPairB B)) i (vPartner c i) (vSign c i)).ok =
      true := by
    unfold liftOk at hlo
    simp only [Bool.and_eq_true] at hlo
    exact ok_add_left hlo.1.1.1.2
  have hok : (argW (allPairB B) i (vPartner c i)).ok = true := by
    unfold vAngle at hTok
    split_ifs at hTok
    · exact ok_add_left hTok
    · exact ok_sub_left hTok
  obtain ⟨w1, w2⟩ := hψP hok
  have hcij : Cross (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)) := by
    rcases hi with e | e
    · have hp : vPartner c i = (crPair c).2 := by simp [vPartner, e]
      rw [hp, e]; exact hcr
    · have hne : i ≠ (crPair c).1 := by rw [e]; exact (ne_of_lt (crPair_lt c)).symm
      have hp : vPartner c i = (crPair c).1 := by simp [vPartner, hne]
      rw [hp, e, cdist_comm]; exact hcr.symm
  obtain ⟨t1, t2⟩ := vert_polar hcij (vSign_cases c i) w1 w2
  have hcos : Real.cos θ = Real.cos (ψ i (vPartner c i) + (vSign c i : ℝ) *
      Real.arccos (trGam (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)))) := by
    have := q1.symm.trans (v1.trans t1)
    exact mul_left_cancel₀ hr.ne' this
  have hsin : Real.sin θ = Real.sin (ψ i (vPartner c i) + (vSign c i : ℝ) *
      Real.arccos (trGam (cdist X i (vPartner c i)) (X.rr i) (X.rr (vPartner c i)))) := by
    have := q2.symm.trans (v2.trans t2)
    exact mul_left_cancel₀ hr.ne' this
  obtain ⟨t, ht⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos hsin)
  have hT : Encl (vAngle (allPairB B) (allPairG B (allPairB B)) i (vPartner c i) (vSign c i))
      (ψ i (vPartner c i) + (vSign c i : ℝ) * fDel X i (vPartner c i)) := by
    unfold vAngle fDel
    split_ifs with h
    · rw [h]; exact (hψE.add ed).congr (by push_cast; ring)
    · have h' : vSign c i = -1 := (vSign_int c i).resolve_left h
      rw [h']; exact (hψE.sub ed).congr (by push_cast; ring)
  have hΦE := dirT_encl hX (hcrB c) (hrange c hcm)
  rw [← hΦdef] at hΦE
  have b1 := Real.arcsin_le_pi_div_two (rayS w Φ / X.ent i 2)
  have b2 := Real.neg_pi_div_two_le_arcsin (rayS w Φ / X.ent i 2)
  exact lift_sound hT hΦE (by rw [hθdef]; linarith) (by rw [hθdef]; linarith)
    ⟨t, by unfold fDel; linarith⟩ hlo

theorem gradCertQ_spec {B : V9 (Ival α)} {D : ArrData α} {G : V9 (Ival α)}
    (h : gradCertQ B D = some G) :
    (∀ m < D.brk.length, vOk B (allPairB B) (allPairG B (allPairB B)) D m = true) ∧
      D.idx.getD 0 0 = D.idx.getD D.brk.length 0 ∧
      G = V9.ofFn fun i comp =>
        if comp = 2 then
          (B.rr i).mul (((gPart (allPairB B) (allPairG B (allPairB B)) D i (nxt i) comp).add
            (gPart (allPairB B) (allPairG B (allPairB B)) D i (prv i) comp)).add
            (scaleI (cntM B (allPairB B) (allPairG B (allPairB B)) D i +
              if i = D.idx.getD 0 0 then 1 else 0) twoPiIv))
        else (gPart (allPairB B) (allPairG B (allPairB B)) D i (nxt i) comp).add
          (gPart (allPairB B) (allPairG B (allPairB B)) D i (prv i) comp) := by
  unfold gradCertQ at h
  dsimp only at h
  split_ifs at h with h1
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h1
  exact ⟨fun m hm => h1.1 m hm, h1.2, rfl⟩

/-- The integer `Σ_m κ_{m,i} k_{m,i}` of the certificate (`cntM`). -/
def Mof (B0 : V9 (Ival α)) (D : ArrData α) (i : Fin 3) : ℤ :=
  isum (fun m => coefI D m i *
    (vShift (rotQ D.q B0) (allPairB (rotQ D.q B0)) (allPairG (rotQ D.q B0) (allPairB (rotQ D.q B0)))
      D m i).getD 0) D.brk.length

/-- **The identity behind the certificate gradient and value**: for a configuration `x` of the box
there are angles `ψ` such that `G'` encloses the real gradient `gR` of the turned configuration, and
for every velocity `V` the sum of `hasDerivAt_tri3_of_cert` equals `Σ gR · V`. -/
theorem cert_identity {B0 : V9 (Ival α)} {D : ArrData α} (hD : arrCert B0 = some D)
    {G' : V9 (Ival α)} (hG' : gradCertQ (rotQ D.q B0) D = some G') {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ ψ : Fin 3 → Fin 3 → ℝ,
      (∀ i c, Encl (G'.ent i c) (gR (rotRQ D.q x) D ψ (Mof B0 D) i c)) ∧
      ∀ V : V9 ℝ,
        ∑ k ∈ Finset.range (D.brk.length + 1),
          (dsecG0 (val D.zx - (rotRQ D.q x).ent (D.idx.getD k 0) 0)
              (val D.zy - (rotRQ D.q x).ent (D.idx.getD k 0) 1) ((rotRQ D.q x).ent (D.idx.getD k 0) 2)
              (brkFun (rotRQ D.q x) (val D.zx, val D.zy) D.brk (k + 1))
              (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1) (V.ent (D.idx.getD k 0) 2) -
            dsecG0 (val D.zx - (rotRQ D.q x).ent (D.idx.getD k 0) 0)
              (val D.zy - (rotRQ D.q x).ent (D.idx.getD k 0) 1) ((rotRQ D.q x).ent (D.idx.getD k 0) 2)
              (brkFun (rotRQ D.q x) (val D.zx, val D.zy) D.brk k)
              (0 - V.ent (D.idx.getD k 0) 0) (0 - V.ent (D.idx.getD k 0) 1)
              (V.ent (D.idx.getD k 0) 2)) =
          ∑ i, ∑ c, gR (rotRQ D.q x) D ψ (Mof B0 D) i c * V.ent i c := by
  obtain ⟨q, hq⟩ := arrCert_eq hD
  have hDq := arrCertQ_q hq
  obtain ⟨hcrB, hrange, -⟩ := arrCertQ_facts hq
  rw [← hDq] at hcrB hrange
  have hX : InBox (rotQ D.q B0) (rotRQ D.q x) := inBox_rotQ hx D.q
  obtain ⟨hvok, hI, hGdef⟩ := gradCertQ_spec hG'
  have hz : ∀ i, (val D.zx - (rotRQ D.q x).cx i) ^ 2 + (val D.zy - (rotRQ D.q x).cy i) ^ 2 <
      (rotRQ D.q x).rr i ^ 2 := (arrCert_sound hD hx).2.1
  have hψex : ∀ i j : Fin 3, ∃ θ : ℝ, j ≠ i →
      Encl (argW (allPairB (rotQ D.q B0)) i j) θ ∧ ((argW (allPairB (rotQ D.q B0)) i j).ok = true →
        (rotRQ D.q x).cx j - (rotRQ D.q x).cx i = cdist (rotRQ D.q x) i j * Real.cos θ ∧
          (rotRQ D.q x).cy j - (rotRQ D.q x).cy i = cdist (rotRQ D.q x) i j * Real.sin θ) := by
    intro i j
    by_cases hok : (argW (allPairB (rotQ D.q B0)) i j).ok = true
    · by_cases hji : j ≠ i
      · obtain ⟨e1, e2, -⟩ := orEncl_of hX hcrB (Ne.symm hji)
        obtain ⟨-, θ, hθ, p1, p2⟩ := atan2Iv_sound e2 e1 hok
        exact ⟨θ, fun _ => ⟨hθ, fun _ => ⟨p1, p2⟩⟩⟩
      · exact ⟨0, fun h => absurd h hji⟩
    · exact ⟨0, fun _ => ⟨fun h => absurd h hok, fun h => absurd h hok⟩⟩
  choose ψ hψ using hψex
  refine ⟨ψ, ?_, ?_⟩
  · intro i c
    rw [hGdef, ent_ofFn]
    have hp1 := gPart_encl (D := D) (orEncl_of hX hcrB (Ne.symm (nxt_ne i)))
      (hψ i (nxt i) (nxt_ne i)).1 c
    have hp2 := gPart_encl (D := D) (orEncl_of hX hcrB (Ne.symm (prv_ne i)))
      (hψ i (prv i) (prv_ne i)).1 c
    unfold gR
    by_cases hc : c = 2
    · simp only [if_pos hc]
      exact (hX i 2).mul ((hp1.add hp2).add (scaleI_encl twoPiIv_encl _))
    · simp only [if_neg hc]
      exact hp1.add hp2
  · intro V
    have hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
        pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true := by
      intro m hm hab
      have := hvok m hm
      unfold vOk at this
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
      rcases this with h | h
      · exact absurd h hab
      · exact h.1.1
    have hθ : ∀ m < D.brk.length, ∀ i, coefI D m i ≠ 0 →
        brkFun (rotRQ D.q x) (val D.zx, val D.zy) D.brk (m + 1) -
            Real.arcsin (rayS (val D.zx - (rotRQ D.q x).ent i 0, val D.zy - (rotRQ D.q x).ent i 1)
              (brkFun (rotRQ D.q x) (val D.zx, val D.zy) D.brk (m + 1)) / (rotRQ D.q x).ent i 2) =
          ψ i (vPartner (D.brk.getD m 0) i) +
            (vSign (D.brk.getD m 0) i : ℝ) * fDel (rotRQ D.q x) i (vPartner (D.brk.getD m 0) i) +
            2 * Real.pi * ((vShift (rotQ D.q B0) (allPairB (rotQ D.q B0))
              (allPairG (rotQ D.q B0) (allPairB (rotQ D.q B0))) D m i).getD 0 : ℤ) := by
      intro m hm i h0
      have hab : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 := by
        intro e; apply h0; unfold coefI; rw [if_pos e]
      have hi : i = D.idx.getD m 0 ∨ i = D.idx.getD (m + 1) 0 := by
        by_contra hn; push_neg at hn; apply h0; unfold coefI
        rw [if_neg hab, if_neg hn.1, if_neg hn.2]
      have hv := hvok m hm
      unfold vOk at hv
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hv
      have hv' := hv.resolve_left hab
      obtain ⟨⟨hp, hsa⟩, hsb⟩ := hv'
      have hsi : (vShift (rotQ D.q B0) (allPairB (rotQ D.q B0))
          (allPairG (rotQ D.q B0) (allPairB (rotQ D.q B0))) D m i).isSome = true := by
        rcases hi with e | e <;> rw [e]
        · exact hsa
        · exact hsb
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsi
      have hic : i = (crPair (D.brk.getD m 0)).1 ∨ i = (crPair (D.brk.getD m 0)).2 := by
        unfold pairIs at hp
        simp only [Bool.or_eq_true, beq_iff_eq, Prod.ext_iff] at hp
        rcases hi with e | e <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (e.trans h1.symm)
        · exact Or.inr (e.trans h2.symm)
        · exact Or.inr (e.trans h2.symm)
        · exact Or.inl (e.trans h1.symm)
      rw [hk]
      exact theta_eq hX hcrB hrange hz hψ hm hic hk
    exact deriv_sum_eq (X := rotRQ D.q x) (V := V) (zx := val D.zx) (zy := val D.zy)
      (D := D) (ψ := ψ) hI hz (fun c => cross_of_rel hX (hcrB c)) hpair hθ

/-- **Soundness of the certificate gradient.** For every configuration `x` of the box there is a
vector `g`, enclosed by `G`, such that along every differentiable curve of configurations through `x`
that stays in the box near `τ`, the derivative of the three-disc area is `Σ g · velocity`. -/
theorem gradCert0_sound {B0 : V9 (Ival α)} {G : V9 (Ival α)} (hG : gradCert0 B0 = some G)
    {x : V9 ℝ} (hx : InBox B0 x) :
    ∃ g : V9 ℝ, (∀ i c, Encl (G.ent i c) (g.ent i c)) ∧
      ∀ {cfg : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ}, cfg τ = x → (∀ᶠ y in 𝓝 τ, InBox B0 (cfg y)) →
        (∀ i c, HasDerivAt (fun y => (cfg y).ent i c) (v.ent i c) τ) →
        HasDerivAt (fun y => triArea (cfg y)) (∑ i, ∑ c, g.ent i c * v.ent i c) τ := by
  unfold gradCert0 at hG
  split at hG
  · simp at hG
  rename_i D hD
  obtain ⟨G', hG', hGG⟩ := Option.map_eq_some_iff.mp hG
  subst hGG
  obtain ⟨ψ, hE, hId⟩ := cert_identity hD hG' hx
  refine ⟨unrotRQ D.q (V9.ofFn fun i c => gR (rotRQ D.q x) D ψ (Mof B0 D) i c), ?_, ?_⟩
  · apply encl_unrotQ
    intro i c
    rw [ent_ofFn]
    exact hE i c
  · intro cfg v τ hτ hbox hd
    have hder := hasDerivAt_tri3_of_cert hD hbox hd
    rw [hτ] at hder
    refine hder.congr_deriv ((hId (rotRQ D.q v)).trans ?_)
    rw [← dot_rotRQ v D.q]
    simp only [ent_ofFn]

/-! ## The value by Euler's relation -/

/-- The scaling velocity about `z`: `(cᵢ - z, rᵢ)`. -/
def Vz (X : V9 ℝ) (zx zy : ℝ) : V9 ℝ :=
  V9.ofFn fun i c => if c = 0 then X.ent i 0 - zx else if c = 1 then X.ent i 1 - zy else X.ent i 2

theorem secG_eq_Fr (X : V9 ℝ) (zx zy : ℝ) (i : Fin 3) (φ : ℝ) :
    secG (zx - X.ent i 0, zy - X.ent i 1) (X.ent i 2) φ = Fr X (Vz X zx zy) zx zy i φ / 2 := by
  have e0 : (Vz X zx zy).ent i 0 = X.ent i 0 - zx := by unfold Vz; rw [ent_ofFn]; simp
  have e1 : (Vz X zx zy).ent i 1 = X.ent i 1 - zy := by unfold Vz; rw [ent_ofFn]; simp
  have e2 : (Vz X zx zy).ent i 2 = X.ent i 2 := by unfold Vz; rw [ent_ofFn]; simp
  unfold Fr secG radR rayP rayS
  rw [e0, e1, e2]
  ring

/-- **Soundness of the certificate value**: `valCert B` encloses the three-disc area of every
configuration of the box. -/
theorem valCert_sound {B0 : V9 (Ival α)} {A : Ival α} (hA : valCert B0 = some A) {x : V9 ℝ}
    (hx : InBox B0 x) : Encl A (triArea x) := by
  unfold valCert at hA
  split at hA
  · simp at hA
  rename_i D hD
  obtain ⟨G', hG', hAA⟩ := Option.map_eq_some_iff.mp hA
  subst hAA
  obtain ⟨ψ, hE, hId⟩ := cert_identity hD hG' hx
  have hX : InBox (rotQ D.q B0) (rotRQ D.q x) := inBox_rotQ hx D.q
  have harr := arrCert_sound hD hx
  obtain ⟨hpos, hin, h0, hn, hmono, hidx⟩ := harr
  have hsum := tri3_eq_sum_secG hpos hin h0 hn hmono _ hidx
  have hval : triArea x = (∑ i, ∑ c, gR (rotRQ D.q x) D ψ (Mof B0 D) i c *
      (Vz (rotRQ D.q x) (val D.zx) (val D.zy)).ent i c) / 2 := by
    rw [← triArea_rotRQ x D.q]
    unfold triArea
    rw [hsum, ← hId (Vz (rotRQ D.q x) (val D.zx) (val D.zy)), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dsecG0_sub_Fr]
    simp only [csOf, V9.cx, V9.cy, V9.rr]
    rw [secG_eq_Fr, secG_eq_Fr]
    ring
  rw [hval]
  have hv : ∀ i c, Encl (TSPCheckL2.Gap2.Tri.V9.ent (rotQ D.q B0) i c) ((rotRQ D.q x).ent i c) := hX
  have ez : ∀ i, (Vz (rotRQ D.q x) (val D.zx) (val D.zy)).ent i 0 = (rotRQ D.q x).ent i 0 - val D.zx :=
    fun i => by unfold Vz; rw [ent_ofFn]; simp
  have ez1 : ∀ i, (Vz (rotRQ D.q x) (val D.zx) (val D.zy)).ent i 1 = (rotRQ D.q x).ent i 1 - val D.zy :=
    fun i => by unfold Vz; rw [ent_ofFn]; simp
  have ez2 : ∀ i, (Vz (rotRQ D.q x) (val D.zx) (val D.zy)).ent i 2 = (rotRQ D.q x).ent i 2 :=
    fun i => by unfold Vz; rw [ent_ofFn]; simp
  have ht : ∀ i : Fin 3, Encl
      (((((rotQ D.q B0).rr i).mul (G'.ent i 2)).add ((((rotQ D.q B0).cx i).sub (pt D.zx)).mul
        (G'.ent i 0))).add ((((rotQ D.q B0).cy i).sub (pt D.zy)).mul (G'.ent i 1)))
      (∑ c, gR (rotRQ D.q x) D ψ (Mof B0 D) i c * (Vz (rotRQ D.q x) (val D.zx) (val D.zy)).ent i c) := by
    intro i
    rw [Fin.sum_univ_three, ez, ez1, ez2]
    exact (((((hv i 2).mul (hE i 2)).add (((hv i 0).sub (Encl.point D.zx)).mul (hE i 0))).add
      (((hv i 1).sub (Encl.point D.zy)).mul (hE i 1)))).congr (by ring)
  unfold valCertQ
  rw [Fin.sum_univ_three]
  exact ((Encl.ofDyadic 1 1).mul (((ht 0).add (ht 1)).add (ht 2))).congr (by push_cast; ring)

end T3

end Gap2

end

end TSPConstantL2
