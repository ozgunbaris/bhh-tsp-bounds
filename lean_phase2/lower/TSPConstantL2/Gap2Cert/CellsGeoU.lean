/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainRefine

/-!
# G12 (v): semantics of `geomFromBase` for composed functions

The statements of `MainGeoSem` (`geo_val`, `geo_sem1`, `geo_derH`) with every function `F` of the
cell coordinates replaced by `F ∘ x` for a map `x` of the parameter box (the cell map of an
aligned cell), and the `ρ` slot by any function `R` (for aligned cells `ρ(x) · Jac`). The proofs
are those of `MainGeoSem`; only the pointwise facts change (`Good κ c t (x u)`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet jCompose jConst jZero jAdd jSub jScale jMul jRecip jTighten
  capLo0 cap01 raise0 tightenO lensJet triJet triVG v9Of Base Geo GeoC geomFromBase piI zero3)
open TSPCheckL2.Gap2 (badIv unitIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Hypotheses and conclusions -/

/-- Value semantics of base jets for `F ∘ x` (`ρ` slot `R`). -/
structure BaseValU (b : Base α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  r3 : JVal b.r3 (fun u => crd (x u) 0) lo hi
  r2 : JVal b.r2 (fun u => r2F (x u)) lo hi
  w2 : JVal b.w2 (fun u => w2F κ c t (x u)) lo hi
  w3 : JVal b.w3 (fun u => w3F κ c t (x u)) lo hi
  p2x : JVal b.p2x (fun u => p2xF (x u)) lo hi
  p2y : JVal b.p2y (fun u => p2yF (x u)) lo hi
  d23 : JVal b.d23 (fun u => d23F (x u)) lo hi
  rho : JVal b.rho R lo hi

/-- First-order semantics of base jets for `F ∘ x`. -/
structure BaseS1U (b : Base α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  r3 : JSem1 b.r3 (fun u => crd (x u) 0) lo hi
  r2 : JSem1 b.r2 (fun u => r2F (x u)) lo hi
  w2 : JSem1 b.w2 (fun u => w2F κ c t (x u)) lo hi
  w3 : JSem1 b.w3 (fun u => w3F κ c t (x u)) lo hi
  p2x : JSem1 b.p2x (fun u => p2xF (x u)) lo hi
  p2y : JSem1 b.p2y (fun u => p2yF (x u)) lo hi
  d23 : JSem1 b.d23 (fun u => d23F (x u)) lo hi
  rho : JSem1 b.rho R lo hi

/-- Second-derivative rows of base jets for `F ∘ x`. -/
structure BaseDHU (b : Base α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  r3 : JDerH b.r3 (fun u => crd (x u) 0) lo hi
  r2 : JDerH b.r2 (fun u => r2F (x u)) lo hi
  w2 : JDerH b.w2 (fun u => w2F κ c t (x u)) lo hi
  w3 : JDerH b.w3 (fun u => w3F κ c t (x u)) lo hi
  p2x : JDerH b.p2x (fun u => p2xF (x u)) lo hi
  p2y : JDerH b.p2y (fun u => p2yF (x u)) lo hi
  d23 : JDerH b.d23 (fun u => d23F (x u)) lo hi
  rho : JDerH b.rho R lo hi

/-- Centre data of `geomFromBase` for `F ∘ x`. -/
structure GeoCOKU (C : Option (GeoC α)) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ)
    (lo hi : Fin 3 → ℝ) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Prop where
  p2x : CentreOK (C.map (·.p2x)) (fun u => p2xF (x u)) lo hi hw
  p2y : CentreOK (C.map (·.p2y)) (fun u => p2yF (x u)) lo hi hw
  d23 : CentreOK (C.map (·.d23)) (fun u => d23F (x u)) lo hi hw
  rho : CentreOK (C.map (·.rho)) R lo hi hw
  b2o : CentreOK (C.map (·.b2o)) (fun u => b2oF κ c t (x u)) lo hi hw
  b3o : CentreOK (C.map (·.b3o)) (fun u => b3oF κ c t (x u)) lo hi hw
  b23 : CentreOK (C.map (·.b23)) (fun u => b23F κ c t (x u)) lo hi hw
  q2 : CentreOK (C.map (·.q2)) (fun u => q2F κ c t (x u)) lo hi hw
  q3 : CentreOK (C.map (·.q3)) (fun u => q3F κ c t (x u)) lo hi hw
  b23o : CentreOK (C.map (·.b23o)) (fun u => b23oF κ c t (x u)) lo hi hw
  q23 : CentreOK (C.map (·.q23)) (fun u => q23F κ c t (x u)) lo hi hw
  U : CentreOK (C.map (·.U)) (fun u => UF κ c t (x u)) lo hi hw
  a2 : CentreOK (C.map (·.a2)) (fun u => a2F κ c t (x u)) lo hi hw
  a3 : CentreOK (C.map (·.a3)) (fun u => a3F κ c t (x u)) lo hi hw
  pi00 : CentreOK (C.map (·.pi00)) (fun u => piF κ c t 0 (x u)) lo hi hw
  pi10 : CentreOK (C.map (·.pi10)) (fun u => piF κ c t 1 (x u)) lo hi hw
  pi01 : CentreOK (C.map (·.pi01)) (fun u => piF κ c t 2 (x u)) lo hi hw
  pi11 : CentreOK (C.map (·.pi11)) (fun u => piF κ c t 3 (x u)) lo hi hw

/-- Value semantics of the fields of a `Geo` for `F ∘ x`. -/
structure GeoValU (X : Geo α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  p2x : JVal X.b.p2x (fun u => p2xF (x u)) lo hi
  p2y : JVal X.b.p2y (fun u => p2yF (x u)) lo hi
  d23 : JVal X.b.d23 (fun u => d23F (x u)) lo hi
  rho : JVal X.b.rho R lo hi
  b2o : JVal X.b2o (fun u => b2oF κ c t (x u)) lo hi
  b3o : JVal X.b3o (fun u => b3oF κ c t (x u)) lo hi
  b23 : JVal X.b23 (fun u => b23F κ c t (x u)) lo hi
  q2 : JVal X.q2 (fun u => q2F κ c t (x u)) lo hi
  q3 : JVal X.q3 (fun u => q3F κ c t (x u)) lo hi
  b23o : JVal X.b23o (fun u => b23oF κ c t (x u)) lo hi
  q23 : JVal X.q23 (fun u => q23F κ c t (x u)) lo hi
  U : JVal X.U (fun u => UF κ c t (x u)) lo hi
  a2 : JVal X.a2 (fun u => a2F κ c t (x u)) lo hi
  a3 : JVal X.a3 (fun u => a3F κ c t (x u)) lo hi
  pi : ∀ i, JVal (piJ X i) (fun u => piF κ c t i (x u)) lo hi

/-- First-order semantics of the fields of a `Geo` for `F ∘ x`. -/
structure GeoS1U (X : Geo α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  b : BaseS1U X.b κ c t x R lo hi
  b2o : JSem1 X.b2o (fun u => b2oF κ c t (x u)) lo hi
  b3o : JSem1 X.b3o (fun u => b3oF κ c t (x u)) lo hi
  b23 : JSem1 X.b23 (fun u => b23F κ c t (x u)) lo hi
  q2 : JSem1 X.q2 (fun u => q2F κ c t (x u)) lo hi
  q3 : JSem1 X.q3 (fun u => q3F κ c t (x u)) lo hi
  b23o : JSem1 X.b23o (fun u => b23oF κ c t (x u)) lo hi
  q23 : JSem1 X.q23 (fun u => q23F κ c t (x u)) lo hi
  U : JSem1 X.U (fun u => UF κ c t (x u)) lo hi
  a2 : JSem1 X.a2 (fun u => a2F κ c t (x u)) lo hi
  a3 : JSem1 X.a3 (fun u => a3F κ c t (x u)) lo hi
  pi : ∀ i, JSem1 (piJ X i) (fun u => piF κ c t i (x u)) lo hi

/-- Second-derivative rows of the same fields. -/
structure GeoDHU (X : Geo α) (κ c t : ℝ) (x : P3 → P3) (R : P3 → ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  rho : JDerH X.b.rho R lo hi
  U : JDerH X.U (fun u => UF κ c t (x u)) lo hi
  a2 : JDerH X.a2 (fun u => a2F κ c t (x u)) lo hi
  a3 : JDerH X.a3 (fun u => a3F κ c t (x u)) lo hi
  pi : ∀ i, JDerH (piJ X i) (fun u => piF κ c t i (x u)) lo hi

/-! ## Value semantics (no centre data) -/

section Val

variable {κ c t : ℝ} {x : P3 → P3} {R : P3 → ℝ} {lo hi : Fin 3 → ℝ}

theorem xbJ_valU {b : Base α} (hb : BaseValU b κ c t x R lo hi) :
    ∀ k, JVal (xbJ b k) (fun u => xbF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_val Encl.zero lo hi
  · exact hb.w3
  · exact jConst_val Encl.zero lo hi
  · exact jConst_val Encl.zero lo hi
  · exact hb.r3

theorem xqJ_valU {b : Base α} (hb : BaseValU b κ c t x R lo hi) :
    ∀ k, JVal (xqJ b k) (fun u => xqF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact jConst_val Encl.zero lo hi
  · exact jConst_val Encl.zero lo hi
  · exact hb.r2
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_val Encl.zero lo hi
  · exact hb.w3

/-- **Values of `geomFromBase` without centre data**, composed functions. -/
theorem geo_valU (hAG : TriAGHyp α) (order : Nat) (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    {b0 : Base α} (hb : BaseValU b0 κ c t x R lo hi) (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q)) :
    GeoValU (geomFromBase order none hw b0) κ c t x R lo hi := by
  have bT : BaseValU (baseT none hw b0) κ c t x R lo hi := hb
  have l1 : JVal (geomFromBase order none hw b0).b2o (fun u => b2oF κ c t (x u)) lo hi := by
    rw [geo_b2o]; exact lensJet_val order hb.r2 hb.r3 hb.w2 fun q hq => (hG q hq).r2.le
  have l2 : JVal (geomFromBase order none hw b0).b3o (fun u => b3oF κ c t (x u)) lo hi := by
    rw [geo_b3o]; exact lensJet_val order hb.r3 hb.r3 hb.w3 fun q hq => (hG q hq).r3
  have l3 : JVal (geomFromBase order none hw b0).b23 (fun u => b23F κ c t (x u)) lo hi := by
    rw [geo_b23]; exact lensJet_val order bT.d23 hb.w2 hb.w3 fun q _ => good_d23_nonneg _
  have l4 : JVal (geomFromBase order none hw b0).q2 (fun u => q2F κ c t (x u)) lo hi := by
    rw [geo_q2]; exact lensJet_val order hb.r2 hb.r2 hb.w2 fun q hq => (hG q hq).r2.le
  have l5 : JVal (geomFromBase order none hw b0).q3 (fun u => q3F κ c t (x u)) lo hi := by
    rw [geo_q3]; exact lensJet_val order hb.r3 hb.r2 hb.w3 fun q hq => (hG q hq).r3
  have tb : JVal (geomFromBase order none hw b0).b23o (fun u => b23oF κ c t (x u)) lo hi := by
    rw [geo_b23o]; exact triJet_val order hAG (xbJ_valU bT)
  have tq : JVal (geomFromBase order none hw b0).q23 (fun u => q23F κ c t (x u)) lo hi := by
    rw [geo_q23]; exact triJet_val order hAG (xqJ_valU bT)
  have hU : JVal (geomFromBase order none hw b0).U (fun u => UF κ c t (x u)) lo hi := by
    rw [geo_U]
    exact capLo0_val (jSub_val l3 tb) fun q hq => UF_nonneg (hG q hq)
  have ha2 : JVal (geomFromBase order none hw b0).a2 (fun u => a2F κ c t (x u)) lo hi := by
    rw [geo_a2]
    exact capLo0_val (jSub_val (jSub_val (jScale_val piI_encl (jMul_val order hb.w2 hb.w2)) l1) hU)
      fun q hq => a2F_nonneg (hG q hq)
  have ha3 : JVal (geomFromBase order none hw b0).a3 (fun u => a3F κ c t (x u)) lo hi := by
    rw [geo_a3]
    exact capLo0_val (jSub_val (jSub_val (jScale_val piI_encl (jMul_val order hb.w3 hb.w3)) l2) hU)
      fun q hq => a3F_nonneg (hG q hq)
  have hR : JVal (recJ order b0) (fun q => 1 / d1F (x q)) lo hi :=
    jRecip_val order (jScale_val piI_encl (jMul_val 2 hb.r2 hb.r2))
  have hpi : ∀ i, JVal (piJ (geomFromBase order none hw b0) i) (fun u => piF κ c t i (x u))
      lo hi := by
    intro i
    fin_cases i
    · show JVal (geomFromBase order none hw b0).pi00 _ lo hi
      rw [geo_pi00]
      exact cap01_val (jSub_val (jConst_val Encl.one lo hi)
        (jMul_val order (jSub_val (jAdd_val l4 l5) tq) hR)) fun q hq => piF_mem (hG q hq) 0
    · show JVal (geomFromBase order none hw b0).pi10 _ lo hi
      rw [geo_pi10]
      exact cap01_val (jMul_val order (jSub_val l4 tq) hR) fun q hq => piF_mem (hG q hq) 1
    · show JVal (geomFromBase order none hw b0).pi01 _ lo hi
      rw [geo_pi01]
      exact cap01_val (jMul_val order (jSub_val l5 tq) hR) fun q hq => piF_mem (hG q hq) 2
    · show JVal (geomFromBase order none hw b0).pi11 _ lo hi
      rw [geo_pi11]
      exact cap01_val (jMul_val order tq hR) fun q hq => piF_mem (hG q hq) 3
  exact ⟨hb.p2x, hb.p2y, hb.d23, hb.rho, l1, l2, l3, l4, l5, tb, tq, hU, ha2, ha3, hpi⟩

end Val

/-! ## First order with centre data -/

section S1

variable {κ c t : ℝ} {x : P3 → P3} {R : P3 → ℝ} {lo hi : Fin 3 → ℝ}

theorem xbJ_sem1U {b : Base α} (hb : BaseS1U b κ c t x R lo hi) :
    ∀ k, JSem1 (xbJ b k) (fun u => xbF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_sem Encl.zero lo hi
  · exact hb.w3
  · exact jConst_sem Encl.zero lo hi
  · exact jConst_sem Encl.zero lo hi
  · exact hb.r3

theorem xqJ_sem1U {b : Base α} (hb : BaseS1U b κ c t x R lo hi) :
    ∀ k, JSem1 (xqJ b k) (fun u => xqF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact jConst_sem Encl.zero lo hi
  · exact jConst_sem Encl.zero lo hi
  · exact hb.r2
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_sem Encl.zero lo hi
  · exact hb.w3

theorem xbJ_derHU {b : Base α} (hb : BaseDHU b κ c t x R lo hi) :
    ∀ k, JDerH (xbJ b k) (fun u => xbF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_derH 0 lo hi
  · exact hb.w3
  · exact jConst_derH 0 lo hi
  · exact jConst_derH 0 lo hi
  · exact hb.r3

theorem xqJ_derHU {b : Base α} (hb : BaseDHU b κ c t x R lo hi) :
    ∀ k, JDerH (xqJ b k) (fun u => xqF κ c t k (x u)) lo hi := by
  intro k
  fin_cases k
  · exact jConst_derH 0 lo hi
  · exact jConst_derH 0 lo hi
  · exact hb.r2
  · exact hb.p2x
  · exact hb.p2y
  · exact hb.w2
  · exact hb.r3
  · exact jConst_derH 0 lo hi
  · exact hb.w3

/-- **First-order semantics of `geomFromBase`** with centre data, composed functions. -/
theorem geo_sem1U (hAG : TriAGHyp α) (order : Nat) {C : Option (GeoC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {b0 : Base α} (hb : BaseS1U b0 κ c t x R lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q)) (hC : GeoCOKU C κ c t x R lo hi hw) :
    GeoS1U (geomFromBase order C hw b0) κ c t x R lo hi := by
  have bT : BaseS1U (baseT C hw b0) κ c t x R lo hi :=
    ⟨hb.r3, hb.r2, hb.w2, hb.w3, tightenO_sem hb.p2x hC.p2x, tightenO_sem hb.p2y hC.p2y,
      tightenO_sem hb.d23 hC.d23, tightenO_sem hb.rho hC.rho⟩
  have l1 : JSem1 (geomFromBase order C hw b0).b2o (fun u => b2oF κ c t (x u)) lo hi := by
    rw [geo_b2o]
    exact finO_sem (lensJet_sem1 order hb.r2 hb.r3 hb.w2 fun q hq => (hG q hq).r2.le)
      (fun q _ => lens_nonneg _ _ _) hC.b2o
  have l2 : JSem1 (geomFromBase order C hw b0).b3o (fun u => b3oF κ c t (x u)) lo hi := by
    rw [geo_b3o]
    exact finO_sem (lensJet_sem1 order hb.r3 hb.r3 hb.w3 fun q hq => (hG q hq).r3)
      (fun q _ => lens_nonneg _ _ _) hC.b3o
  have l3 : JSem1 (geomFromBase order C hw b0).b23 (fun u => b23F κ c t (x u)) lo hi := by
    rw [geo_b23]
    exact finO_sem (lensJet_sem1 order bT.d23 hb.w2 hb.w3 fun q _ => good_d23_nonneg _)
      (fun q _ => lens_nonneg _ _ _) hC.b23
  have l4 : JSem1 (geomFromBase order C hw b0).q2 (fun u => q2F κ c t (x u)) lo hi := by
    rw [geo_q2]
    exact finO_sem (lensJet_sem1 order hb.r2 hb.r2 hb.w2 fun q hq => (hG q hq).r2.le)
      (fun q _ => lens_nonneg _ _ _) hC.q2
  have l5 : JSem1 (geomFromBase order C hw b0).q3 (fun u => q3F κ c t (x u)) lo hi := by
    rw [geo_q3]
    exact finO_sem (lensJet_sem1 order hb.r3 hb.r2 hb.w3 fun q hq => (hG q hq).r3)
      (fun q _ => lens_nonneg _ _ _) hC.q3
  have tb : JSem1 (geomFromBase order C hw b0).b23o (fun u => b23oF κ c t (x u)) lo hi := by
    rw [geo_b23o]
    exact finO_sem (triJet_sem1 order hAG (xbJ_sem1U bT)) (fun q _ => b23oF_nonneg _) hC.b23o
  have tq : JSem1 (geomFromBase order C hw b0).q23 (fun u => q23F κ c t (x u)) lo hi := by
    rw [geo_q23]
    exact finO_sem (triJet_sem1 order hAG (xqJ_sem1U bT)) (fun q _ => q23F_nonneg _) hC.q23
  have hU : JSem1 (geomFromBase order C hw b0).U (fun u => UF κ c t (x u)) lo hi := by
    rw [geo_U]
    exact tightenO_sem (capLo0_sem (jSub_sem l3 tb) fun q hq => UF_nonneg (hG q hq)) hC.U
  have ha2 : JSem1 (geomFromBase order C hw b0).a2 (fun u => a2F κ c t (x u)) lo hi := by
    rw [geo_a2]
    exact tightenO_sem (capLo0_sem (jSub_sem (jSub_sem (jScale_sem piI_encl
      (jMul_sem order hb.w2 hb.w2)) l1) hU) fun q hq => a2F_nonneg (hG q hq)) hC.a2
  have ha3 : JSem1 (geomFromBase order C hw b0).a3 (fun u => a3F κ c t (x u)) lo hi := by
    rw [geo_a3]
    exact tightenO_sem (capLo0_sem (jSub_sem (jSub_sem (jScale_sem piI_encl
      (jMul_sem order hb.w3 hb.w3)) l2) hU) fun q hq => a3F_nonneg (hG q hq)) hC.a3
  have hR : JSem1 (recJ order b0) (fun q => 1 / d1F (x q)) lo hi :=
    jRecip_sem order (jScale_sem piI_encl (jMul_sem 2 hb.r2 hb.r2)) fun q hq => d1F_pos (hG q hq)
  have hpi : ∀ i, JSem1 (piJ (geomFromBase order C hw b0) i) (fun u => piF κ c t i (x u))
      lo hi := by
    intro i
    fin_cases i
    · show JSem1 (geomFromBase order C hw b0).pi00 _ lo hi
      rw [geo_pi00]
      exact frO_sem (jSub_sem (jConst_sem Encl.one lo hi)
        (jMul_sem order (jSub_sem (jAdd_sem l4 l5) tq) hR)) (fun q hq => piF_mem (hG q hq) 0)
        hC.pi00
    · show JSem1 (geomFromBase order C hw b0).pi10 _ lo hi
      rw [geo_pi10]
      exact frO_sem (jMul_sem order (jSub_sem l4 tq) hR) (fun q hq => piF_mem (hG q hq) 1) hC.pi10
    · show JSem1 (geomFromBase order C hw b0).pi01 _ lo hi
      rw [geo_pi01]
      exact frO_sem (jMul_sem order (jSub_sem l5 tq) hR) (fun q hq => piF_mem (hG q hq) 2) hC.pi01
    · show JSem1 (geomFromBase order C hw b0).pi11 _ lo hi
      rw [geo_pi11]
      exact frO_sem (jMul_sem order tq hR) (fun q hq => piF_mem (hG q hq) 3) hC.pi11
  exact ⟨bT, l1, l2, l3, l4, l5, tb, tq, hU, ha2, ha3, hpi⟩

/-- **Second-derivative rows of `geomFromBase`**, composed functions. -/
theorem geo_derHU (hH : TriHessHyp α) (order : Nat) {C : Option (GeoC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {b0 : Base α}
    (hS : GeoS1U (geomFromBase order C hw b0) κ c t x R lo hi) (hb : BaseDHU b0 κ c t x R lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q)) :
    GeoDHU (geomFromBase order C hw b0) κ c t x R lo hi := by
  have bT : BaseDHU (baseT C hw b0) κ c t x R lo hi :=
    ⟨hb.r3, hb.r2, hb.w2, hb.w3, tightenO_derH hb.p2x _ hw, tightenO_derH hb.p2y _ hw,
      tightenO_derH hb.d23 _ hw, tightenO_derH hb.rho _ hw⟩
  have vb : BaseValU (baseT C hw b0) κ c t x R lo hi :=
    ⟨hS.b.r3.1, hS.b.r2.1, hS.b.w2.1, hS.b.w3.1, hS.b.p2x.1, hS.b.p2y.1, hS.b.d23.1, hS.b.rho.1⟩
  have l1 : JDerH (geomFromBase order C hw b0).b2o (fun u => b2oF κ c t (x u)) lo hi := by
    rw [geo_b2o]
    exact finO_derH (lensJet_derH order vb.r2 vb.r3 vb.w2 hb.r2 hb.r3 hb.w2) _ hw
  have l2 : JDerH (geomFromBase order C hw b0).b3o (fun u => b3oF κ c t (x u)) lo hi := by
    rw [geo_b3o]
    exact finO_derH (lensJet_derH order vb.r3 vb.r3 vb.w3 hb.r3 hb.r3 hb.w3) _ hw
  have l3 : JDerH (geomFromBase order C hw b0).b23 (fun u => b23F κ c t (x u)) lo hi := by
    rw [geo_b23]
    exact finO_derH (lensJet_derH order vb.d23 vb.w2 vb.w3 bT.d23 hb.w2 hb.w3) _ hw
  have l4 : JDerH (geomFromBase order C hw b0).q2 (fun u => q2F κ c t (x u)) lo hi := by
    rw [geo_q2]
    exact finO_derH (lensJet_derH order vb.r2 vb.r2 vb.w2 hb.r2 hb.r2 hb.w2) _ hw
  have l5 : JDerH (geomFromBase order C hw b0).q3 (fun u => q3F κ c t (x u)) lo hi := by
    rw [geo_q3]
    exact finO_derH (lensJet_derH order vb.r3 vb.r2 vb.w3 hb.r3 hb.r2 hb.w3) _ hw
  have tb : JDerH (geomFromBase order C hw b0).b23o (fun u => b23oF κ c t (x u)) lo hi := by
    rw [geo_b23o]
    exact finO_derH (triJet_derH order hH (xbJ_valU vb) (xbJ_derHU bT)) _ hw
  have tq : JDerH (geomFromBase order C hw b0).q23 (fun u => q23F κ c t (x u)) lo hi := by
    rw [geo_q23]
    exact finO_derH (triJet_derH order hH (xqJ_valU vb) (xqJ_derHU bT)) _ hw
  have hU : JDerH (geomFromBase order C hw b0).U (fun u => UF κ c t (x u)) lo hi := by
    rw [geo_U]
    exact tightenO_derH (capLo0_derH (jSub_derH l3 tb)) _ hw
  have ha2 : JDerH (geomFromBase order C hw b0).a2 (fun u => a2F κ c t (x u)) lo hi := by
    rw [geo_a2]
    exact tightenO_derH (capLo0_derH (jSub_derH (jSub_derH (jScale_derH piI_encl
      (jMul_derH order vb.w2 vb.w2 hb.w2 hb.w2)) l1) hU)) _ hw
  have ha3 : JDerH (geomFromBase order C hw b0).a3 (fun u => a3F κ c t (x u)) lo hi := by
    rw [geo_a3]
    exact tightenO_derH (capLo0_derH (jSub_derH (jSub_derH (jScale_derH piI_encl
      (jMul_derH order vb.w3 vb.w3 hb.w3 hb.w3)) l2) hU)) _ hw
  have vD : JVal (jScale piI (jMul 2 b0.r2 b0.r2)) (fun u => d1F (x u)) lo hi :=
    jScale_val piI_encl (jMul_val 2 vb.r2 vb.r2)
  have hR : JDerH (recJ order b0) (fun q => 1 / d1F (x q)) lo hi :=
    jRecip_derH order vD (jScale_derH piI_encl (jMul_derH 2 vb.r2 vb.r2 hb.r2 hb.r2))
      fun q hq => d1F_pos (hG q hq)
  have vR : JVal (recJ order b0) (fun q => 1 / d1F (x q)) lo hi := jRecip_val order vD
  have v4 := hS.q2.1
  have v5 := hS.q3.1
  have vq := hS.q23.1
  have hpi : ∀ i, JDerH (piJ (geomFromBase order C hw b0) i) (fun u => piF κ c t i (x u))
      lo hi := by
    intro i
    fin_cases i
    · show JDerH (geomFromBase order C hw b0).pi00 _ lo hi
      rw [geo_pi00]
      exact frO_derH (jSub_derH (jConst_derH 1 lo hi) (jMul_derH order
        (jSub_val (jAdd_val v4 v5) vq) vR (jSub_derH (jAdd_derH l4 l5) tq) hR)) _ hw
    · show JDerH (geomFromBase order C hw b0).pi10 _ lo hi
      rw [geo_pi10]
      exact frO_derH (jMul_derH order (jSub_val v4 vq) vR (jSub_derH l4 tq) hR) _ hw
    · show JDerH (geomFromBase order C hw b0).pi01 _ lo hi
      rw [geo_pi01]
      exact frO_derH (jMul_derH order (jSub_val v5 vq) vR (jSub_derH l5 tq) hR) _ hw
    · show JDerH (geomFromBase order C hw b0).pi11 _ lo hi
      rw [geo_pi11]
      exact frO_derH (jMul_derH order vq vR tq hR) _ hw
  exact ⟨bT.rho, hU, ha2, ha3, hpi⟩

end S1

end MainCell

end

end Gap2

end TSPConstantL2
