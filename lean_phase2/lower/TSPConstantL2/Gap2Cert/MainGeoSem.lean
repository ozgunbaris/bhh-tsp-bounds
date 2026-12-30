/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainIdent
import TSPConstantL2.Gap2Cert.MainLens2

/-!
# G12 (iv): semantics of `geomFromBase`

`geomFromBase order C hw b0` (`TSPCheckL2/Gap2/MainGeom.lean`) computes the lens, three-disc,
atom-mean and pattern-fraction jets from base jets `b0`. With base jets that enclose
`r₃, r₂, w₂, w₃, p₂, d₂₃, ρ` on a box of `Good` points (`MainIdent`):

* `geo_val`: without centre data (`C = none`, used by `pointEval` at order `0` on the tiny box
  around the centre), every value row encloses its real function (`GeoVal`);
* `geo_sem1`: with centre data that enclose the functions at a point of the box (`GeoCOK`), the
  jets have first-order semantics (`GeoS1`);
* `geo_derH`: their certified second-derivative rows are valid (`GeoDH`).

The value rules `jAdd_val`, …, `lensJet_val`, `triJet_val` need only the value rows of the
inputs, so they hold on boxes of zero width.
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

/-! ## Value rules -/

theorem jConst_val {I : Ival α} {c : ℝ} (hI : Encl I c) (lo hi : Fin 3 → ℝ) :
    JVal (jConst I) (fun _ => c) lo hi := fun _ _ => hI

theorem jAdd_val {A B : Jet α} {f g : P3 → ℝ} {lo hi : Fin 3 → ℝ} (hA : JVal A f lo hi)
    (hB : JVal B g lo hi) : JVal (jAdd A B) (fun q => f q + g q) lo hi :=
  fun q hq => (hA q hq).add (hB q hq)

theorem jSub_val {A B : Jet α} {f g : P3 → ℝ} {lo hi : Fin 3 → ℝ} (hA : JVal A f lo hi)
    (hB : JVal B g lo hi) : JVal (jSub A B) (fun q => f q - g q) lo hi :=
  fun q hq => (hA q hq).sub (hB q hq)

theorem jScale_val {c : Ival α} {κ : ℝ} (hc : Encl c κ) {A : Jet α} {f : P3 → ℝ}
    {lo hi : Fin 3 → ℝ} (hA : JVal A f lo hi) : JVal (jScale c A) (fun q => κ * f q) lo hi :=
  fun q hq => hc.mul (hA q hq)

theorem jMul_val (o : Nat) {A B : Jet α} {f g : P3 → ℝ} {lo hi : Fin 3 → ℝ} (hA : JVal A f lo hi)
    (hB : JVal B g lo hi) : JVal (jMul o A B) (fun q => f q * g q) lo hi :=
  fun q hq => by rw [jMul_v]; exact (hA q hq).mul (hB q hq)

theorem jRecip_val (o : Nat) {A : Jet α} {f : P3 → ℝ} {lo hi : Fin 3 → ℝ} (hA : JVal A f lo hi) :
    JVal (jRecip o A) (fun q => 1 / f q) lo hi :=
  fun q hq => by rw [jRecip_v]; exact Encl.one.div (hA q hq)

theorem capLo0_val {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JVal o F lo hi)
    (h0 : ∀ q ∈ cbox lo hi, 0 ≤ F q) : JVal (capLo0 o) F lo hi := fun q hq => by
  have e : (capLo0 o).v = raise0 o.v := by unfold capLo0 raise0; split_ifs <;> rfl
  rw [e]
  exact raise0_encl (ho q hq) (h0 q hq)

theorem cap01_val {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JVal o F lo hi)
    (h01 : ∀ q ∈ cbox lo hi, 0 ≤ F q ∧ F q ≤ 1) : JVal (cap01 o) F lo hi := fun q hq => by
  have hu := unitIv_encl (α := α) (h01 q hq).1 (h01 q hq).2
  show Encl (if o.v.ok = true then o.v.meet unitIv else unitIv) (F q)
  split_ifs
  · exact (ho q hq).meet hu
  · exact hu

theorem JSem1.of_eq {J : Jet α} {F G : P3 → ℝ} {lo hi : Fin 3 → ℝ} (h : JSem1 J F lo hi)
    (e : ∀ q, F q = G q) : JSem1 J G lo hi := by
  have : F = G := funext e
  exact this ▸ h

theorem JVal.of_eq {J : Jet α} {F G : P3 → ℝ} {lo hi : Fin 3 → ℝ} (h : JVal J F lo hi)
    (e : ∀ q, F q = G q) : JVal J G lo hi := by
  have : F = G := funext e
  exact this ▸ h

theorem JVal.mono {J : Jet α} {F : P3 → ℝ} {lo hi lo' hi' : Fin 3 → ℝ} (h : JVal J F lo hi)
    (hs : SubBox lo hi lo' hi') : JVal J F lo' hi' := fun q hq => h q (cbox_mono hs hq)

theorem JDerH.mono {J : Jet α} {F : P3 → ℝ} {lo hi lo' hi' : Fin 3 → ℝ} (h : JDerH J F lo hi)
    (hs : SubBox lo hi lo' hi') : JDerH J F lo' hi' := by
  intro i hi q hq
  obtain ⟨D1, D2, hD⟩ := h i hi q (cbox_mono hs hq)
  exact ⟨D1, D2, fun t ht => hD t ⟨(hs i).1.trans_lt ht.1, ht.2.trans_le (hs i).2⟩⟩

/-- The value row raised to `0` (`fq` of `hJets`). -/
theorem raise0J_sem1 {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JSem1 o F lo hi)
    (h0 : ∀ q ∈ cbox lo hi, 0 ≤ F q) : JSem1 (⟨raise0 o.v, o.g, o.h⟩ : Jet α) F lo hi :=
  ⟨fun q hq => raise0_encl (ho.1 q hq) (h0 q hq), ho.2⟩

theorem raise0J_val {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JVal o F lo hi)
    (h0 : ∀ q ∈ cbox lo hi, 0 ≤ F q) : JVal (⟨raise0 o.v, o.g, o.h⟩ : Jet α) F lo hi :=
  fun q hq => raise0_encl (ho q hq) (h0 q hq)

theorem raise0J_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi) :
    JDerH (⟨raise0 o.v, o.g, o.h⟩ : Jet α) F lo hi :=
  derH_of_rows ho rfl rfl

omit [DirArithModel α] in
theorem cap01_h (o : Jet α) : (cap01 o).h = o.h := rfl

theorem cap01_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi) :
    JDerH (cap01 o) F lo hi := derH_of_rows ho rfl rfl

theorem capLo0_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi) :
    JDerH (capLo0 o) F lo hi := derH_of_rows ho (capLo0_g o) (capLo0_h o)

theorem tightenO_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi)
    (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    JDerH (tightenO o c hw) F lo hi := derH_of_rows ho (tightenO_g o c hw) (tightenO_h o c hw)

omit [DirArithModel α] in
theorem tightenO_none (o : Jet α) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : tightenO o none hw = o :=
  rfl

/-- **Value of the lens jet**, from the value rows of the inputs. -/
theorem lensJet_val (order : Nat) {d a b : Jet α} {D A Bf : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (hd : JVal d D lo hi) (ha : JVal a A lo hi) (hb : JVal b Bf lo hi)
    (hD0 : ∀ q ∈ cbox lo hi, 0 ≤ D q) :
    JVal (lensJet order d a b).1 (fun q => lens (A q) (Bf q) (D q)) lo hi := by
  intro q hq
  have hv : Encl (if d.v.ok && a.v.ok && b.v.ok then
      raise0 (TSPCheckL2.Gap2.LensJ.lensValIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi)
      else badIv) (lens (A q) (Bf q) (D q)) := by
    split_ifs with hok
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨o0, o1⟩, o2⟩ := hok
      obtain ⟨-, -, l0, u0⟩ := hd q hq o0
      obtain ⟨-, -, l1, u1⟩ := ha q hq o1
      obtain ⟨-, -, l2, u2⟩ := hb q hq o2
      exact raise0_encl (Lens.lensValIv_sound (hD0 q hq) (fun _ => l0) u0 ⟨l1, u1⟩ ⟨l2, u2⟩)
        (lens_nonneg _ _ _)
    · exact Encl.of_not_ok rfl
  unfold lensJet
  dsimp only
  generalize (if d.v.ok && a.v.ok && b.v.ok then
      raise0 (TSPCheckL2.Gap2.LensJ.lensValIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi)
      else badIv) = V at hv ⊢
  split_ifs <;> (rw [jCompose_v]; exact hv)

/-- **Value of the three-disc jet**, from the value rows of the inputs. -/
theorem triJet_val (order : Nat) (hAG : TriAGHyp α) {X : Fin 9 → Jet α}
    {Fs : Fin 9 → P3 → ℝ} {lo hi : Fin 3 → ℝ} (hX : ∀ k, JVal (X k) (Fs k) lo hi) :
    JVal (triJet order X).1 (fun q => triΦ fun k => Fs k q) lo hi := by
  intro q hq
  have hin : T3.InBox (v9Of X) (toV9 fun k => Fs k q) := (inBox_iff X _).2 fun k => hX k q hq
  have hval : Encl (raise0 (triVG (v9Of X)).1) (triΦ fun k => Fs k q) :=
    raise0_encl (triVG_val hAG _ hin) (triArea_nonneg _)
  unfold triJet
  dsimp only
  by_cases h1 : order < 1
  · simp only [h1, ↓reduceIte]
    rw [jCompose_v]
    refine raise0_encl ?_ (triArea_nonneg _)
    split
    · split
      · rename_i A hA
        exact T3.valMV_sound hA hin
      · exact hAG.1 _ _ hin
    · exact hAG.1 _ _ hin
  simp only [h1, ↓reduceIte]
  generalize raise0 (triVG (v9Of X)).1 = V at hval ⊢
  split_ifs <;> (try split) <;> (rw [jCompose_v]; exact hval)

/-! ## The field equations of `geomFromBase` -/

/-- The `fin` of `geomFromBase`: the mean-value form and the cap at `0` when a centre is given. -/
def finO (o : Jet α) (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Jet α :=
  match c with
  | some cv => capLo0 (jTighten o cv hw)
  | none => o

/-- The `fr` of `geomFromBase`. -/
def frO (o : Jet α) (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Jet α :=
  cap01 (tightenO o c hw)

/-- The tightened base jets. -/
def baseT (C : Option (GeoC α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (b0 : Base α) : Base α :=
  { b0 with
    p2x := tightenO b0.p2x (C.map (·.p2x)) hw
    p2y := tightenO b0.p2y (C.map (·.p2y)) hw
    d23 := tightenO b0.d23 (C.map (·.d23)) hw
    rho := tightenO b0.rho (C.map (·.rho)) hw }

/-- The input jets of `|B₂ ∩ B₃ ∩ O|`. -/
def xbJ (b : Base α) : Fin 9 → Jet α := fun k =>
  match k with
  | 0 => b.p2x | 1 => b.p2y | 2 => b.w2 | 3 => b.r3 | 4 => jZero | 5 => b.w3 | 6 => jZero
  | 7 => jZero | 8 => b.r3

/-- The input jets of `|D₁ ∩ B₂ ∩ B₃|`. -/
def xqJ (b : Base α) : Fin 9 → Jet α := fun k =>
  match k with
  | 0 => jZero | 1 => jZero | 2 => b.r2 | 3 => b.p2x | 4 => b.p2y | 5 => b.w2 | 6 => b.r3
  | 7 => jZero | 8 => b.w3

section Fields

variable (order : Nat) (C : Option (GeoC α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (b0 : Base α)

omit [DirArithModel α]

theorem geo_b : (geomFromBase order C hw b0).b = baseT C hw b0 := rfl

theorem geo_b2o : (geomFromBase order C hw b0).b2o =
    finO (lensJet order b0.r2 b0.r3 b0.w2).1 (C.map (·.b2o)) hw := rfl

theorem geo_b3o : (geomFromBase order C hw b0).b3o =
    finO (lensJet order b0.r3 b0.r3 b0.w3).1 (C.map (·.b3o)) hw := rfl

theorem geo_b23 : (geomFromBase order C hw b0).b23 =
    finO (lensJet order (baseT C hw b0).d23 b0.w2 b0.w3).1 (C.map (·.b23)) hw := rfl

theorem geo_q2 : (geomFromBase order C hw b0).q2 =
    finO (lensJet order b0.r2 b0.r2 b0.w2).1 (C.map (·.q2)) hw := rfl

theorem geo_q3 : (geomFromBase order C hw b0).q3 =
    finO (lensJet order b0.r3 b0.r2 b0.w3).1 (C.map (·.q3)) hw := rfl

theorem geo_b23o : (geomFromBase order C hw b0).b23o =
    finO (triJet order (xbJ (baseT C hw b0))).1 (C.map (·.b23o)) hw := by
  show finO (triJet order _).1 _ hw = _
  congr 3

theorem geo_q23 : (geomFromBase order C hw b0).q23 =
    finO (triJet order (xqJ (baseT C hw b0))).1 (C.map (·.q23)) hw := by
  show finO (triJet order _).1 _ hw = _
  congr 3

theorem geo_U : (geomFromBase order C hw b0).U =
    tightenO (capLo0 (jSub (geomFromBase order C hw b0).b23 (geomFromBase order C hw b0).b23o))
      (C.map (·.U)) hw := rfl

theorem geo_a2 : (geomFromBase order C hw b0).a2 =
    tightenO (capLo0 (jSub (jSub (jScale piI (jMul order b0.w2 b0.w2))
      (geomFromBase order C hw b0).b2o) (geomFromBase order C hw b0).U)) (C.map (·.a2)) hw := rfl

theorem geo_a3 : (geomFromBase order C hw b0).a3 =
    tightenO (capLo0 (jSub (jSub (jScale piI (jMul order b0.w3 b0.w3))
      (geomFromBase order C hw b0).b3o) (geomFromBase order C hw b0).U)) (C.map (·.a3)) hw := rfl

/-- `1/|D₁|`. -/
def recJ (order : Nat) (b0 : Base α) : Jet α := jRecip order (jScale piI (jMul 2 b0.r2 b0.r2))

theorem geo_pi11 : (geomFromBase order C hw b0).pi11 =
    frO (jMul order (geomFromBase order C hw b0).q23 (recJ order b0)) (C.map (·.pi11)) hw := rfl

theorem geo_pi10 : (geomFromBase order C hw b0).pi10 =
    frO (jMul order (jSub (geomFromBase order C hw b0).q2 (geomFromBase order C hw b0).q23)
      (recJ order b0)) (C.map (·.pi10)) hw := rfl

theorem geo_pi01 : (geomFromBase order C hw b0).pi01 =
    frO (jMul order (jSub (geomFromBase order C hw b0).q3 (geomFromBase order C hw b0).q23)
      (recJ order b0)) (C.map (·.pi01)) hw := rfl

theorem geo_pi00 : (geomFromBase order C hw b0).pi00 =
    frO (jSub (jConst Ival.one) (jMul order (jSub (jAdd (geomFromBase order C hw b0).q2
      (geomFromBase order C hw b0).q3) (geomFromBase order C hw b0).q23) (recJ order b0)))
      (C.map (·.pi00)) hw := rfl

end Fields

/-! ## Hypotheses and conclusions -/

/-- `p₂ₓ`, `p₂ᵧ`. -/
def p2xF (q : P3) : ℝ := r2F q * Real.cos (crd q 2)
def p2yF (q : P3) : ℝ := r2F q * Real.sin (crd q 2)

/-- The pattern-fraction jets of a `Geo`. -/
def piJ (X : Geo α) : Fin 4 → Jet α
  | 0 => X.pi00
  | 1 => X.pi10
  | 2 => X.pi01
  | 3 => X.pi11

/-- Value semantics of base jets. -/
structure BaseVal (b : Base α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  r3 : JVal b.r3 (fun q => crd q 0) lo hi
  r2 : JVal b.r2 r2F lo hi
  w2 : JVal b.w2 (w2F κ c t) lo hi
  w3 : JVal b.w3 (w3F κ c t) lo hi
  p2x : JVal b.p2x p2xF lo hi
  p2y : JVal b.p2y p2yF lo hi
  d23 : JVal b.d23 d23F lo hi
  rho : JVal b.rho rhoF lo hi

/-- First-order semantics of base jets. -/
structure BaseS1 (b : Base α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  r3 : JSem1 b.r3 (fun q => crd q 0) lo hi
  r2 : JSem1 b.r2 r2F lo hi
  w2 : JSem1 b.w2 (w2F κ c t) lo hi
  w3 : JSem1 b.w3 (w3F κ c t) lo hi
  p2x : JSem1 b.p2x p2xF lo hi
  p2y : JSem1 b.p2y p2yF lo hi
  d23 : JSem1 b.d23 d23F lo hi
  rho : JSem1 b.rho rhoF lo hi

/-- Second-derivative rows of base jets. -/
structure BaseDH (b : Base α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  r3 : JDerH b.r3 (fun q => crd q 0) lo hi
  r2 : JDerH b.r2 r2F lo hi
  w2 : JDerH b.w2 (w2F κ c t) lo hi
  w3 : JDerH b.w3 (w3F κ c t) lo hi
  p2x : JDerH b.p2x p2xF lo hi
  p2y : JDerH b.p2y p2yF lo hi
  d23 : JDerH b.d23 d23F lo hi
  rho : JDerH b.rho rhoF lo hi

/-- The centre data of `geomFromBase` enclose the functions at a point of the box. -/
structure GeoCOK (C : Option (GeoC α)) (κ c t : ℝ) (lo hi : Fin 3 → ℝ)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Prop where
  p2x : CentreOK (C.map (·.p2x)) p2xF lo hi hw
  p2y : CentreOK (C.map (·.p2y)) p2yF lo hi hw
  d23 : CentreOK (C.map (·.d23)) d23F lo hi hw
  rho : CentreOK (C.map (·.rho)) rhoF lo hi hw
  b2o : CentreOK (C.map (·.b2o)) (b2oF κ c t) lo hi hw
  b3o : CentreOK (C.map (·.b3o)) (b3oF κ c t) lo hi hw
  b23 : CentreOK (C.map (·.b23)) (b23F κ c t) lo hi hw
  q2 : CentreOK (C.map (·.q2)) (q2F κ c t) lo hi hw
  q3 : CentreOK (C.map (·.q3)) (q3F κ c t) lo hi hw
  b23o : CentreOK (C.map (·.b23o)) (b23oF κ c t) lo hi hw
  q23 : CentreOK (C.map (·.q23)) (q23F κ c t) lo hi hw
  U : CentreOK (C.map (·.U)) (UF κ c t) lo hi hw
  a2 : CentreOK (C.map (·.a2)) (a2F κ c t) lo hi hw
  a3 : CentreOK (C.map (·.a3)) (a3F κ c t) lo hi hw
  pi00 : CentreOK (C.map (·.pi00)) (piF κ c t 0) lo hi hw
  pi10 : CentreOK (C.map (·.pi10)) (piF κ c t 1) lo hi hw
  pi01 : CentreOK (C.map (·.pi01)) (piF κ c t 2) lo hi hw
  pi11 : CentreOK (C.map (·.pi11)) (piF κ c t 3) lo hi hw

/-- Value semantics of all fields of a `Geo` that `Geo.centre` keeps. -/
structure GeoVal (X : Geo α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  p2x : JVal X.b.p2x p2xF lo hi
  p2y : JVal X.b.p2y p2yF lo hi
  d23 : JVal X.b.d23 d23F lo hi
  rho : JVal X.b.rho rhoF lo hi
  b2o : JVal X.b2o (b2oF κ c t) lo hi
  b3o : JVal X.b3o (b3oF κ c t) lo hi
  b23 : JVal X.b23 (b23F κ c t) lo hi
  q2 : JVal X.q2 (q2F κ c t) lo hi
  q3 : JVal X.q3 (q3F κ c t) lo hi
  b23o : JVal X.b23o (b23oF κ c t) lo hi
  q23 : JVal X.q23 (q23F κ c t) lo hi
  U : JVal X.U (UF κ c t) lo hi
  a2 : JVal X.a2 (a2F κ c t) lo hi
  a3 : JVal X.a3 (a3F κ c t) lo hi
  pi : ∀ i, JVal (piJ X i) (piF κ c t i) lo hi

/-- First-order semantics of the fields of a `Geo`. -/
structure GeoS1 (X : Geo α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  b : BaseS1 X.b κ c t lo hi
  b2o : JSem1 X.b2o (b2oF κ c t) lo hi
  b3o : JSem1 X.b3o (b3oF κ c t) lo hi
  b23 : JSem1 X.b23 (b23F κ c t) lo hi
  q2 : JSem1 X.q2 (q2F κ c t) lo hi
  q3 : JSem1 X.q3 (q3F κ c t) lo hi
  b23o : JSem1 X.b23o (b23oF κ c t) lo hi
  q23 : JSem1 X.q23 (q23F κ c t) lo hi
  U : JSem1 X.U (UF κ c t) lo hi
  a2 : JSem1 X.a2 (a2F κ c t) lo hi
  a3 : JSem1 X.a3 (a3F κ c t) lo hi
  pi : ∀ i, JSem1 (piJ X i) (piF κ c t i) lo hi

/-- Second-derivative rows of the same fields. -/
structure GeoDH (X : Geo α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  rho : JDerH X.b.rho rhoF lo hi
  U : JDerH X.U (UF κ c t) lo hi
  a2 : JDerH X.a2 (a2F κ c t) lo hi
  a3 : JDerH X.a3 (a3F κ c t) lo hi
  pi : ∀ i, JDerH (piJ X i) (piF κ c t i) lo hi

/-! ## Facts on `Good` boxes -/

section GoodBox

variable {κ c t : ℝ} {lo hi : Fin 3 → ℝ}

theorem good_d23_nonneg (q : P3) : 0 ≤ d23F q := Real.sqrt_nonneg _

theorem good_lensD {G : ∀ q ∈ cbox lo hi, Good κ c t q} :
    (∀ q ∈ cbox lo hi, 0 ≤ r2F q) ∧ (∀ q ∈ cbox lo hi, 0 ≤ crd q 0) :=
  ⟨fun q hq => (G q hq).r2.le, fun q hq => (G q hq).r3⟩

theorem b23oF_nonneg (q : P3) : 0 ≤ b23oF κ c t q := triArea_nonneg _

theorem q23F_nonneg (q : P3) : 0 ≤ q23F κ c t q := triArea_nonneg _

theorem d1F_pos {q : P3} (G : Good κ c t q) : 0 < d1F q := by
  unfold d1F; have := G.r2; positivity

end GoodBox

/-! ## Value semantics (no centre data) -/

theorem xbJ_val {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseVal b κ c t lo hi) :
    ∀ k, JVal (xbJ b k) (xbF κ c t k) lo hi := by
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

theorem xqJ_val {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseVal b κ c t lo hi) :
    ∀ k, JVal (xqJ b k) (xqF κ c t k) lo hi := by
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

/-- **Values of `geomFromBase` without centre data.** -/
theorem geo_val (hAG : TriAGHyp α) (order : Nat) (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    {b0 : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseVal b0 κ c t lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t q) :
    GeoVal (geomFromBase order none hw b0) κ c t lo hi := by
  have bT : BaseVal (baseT none hw b0) κ c t lo hi := hb
  have l1 : JVal (geomFromBase order none hw b0).b2o (b2oF κ c t) lo hi := by
    rw [geo_b2o]; exact lensJet_val order hb.r2 hb.r3 hb.w2 fun q hq => (hG q hq).r2.le
  have l2 : JVal (geomFromBase order none hw b0).b3o (b3oF κ c t) lo hi := by
    rw [geo_b3o]; exact lensJet_val order hb.r3 hb.r3 hb.w3 fun q hq => (hG q hq).r3
  have l3 : JVal (geomFromBase order none hw b0).b23 (b23F κ c t) lo hi := by
    rw [geo_b23]; exact lensJet_val order bT.d23 hb.w2 hb.w3 fun q _ => good_d23_nonneg q
  have l4 : JVal (geomFromBase order none hw b0).q2 (q2F κ c t) lo hi := by
    rw [geo_q2]; exact lensJet_val order hb.r2 hb.r2 hb.w2 fun q hq => (hG q hq).r2.le
  have l5 : JVal (geomFromBase order none hw b0).q3 (q3F κ c t) lo hi := by
    rw [geo_q3]; exact lensJet_val order hb.r3 hb.r2 hb.w3 fun q hq => (hG q hq).r3
  have tb : JVal (geomFromBase order none hw b0).b23o (b23oF κ c t) lo hi := by
    rw [geo_b23o]; exact triJet_val order hAG (xbJ_val bT)
  have tq : JVal (geomFromBase order none hw b0).q23 (q23F κ c t) lo hi := by
    rw [geo_q23]; exact triJet_val order hAG (xqJ_val bT)
  have hU : JVal (geomFromBase order none hw b0).U (UF κ c t) lo hi := by
    rw [geo_U]
    exact capLo0_val (jSub_val l3 tb) fun q hq => UF_nonneg (hG q hq)
  have ha2 : JVal (geomFromBase order none hw b0).a2 (a2F κ c t) lo hi := by
    rw [geo_a2]
    exact capLo0_val (jSub_val (jSub_val (jScale_val piI_encl (jMul_val order hb.w2 hb.w2)) l1) hU)
      fun q hq => a2F_nonneg (hG q hq)
  have ha3 : JVal (geomFromBase order none hw b0).a3 (a3F κ c t) lo hi := by
    rw [geo_a3]
    exact capLo0_val (jSub_val (jSub_val (jScale_val piI_encl (jMul_val order hb.w3 hb.w3)) l2) hU)
      fun q hq => a3F_nonneg (hG q hq)
  have hR : JVal (recJ order b0) (fun q => 1 / d1F q) lo hi :=
    jRecip_val order (jScale_val piI_encl (jMul_val 2 hb.r2 hb.r2))
  have hpi : ∀ i, JVal (piJ (geomFromBase order none hw b0) i) (piF κ c t i) lo hi := by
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

/-! ## First order with centre data -/

theorem finO_sem {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JSem1 o F lo hi)
    (h0 : ∀ q ∈ cbox lo hi, 0 ≤ F q) {c : Option (Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hc : CentreOK c F lo hi hw) : JSem1 (finO o c hw) F lo hi := by
  cases c with
  | none => exact ho
  | some cv =>
    obtain ⟨m, hm, hcv, hd⟩ := hc cv rfl
    exact capLo0_sem (jTighten_sem ho hm hcv hd) h0

theorem finO_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi)
    (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : JDerH (finO o c hw) F lo hi := by
  cases c with
  | none => exact ho
  | some cv =>
    exact derH_of_rows ho (by show (capLo0 _).g = _; rw [capLo0_g, jTighten_g])
      (by show (capLo0 _).h = _; rw [capLo0_h, jTighten_h])

theorem frO_sem {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JSem1 o F lo hi)
    (h01 : ∀ q ∈ cbox lo hi, 0 ≤ F q ∧ F q ≤ 1) {c : Option (Ival α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} (hc : CentreOK c F lo hi hw) :
    JSem1 (frO o c hw) F lo hi :=
  cap01_sem (tightenO_sem ho hc) h01

theorem frO_derH {o : Jet α} {F : P3 → ℝ} {lo hi : Fin 3 → ℝ} (ho : JDerH o F lo hi)
    (c : Option (Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) : JDerH (frO o c hw) F lo hi :=
  cap01_derH (tightenO_derH ho c hw)

theorem xbJ_sem1 {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseS1 b κ c t lo hi) :
    ∀ k, JSem1 (xbJ b k) (xbF κ c t k) lo hi := by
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

theorem xqJ_sem1 {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseS1 b κ c t lo hi) :
    ∀ k, JSem1 (xqJ b k) (xqF κ c t k) lo hi := by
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

theorem xbJ_derH {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseDH b κ c t lo hi) :
    ∀ k, JDerH (xbJ b k) (xbF κ c t k) lo hi := by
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

theorem xqJ_derH {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ} (hb : BaseDH b κ c t lo hi) :
    ∀ k, JDerH (xqJ b k) (xqF κ c t k) lo hi := by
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

/-- **First-order semantics of `geomFromBase`** with centre data. -/
theorem geo_sem1 (hAG : TriAGHyp α) (order : Nat) {C : Option (GeoC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {b0 : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ}
    (hb : BaseS1 b0 κ c t lo hi) (hG : ∀ q ∈ cbox lo hi, Good κ c t q)
    (hC : GeoCOK C κ c t lo hi hw) : GeoS1 (geomFromBase order C hw b0) κ c t lo hi := by
  have bT : BaseS1 (baseT C hw b0) κ c t lo hi :=
    ⟨hb.r3, hb.r2, hb.w2, hb.w3, tightenO_sem hb.p2x hC.p2x, tightenO_sem hb.p2y hC.p2y,
      tightenO_sem hb.d23 hC.d23, tightenO_sem hb.rho hC.rho⟩
  have l1 : JSem1 (geomFromBase order C hw b0).b2o (b2oF κ c t) lo hi := by
    rw [geo_b2o]
    exact finO_sem (lensJet_sem1 order hb.r2 hb.r3 hb.w2 fun q hq => (hG q hq).r2.le)
      (fun q _ => lens_nonneg _ _ _) hC.b2o
  have l2 : JSem1 (geomFromBase order C hw b0).b3o (b3oF κ c t) lo hi := by
    rw [geo_b3o]
    exact finO_sem (lensJet_sem1 order hb.r3 hb.r3 hb.w3 fun q hq => (hG q hq).r3)
      (fun q _ => lens_nonneg _ _ _) hC.b3o
  have l3 : JSem1 (geomFromBase order C hw b0).b23 (b23F κ c t) lo hi := by
    rw [geo_b23]
    exact finO_sem (lensJet_sem1 order bT.d23 hb.w2 hb.w3 fun q _ => good_d23_nonneg q)
      (fun q _ => lens_nonneg _ _ _) hC.b23
  have l4 : JSem1 (geomFromBase order C hw b0).q2 (q2F κ c t) lo hi := by
    rw [geo_q2]
    exact finO_sem (lensJet_sem1 order hb.r2 hb.r2 hb.w2 fun q hq => (hG q hq).r2.le)
      (fun q _ => lens_nonneg _ _ _) hC.q2
  have l5 : JSem1 (geomFromBase order C hw b0).q3 (q3F κ c t) lo hi := by
    rw [geo_q3]
    exact finO_sem (lensJet_sem1 order hb.r3 hb.r2 hb.w3 fun q hq => (hG q hq).r3)
      (fun q _ => lens_nonneg _ _ _) hC.q3
  have tb : JSem1 (geomFromBase order C hw b0).b23o (b23oF κ c t) lo hi := by
    rw [geo_b23o]
    exact finO_sem (triJet_sem1 order hAG (xbJ_sem1 bT)) (fun q _ => b23oF_nonneg q) hC.b23o
  have tq : JSem1 (geomFromBase order C hw b0).q23 (q23F κ c t) lo hi := by
    rw [geo_q23]
    exact finO_sem (triJet_sem1 order hAG (xqJ_sem1 bT)) (fun q _ => q23F_nonneg q) hC.q23
  have hU : JSem1 (geomFromBase order C hw b0).U (UF κ c t) lo hi := by
    rw [geo_U]
    exact tightenO_sem (capLo0_sem (jSub_sem l3 tb) fun q hq => UF_nonneg (hG q hq)) hC.U
  have ha2 : JSem1 (geomFromBase order C hw b0).a2 (a2F κ c t) lo hi := by
    rw [geo_a2]
    exact tightenO_sem (capLo0_sem (jSub_sem (jSub_sem (jScale_sem piI_encl
      (jMul_sem order hb.w2 hb.w2)) l1) hU) fun q hq => a2F_nonneg (hG q hq)) hC.a2
  have ha3 : JSem1 (geomFromBase order C hw b0).a3 (a3F κ c t) lo hi := by
    rw [geo_a3]
    exact tightenO_sem (capLo0_sem (jSub_sem (jSub_sem (jScale_sem piI_encl
      (jMul_sem order hb.w3 hb.w3)) l2) hU) fun q hq => a3F_nonneg (hG q hq)) hC.a3
  have hR : JSem1 (recJ order b0) (fun q => 1 / d1F q) lo hi :=
    jRecip_sem order (jScale_sem piI_encl (jMul_sem 2 hb.r2 hb.r2)) fun q hq => d1F_pos (hG q hq)
  have hpi : ∀ i, JSem1 (piJ (geomFromBase order C hw b0) i) (piF κ c t i) lo hi := by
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

/-- **Second-derivative rows of `geomFromBase`.** -/
theorem geo_derH (hH : TriHessHyp α) (order : Nat) {C : Option (GeoC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} {b0 : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ}
    (hS : GeoS1 (geomFromBase order C hw b0) κ c t lo hi) (hb : BaseDH b0 κ c t lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t q) : GeoDH (geomFromBase order C hw b0) κ c t lo hi := by
  have bT : BaseDH (baseT C hw b0) κ c t lo hi :=
    ⟨hb.r3, hb.r2, hb.w2, hb.w3, tightenO_derH hb.p2x _ hw, tightenO_derH hb.p2y _ hw,
      tightenO_derH hb.d23 _ hw, tightenO_derH hb.rho _ hw⟩
  have vb : BaseVal (baseT C hw b0) κ c t lo hi :=
    ⟨hS.b.r3.1, hS.b.r2.1, hS.b.w2.1, hS.b.w3.1, hS.b.p2x.1, hS.b.p2y.1, hS.b.d23.1, hS.b.rho.1⟩
  have l1 : JDerH (geomFromBase order C hw b0).b2o (b2oF κ c t) lo hi := by
    rw [geo_b2o]
    exact finO_derH (lensJet_derH order vb.r2 vb.r3 vb.w2 hb.r2 hb.r3 hb.w2) _ hw
  have l2 : JDerH (geomFromBase order C hw b0).b3o (b3oF κ c t) lo hi := by
    rw [geo_b3o]
    exact finO_derH (lensJet_derH order vb.r3 vb.r3 vb.w3 hb.r3 hb.r3 hb.w3) _ hw
  have l3 : JDerH (geomFromBase order C hw b0).b23 (b23F κ c t) lo hi := by
    rw [geo_b23]
    exact finO_derH (lensJet_derH order vb.d23 vb.w2 vb.w3 bT.d23 hb.w2 hb.w3) _ hw
  have l4 : JDerH (geomFromBase order C hw b0).q2 (q2F κ c t) lo hi := by
    rw [geo_q2]
    exact finO_derH (lensJet_derH order vb.r2 vb.r2 vb.w2 hb.r2 hb.r2 hb.w2) _ hw
  have l5 : JDerH (geomFromBase order C hw b0).q3 (q3F κ c t) lo hi := by
    rw [geo_q3]
    exact finO_derH (lensJet_derH order vb.r3 vb.r2 vb.w3 hb.r3 hb.r2 hb.w3) _ hw
  have tb : JDerH (geomFromBase order C hw b0).b23o (b23oF κ c t) lo hi := by
    rw [geo_b23o]
    exact finO_derH (triJet_derH order hH (xbJ_val vb) (xbJ_derH bT)) _ hw
  have tq : JDerH (geomFromBase order C hw b0).q23 (q23F κ c t) lo hi := by
    rw [geo_q23]
    exact finO_derH (triJet_derH order hH (xqJ_val vb) (xqJ_derH bT)) _ hw
  have hU : JDerH (geomFromBase order C hw b0).U (UF κ c t) lo hi := by
    rw [geo_U]
    exact tightenO_derH (capLo0_derH (jSub_derH l3 tb)) _ hw
  have ha2 : JDerH (geomFromBase order C hw b0).a2 (a2F κ c t) lo hi := by
    rw [geo_a2]
    exact tightenO_derH (capLo0_derH (jSub_derH (jSub_derH (jScale_derH piI_encl
      (jMul_derH order vb.w2 vb.w2 hb.w2 hb.w2)) l1) hU)) _ hw
  have ha3 : JDerH (geomFromBase order C hw b0).a3 (a3F κ c t) lo hi := by
    rw [geo_a3]
    exact tightenO_derH (capLo0_derH (jSub_derH (jSub_derH (jScale_derH piI_encl
      (jMul_derH order vb.w3 vb.w3 hb.w3 hb.w3)) l2) hU)) _ hw
  have vD : JVal (jScale piI (jMul 2 b0.r2 b0.r2)) d1F lo hi :=
    jScale_val piI_encl (jMul_val 2 vb.r2 vb.r2)
  have hR : JDerH (recJ order b0) (fun q => 1 / d1F q) lo hi :=
    jRecip_derH order vD (jScale_derH piI_encl (jMul_derH 2 vb.r2 vb.r2 hb.r2 hb.r2))
      fun q hq => d1F_pos (hG q hq)
  have vR : JVal (recJ order b0) (fun q => 1 / d1F q) lo hi := jRecip_val order vD
  have v4 := hS.q2.1
  have v5 := hS.q3.1
  have vq := hS.q23.1
  have hpi : ∀ i, JDerH (piJ (geomFromBase order C hw b0) i) (piF κ c t i) lo hi := by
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

end MainCell

end

end Gap2

end TSPConstantL2
