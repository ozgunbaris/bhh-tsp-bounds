/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBoxSem

/-!
# G12 (iv): the integrand jets of one count state

For a count state `(k₂, k₃)`, `pointEval` computes the `J` parts and the nine `h` at order `0` on
`centreBox B` (`stOf`), and `boxJets` the jets of the integrands `ρ h` on `B` with these centre
data (`hjOf`). On a box `B` with `GeomBox`, positive widths and `Good` at every point:

* `state_val`: the value rows of `pointEval` enclose `fJs`, `fVs`, `hF` on `centreBox B`;
* `state_sem`: the integrand jets have first-order semantics and valid second-derivative rows
  for `intF κ c t k₂ k₃ j = ρ · hF j` on `B`;
* `centre_fc`: the centre integrands of `centreIntegrands` enclose `intF` at the centre.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Geo GeoC geomJets baseJets Box centreBox hwOf jConst jZero jAdd
  jMul cap01 raise0 tightenO jOne jpartJets JPart JPartC fillTabs hJets HJ pSum StateC pointEval
  centreIntegrands boxJets mIdx)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## `jOne` and `jpartJets` without centre data -/

theorem jOne_val (order : Nat) {X : Geo α} {F : ℕ × ℕ × ℕ → Ival α} {c : Option (Ival α)}
    (hc : c = none) {hw : TSPCheckL2.Gap2.MainCell.T3 α} {G : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    (hv : ∀ q ∈ cbox lo hi, Encl (F (0, 0, 0)) (G q))
    (h01 : ∀ q ∈ cbox lo hi, 0 ≤ G q ∧ G q ≤ 1) : JVal (jOne order X F c hw) G lo hi := by
  subst hc
  unfold jOne
  dsimp only
  refine cap01_val ?_ h01
  rw [tightenO_none]
  split_ifs <;> exact fun q hq => by rw [jCompose_v]; exact hv q hq

theorem jpart_val (order : Nat) {X : Geo α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ}
    (hX : GeoVal X κ c t lo hi) (hG : ∀ q ∈ cbox lo hi, Good κ c t q) (k2 k3 : ℕ)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (∀ ii, JVal ((jpartJets order X (fillTabs X) k2 k3 none hw).J ii) (fJs κ c t k2 k3 ii) lo hi) ∧
    ∀ ii iv, JVal ((jpartJets order X (fillTabs X) k2 k3 none hw).v ii iv)
      (fVs κ c t k2 k3 ii iv) lo hi := by
  have hy : ∀ q ∈ cbox lo hi, ∀ k,
      Encl (poisY X k).v (poisF (a2F κ c t) (a3F κ c t) (UF κ c t) k q) := by
    intro q hq k
    fin_cases k
    · exact hX.a2 q hq
    · exact hX.a3 q hq
    · exact hX.U q hq
  refine ⟨fun ii => ?_, fun ii iv => ?_⟩
  · rw [jpart_J]
    refine jOne_val order rfl (G := fJs κ c t k2 k3 ii) (fun q hq => ?_)
      fun q hq => fJs_mem (hG q hq) k2 k3 ii
    show Encl _ (pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)
      fun m => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) m q)
    exact tab_J X (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) _ (hy q hq) (nonneg3_poisF (hG q hq))
  · rw [jpart_v]
    refine jOne_val order rfl (G := fVs κ c t k2 k3 ii iv) (fun q hq => ?_)
      fun q hq => fVs_mem (hG q hq) k2 k3 ii iv
    show Encl _ (pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)
      fun m => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) m q)
    exact tab_v X (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) _ (hy q hq)
      (nonneg3_poisF (hG q hq))

/-! ## `hJets` -/

/-- The `h` of `hJets` before the cap. -/
def rawH (order : Nat) (X : Geo α) (P : JPart α) (q : Fin 9) : Jet α :=
  if q.val = 1 then pSum order X P.J
  else if q.val = 2 then P.J 0
  else if q.val = 3 then P.v 0 0
  else if q.val = 4 then P.v 0 1
  else if q.val = 5 then P.v 0 2
  else if q.val = 6 then pSum order X fun ii => P.v ii 0
  else if q.val = 7 then pSum order X fun ii => P.v ii 1
  else if q.val = 8 then pSum order X fun ii => P.v ii 2
  else jConst Ival.one

omit [DirArithModel α] in
theorem hJets_h (order : Nat) (X : Geo α) (P : JPart α) (C : Option (Fin 9 → Ival α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    (hJets order X P C hw).h q =
      if q = 0 then jConst Ival.one else cap01 (tightenO (rawH order X P q) (C.map (· q)) hw) := by
  fin_cases q <;> rfl

omit [DirArithModel α] in
theorem hJets_f (order : Nat) (X : Geo α) (P : JPart α) (C : Option (Fin 9 → Ival α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    (hJets order X P C hw).f q =
      ⟨raise0 (jMul (if q = 0 then 2 else order) X.b.rho ((hJets order X P C hw).h q)).v,
        (jMul (if q = 0 then 2 else order) X.b.rho ((hJets order X P C hw).h q)).g,
        (jMul (if q = 0 then 2 else order) X.b.rho ((hJets order X P C hw).h q)).h⟩ := by
  fin_cases q <;> rfl

section Rules

variable {κ c t : ℝ} {lo hi : Fin 3 → ℝ} {X : Geo α} {P : JPart α} {k2 k3 : ℕ}

theorem rawH_val (order : Nat) (hpi : ∀ i, JVal (piJ X i) (piF κ c t i) lo hi)
    (hJ : ∀ ii, JVal (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JVal (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi) (q : Fin 9) :
    JVal (rawH order X P q) (hF κ c t k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JVal (Q i) (G i) lo hi) →
      JVal (pSum order X Q) (pSumF κ c t G) lo hi := fun Q G hQ =>
    jAdd_val (jAdd_val (jAdd_val (jAdd_val (jConst_val Encl.zero lo hi)
      (jMul_val order (hpi 0) (hQ 0))) (jMul_val order (hpi 1) (hQ 1)))
      (jMul_val order (hpi 2) (hQ 2))) (jMul_val order (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_val Encl.one lo hi
  · exact pS P.J (fJs κ c t k2 k3) hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVs κ c t k2 k3 ii 0) fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVs κ c t k2 k3 ii 1) fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVs κ c t k2 k3 ii 2) fun i => hv i 2

theorem rawH_sem1 (order : Nat) (hpi : ∀ i, JSem1 (piJ X i) (piF κ c t i) lo hi)
    (hJ : ∀ ii, JSem1 (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JSem1 (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi) (q : Fin 9) :
    JSem1 (rawH order X P q) (hF κ c t k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JSem1 (Q i) (G i) lo hi) →
      JSem1 (pSum order X Q) (pSumF κ c t G) lo hi := fun Q G hQ =>
    jAdd_sem (jAdd_sem (jAdd_sem (jAdd_sem (jConst_sem Encl.zero lo hi)
      (jMul_sem order (hpi 0) (hQ 0))) (jMul_sem order (hpi 1) (hQ 1)))
      (jMul_sem order (hpi 2) (hQ 2))) (jMul_sem order (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_sem Encl.one lo hi
  · exact pS P.J (fJs κ c t k2 k3) hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVs κ c t k2 k3 ii 0) fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVs κ c t k2 k3 ii 1) fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVs κ c t k2 k3 ii 2) fun i => hv i 2

theorem rawH_derH (order : Nat) (vpi : ∀ i, JVal (piJ X i) (piF κ c t i) lo hi)
    (hpi : ∀ i, JDerH (piJ X i) (piF κ c t i) lo hi)
    (vJ : ∀ ii, JVal (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (vv : ∀ ii iv, JVal (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi)
    (hJ : ∀ ii, JDerH (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JDerH (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi) (q : Fin 9) :
    JDerH (rawH order X P q) (hF κ c t k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JVal (Q i) (G i) lo hi) →
      (∀ i, JDerH (Q i) (G i) lo hi) → JDerH (pSum order X Q) (pSumF κ c t G) lo hi :=
    fun Q G vQ hQ =>
    jAdd_derH (jAdd_derH (jAdd_derH (jAdd_derH (jConst_derH 0 lo hi)
      (jMul_derH order (vpi 0) (vQ 0) (hpi 0) (hQ 0)))
      (jMul_derH order (vpi 1) (vQ 1) (hpi 1) (hQ 1)))
      (jMul_derH order (vpi 2) (vQ 2) (hpi 2) (hQ 2)))
      (jMul_derH order (vpi 3) (vQ 3) (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_derH 1 lo hi
  · exact pS P.J (fJs κ c t k2 k3) vJ hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVs κ c t k2 k3 ii 0) (fun i => vv i 0) fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVs κ c t k2 k3 ii 1) (fun i => vv i 1) fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVs κ c t k2 k3 ii 2) (fun i => vv i 2) fun i => hv i 2

theorem hJets_val (order : Nat) (hG : ∀ q ∈ cbox lo hi, Good κ c t q)
    (hpi : ∀ i, JVal (piJ X i) (piF κ c t i) lo hi)
    (hJ : ∀ ii, JVal (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JVal (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    JVal ((hJets order X P none hw).h q) (hF κ c t k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_val Encl.one lo hi
  · exact cap01_val (rawH_val order hpi hJ hv q) fun x hx => hF_mem (hG x hx) k2 k3 q

theorem hJets_sem1 (order : Nat) (hG : ∀ q ∈ cbox lo hi, Good κ c t q)
    (hpi : ∀ i, JSem1 (piJ X i) (piF κ c t i) lo hi)
    (hJ : ∀ ii, JSem1 (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JSem1 (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi)
    {C : Option (Fin 9 → Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hC : ∀ q, CentreOK (C.map (· q)) (hF κ c t k2 k3 q) lo hi hw) (q : Fin 9) :
    JSem1 ((hJets order X P C hw).h q) (hF κ c t k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_sem Encl.one lo hi
  · exact cap01_sem (tightenO_sem (rawH_sem1 order hpi hJ hv q) (hC q))
      fun x hx => hF_mem (hG x hx) k2 k3 q

theorem hJets_derH (order : Nat) (vpi : ∀ i, JVal (piJ X i) (piF κ c t i) lo hi)
    (hpi : ∀ i, JDerH (piJ X i) (piF κ c t i) lo hi)
    (vJ : ∀ ii, JVal (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (vv : ∀ ii iv, JVal (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi)
    (hJ : ∀ ii, JDerH (P.J ii) (fJs κ c t k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JDerH (P.v ii iv) (fVs κ c t k2 k3 ii iv) lo hi)
    (C : Option (Fin 9 → Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    JDerH ((hJets order X P C hw).h q) (hF κ c t k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_derH 1 lo hi
  · exact cap01_derH (tightenO_derH (rawH_derH order vpi hpi vJ vv hJ hv q) _ hw)

theorem rhoF_nonneg {q : P3} (h0 : 0 ≤ crd q 0) (h1 : crd q 1 ≤ crd q 0) : 0 ≤ rhoF q := by
  unfold rhoF gaussF
  have : 0 ≤ (crd q 0 - crd q 1) ^ 3 := pow_nonneg (by linarith) 3
  positivity

theorem intF_nonneg {q : P3} (G : Good κ c t q) (h1 : crd q 1 ≤ crd q 0) (j : Fin 9) :
    0 ≤ intF κ c t k2 k3 j q :=
  mul_nonneg (rhoF_nonneg G.r3 h1) (hF_mem G k2 k3 j).1

end Rules

/-! ## One count state on a cell -/

/-- The order-`0` half-widths of `pointEval`. -/
abbrev hw0 : TSPCheckL2.Gap2.MainCell.T3 α := ⟨zeroUp, zeroUp, zeroUp⟩

/-- The `J` parts of a count state at order `0` on a box (no centre data). -/
def jpP (L : LevelC α) (P : Box α) (k : ℕ × ℕ) : JPart α :=
  jpartJets 0 (geomJets L P 0 none hw0) (fillTabs (geomJets L P 0 none hw0)) k.1 k.2 none hw0

/-- The centre data of one count state (`pointEval`). -/
def stOf (L : LevelC α) (P : Box α) (k : ℕ × ℕ) : StateC α :=
  ⟨(jpP L P k).centre, fun q => ((hJets 0 (geomJets L P 0 none hw0) (jpP L P k) none hw0).h q).v⟩

omit [DirArithModel α] in
theorem pointEval_eq (L : LevelC α) (P : Box α) (ks : List (ℕ × ℕ)) :
    pointEval L P ks = ((geomJets L P 0 none hw0).centre, ks.map (stOf L P)) := rfl

/-- The integrand jets of one count state on a cell with centre data. -/
def hjOf (L : LevelC α) (B : Box α) (order : Nat) (C : GeoC α) (k : ℕ × ℕ) (S : StateC α) : HJ α :=
  hJets order (geomJets L B order (some C) (hwOf B))
    (jpartJets order (geomJets L B order (some C) (hwOf B))
      (fillTabs (geomJets L B order (some C) (hwOf B))) k.1 k.2 (some S.jp) (hwOf B))
    (some S.h) (hwOf B)

omit [DirArithModel α] in
theorem boxJets_eq (L : LevelC α) (B : Box α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (ℕ × ℕ)) :
    (boxJets L B order C S ks).2 = (ks.zip S).map fun p => hjOf L B order C p.1 p.2 := rfl

/-- **Values at order `0` of one count state** on a geometric box with `Good` everywhere. -/
theorem state_val (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {P : Box α} (hP : GeomBox P)
    (hG : ∀ q ∈ cbox (boxLo P) (boxHi P), Good κ c t q) (k : ℕ × ℕ) :
    GeoVal (geomJets L P 0 none hw0) κ c t (boxLo P) (boxHi P) ∧
    (∀ ii, JVal ((jpP L P k).J ii) (fJs κ c t k.1 k.2 ii) (boxLo P) (boxHi P)) ∧
    (∀ ii iv, JVal ((jpP L P k).v ii iv) (fVs κ c t k.1 k.2 ii iv) (boxLo P) (boxHi P)) ∧
    ∀ q, JVal ((hJets 0 (geomJets L P 0 none hw0) (jpP L P k) none hw0).h q)
      (hF κ c t k.1 k.2 q) (boxLo P) (boxHi P) := by
  have V := geo_val hAG 0 hw0 (base_sem2 hL hκ hκ1 hP).val' hG
  obtain ⟨vJ, vv⟩ := jpart_val 0 V hG k.1 k.2 hw0
  exact ⟨V, vJ, vv, hJets_val 0 hG V.pi vJ vv hw0⟩

/-- **The integrand jets of one count state** on a cell `B` with `GeomBox`, positive widths and
`Good` at every point, with the centre data of `pointEval` on `centreBox B`. -/
theorem state_sem (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B)
    (hlt : ∀ i, boxLo B i < boxHi B i) (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q)
    (order : Nat) (k : ℕ × ℕ) (j : Fin 9) :
    JSem1 ((hjOf L B order (geomJets L (centreBox B) 0 none hw0).centre k
        (stOf L (centreBox B) k)).f j) (intF κ c t k.1 k.2 j) (boxLo B) (boxHi B) ∧
      JDerH ((hjOf L B order (geomJets L (centreBox B) 0 none hw0).centre k
        (stOf L (centreBox B) k)).f j) (intF κ c t k.1 k.2 j) (boxLo B) (boxHi B) := by
  obtain ⟨hP, hGP⟩ := centre_geom hB hG
  obtain ⟨-, pJ, pv, ph⟩ := state_val hAG hL hκ hκ1 hP hGP k
  have S1 := geomCentre_sem1 hAG hL hκ hκ1 hB hlt hG order hw0
  have DH := geomCentre_derH hAG hH hL hκ hκ1 hB hlt hG order hw0
  set X := geomJets L B order (some (geomJets L (centreBox B) 0 none hw0).centre) (hwOf B)
  have PB : PoisBase X (a2F κ c t) (a3F κ c t) (UF κ c t) (boxLo B) (boxHi B) := by
    refine ⟨fun m => ?_, fun q hq => nonneg3_poisF (hG q hq)⟩
    fin_cases m
    · exact S1.a2
    · exact S1.a3
    · exact S1.U
  have dY : ∀ m, JDerH (poisY X m) (poisF (a2F κ c t) (a3F κ c t) (UF κ c t) m)
      (boxLo B) (boxHi B) := by
    intro m
    fin_cases m
    · exact DH.a2
    · exact DH.a3
    · exact DH.U
  obtain ⟨sJ, sv⟩ := jpart_sem1 order PB k.1 k.2 (some (stOf L (centreBox B) k).jp) (hwOf B)
    (fun ii => centreOK_of hB.ok (pJ ii)) (fun ii iv => centreOK_of hB.ok (pv ii iv))
  obtain ⟨dJ, dv⟩ := jpart_derH order PB dY k.1 k.2 (some (stOf L (centreBox B) k).jp) (hwOf B)
  have hS : ∀ q, JSem1 ((hjOf L B order (geomJets L (centreBox B) 0 none hw0).centre k
      (stOf L (centreBox B) k)).h q) (hF κ c t k.1 k.2 q) (boxLo B) (boxHi B) :=
    hJets_sem1 order hG S1.pi sJ sv fun q => centreOK_of hB.ok (ph q)
  have hD : ∀ q, JDerH ((hjOf L B order (geomJets L (centreBox B) 0 none hw0).centre k
      (stOf L (centreBox B) k)).h q) (hF κ c t k.1 k.2 q) (boxLo B) (boxHi B) :=
    hJets_derH order (fun i => (S1.pi i).1) DH.pi (fun ii => (sJ ii).1) (fun ii iv => (sv ii iv).1)
      dJ dv _ _
  unfold hjOf
  rw [hJets_f]
  refine ⟨raise0J_sem1 (jMul_sem _ S1.b.rho (hS j)) fun q hq =>
    intF_nonneg (hG q hq) (hB.pos q hq).2 j, raise0J_derH (jMul_derH _ S1.b.rho.1 (hS j).1 DH.rho (hD j))⟩

/-- **The centre integrands** of `centreIntegrands` enclose `intF` at every point of the centre
box. -/
theorem centre_fc (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {P : Box α} (hP : GeomBox P)
    (hG : ∀ q ∈ cbox (boxLo P) (boxHi P), Good κ c t q) (k : ℕ × ℕ) (j : Fin 9)
    {q : P3} (hq : q ∈ cbox (boxLo P) (boxHi P)) :
    Encl (if j = 0 then (geomJets L P 0 none hw0).centre.rho
      else raise0 ((geomJets L P 0 none hw0).centre.rho.mul ((stOf L P k).h j)))
      (intF κ c t k.1 k.2 j q) := by
  obtain ⟨V, -, -, ph⟩ := state_val hAG hL hκ hκ1 hP hG k
  have hr : Encl (geomJets L P 0 none hw0).b.rho.v (rhoF q) := V.rho q hq
  split_ifs with h0
  · subst h0
    show Encl _ (rhoF q * 1)
    rw [mul_one]; exact hr
  · exact raise0_encl (hr.mul (ph j q hq)) (intF_nonneg (hG q hq) (hP.pos q hq).2 j)

end MainCell

end

end Gap2

end TSPConstantL2
