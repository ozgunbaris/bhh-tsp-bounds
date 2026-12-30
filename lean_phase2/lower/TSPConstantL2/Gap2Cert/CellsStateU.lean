/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsGeoU
import TSPCheckL2.Gap2.CellsBox

/-!
# G12 (v): the integrand jets of one count state, composed functions

The statements of `MainStateSem` for the jets of `Cells.pointEvalB` and `Cells.boxJetsB`, which
start from base jets `b` (not from a box of cell coordinates), with every function `F` replaced by
`F ∘ x` and the `ρ` slot by `R`:

* `fJsU`, `fVsU`, `pSumFU`, `hFU`, `intFU = R · hFU`, and `hFU_eq` (`hFU … u = hF … (x u)`);
* `state_valU`: values at order `0` (no centre data) of the `J` parts and the nine `h`;
* `state_semU`: the integrand jets with the centre data of `pointEvalB` on `centreBox B` have
  first-order semantics and valid second-derivative rows for `intFU` on `B`;
* `centre_fcU`: the centre integrands of `centreIntegrandsB` enclose `intFU` on `centreBox B`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Base Geo GeoC geomFromBase Box centreBox hwOf jConst jZero jAdd
  jMul cap01 raise0 tightenO jOne jpartJets JPart JPartC fillTabs hJets HJ pSum StateC mIdx)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The functions -/

omit [DirArith α] [DirArithModel α] in
theorem poisF_0 (A2 A3 Uf : P3 → ℝ) : poisF A2 A3 Uf 0 = A2 := rfl

omit [DirArith α] [DirArithModel α] in
theorem poisF_1 (A2 A3 Uf : P3 → ℝ) : poisF A2 A3 Uf 1 = A3 := rfl

omit [DirArith α] [DirArithModel α] in
theorem poisF_2 (A2 A3 Uf : P3 → ℝ) : poisF A2 A3 Uf 2 = Uf := rfl

section Fun

variable (κ c t : ℝ) (x : P3 → P3)

/-- `J(k + i)` of a count state as a function of the parameters. -/
def fJsU (k2 k3 : ℕ) (ii : Fin 4) : P3 → ℝ :=
  fJ k2 k3 ii (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u))

/-- `v_X(k + i)` as a function of the parameters. -/
def fVsU (k2 k3 : ℕ) (ii : Fin 4) (iv : Fin 3) : P3 → ℝ :=
  fV k2 k3 ii iv (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u))

/-- `Σ πᵢ Pᵢ` with the pattern fractions at `x u`. -/
def pSumFU (P : Fin 4 → P3 → ℝ) (u : P3) : ℝ :=
  0 + piF κ c t 0 (x u) * P 0 u + piF κ c t 1 (x u) * P 1 u + piF κ c t 2 (x u) * P 2 u +
    piF κ c t 3 (x u) * P 3 u

/-- The nine `h` as functions of the parameters. -/
def hFU (k2 k3 : ℕ) : Fin 9 → P3 → ℝ
  | 0 => fun _ => 1
  | 1 => pSumFU κ c t x (fJsU κ c t x k2 k3)
  | 2 => fJsU κ c t x k2 k3 0
  | 3 => fVsU κ c t x k2 k3 0 0
  | 4 => fVsU κ c t x k2 k3 0 1
  | 5 => fVsU κ c t x k2 k3 0 2
  | 6 => pSumFU κ c t x fun ii => fVsU κ c t x k2 k3 ii 0
  | 7 => pSumFU κ c t x fun ii => fVsU κ c t x k2 k3 ii 1
  | 8 => pSumFU κ c t x fun ii => fVsU κ c t x k2 k3 ii 2

/-- The nine integrands `R · h`. -/
def intFU (R : P3 → ℝ) (k2 k3 : ℕ) (j : Fin 9) (u : P3) : ℝ := R u * hFU κ c t x k2 k3 j u

omit [DirArith α] [DirArithModel α] in
theorem poisF_comp (u : P3) :
    (fun k => poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u))
      (fun u => UF κ c t (x u)) k u) =
      fun k => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) k (x u) := by
  funext k
  match k with
  | 0 => simp only [poisF_0]
  | 1 => simp only [poisF_1]
  | 2 => simp only [poisF_2]

theorem fJsU_eq (k2 k3 : ℕ) (ii : Fin 4) (u : P3) :
    fJsU κ c t x k2 k3 ii u = fJs κ c t k2 k3 ii (x u) := by
  show pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) (fun k => poisF (fun u => a2F κ c t (x u))
      (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u)) k u) =
    pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)
      (fun k => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) k (x u))
  exact congrArg (pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)) (poisF_comp κ c t x u)

theorem fVsU_eq (k2 k3 : ℕ) (ii : Fin 4) (iv : Fin 3) (u : P3) :
    fVsU κ c t x k2 k3 ii iv u = fVs κ c t k2 k3 ii iv (x u) := by
  show pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)
      (fun k => poisF (fun u => a2F κ c t (x u))
        (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u)) k u) =
    pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0)
      (fun k => poisF (a2F κ c t) (a3F κ c t) (UF κ c t) k (x u))
  exact congrArg (pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0))
    (poisF_comp κ c t x u)

theorem hFU_eq (k2 k3 : ℕ) (j : Fin 9) (u : P3) :
    hFU κ c t x k2 k3 j u = hF κ c t k2 k3 j (x u) := by
  match j with
  | 0 => rfl
  | 1 =>
    show pSumFU κ c t x (fJsU κ c t x k2 k3) u = pSumF κ c t (fJs κ c t k2 k3) (x u)
    simp only [pSumFU, pSumF, fJsU_eq]
  | 2 => exact fJsU_eq κ c t x k2 k3 0 u
  | 3 => exact fVsU_eq κ c t x k2 k3 0 0 u
  | 4 => exact fVsU_eq κ c t x k2 k3 0 1 u
  | 5 => exact fVsU_eq κ c t x k2 k3 0 2 u
  | 6 =>
    show pSumFU κ c t x (fun ii => fVsU κ c t x k2 k3 ii 0) u =
      pSumF κ c t (fun ii => fVs κ c t k2 k3 ii 0) (x u)
    simp only [pSumFU, pSumF, fVsU_eq]
  | 7 =>
    show pSumFU κ c t x (fun ii => fVsU κ c t x k2 k3 ii 1) u =
      pSumF κ c t (fun ii => fVs κ c t k2 k3 ii 1) (x u)
    simp only [pSumFU, pSumF, fVsU_eq]
  | 8 =>
    show pSumFU κ c t x (fun ii => fVsU κ c t x k2 k3 ii 2) u =
      pSumF κ c t (fun ii => fVs κ c t k2 k3 ii 2) (x u)
    simp only [pSumFU, pSumF, fVsU_eq]

end Fun

section Mem

variable {κ c t : ℝ} {x : P3 → P3} {u : P3}

theorem nonneg3_poisFU (G : Good κ c t (x u)) :
    nonneg3 fun k => poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u))
      (fun u => UF κ c t (x u)) k u := by
  intro k
  match k with
  | 0 => simp only [poisF_0]; exact a2F_nonneg G
  | 1 => simp only [poisF_1]; exact a3F_nonneg G
  | 2 => simp only [poisF_2]; exact UF_nonneg G

theorem fJsU_mem (G : Good κ c t (x u)) (k2 k3 : ℕ) (ii : Fin 4) :
    0 ≤ fJsU κ c t x k2 k3 ii u ∧ fJsU κ c t x k2 k3 ii u ≤ 1 := by
  rw [fJsU_eq]; exact fJs_mem G k2 k3 ii

theorem fVsU_mem (G : Good κ c t (x u)) (k2 k3 : ℕ) (ii : Fin 4) (iv : Fin 3) :
    0 ≤ fVsU κ c t x k2 k3 ii iv u ∧ fVsU κ c t x k2 k3 ii iv u ≤ 1 := by
  rw [fVsU_eq]; exact fVs_mem G k2 k3 ii iv

theorem hFU_mem (G : Good κ c t (x u)) (k2 k3 : ℕ) (j : Fin 9) :
    0 ≤ hFU κ c t x k2 k3 j u ∧ hFU κ c t x k2 k3 j u ≤ 1 := by
  rw [hFU_eq]; exact hF_mem G k2 k3 j

end Mem

/-! ## `jpartJets` without centre data -/

theorem jpart_valU (order : Nat) {X : Geo α} {κ c t : ℝ} {x : P3 → P3} {R : P3 → ℝ}
    {lo hi : Fin 3 → ℝ} (hX : GeoValU X κ c t x R lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q)) (k2 k3 : ℕ) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (∀ ii, JVal ((jpartJets order X (fillTabs X) k2 k3 none hw).J ii) (fJsU κ c t x k2 k3 ii)
      lo hi) ∧
    ∀ ii iv, JVal ((jpartJets order X (fillTabs X) k2 k3 none hw).v ii iv)
      (fVsU κ c t x k2 k3 ii iv) lo hi := by
  have hy : ∀ q ∈ cbox lo hi, ∀ k, Encl (poisY X k).v
      (poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u))
        k q) := by
    intro q hq k
    match k with
    | 0 => simp only [poisF_0]; exact hX.a2 q hq
    | 1 => simp only [poisF_1]; exact hX.a3 q hq
    | 2 => simp only [poisF_2]; exact hX.U q hq
  refine ⟨fun ii => ?_, fun ii iv => ?_⟩
  · rw [jpart_J]
    refine jOne_val order rfl (G := fJsU κ c t x k2 k3 ii) (fun q hq => ?_)
      fun q hq => fJsU_mem (hG q hq) k2 k3 ii
    show Encl _ (pP false false (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) fun m =>
      poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u)) m q)
    exact tab_J X (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) _ (hy q hq) (nonneg3_poisFU (hG q hq))
  · rw [jpart_v]
    refine jOne_val order rfl (G := fVsU κ c t x k2 k3 ii iv) (fun q hq => ?_)
      fun q hq => fVsU_mem (hG q hq) k2 k3 ii iv
    show Encl _ (pP (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) fun m =>
      poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u)) (fun u => UF κ c t (x u)) m q)
    exact tab_v X (mIdx iv).1 (mIdx iv).2 (nT2 k2 ii) (nT3 k3 ii) (0, 0, 0) _ (hy q hq)
      (nonneg3_poisFU (hG q hq))

/-! ## `hJets` -/

section Rules

variable {κ c t : ℝ} {x : P3 → P3} {lo hi : Fin 3 → ℝ} {X : Geo α} {P : JPart α} {k2 k3 : ℕ}

theorem rawH_valU (order : Nat) (hpi : ∀ i, JVal (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hJ : ∀ ii, JVal (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JVal (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi) (q : Fin 9) :
    JVal (rawH order X P q) (hFU κ c t x k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JVal (Q i) (G i) lo hi) →
      JVal (pSum order X Q) (pSumFU κ c t x G) lo hi := fun Q G hQ =>
    jAdd_val (jAdd_val (jAdd_val (jAdd_val (jConst_val Encl.zero lo hi)
      (jMul_val order (hpi 0) (hQ 0))) (jMul_val order (hpi 1) (hQ 1)))
      (jMul_val order (hpi 2) (hQ 2))) (jMul_val order (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_val Encl.one lo hi
  · exact pS P.J (fJsU κ c t x k2 k3) hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVsU κ c t x k2 k3 ii 0) fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVsU κ c t x k2 k3 ii 1) fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVsU κ c t x k2 k3 ii 2) fun i => hv i 2

theorem rawH_sem1U (order : Nat) (hpi : ∀ i, JSem1 (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hJ : ∀ ii, JSem1 (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JSem1 (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi) (q : Fin 9) :
    JSem1 (rawH order X P q) (hFU κ c t x k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JSem1 (Q i) (G i) lo hi) →
      JSem1 (pSum order X Q) (pSumFU κ c t x G) lo hi := fun Q G hQ =>
    jAdd_sem (jAdd_sem (jAdd_sem (jAdd_sem (jConst_sem Encl.zero lo hi)
      (jMul_sem order (hpi 0) (hQ 0))) (jMul_sem order (hpi 1) (hQ 1)))
      (jMul_sem order (hpi 2) (hQ 2))) (jMul_sem order (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_sem Encl.one lo hi
  · exact pS P.J (fJsU κ c t x k2 k3) hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVsU κ c t x k2 k3 ii 0) fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVsU κ c t x k2 k3 ii 1) fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVsU κ c t x k2 k3 ii 2) fun i => hv i 2

theorem rawH_derHU (order : Nat) (vpi : ∀ i, JVal (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hpi : ∀ i, JDerH (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (vJ : ∀ ii, JVal (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (vv : ∀ ii iv, JVal (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi)
    (hJ : ∀ ii, JDerH (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JDerH (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi) (q : Fin 9) :
    JDerH (rawH order X P q) (hFU κ c t x k2 k3 q) lo hi := by
  have pS : ∀ (Q : Fin 4 → Jet α) (G : Fin 4 → P3 → ℝ), (∀ i, JVal (Q i) (G i) lo hi) →
      (∀ i, JDerH (Q i) (G i) lo hi) → JDerH (pSum order X Q) (pSumFU κ c t x G) lo hi :=
    fun Q G vQ hQ =>
    jAdd_derH (jAdd_derH (jAdd_derH (jAdd_derH (jConst_derH 0 lo hi)
      (jMul_derH order (vpi 0) (vQ 0) (hpi 0) (hQ 0)))
      (jMul_derH order (vpi 1) (vQ 1) (hpi 1) (hQ 1)))
      (jMul_derH order (vpi 2) (vQ 2) (hpi 2) (hQ 2)))
      (jMul_derH order (vpi 3) (vQ 3) (hpi 3) (hQ 3))
  fin_cases q
  · exact jConst_derH 1 lo hi
  · exact pS P.J (fJsU κ c t x k2 k3) vJ hJ
  · exact hJ 0
  · exact hv 0 0
  · exact hv 0 1
  · exact hv 0 2
  · exact pS (fun ii => P.v ii 0) (fun ii => fVsU κ c t x k2 k3 ii 0) (fun i => vv i 0)
      fun i => hv i 0
  · exact pS (fun ii => P.v ii 1) (fun ii => fVsU κ c t x k2 k3 ii 1) (fun i => vv i 1)
      fun i => hv i 1
  · exact pS (fun ii => P.v ii 2) (fun ii => fVsU κ c t x k2 k3 ii 2) (fun i => vv i 2)
      fun i => hv i 2

theorem hJets_valU (order : Nat) (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q))
    (hpi : ∀ i, JVal (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hJ : ∀ ii, JVal (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JVal (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    JVal ((hJets order X P none hw).h q) (hFU κ c t x k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_val Encl.one lo hi
  · exact cap01_val (rawH_valU order hpi hJ hv q) fun y hy => hFU_mem (hG y hy) k2 k3 q

theorem hJets_sem1U (order : Nat) (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q))
    (hpi : ∀ i, JSem1 (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hJ : ∀ ii, JSem1 (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JSem1 (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi)
    {C : Option (Fin 9 → Ival α)} {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hC : ∀ q, CentreOK (C.map (· q)) (hFU κ c t x k2 k3 q) lo hi hw) (q : Fin 9) :
    JSem1 ((hJets order X P C hw).h q) (hFU κ c t x k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_sem Encl.one lo hi
  · exact cap01_sem (tightenO_sem (rawH_sem1U order hpi hJ hv q) (hC q))
      fun y hy => hFU_mem (hG y hy) k2 k3 q

theorem hJets_derHU (order : Nat) (vpi : ∀ i, JVal (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (hpi : ∀ i, JDerH (piJ X i) (fun u => piF κ c t i (x u)) lo hi)
    (vJ : ∀ ii, JVal (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (vv : ∀ ii iv, JVal (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi)
    (hJ : ∀ ii, JDerH (P.J ii) (fJsU κ c t x k2 k3 ii) lo hi)
    (hv : ∀ ii iv, JDerH (P.v ii iv) (fVsU κ c t x k2 k3 ii iv) lo hi)
    (C : Option (Fin 9 → Ival α)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (q : Fin 9) :
    JDerH ((hJets order X P C hw).h q) (hFU κ c t x k2 k3 q) lo hi := by
  rw [hJets_h]
  split_ifs with h0
  · subst h0; exact jConst_derH 1 lo hi
  · exact cap01_derH (tightenO_derH (rawH_derHU order vpi hpi vJ vv hJ hv q) _ hw)

end Rules

/-! ## The jets of `pointEvalB` and `boxJetsB` -/

/-- The `J` parts of a count state at order `0` from base jets `b` (no centre data). -/
def jpB (b : Base α) (k : ℕ × ℕ) : JPart α :=
  jpartJets 0 (geomFromBase 0 none hw0 b) (fillTabs (geomFromBase 0 none hw0 b)) k.1 k.2 none hw0

/-- The centre data of one count state (`pointEvalB`). -/
def stB (b : Base α) (k : ℕ × ℕ) : StateC α :=
  ⟨(jpB b k).centre, fun q => ((hJets 0 (geomFromBase 0 none hw0 b) (jpB b k) none hw0).h q).v⟩

omit [DirArithModel α] in
theorem pointEvalB_eq (b : Base α) (ks : List (ℕ × ℕ)) :
    TSPCheckL2.Gap2.Cells.pointEvalB b ks = ((geomFromBase 0 none hw0 b).centre, ks.map (stB b)) :=
  rfl

/-- The integrand jets of one count state with centre data. -/
def hjB (b : Base α) (order : Nat) (C : GeoC α) (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    (k : ℕ × ℕ) (S : StateC α) : HJ α :=
  hJets order (geomFromBase order (some C) hw b)
    (jpartJets order (geomFromBase order (some C) hw b)
      (fillTabs (geomFromBase order (some C) hw b)) k.1 k.2 (some S.jp) hw) (some S.h) hw

omit [DirArithModel α] in
theorem boxJetsB_eq (b : Base α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (ℕ × ℕ)) (hw : TSPCheckL2.Gap2.MainCell.T3 α) :
    (TSPCheckL2.Gap2.Cells.boxJetsB b order C S ks hw).2 =
      (ks.zip S).map fun p => hjB b order C hw p.1 p.2 := rfl

/-- The centre integrands of one count state (`centreIntegrandsB`). -/
def fcB (b : Base α) (k : ℕ × ℕ) : Fin 9 → Ival α := fun j =>
  if j = 0 then (geomFromBase 0 none hw0 b).centre.rho
  else raise0 ((geomFromBase 0 none hw0 b).centre.rho.mul ((stB b k).h j))

/-- The integrand jets of one count state on a box with the centre data of `Xc`. -/
def hjFB (b Xc : Base α) (order : Nat) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (k : ℕ × ℕ) :
    Fin 9 → Jet α :=
  (hjB b order (geomFromBase 0 none hw0 Xc).centre hw k (stB Xc k)).f

omit [DirArithModel α] in
theorem centreIntB_one (b : Base α) (a : ℕ × ℕ) :
    (TSPCheckL2.Gap2.Cells.centreIntegrandsB b [a]).2.2 = [fcB b a] := rfl

omit [DirArithModel α] in
theorem centreIntB_three (b : Base α) (a d e : ℕ × ℕ) :
    (TSPCheckL2.Gap2.Cells.centreIntegrandsB b [a, d, e]).2.2 = [fcB b a, fcB b d, fcB b e] := rfl

omit [DirArithModel α] in
theorem boxJetsB_one (b Xc : Base α) (order : Nat) (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    (a : ℕ × ℕ) :
    (TSPCheckL2.Gap2.Cells.boxJetsB b order (TSPCheckL2.Gap2.Cells.centreIntegrandsB Xc [a]).1
      (TSPCheckL2.Gap2.Cells.centreIntegrandsB Xc [a]).2.1 [a] hw).2.map (·.f) =
      [hjFB b Xc order hw a] := rfl

omit [DirArithModel α] in
theorem boxJetsB_three (b Xc : Base α) (order : Nat) (hw : TSPCheckL2.Gap2.MainCell.T3 α)
    (a d e : ℕ × ℕ) :
    (TSPCheckL2.Gap2.Cells.boxJetsB b order
      (TSPCheckL2.Gap2.Cells.centreIntegrandsB Xc [a, d, e]).1
      (TSPCheckL2.Gap2.Cells.centreIntegrandsB Xc [a, d, e]).2.1 [a, d, e] hw).2.map (·.f) =
      [hjFB b Xc order hw a, hjFB b Xc order hw d, hjFB b Xc order hw e] := rfl

/-- **Values at order `0` of one count state** from base jets with value semantics. -/
theorem state_valU (hAG : TriAGHyp α) {κ c t : ℝ} {x : P3 → P3} {R : P3 → ℝ} {lo hi : Fin 3 → ℝ}
    {b : Base α} (hb : BaseValU b κ c t x R lo hi) (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q))
    (k : ℕ × ℕ) :
    GeoValU (geomFromBase 0 none hw0 b) κ c t x R lo hi ∧
    (∀ ii, JVal ((jpB b k).J ii) (fJsU κ c t x k.1 k.2 ii) lo hi) ∧
    (∀ ii iv, JVal ((jpB b k).v ii iv) (fVsU κ c t x k.1 k.2 ii iv) lo hi) ∧
    ∀ q, JVal ((hJets 0 (geomFromBase 0 none hw0 b) (jpB b k) none hw0).h q)
      (hFU κ c t x k.1 k.2 q) lo hi := by
  have V := geo_valU hAG 0 hw0 hb hG
  obtain ⟨vJ, vv⟩ := jpart_valU 0 V hG k.1 k.2 hw0
  exact ⟨V, vJ, vv, hJets_valU 0 hG V.pi vJ vv hw0⟩

/-- **The integrand jets of one count state** on a box `B` from base jets `b` with first-order
semantics and valid second-derivative rows on `B`, with the centre data of `pointEvalB Xc` (base
jets `Xc` with value semantics on `centreBox B`). -/
theorem state_semU (hAG : TriAGHyp α) (hH : TriHessHyp α) {κ c t : ℝ} {x : P3 → P3}
    {R : P3 → ℝ} {B : Box α} (hB : BoxOK B) {b Xc : Base α}
    (hb : BaseS1U b κ c t x R (boxLo B) (boxHi B)) (hbd : BaseDHU b κ c t x R (boxLo B) (boxHi B))
    (hc : BaseValU Xc κ c t x R (boxLo (centreBox B)) (boxHi (centreBox B)))
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t (x q))
    (hR0 : ∀ q ∈ cbox (boxLo B) (boxHi B), 0 ≤ R q) (order : Nat) (k : ℕ × ℕ) (j : Fin 9) :
    JSem1 (hjFB b Xc order (hwOf B) k j) (intFU κ c t x R k.1 k.2 j) (boxLo B) (boxHi B) ∧
      JDerH (hjFB b Xc order (hwOf B) k j) (intFU κ c t x R k.1 k.2 j) (boxLo B) (boxHi B) := by
  obtain ⟨-, -, hsub⟩ := centreBox_ok hB
  have hGc : ∀ q ∈ cbox (boxLo (centreBox B)) (boxHi (centreBox B)), Good κ c t (x q) :=
    fun q hq => hG q (cbox_mono hsub hq)
  obtain ⟨V, pJ, pv, ph⟩ := state_valU hAG hc hGc k
  have K := fun {cv : Ival α} {F : P3 → ℝ} (h : ∀ q ∈ cbox (boxLo (centreBox B))
    (boxHi (centreBox B)), Encl cv (F q)) => centreOK_of hB h
  have hC : GeoCOKU (some (geomFromBase 0 none hw0 Xc).centre) κ c t x R (boxLo B) (boxHi B)
      (hwOf B) :=
    ⟨K V.p2x, K V.p2y, K V.d23, K V.rho, K V.b2o, K V.b3o, K V.b23, K V.q2, K V.q3, K V.b23o,
      K V.q23, K V.U, K V.a2, K V.a3, K (V.pi 0), K (V.pi 1), K (V.pi 2), K (V.pi 3)⟩
  have S1 := geo_sem1U hAG order hb hG hC
  have DH := geo_derHU hH order S1 hbd hG
  set X := geomFromBase order (some (geomFromBase 0 none hw0 Xc).centre) (hwOf B) b
  have PB : PoisBase X (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u))
      (fun u => UF κ c t (x u)) (boxLo B) (boxHi B) := by
    refine ⟨fun m => ?_, fun q hq => nonneg3_poisFU (hG q hq)⟩
    match m with
    | 0 => rw [poisF_0]; exact S1.a2
    | 1 => rw [poisF_1]; exact S1.a3
    | 2 => rw [poisF_2]; exact S1.U
  have dY : ∀ m, JDerH (poisY X m) (poisF (fun u => a2F κ c t (x u)) (fun u => a3F κ c t (x u))
      (fun u => UF κ c t (x u)) m) (boxLo B) (boxHi B) := by
    intro m
    match m with
    | 0 => rw [poisF_0]; exact DH.a2
    | 1 => rw [poisF_1]; exact DH.a3
    | 2 => rw [poisF_2]; exact DH.U
  obtain ⟨sJ, sv⟩ := jpart_sem1 order PB k.1 k.2 (some (stB Xc k).jp) (hwOf B)
    (fun ii => centreOK_of hB (pJ ii)) (fun ii iv => centreOK_of hB (pv ii iv))
  obtain ⟨dJ, dv⟩ := jpart_derH order PB dY k.1 k.2 (some (stB Xc k).jp) (hwOf B)
  have hS : ∀ q, JSem1 ((hjB b order (geomFromBase 0 none hw0 Xc).centre (hwOf B) k
      (stB Xc k)).h q) (hFU κ c t x k.1 k.2 q) (boxLo B) (boxHi B) :=
    hJets_sem1U order hG S1.pi sJ sv fun q => centreOK_of hB (ph q)
  have hD : ∀ q, JDerH ((hjB b order (geomFromBase 0 none hw0 Xc).centre (hwOf B) k
      (stB Xc k)).h q) (hFU κ c t x k.1 k.2 q) (boxLo B) (boxHi B) :=
    hJets_derHU order (fun i => (S1.pi i).1) DH.pi (fun ii => (sJ ii).1)
      (fun ii iv => (sv ii iv).1) dJ dv _ _
  unfold hjFB hjB
  rw [hJets_f]
  refine ⟨raise0J_sem1 (jMul_sem _ S1.b.rho (hS j)) fun q hq =>
    mul_nonneg (hR0 q hq) (hFU_mem (hG q hq) k.1 k.2 j).1,
    raise0J_derH (jMul_derH _ S1.b.rho.1 (hS j).1 DH.rho (hD j))⟩

/-- **The centre integrands** of `centreIntegrandsB` enclose `intFU` on the box of the centre
jets. -/
theorem centre_fcU (hAG : TriAGHyp α) {κ c t : ℝ} {x : P3 → P3} {R : P3 → ℝ}
    {lo hi : Fin 3 → ℝ} {b : Base α} (hb : BaseValU b κ c t x R lo hi)
    (hG : ∀ q ∈ cbox lo hi, Good κ c t (x q)) (hR0 : ∀ q ∈ cbox lo hi, 0 ≤ R q) (k : ℕ × ℕ)
    (j : Fin 9) {q : P3} (hq : q ∈ cbox lo hi) :
    Encl (fcB b k j) (intFU κ c t x R k.1 k.2 j q) := by
  obtain ⟨V, -, -, ph⟩ := state_valU hAG hb hG k
  have hr : Encl (geomFromBase 0 none hw0 b).b.rho.v (R q) := V.rho q hq
  unfold fcB
  split_ifs with h0
  · subst h0
    show Encl _ (R q * 1)
    rw [mul_one]; exact hr
  · exact raise0_encl (hr.mul (ph j q hq)) (mul_nonneg (hR0 q hq) (hFU_mem (hG q hq) _ _ j).1)

end MainCell

end

end Gap2

end TSPConstantL2
