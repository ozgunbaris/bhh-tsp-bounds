/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriHessGrad

/-!
# G12 (iii): the certificate Hessian encloses the raw Hessian `hR`

* `vertexDalpha_encl`: the vertex data of the checker enclose `dvR`, `cos α`, `sin α`;
* **`hessCertQ_encl`**: every entry of `hessCertQ` encloses the corresponding entry of `hR`.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 rotQ crPair ArrData allPairB allPairG pairB relCross coefI vPartner
  vSign scaleI sumIv widenTiny vertexDalpha VDer vdOf hvTerm hessCertQ dOf hOf aOf uOf two)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem unit_encl {t : ℝ} (h : |t| ≤ 1) :
    Encl (Ival.mkChk (neg (oneUp : α)) oneUp true) t := by
  refine Encl.mkChk fun _ hl hh => ?_
  have h1 := one_le_val_oneUp hh
  have hfin : isFin (oneUp : α) = true := hh
  obtain ⟨-, vn⟩ := val_neg _ hfin
  rw [vn]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem dOf_encl {B : V9 (Ival α)} {X : V9 ℝ} (hX : InBox B X) {i j : Fin 3} (hij : i ≠ j) :
    Encl (dOf (allPairB B) i j) (cdist X i j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact (pairB_sound hX _ _).2.2
    | exact (pairB_sound hX _ _).2.2.congr (cdist_comm _ _ _)

theorem cross_any {B : V9 (Ival α)} {X : V9 ℝ} (hX : InBox B X)
    (hcrB : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) {i j : Fin 3}
    (hij : i ≠ j) : Cross (cdist X i j) (X.rr i) (X.rr j) := by
  have r01 := cross_of_rel hX (hcrB 0)
  have r02 := cross_of_rel hX (hcrB 2)
  have r12 := cross_of_rel hX (hcrB 4)
  simp only [crPair] at r01 r02 r12
  norm_num at r01 r02 r12
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact r01 | exact r02 | exact r12
    | (rw [cdist_comm]; exact r01.symm) | (rw [cdist_comm]; exact r02.symm)
    | (rw [cdist_comm]; exact r12.symm)

theorem abs_pv_div_le {X : V9 ℝ} {i j : Fin 3} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hc : Cross (cdist X i j) (X.rr i) (X.rr j)) :
    |pvx X i j σ / X.rr i| ≤ 1 ∧ |pvy X i j σ / X.rr i| ≤ 1 := by
  have h := (pv_circ hσ hc).1
  have hr := hc.ri_pos
  constructor
  · rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (pvy X i j σ)]) hr.le |>.elim
      (fun a b => abs_le.mpr ⟨a, b⟩)
  · rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (pvx X i j σ)]) hr.le |>.elim
      (fun a b => abs_le.mpr ⟨a, b⟩)

/-- **The vertex data of the checker enclose the real ones.** -/
theorem vertexDalpha_encl {B : V9 (Ival α)} {X : V9 ℝ} (hX : InBox B X)
    (hcrB : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) {i j : Fin 3}
    (hij : i ≠ j) (s : Bool) :
    (∀ i' c', Encl ((vertexDalpha B (allPairB B) (allPairG B (allPairB B)) i j s).D.ent i' c')
        ((dvR X i j (if s then 1 else -1)).ent i' c')) ∧
      Encl (vertexDalpha B (allPairB B) (allPairG B (allPairB B)) i j s).cos
        (pvx X i j (if s then 1 else -1) / X.rr i) ∧
      Encl (vertexDalpha B (allPairB B) (allPairG B (allPairB B)) i j s).sin
        (pvy X i j (if s then 1 else -1) / X.rr i) := by
  obtain ⟨-, -, u1, u2, ea, eh, -⟩ := orEncl_of hX hcrB hij
  obtain ⟨-, -, -, -, eb, -, -⟩ := orEncl_of hX hcrB hij.symm
  have ed := dOf_encl hX hij
  have er := hX i 2
  have es := hX j 2
  have hc := cross_any hX hcrB hij
  have hσ : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  obtain ⟨ux, uy⟩ := abs_pv_div_le hσ hc
  refine ⟨fun i' c' => ?_, ?_, ?_⟩
  · unfold vertexDalpha dvR dAx dAy dVj dVi
    simp only [ent_ofFn]
    cases s
    · simp only [Bool.false_eq_true, if_false]
      split_ifs
      · exact ((u2.neg.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).neg.mul u1)).congr (by ring)
      · exact ((u1.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).neg.mul u2)).congr (by ring)
      · exact (es.div (ed.mul eh)).neg.congr (by simp only [V9.rr]; ring)
      · exact ((u2.neg.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).neg.mul u1)).neg.congr
          (by ring)
      · exact ((u1.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).neg.mul u2)).neg.congr (by ring)
      · exact ((((er.sqr.add es.sqr).sub ed.sqr)).div (encl_two.mul ((ed.mul eh).mul er))).congr
          (by simp only [V9.rr]; ring)
      · exact Encl.zero
    · simp only [↓reduceIte]
      split_ifs
      · exact ((u2.neg.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).mul u1)).congr (by ring)
      · exact ((u1.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).mul u2)).congr (by ring)
      · exact (es.div (ed.mul eh)).congr (by simp only [V9.rr]; ring)
      · exact ((u2.neg.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).mul u1)).neg.congr (by ring)
      · exact ((u1.mul (Encl.one.div ed)).sub ((eb.div (ed.mul eh)).mul u2)).neg.congr (by ring)
      · exact ((((er.sqr.add es.sqr).sub ed.sqr)).div (encl_two.mul ((ed.mul eh).mul er))).neg.congr
          (by simp only [V9.rr]; ring)
      · exact Encl.zero
  · unfold vertexDalpha
    dsimp only
    refine Encl.meet ?_ (unit_encl ux)
    cases s
    · exact (((ea.mul u1).add (eh.mul u2)).div er).congr (by unfold pvx; simp only [V9.rr, Bool.false_eq_true, ↓reduceIte]; ring)
    · exact (((ea.mul u1).sub (eh.mul u2)).div er).congr (by unfold pvx; simp only [V9.rr, Bool.false_eq_true, ↓reduceIte]; ring)
  · unfold vertexDalpha
    dsimp only
    refine Encl.meet ?_ (unit_encl uy)
    cases s
    · exact (((ea.mul u2).sub (eh.mul u1)).div er).congr (by unfold pvy; simp only [V9.rr, Bool.false_eq_true, ↓reduceIte]; ring)
    · exact (((ea.mul u2).add (eh.mul u1)).div er).congr (by unfold pvy; simp only [V9.rr, Bool.false_eq_true, ↓reduceIte]; ring)

theorem sumIv_encl {f : ℕ → Ival α} {g : ℕ → ℝ} :
    ∀ n, (∀ m < n, Encl (f m) (g m)) → Encl (sumIv f n) (∑ m ∈ Finset.range n, g m)
  | 0, _ => by simp only [sumIv, Finset.range_zero, Finset.sum_empty]; exact Encl.zero
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact (sumIv_encl n fun m hm => h m (by omega)).add (h n (by omega))

theorem get_ent {β : Type} (v : V9 β) (i c : Fin 3) (h : 3 * i.val + c.val < 9) :
    v.get ⟨3 * i.val + c.val, h⟩ = v.ent i c := by
  unfold V9.get
  have hc := c.isLt
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

theorem vSign_real (c : Fin 6) (i : Fin 3) :
    (if (vSign c i == 1) = true then (1 : ℝ) else -1) = (vSign c i : ℝ) := by
  rcases vSign_int c i with e | e <;> rw [e] <;> simp

theorem vd_eq (B : V9 (Ival α)) (D : ArrData α) {m : ℕ} (hm : m < D.brk.length) (i : Fin 3) :
    ((List.map (fun m => List.map (fun i => vdOf B (allPairB B) (allPairG B (allPairB B)) D m i)
      (List.finRange 3)) (List.range D.brk.length)).getD m []).getD i.val default =
      vdOf B (allPairB B) (allPairG B (allPairB B)) D m i := by
  simp [List.getD_eq_getElem?_getD, hm]

/-- One vertex term of row `(i, c)`, column `(i', c')`. -/
theorem hvTerm_encl {B : V9 (Ival α)} {X : V9 ℝ} (hX : InBox B X)
    (hcrB : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) (D : ArrData α)
    (m : ℕ) (i c i' c' : Fin 3) (h : 3 * i'.val + c'.val < 9) :
    Encl (scaleI (coefI D m i) (hvTerm (vdOf B (allPairB B) (allPairG B (allPairB B)) D m i) c
        ⟨3 * i'.val + c'.val, h⟩))
      ((coefI D m i : ℝ) *
        (wR X D m i c * (dvR X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i)).ent i' c')) := by
  refine scaleI_encl ?_ _
  obtain ⟨hD, hco, hsi⟩ := vertexDalpha_encl hX hcrB (vPartner_ne (D.brk.getD m 0) i).symm
    (vSign (D.brk.getD m 0) i == 1)
  rw [vSign_real] at hD hco hsi
  unfold vdOf hvTerm wR
  dsimp only
  rw [get_ent]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, if_false, if_true]
    exact hco.mul (hD i' c')
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, if_false]
    exact hsi.mul (hD i' c')
  · simp only [Fin.reduceFinMk, Fin.isValue, if_true, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_false, one_mul]
    exact hD i' c'

/-- **The certificate Hessian encloses the raw Hessian `hR`.** -/
theorem hessCertQ_encl {B : V9 (Ival α)} {D : ArrData α} {G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (hH : hessCertQ B D G = some H) {X : V9 ℝ} (hX : InBox B X)
    (hcrB : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) {zx zy : ℝ}
    (hG : ∀ i c, Encl (G.ent i c) (gT X zx zy D i c)) (i c i' c' : Fin 3) :
    Encl ((H.ent i c).ent i' c') (hR X zx zy D i c i' c') := by
  unfold hessCertQ at hH
  dsimp only at hH
  split_ifs at hH
  simp only [Option.some.injEq] at hH
  subst hH
  rw [ent_ofFn, ent_ofFn]
  try dsimp only
  have hS := (hX i 2).mul (sumIv_encl (f := fun m => scaleI (coefI D m i)
      (hvTerm (((List.map (fun m => List.map (fun i => vdOf B (allPairB B) (allPairG B (allPairB B)) D m i)
        (List.finRange 3)) (List.range D.brk.length)).getD m []).getD i.val default) c
        ⟨3 * i'.val + c'.val, by omega⟩)) D.brk.length fun m hm => by
      try dsimp only
      rw [vd_eq B D hm i]
      exact hvTerm_encl hX hcrB D m i c i' c' (by omega))
  unfold hR
  by_cases hic : i' = i ∧ c' = 2
  · rw [if_pos (by simp [hic.1, hic.2]), if_pos hic]
    exact hS.add ((widenTiny_encl (hG i c)).div (hX i 2))
  · rw [if_neg (by simpa using hic), if_neg hic, add_zero]
    exact hS

end T3

end Gap2

end

end TSPConstantL2
