/-
Lookahead package (task B1, 16 December 2026): the cost of a choice at a decision configuration of
the S1 family is bounded by the window costs and the row of the new point that `prepCfgY` computes
for the fine cell of the leaving height (`choiceCostY_le`, the analogue of phase-1 `choiceCost_le`
with the per-span class tables and the fine tables).

The proof follows phase-1 `choiceCost_le` (`TSPConstant/Upper/CertSound.lean`): every edge `(i, j)`
of the choice is bounded by its table entry, a window edge (`1 ≤ i`) by `pairCostY`
(`choiceY_window`) and the edge `(0, j)` of the new point by `rowCostY` (`choiceY_new`); an edge with
`j < w` reads the class table of span `j - i` (phase-1 `kappaBar_le_costRow` with `spanP (j - i)`,
`choiceY_class`), an edge with `j = w` the fine table (`kappaBarF_le_fineRow`, `choiceY_fine`). The
cells of `κ` are read through their natural-number values: the gap cells and the height cells of
the ages `0, …, w - 1` are the digits of the phase-1 configuration `toP1 c` (`gap_eq`, `height_eq`),
the fine cell of the leaving height is `y_w r + lam` (`fine_eq`).
-/
import TSPConstant3.Upper.LookFacts
import TSPConstant3.Upper.FineSound
import TSPCheck3.Upper.CheckY

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper TSPConstant.WP_U5

namespace LookData

variable {D : LookData}

/-! ## The tests of `setupYOk` and the tables of an instance -/

/-- The parts of `setupYOk` that the cost bound reads. -/
lemma choiceY_setupYOk {Y : YInst} (h : setupYOk Y = true) :
    setupSOk Y.base = true ∧ 1 ≤ Y.r ∧
      ∀ k, 1 ≤ k → k ≤ Y.base.aut.w →
        (Y.subAt k).1 % Y.r = 0 ∧ (classData (Y.spanP k)).ok = true := by
  unfold setupYOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h5, fun k hk1 hk2 => ?_⟩
  have := h6 k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
  exact ⟨this.1.2, this.2⟩

/-- `setupOk` of the base instance. -/
lemma choiceY_setupOk {Y : YInst} (h : setupYOk Y = true) : setupOk Y.base = true := by
  have h0 := (choiceY_setupYOk h).1
  simp only [setupSOk, Bool.and_eq_true] at h0
  exact h0.1.1.1.1.1.1

/-- The grid of span `k` is the class grid: `spanP k` changes only `m` and `T`. -/
lemma choiceY_eqGrid {Y : YInst} (hY : RepresentsY Y D) (k : ℕ) : EqGrid (Y.spanP k) D.Q0.G :=
  let h := eqGrid_of hY.base
  ⟨h.Ng_eq, h.Ny_eq, h.h_eq, h.q_eq, h.t_eq⟩

/-- The rows of the class tables. -/
lemma choiceY_classTables (Y : YInst) {k g : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Y.base.aut.w)
    (hg : g < Y.base.Ng ^ k) :
    ((classTables Y).getD k #[]).getD g #[] =
      costRow (classData (Y.spanP k)) Y.base.Ng Y.base.Ny (Y.subAt k).1 k g := by
  simp only [classTables]
  rw [getD_map_range _ (show k < Y.base.aut.w + 1 by omega), ite_eq_left ⟨hk1, hk2⟩]
  exact getD_map_range _ hg _

/-- The rows of the fine tables. -/
lemma choiceY_fineTables (Y : YInst) {k g : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Y.base.aut.w)
    (hg : g < Y.base.Ng ^ k) :
    ((fineTables Y).getD k #[]).getD g #[] =
      fineRow (classData (Y.spanP k)) Y.base.Ng Y.base.Ny (Y.subAt k).1 Y.r k g := by
  simp only [fineTables]
  rw [getD_map_range _ (show k < Y.base.aut.w + 1 by omega), ite_eq_left hk1]
  exact getD_map_range _ hg _

/-! ## The entries `pairCostY`, `rowCostY` and the arrays of `prepCfgY` -/

/-- `pairCostY` of the code `i (w + 1) + j` of a window edge, `1 ≤ i < j ≤ w`. -/
lemma choiceY_pairCost (Y : YInst) (dg : Array ℕ) (lam i j : ℕ) (h1 : 1 ≤ i) (hij : i < j)
    (hj : j ≤ Y.base.aut.w) :
    pairCostY (setupY Y) dg lam (i * (Y.base.aut.w + 1) + j) =
      if j < Y.base.aut.w then
        lookupC (setupY Y) (j - i) (encFrom dg Y.base.Ng (i - 1) (j - i))
          (absDiff (dg.getD (2 * (i - 1)) 0) (dg.getD (2 * (j - 1)) 0))
      else lookupF (setupY Y) (j - i) (encFrom dg Y.base.Ng (i - 1) (j - i))
          ((dg.getD (2 * (i - 1)) 0 + Y.base.Ny - dg.getD (2 * (Y.base.aut.w - 1)) 0) * Y.r -
            lam) := by
  have hc1 : (i * (Y.base.aut.w + 1) + j) / (Y.base.aut.w + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  have hc2 : (i * (Y.base.aut.w + 1) + j) % (Y.base.aut.w + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hw : (setupY Y).S.I.w = Y.base.aut.w := rfl
  unfold pairCostY
  simp only [hw, hc1, hc2]
  exact ite_eq_left ⟨h1, hij⟩

/-- `rowCostY` of the index `j P + (a Ny + b)` of the edge `(0, j)`, `1 ≤ j ≤ w`. -/
lemma choiceY_rowCost (Y : YInst) (dg encJ : Array ℕ) (lam j a b : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ Y.base.aut.w) (ha : a < Y.base.Ng) (hb : b < Y.base.Ny) :
    rowCostY (setupY Y) dg encJ lam (j * (Y.base.Ng * Y.base.Ny) + (a * Y.base.Ny + b)) =
      if j < Y.base.aut.w then
        lookupC (setupY Y) j (a + Y.base.Ng * encJ.getD j 0) (absDiff b (dg.getD (2 * (j - 1)) 0))
      else lookupF (setupY Y) j (a + Y.base.Ng * encJ.getD j 0)
          ((b + Y.base.Ny - dg.getD (2 * (Y.base.aut.w - 1)) 0) * Y.r - lam) := by
  have hab : a * Y.base.Ny + b < Y.base.Ng * Y.base.Ny := by nlinarith
  have hP0 : 0 < Y.base.Ng * Y.base.Ny := by omega
  have hr1 : (j * (Y.base.Ng * Y.base.Ny) + (a * Y.base.Ny + b)) / (Y.base.Ng * Y.base.Ny) = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP0, Nat.div_eq_of_lt hab]
    simp
  have hr2 : (j * (Y.base.Ng * Y.base.Ny) + (a * Y.base.Ny + b)) % (Y.base.Ng * Y.base.Ny) =
      a * Y.base.Ny + b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hab]
  have hr3 : (a * Y.base.Ny + b) / Y.base.Ny = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]
    simp
  have hr4 : (a * Y.base.Ny + b) % Y.base.Ny = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hP : (setupY Y).S.I.P = Y.base.Ng * Y.base.Ny := rfl
  have hw : (setupY Y).S.I.w = Y.base.aut.w := rfl
  have hNy : (setupY Y).S.I.Ny = Y.base.Ny := rfl
  unfold rowCostY
  simp only [hP, hw, hNy, hr1, hr2, hr3, hr4]
  exact ite_eq_left ⟨hj1, hj⟩

/-- The window costs `cw[lam][q]` of `prepCfgY`. -/
lemma choiceY_cw (Y : YInst) (dg : Array ℕ) {lam q : ℕ} (hlam : lam < (setupY Y).r)
    (hq : q < (setupY Y).S.I.nch) :
    ((prepCfgY (setupY Y) dg).cw.getD lam #[]).getD q 0 =
      (((setupY Y).S.I.winC.getD q []).map fun code =>
        ((Array.range (((setupY Y).S.I.w + 1) * ((setupY Y).S.I.w + 1))).map fun code =>
          pairCostY (setupY Y) dg lam code).getD code 0).sum := by
  simp only [prepCfgY]
  rw [getD_map_range _ hlam, getD_map_range _ hq, foldl_add_eq, zero_add]

/-- The rows `rows[lam][idx]` of `prepCfgY`. -/
lemma choiceY_rows (Y : YInst) (dg : Array ℕ) {lam idx : ℕ} (hlam : lam < (setupY Y).r)
    (hidx : idx < ((setupY Y).S.I.w + 1) * (setupY Y).S.I.P) :
    ((prepCfgY (setupY Y) dg).rows.getD lam #[]).getD idx 0 =
      rowCostY (setupY Y) dg ((Array.range ((setupY Y).S.I.w + 1)).map fun j =>
        encFrom dg (setupY Y).S.I.Ng 0 (j - 1)) lam idx := by
  simp only [prepCfgY]
  rw [getD_map_range _ hlam, getD_map_range _ hidx]

/-- The index of the fine table: `r y_i + r Ny - (y_w r + lam) = (y_i + Ny - y_w) r - lam`. -/
lemma choiceY_fineIdx (yi yw lam r Ny : ℕ) (hyw : yw < Ny) :
    r * yi + r * Ny - (yw * r + lam) = (yi + Ny - yw) * r - lam := by
  have h1 : (yi + Ny - yw) * r + yw * r = r * yi + r * Ny := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    ring
  omega

/-! ## The cost of an edge and the cells of a compatible decision configuration -/

/-- The cost of an edge `(i, j)` with `j < w`. -/
theorem choiceY_cost_lt (e : Edge D.Q0.w) (κ : D.grids.DConf) (hj : (e.1.2 : ℕ) < D.Q0.w) :
    D.cost e κ = kappaBar (D.sub ((e.1.2 : ℕ) - e.1.1)) ((e.1.2 : ℕ) - e.1.1)
      (fun l => κ.2 (D.grids.gIdx ((e.1.1 : ℕ) + l) (by
        have := l.isLt; have : (e.1.1 : ℕ) < e.1.2 := e.2; show _ < D.Q0.w; omega)))
      (cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx e.1.1 (by
        have : (e.1.1 : ℕ) < e.1.2 := e.2; show _ ≤ D.Q0.w; omega))))
      (cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx e.1.2 (by
        show _ ≤ D.Q0.w; omega)))) := by
  unfold cost
  exact ite_eq_left hj

/-- The cost of an edge `(i, w)` to the leaving point. -/
theorem choiceY_cost_not_lt (e : Edge D.Q0.w) (κ : D.grids.DConf) (hj : ¬ (e.1.2 : ℕ) < D.Q0.w) :
    D.cost e κ = kappaBarF (D.sub ((e.1.2 : ℕ) - e.1.1)) D.r ((e.1.2 : ℕ) - e.1.1)
      (fun l => κ.2 (D.grids.gIdx ((e.1.1 : ℕ) + l) (by
        have := l.isLt; have : (e.1.1 : ℕ) < e.1.2 := e.2; show _ < D.Q0.w; omega)))
      (cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx e.1.1 (by
        have : (e.1.1 : ℕ) < e.1.2 := e.2; show _ ≤ D.Q0.w; omega))))
      (cellMod (D.r * D.Q0.G.Ny) (Nat.mul_pos D.r_pos D.Q0.G.Ny_pos) (κ.1 (D.grids.yIdx e.1.2 (by
        have := e.1.2.isLt; show _ ≤ D.Q0.w; omega)))) := by
  unfold cost
  exact ite_eq_right hj

theorem choiceY_kval (κ : D.grids.DConf) {i j : Fin (D.grids.w + D.grids.Ly + 1)}
    (h : i.val = j.val) : (κ.1 i).val = (κ.1 j).val := by
  obtain rfl : i = j := Fin.ext h
  rfl

/-- The gap cell of age `p + 1` is the digit `2 p + 1` of the configuration. -/
lemma choiceY_gap {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k p : ℕ)
    (hk : k < D.Q0.w) (hp : k = p + 1) :
    ((κ.2 (D.grids.gIdx k hk) : Fin D.Q0.G.Ng) : ℕ) =
      (cfgDigits D.Q0 (D.toP1 c)).toArray.getD (2 * p + 1) 0 := by
  subst hp
  refine (congrArg Fin.val (gap_eq hc (p + 1) hk)).trans ?_
  rw [arr_getD, cfgDigits_getD_g (D.toP1 c) (show p < D.Q0.w - 1 by omega)]
  simp [SpurProblem.gammaOf]

/-- The gap cell of age `0` is the gap class of the new point. -/
lemma choiceY_gap0 {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.Q0.w) (h0 : k = 0) :
    ((κ.2 (D.grids.gIdx k hk) : Fin D.Q0.G.Ng) : ℕ) = (D.aOf κ : ℕ) := by
  subst h0
  refine (congrArg Fin.val (gap_eq hc 0 hk)).trans ?_
  simp [SpurProblem.gammaOf]

/-- The height cell of age `p + 1 < w` is the digit `2 p` of the configuration. -/
lemma choiceY_height {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k p : ℕ)
    (hk : k ≤ D.Q0.w) (hkw : k < D.Q0.w) (hp : k = p + 1) :
    ((cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx k hk)) : Fin D.Q0.G.Ny) : ℕ) =
      (cfgDigits D.Q0 (D.toP1 c)).toArray.getD (2 * p) 0 := by
  subst hp
  refine (congrArg Fin.val (height_eq hc (p + 1) hkw)).trans ?_
  rw [arr_getD, cfgDigits_getD_y (D.toP1 c) (show p < D.Q0.w by omega)]
  simp [SpurProblem.etaOf]

/-- The height cell of age `0` is the height class of the new point. -/
lemma choiceY_height0 {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k ≤ D.Q0.w) (h0 : k = 0) :
    ((cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx k hk)) : Fin D.Q0.G.Ny) : ℕ) =
      (D.bOf κ : ℕ) := by
  subst h0
  refine (congrArg Fin.val (height_eq hc 0 (by have := D.w3; omega))).trans ?_
  simp [SpurProblem.etaOf]

/-- The digit of the height class `y_w` is below `Ny`. -/
lemma choiceY_yw_lt {Y : YInst} (hY : RepresentsY Y D) (c : D.grids.Config) :
    (cfgDigits D.Q0 (D.toP1 c)).toArray.getD (2 * (D.Q0.w - 1)) 0 < Y.base.Ny := by
  have hw3 := D.w3
  rw [arr_getD, cfgDigits_getD_y (D.toP1 c) (show D.Q0.w - 1 < D.Q0.w by omega),
    ← hY.base.Ny_eq]
  exact Fin.isLt _

/-- The fine cell of the leaving height is `y_w r + lam`. -/
lemma choiceY_fine {Y : YInst} (hY : RepresentsY Y D) {c : D.grids.Config} {κ : D.grids.DConf}
    (hc : D.grids.compat c κ) (k : ℕ) (hk : k ≤ D.Q0.w) (hkw : k = D.Q0.w) :
    ((cellMod (D.r * D.Q0.G.Ny) (Nat.mul_pos D.r_pos D.Q0.G.Ny_pos) (κ.1 (D.grids.yIdx k hk)) :
      Fin (D.r * D.Q0.G.Ny)) : ℕ) =
      (cfgDigits D.Q0 (D.toP1 c)).toArray.getD (2 * (D.Q0.w - 1)) 0 * D.r + D.lamOf κ := by
  have hw3 := D.w3
  subst hkw
  have e1 : (κ.1 (D.grids.yIdx D.Q0.w hk)).val = (κ.1 (Fin.last _)).val :=
    choiceY_kval κ (by show 1 + D.Q0.w = D.Q0.w + 1; omega)
  have hlt : ((D.toP1 c).2 ⟨D.Q0.w - 1, by omega⟩).val < D.Q0.G.Ny := Fin.isLt _
  have hlam : D.lamOf κ < D.r := lam_lt κ
  rw [arr_getD, cfgDigits_getD_y (D.toP1 c) (show D.Q0.w - 1 < D.Q0.w by omega)]
  show (κ.1 (D.grids.yIdx D.Q0.w hk)).val % (D.r * D.Q0.G.Ny) = _
  rw [e1, fine_eq hY hc]
  apply Nat.mod_eq_of_lt
  have h2 : (((D.toP1 c).2 ⟨D.Q0.w - 1, by omega⟩).val + 1) * D.r ≤ D.Q0.G.Ny * D.r :=
    Nat.mul_le_mul hlt (le_refl _)
  nlinarith

/-- The gap digits of a window edge `(i, i + k)`, `1 ≤ i`. -/
lemma choiceY_encWindow {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (i k : ℕ) (h1 : 1 ≤ i) (hk : i + k ≤ D.Q0.w) (Ng : ℕ) :
    encList Ng (gsList (G := D.Q0.G) fun l : Fin k =>
      κ.2 (D.grids.gIdx (i + l) (by have := l.isLt; show _ < D.Q0.w; omega))) =
      encFrom (cfgDigits D.Q0 (D.toP1 c)).toArray Ng (i - 1) k := by
  rw [encFrom_eq]
  unfold gsList
  congr 1
  congr 1
  funext l
  exact choiceY_gap hc _ _ _ (by omega)

/-- The gap digits of the edge `(0, j)` of the new point: the gap class `a` of the new point and
the digits `g_1, …, g_{j-1}`. -/
lemma choiceY_encNew {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (i k j : ℕ) (h0 : i = 0) (hkj : k = j) (hj1 : 1 ≤ j) (hk : i + k ≤ D.Q0.w) (Ng : ℕ) :
    encList Ng (gsList (G := D.Q0.G) fun l : Fin k =>
      κ.2 (D.grids.gIdx (i + l) (by have := l.isLt; show _ < D.Q0.w; omega))) =
      (D.aOf κ : ℕ) + Ng * encFrom (cfgDigits D.Q0 (D.toP1 c)).toArray Ng 0 (j - 1) := by
  subst h0
  subst hkj
  unfold gsList
  rw [encList_ofFn_pos Ng hj1, encFrom_eq]
  refine congrArg₂ (· + ·) ?_ (congrArg (Ng * ·) ?_)
  · exact choiceY_gap0 hc _ _ (by simp)
  · apply encList_ofFn_congr _ rfl
    intro l h1 h2
    exact choiceY_gap hc _ _ _ (by simp)

/-! ## The bounds of one edge -/

/-- An edge with `j < w` is bounded by the class table of its span. -/
lemma choiceY_class {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true) {k k' : ℕ}
    (hkk : k = k') (hk1 : 1 ≤ k) (hk2 : k < D.Q0.w) (gs : Fin k → Fin D.Q0.G.Ng)
    (b b' : Fin D.Q0.G.Ny) {g δ : ℕ} (hg : encList Y.base.Ng (gsList gs) = g)
    (hδ : absDiff (b : ℕ) (b' : ℕ) = δ) :
    kappaBar (D.sub k) k gs b b' ≤ (lookupC (setupY Y) k' g δ : ℝ) / 10 ^ Y.base.scaleExp := by
  rw [← hkk]
  subst hg hδ
  obtain ⟨-, -, hspan⟩ := choiceY_setupYOk hok
  have hw := hY.base.w_eq
  have hG := choiceY_eqGrid hY k
  have hlt : encList Y.base.Ng (gsList gs) < Y.base.Ng ^ k := encList_gsList_lt hG gs
  have hsp := hspan k hk1 (by omega)
  unfold lookupC
  rw [show (setupY Y).tblC = classTables Y from rfl, choiceY_classTables Y hk1 (by omega) hlt]
  exact kappaBar_le_costRow hG (D.sub k) (hY.sub_eq k hk1 hk2.le) hsp.2 k gs b b'

/-- An edge to the leaving point is bounded by the fine table of its span. -/
lemma choiceY_fineBound {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true) {k k' : ℕ}
    (hkk : k = k') (hk1 : 1 ≤ k) (hk2 : k ≤ D.Q0.w) (gs : Fin k → Fin D.Q0.G.Ng)
    (b : Fin D.Q0.G.Ny) (b'' : Fin (D.r * D.Q0.G.Ny)) {g e : ℕ}
    (hg : encList Y.base.Ng (gsList gs) = g)
    (he : D.r * (b : ℕ) + D.r * Y.base.Ny - (b'' : ℕ) = e) :
    kappaBarF (D.sub k) D.r k gs b b'' ≤ (lookupF (setupY Y) k' g e : ℝ) / 10 ^ Y.base.scaleExp := by
  rw [← hkk]
  subst hg he
  obtain ⟨-, -, hspan⟩ := choiceY_setupYOk hok
  have hw := hY.base.w_eq
  have hG := choiceY_eqGrid hY k
  have hlt : encList Y.base.Ng (gsList gs) < Y.base.Ng ^ k := encList_gsList_lt hG gs
  have hsp := hspan k hk1 (by omega)
  have hdvd : D.r ∣ (Y.spanP k).m := by
    rw [hY.r_eq]
    exact Nat.dvd_of_mod_eq_zero hsp.1
  unfold lookupF
  rw [show (setupY Y).tblF = fineTables Y from rfl, choiceY_fineTables Y hk1 (by omega) hlt,
    ← hY.r_eq]
  exact kappaBarF_le_fineRow hG (D.sub k) (hY.sub_eq k hk1 hk2) hsp.2 D.r_pos hdvd k gs b b''

/-- The bound of a window edge `(i, j)`, `1 ≤ i < j ≤ w`, by the entry `pairCostY`. -/
theorem choiceY_window {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (e : Edge D.Q0.w) (h1 : 1 ≤ (e.1.1 : ℕ)) :
    D.cost e κ ≤ (pairCostY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray (D.lamOf κ)
      ((e.1.1 : ℕ) * (Y.base.aut.w + 1) + e.1.2) : ℝ) / 10 ^ Y.base.scaleExp := by
  have hij : (e.1.1 : ℕ) < e.1.2 := e.2
  have hj : (e.1.2 : ℕ) ≤ D.Q0.w := Nat.lt_succ_iff.mp e.1.2.isLt
  have hw := hY.base.w_eq
  rw [choiceY_pairCost Y _ _ _ _ h1 hij (by omega)]
  by_cases hjl : (e.1.2 : ℕ) < D.Q0.w
  · rw [choiceY_cost_lt e κ hjl, ite_eq_left (show (e.1.2 : ℕ) < Y.base.aut.w by omega)]
    refine choiceY_class hY hok rfl (by omega) (by omega) _ _ _
      (choiceY_encWindow hc (e.1.1 : ℕ) ((e.1.2 : ℕ) - e.1.1) h1 (by omega) _) ?_
    rw [choiceY_height hc (e.1.1 : ℕ) ((e.1.1 : ℕ) - 1) (by omega) (by omega) (by omega),
      choiceY_height hc (e.1.2 : ℕ) ((e.1.2 : ℕ) - 1) hj hjl (by omega)]
  · have hjw : (e.1.2 : ℕ) = D.Q0.w := by omega
    rw [choiceY_cost_not_lt e κ hjl, ite_eq_right (show ¬ (e.1.2 : ℕ) < Y.base.aut.w by omega)]
    refine choiceY_fineBound hY hok rfl (by omega) (by omega) _ _ _
      (choiceY_encWindow hc (e.1.1 : ℕ) ((e.1.2 : ℕ) - e.1.1) h1 (by omega) _) ?_
    rw [choiceY_height hc (e.1.1 : ℕ) ((e.1.1 : ℕ) - 1) (by omega) (by omega) (by omega),
      choiceY_fine hY hc (e.1.2 : ℕ) hj hjw, ← hw, ← hY.r_eq]
    exact choiceY_fineIdx _ _ _ _ _ (choiceY_yw_lt hY c)

/-- The bound of the edge `(0, j)` of the new point by the entry `rowCostY`. -/
theorem choiceY_new {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (e : Edge D.Q0.w) (h0 : (e.1.1 : ℕ) = 0) :
    D.cost e κ ≤ (rowCostY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray
      ((Array.range ((setupY Y).S.I.w + 1)).map fun j =>
        encFrom (cfgDigits D.Q0 (D.toP1 c)).toArray (setupY Y).S.I.Ng 0 (j - 1))
      (D.lamOf κ) ((e.1.2 : ℕ) * (Y.base.Ng * Y.base.Ny) +
        ((D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ)) : ℝ) / 10 ^ Y.base.scaleExp := by
  have hij : (e.1.1 : ℕ) < e.1.2 := e.2
  have hj : (e.1.2 : ℕ) ≤ D.Q0.w := Nat.lt_succ_iff.mp e.1.2.isLt
  have hw := hY.base.w_eq
  have ha : (D.aOf κ : ℕ) < Y.base.Ng := hY.base.Ng_eq ▸ (D.aOf κ).isLt
  have hb : (D.bOf κ : ℕ) < Y.base.Ny := hY.base.Ny_eq ▸ (D.bOf κ).isLt
  rw [choiceY_rowCost Y _ _ _ _ _ _ (by omega) (by omega) ha hb,
    getD_map_range _ (show (e.1.2 : ℕ) < (setupY Y).S.I.w + 1 by
      show _ < Y.base.aut.w + 1; omega)]
  by_cases hjl : (e.1.2 : ℕ) < D.Q0.w
  · rw [choiceY_cost_lt e κ hjl, ite_eq_left (show (e.1.2 : ℕ) < Y.base.aut.w by omega)]
    refine choiceY_class hY hok (by omega) (by omega) (by omega) _ _ _
      (choiceY_encNew hc (e.1.1 : ℕ) ((e.1.2 : ℕ) - e.1.1) (e.1.2 : ℕ) h0 (by omega) (by omega)
        (by omega) _) ?_
    exact congrArg₂ absDiff (choiceY_height0 hc _ _ h0)
      (choiceY_height hc _ ((e.1.2 : ℕ) - 1) _ hjl (by omega))
  · have hjw : (e.1.2 : ℕ) = D.Q0.w := by omega
    rw [choiceY_cost_not_lt e κ hjl, ite_eq_right (show ¬ (e.1.2 : ℕ) < Y.base.aut.w by omega)]
    refine choiceY_fineBound hY hok (by omega) (by omega) (by omega) _ _ _
      (choiceY_encNew hc (e.1.1 : ℕ) ((e.1.2 : ℕ) - e.1.1) (e.1.2 : ℕ) h0 (by omega) (by omega)
        (by omega) _) ?_
    refine Eq.trans (congrArg₂ (fun x z => D.r * x + D.r * Y.base.Ny - z)
      (choiceY_height0 hc _ _ h0) (choiceY_fine hY hc _ _ hjw)) ?_
    rw [← hw, ← hY.r_eq]
    exact choiceY_fineIdx _ _ _ _ _ (choiceY_yw_lt hY c)

/-! ## The cost of a choice -/

/-- **The cost of a choice** at a compatible decision configuration is at most
`cw[lam][q] + rows[lam][rowB[q] + ab]` of the configuration data at the scale `S`. -/
theorem choiceCostY_le {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) {q : ℕ}
    (hq : q < (setupY Y).S.I.nch) (ch : List (Edge D.Q0.w))
    (hch : ch.map (fun x => (x.1.1.val, x.1.2.val)) = pairsOf Y.base.aut q) :
    D.toRev.choiceCostY κ ch ≤
      ((((prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).cw.getD (D.lamOf κ) #[]).getD q 0 +
        ((prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).rows.getD (D.lamOf κ) #[]).getD
          ((setupY Y).S.I.rowB.getD q 0 + ((D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ)) 0 : ℕ) : ℝ) /
        10 ^ Y.base.scaleExp := by
  obtain ⟨-, -, -, -, -, hshape⟩ := setupOk_spec (choiceY_setupOk hok)
  have hw := hY.base.w_eq
  have hNg := hY.base.Ng_eq
  have hNy := hY.base.Ny_eq
  set dg := (cfgDigits D.Q0 (D.toP1 c)).toArray with hdg
  set lam := D.lamOf κ with hlam
  set ab := (D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ with hab_def
  set encJ := (Array.range ((setupY Y).S.I.w + 1)).map fun j =>
    encFrom dg (setupY Y).S.I.Ng 0 (j - 1) with hencJ
  have hlamr : lam < (setupY Y).r := by
    show D.lamOf κ < Y.r
    rw [← hY.r_eq]
    exact lam_lt κ
  have hab : ab < Y.base.Ng * Y.base.Ny := by
    have : (D.aOf κ : ℕ) < Y.base.Ng := hNg ▸ (D.aOf κ).isLt
    have : (D.bOf κ : ℕ) < Y.base.Ny := hNy ▸ (D.bOf κ).isLt
    simp only [ab]
    nlinarith
  -- the bound of every edge
  let B : Edge D.Q0.w → ℕ := fun e => if 1 ≤ (e.1.1 : ℕ) then
    pairCostY (setupY Y) dg lam ((e.1.1 : ℕ) * (Y.base.aut.w + 1) + e.1.2)
    else rowCostY (setupY Y) dg encJ lam ((e.1.2 : ℕ) * (Y.base.Ng * Y.base.Ny) + ab)
  have hB : ∀ e ∈ ch, D.cost e κ ≤ (B e : ℝ) / 10 ^ Y.base.scaleExp := by
    intro e _
    simp only [B]
    split_ifs with h1
    · exact choiceY_window hY hok hc e h1
    · exact choiceY_new hY hok hc e (by omega)
  show (ch.map fun e => D.cost e κ).sum ≤ _
  refine (sum_map_le ch _ _ hB).trans (le_of_eq ?_)
  have hdiv : ∀ l : List (Edge D.Q0.w), (l.map fun x => (B x : ℝ) / 10 ^ Y.base.scaleExp).sum =
      ((l.map B).sum : ℝ) / 10 ^ Y.base.scaleExp := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp [ih, add_div]
  rw [hdiv]
  congr 2
  have hq' : q < Y.base.aut.chPtr.foldl max 0 := hq
  have hSI : (setupY Y).S.I = setupInstY Y.base := rfl
  -- the window part
  have hwin : (setupY Y).S.I.winC.getD q [] = ((ch.filter fun x => 1 ≤ (x.1.1 : ℕ)).map fun x =>
      (x.1.1 : ℕ) * (Y.base.aut.w + 1) + x.1.2) := by
    rw [hSI]
    simp only [setupInstY]
    rw [getD_map_of_lt _ _ (by simp only [Array.size_map, Array.size_range]; exact hq') (d' := []),
      getD_map_range _ hq', ← hch, List.filter_map, List.map_map]
    rfl
  have hcode : ∀ x ∈ ch.filter (fun x => 1 ≤ (x.1.1 : ℕ)),
      (x.1.1 : ℕ) * (Y.base.aut.w + 1) + x.1.2 <
        ((setupY Y).S.I.w + 1) * ((setupY Y).S.I.w + 1) := by
    intro x _
    have h1 := x.2
    have h2 := x.1.2.isLt
    change (x.1.1 : ℕ) * (Y.base.aut.w + 1) + x.1.2 < (Y.base.aut.w + 1) * (Y.base.aut.w + 1)
    have : (x.1.1 : ℕ) < x.1.2 := h1
    rw [← hw]
    nlinarith
  have hcw' : ((prepCfgY (setupY Y) dg).cw.getD lam #[]).getD q 0 =
      ((ch.filter fun x => 1 ≤ (x.1.1 : ℕ)).map B).sum := by
    rw [choiceY_cw Y dg hlamr hq, hwin, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have h1 : 1 ≤ (x.1.1 : ℕ) := by simpa using (List.mem_filter.mp hx).2
    simp only [Function.comp_apply, B, h1, ite_true]
    exact getD_map_range _ (hcode x hx) 0
  -- the edge of the new point
  have hnew : ((ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map B).sum =
      ((prepCfgY (setupY Y) dg).rows.getD lam #[]).getD ((setupY Y).S.I.rowB.getD q 0 + ab) 0 := by
    have hrowB : (setupY Y).S.I.rowB.getD q 0 =
        newJOf (pairsOf Y.base.aut q) * (Y.base.Ng * Y.base.Ny) := by
      rw [hSI]
      simp only [setupInstY]
      rw [getD_map_of_lt _ _ (by simp only [Array.size_map, Array.size_range]; exact hq')
        (d' := []), getD_map_range _ hq']
    have hf : (pairsOf Y.base.aut q).filter (fun p => p.1 = 0) =
        (ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ)) := by
      rw [← hch, List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases h : (x.1.1 : ℕ) = 0 <;> simp [h]
    have hlen := hshape q hq'
    rw [hf, List.length_map] at hlen
    have hJ : newJOf (pairsOf Y.base.aut q) = newJOf ((ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map
        fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ))) := by
      unfold newJOf
      rw [hf]
      congr 1
      symm
      rw [List.filter_eq_self]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at this ⊢
      omega
    have hrowsI : ∀ idx < (Y.base.aut.w + 1) * (Y.base.Ng * Y.base.Ny),
        ((prepCfgY (setupY Y) dg).rows.getD lam #[]).getD idx 0 =
          rowCostY (setupY Y) dg encJ lam idx :=
      fun idx h => choiceY_rows Y dg hlamr h
    rw [hrowB, hJ]
    have hsub : ∀ x ∈ ch.filter (fun x => ¬ 1 ≤ (x.1.1 : ℕ)), ¬ 1 ≤ (x.1.1 : ℕ) := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    generalize ch.filter (fun x => ¬ 1 ≤ (x.1.1 : ℕ)) = L at hlen hsub ⊢
    rcases L with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp only [List.map_nil, List.sum_nil]
      rw [show newJOf [] = 0 from rfl, zero_mul, zero_add, hrowsI ab (by nlinarith)]
      unfold rowCostY
      have : ab / (setupY Y).S.I.P = 0 := Nat.div_eq_of_lt hab
      simp [this]
    · have hx0 : ¬ 1 ≤ (x.1.1 : ℕ) := hsub x (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, B, hx0,
        ite_false]
      rw [show newJOf [((x.1.1 : ℕ), (x.1.2 : ℕ))] = x.1.2 by
        simp [newJOf, show (x.1.1 : ℕ) = 0 by omega]]
      rw [hrowsI _ (by
        have := x.1.2.isLt
        rw [← hw]
        nlinarith)]
    · simp at hlen
  rw [sum_map_split ch (fun x => 1 ≤ (x.1.1 : ℕ)) B, hcw', hnew]

end LookData

end TSPConstant3
