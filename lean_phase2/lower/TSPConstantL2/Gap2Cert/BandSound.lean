/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandTab
import TSPConstantL2.Gap2Cert.MainRefine
import TSPConstantL2.Gap2Cert.MainFastEq

/-!
# Band checker, soundness part 2: sub-cells, rows, pieces and `GapData2`

Two named hypotheses carry the parts proved elsewhere:

* `MainRowsHyp L κ c t` (item 7 of `RECORD_S2_main.md`): the rows of `MainCell.cellBounds` satisfy
  `MainC.Valid` on the open boxes of the sub-cells, under the map `MainCell.mainCOf` of the columns;
* `OvlHyp C Lv κ c t` (adapter to `Ovl.corrBoxM_farCorr`): a correction box whose `corrBoxM` flag
  is `true` gives `FarCorr` with its value at every configuration of the box with `s ≥ 0`, `r₂ > 0`
  (needed only when the overlap correction is on; `BandOvl.lean` derives it).

Results: `sub_sound` (one sub-cell: `L + Δ ≤ cellVal` on its open box, Proposition 3.9 with
Theorem O9 through `Lval_le_cellVal`), `rowVal_sound`, `pieceValR_sound` (pieces of box cells).
Aligned cells: `BandAligned.lean`; the final assembly `exists_gapData2_of_bands`: `BandPiece.lean`.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC Box farUmax tailTau)
open TSPCheckL2.Gap2.Band
open TSPCheckL2.Gap2.MainCell (MRow zeroRow cellBounds regions midIn)
open TSPCheck.Elem (piHi piLo)

local notation "MBox" => TSPCheckL2.Gap2.MainCell.Box

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Boxes as sets -/

/-- The lower and upper corners of a checker box. -/
def loV (B : MBox α) : Fin 3 → ℝ := ![val B.r3lo, val B.slo, val B.phlo]

def hiV (B : MBox α) : Fin 3 → ℝ := ![val B.r3hi, val B.shi, val B.phhi]

/-- The open and the closed box of a checker box. -/
def oSet (B : MBox α) : Set MainCell.P3 := MainCell.obox (loV B) (hiV B)

def cSet (B : MBox α) : Set MainCell.P3 := MainCell.cbox (loV B) (hiV B)

theorem mem_oSet {B : MBox α} {q : MainCell.P3} :
    q ∈ oSet B ↔ (val B.r3lo < q.1 ∧ q.1 < val B.r3hi) ∧ (val B.slo < q.2.1 ∧ q.2.1 < val B.shi) ∧
      (val B.phlo < q.2.2 ∧ q.2.2 < val B.phhi) := by
  simp [oSet, MainCell.obox, loV, hiV, mem_prod, mem_Ioo]

/-- Open boxes separated in one coordinate are disjoint. -/
theorem disj_sep {B B' : MBox α} (i : Fin 3) (h : hiV B i ≤ loV B' i ∨ hiV B' i ≤ loV B i) :
    Disjoint (oSet B) (oSet B') := by
  rw [Set.disjoint_left]
  intro q hq hq'
  rw [oSet, MainCell.mem_obox_iff] at hq hq'
  have h1 := hq i
  have h2 := hq' i
  simp only [mem_Ioo] at h1 h2
  rcases h with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The column map and the named hypotheses -/

/-- What the band checker certifies about a cell before it uses its rows. -/
structure CellOK (B : MBox α) : Prop where
  fin : isFin B.r3lo = true ∧ isFin B.r3hi = true ∧ isFin B.slo = true ∧ isFin B.shi = true ∧
    isFin B.phlo = true ∧ isFin B.phhi = true
  r3 : 0 < val B.r3lo ∧ val B.r3lo ≤ val B.r3hi
  s : 0 ≤ val B.slo ∧ val B.slo ≤ val B.shi
  sr : val B.shi ≤ val B.r3lo
  ph : 0 ≤ val B.phlo ∧ val B.phlo ≤ val B.phhi ∧ val B.phhi ≤ Real.pi

/-- The main-cell rows (item 7 of `RECORD_S2_main.md`, proved as `MainCell.cellBounds_valid`;
`BandMain.lean` derives this form): when `zeroOK` holds, the row of sub-cell `k + 1` of `cellBounds`
with flag `ok` satisfies `MainC.Valid` on the open box of the sub-cell under `mainCOf`, for every
`v₀₀` at least `∫ ρ Ē v₀₀` (the checker has no `V₀₀` column; `Lval` does not use it). -/
def MainRowsHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  TSPCheckL2.Gap2.LensJ.zeroOK (α := α) = true → ∀ (B : MBox α) (k : Fin 4), CellOK B →
    ((cellBounds L B).1.getD (k.val + 1) zeroRow).ok = true → ∀ v00 : ℝ,
    ∫ q in oSet (regions B k.succ), rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00 →
    (MainCell.mainCOf ((cellBounds L B).1.getD (k.val + 1) zeroRow) v00).Valid κ c t
      (oSet (regions B k.succ))

/-- **Named hypothesis** (adapter to `Ovl.corrBoxM_farCorr`, `BandOvl.lean`). -/
def OvlHyp (C : Cfg α) (Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α) (κ c t : ℝ) : Prop :=
  ∀ (x1 x2 x3 x4 x5 x6 : α) (r3 s φ : ℝ),
    (TSPCheckL2.Gap2.Ovl.corrBoxM Lv x1 x2 x3 x4 x5 x6 C.ugrid C.nth C.nsub C.nsplit
      (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).1
      (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).2).val.2 = true →
    val x1 ≤ r3 → r3 ≤ val x2 → val x3 ≤ s → s ≤ val x4 → val x5 ≤ φ → φ ≤ val x6 → 0 ≤ s →
    0 < r3 - s →
    FarCorr κ c t (pt2 r3 s φ) (pt3 r3)
      (val (TSPCheckL2.Gap2.Ovl.corrBoxM Lv x1 x2 x3 x4 x5 x6 C.ugrid C.nth C.nsub C.nsplit
        (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).1
        (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).2).val.1)

/-- The hypotheses of one level. -/
structure LevelHyps (C : Cfg α) (kF cF tF : α) : Prop where
  main : MainRowsHyp (levelOf kF cF tF) (val kF) (val cF) (val tF)
  ovl : C.ovl = true → OvlHyp C (ovlOf kF cF tF) (val kF) (val cF) (val tF)

theorem farCorr_mono {κ c t : ℝ} {p2 p3 : BHHBounds.Pt} {a b : ℝ} (h : FarCorr κ c t p2 p3 b)
    (hab : a ≤ b) : FarCorr κ c t p2 p3 a := by
  unfold FarCorr at *
  linarith

theorem valid_obox {B : MainC} {κ c t : ℝ} {a b : Fin 3 → ℝ}
    (h : B.Valid κ c t (MainCell.cbox a b)) : B.Valid κ c t (MainCell.obox a b) := by
  unfold MainC.Valid at *
  simp only [setIntegral_obox]
  exact h

/-! ## Helpers on the checks -/

theorem ltB_sound {a b : α} (h : ltB a b = true) : val a < val b := by
  simp only [ltB, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hp⟩ := h
  have h1 := isPos_sound hp
  have h2 := subDn_le b a hb ha h1.1
  linarith [h1.2]

theorem midIn_bounds {lo hi : α} (hl : isFin lo = true) (hh : isFin hi = true)
    (hle : val lo ≤ val hi) :
    isFin (midIn lo hi) = true ∧ val lo ≤ val (midIn lo hi) ∧ val (midIn lo hi) ≤ val hi := by
  unfold midIn
  dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨hl, le_rfl, hle⟩
  · exact ⟨hh, hle, le_rfl⟩
  · simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨hm, hlm⟩, hmh⟩ := h3
    exact ⟨hm, le_sound _ _ hl hm hlm, le_sound _ _ hm hh hmh⟩
  · exact ⟨hl, le_rfl, hle⟩

theorem consec_of_pairAll : ∀ (l : List α), PairAll (fun a b => val a ≤ val b) l →
    Consec (fun a b : α => val a ≤ val b) l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1, consec_of_pairAll (b :: rest) h.2⟩

theorem consec_le_last : ∀ (l : List α) (a : α) (d : α),
    Consec (fun x y : α => val x ≤ val y) (a :: l) → val a ≤ val ((a :: l).getLastD d)
  | [], a, _, _ => by simp
  | b :: l, a, d, h => by
    have := consec_le_last l b d h.2
    simp only [List.getLastD_cons] at this ⊢
    exact h.1.trans this

/-- Elements of a sorted list lie between its first and last elements. -/
theorem mem_between {l : List α} (h : Consec (fun x y : α => val x ≤ val y) l) {x : α} (hx : x ∈ l)
    (d e : α) : val (l.headD d) ≤ val x ∧ val x ≤ val (l.getLastD e) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.headD_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨le_rfl, consec_le_last l x e h⟩
    · refine ⟨consec_head_le val l a h x hx, ?_⟩
      cases l with
      | nil => simp at hx
      | cons b l =>
        have := (ih h.2 hx).2
        simpa [List.getLastD_cons] using this

theorem pairwiseB_sound {β : Type} {p : β → β → Bool} : ∀ {l : List β}, pairwiseB p l = true →
    l.Pairwise fun a b => p a b = true
  | [], _ => List.Pairwise.nil
  | a :: rest, h => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pairwiseB_sound h.2)

theorem pair_le : ∀ {l : List α}, Consec (fun x y : α => val x ≤ val y) l → ∀ {p : α × α},
    p ∈ pairs l → val p.1 ≤ val p.2
  | [], _, _, h => by simp [pairs] at h
  | [_], _, _, h => by simp [pairs] at h
  | a :: b :: rest, hc, p, h => by
    have e : pairs (a :: b :: rest) = (a, b) :: pairs (b :: rest) := rfl
    rw [e] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact hc.1
    · exact pair_le hc.2 h

/-- A point strictly inside the range of the edge list lies in a consecutive pair. -/
theorem exists_pair_lt {l : List α} (hz : val (zeroUp : α) = val (zeroDn : α)) {lo hi : α}
    (h0 : leFin (l.headD zeroUp) lo = true) (h1 : leFin hi (l.getLastD zeroDn) = true) {x : ℝ}
    (hx : val lo < x) (hx' : x < val hi) : ∃ p ∈ pairs l, val p.1 ≤ x ∧ x ≤ val p.2 := by
  have a0 := (leFin_sound h0).2.2
  have a1 := (leFin_sound h1).2.2
  match l, a0, a1 with
  | [], a0, a1 => simp only [List.headD_nil, List.getLastD_nil] at a0 a1; linarith
  | [a], a0, a1 => simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil] at a0 a1
                   linarith
  | a :: b :: rest, a0, a1 =>
    exact exists_pair_mem val (a :: b :: rest) zeroUp zeroDn x (by linarith) (by linarith) (by simp)

/-! ## The facts of a row -/

/-- The real content of `rowOK`. -/
structure RowFacts (blo bhi : α) (R : Row α) : Prop where
  fr : isFin R.r3lo = true ∧ isFin R.r3hi = true ∧ isFin R.slo = true ∧ isFin R.shi = true
  r3 : 0 < val R.r3lo ∧ val R.r3lo ≤ val R.r3hi
  s : 0 ≤ val R.slo ∧ val R.slo ≤ val R.shi
  sr : val R.shi ≤ val R.r3lo
  srt : Consec (fun x y : α => val x ≤ val y) R.phE
  finE : ∀ x ∈ R.phE, isFin x = true
  ph : ∀ x ∈ R.phE, 0 ≤ val x ∧ val x ≤ Real.pi
  band : val blo ≤ val R.r3lo ∧ val R.r3hi ≤ val bhi

theorem rowFacts {blo bhi : α} {R : Row α} (h : rowOK blo bhi R = true) : RowFacts blo bhi R := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hr3⟩, hs⟩, hss⟩, hsr⟩, hsrt⟩, hh⟩, hpi⟩, hlast⟩, hb1⟩, hb2⟩ := h
  have r1 := isPos_sound hr
  have r2 := leFin_sound hr3
  have s1 := isNonneg_sound hs
  have s2 := leFin_sound hss
  obtain ⟨hpa, hfe⟩ := sortedChk_sound hsrt
  have hc := consec_of_pairAll _ hpa
  have h0 := (isNonneg_sound hh).2
  have hl := (leFin_sound hlast).2.2
  have hp := (piLo_sound (α := α) hpi).2
  refine ⟨⟨r1.1, r2.2.1, s1.1, s2.2.1⟩, ⟨r1.2, r2.2.2⟩, ⟨s1.2, s2.2.2⟩, (leFin_sound hsr).2.2, hc, hfe,
    fun x hx => ?_, ⟨(leFin_sound hb1).2.2, (leFin_sound hb2).2.2⟩⟩
  obtain ⟨b1, b2⟩ := mem_between hc hx zeroDn zeroUp
  exact ⟨h0.trans b1, b2.trans (hl.trans hp)⟩

/-- The bounds of a sub-cell of a row. -/
theorem subBox_facts {blo bhi : α} {R : Row α} (F : RowFacts blo bhi R) (k : Fin 4) (e1 e2 : α) :
    val R.r3lo ≤ val (subBox R k e1 e2).r3lo ∧ val (subBox R k e1 e2).r3hi ≤ val R.r3hi ∧
      val R.slo ≤ val (subBox R k e1 e2).slo ∧ val (subBox R k e1 e2).shi ≤ val R.shi ∧
      (subBox R k e1 e2).phlo = e1 ∧ (subBox R k e1 e2).phhi = e2 ∧
      val (subBox R k e1 e2).r3lo ≤ val (subBox R k e1 e2).r3hi ∧
      val (subBox R k e1 e2).slo ≤ val (subBox R k e1 e2).shi ∧
      isFin (subBox R k e1 e2).r3lo = true ∧ isFin (subBox R k e1 e2).r3hi = true ∧
      isFin (subBox R k e1 e2).slo = true ∧ isFin (subBox R k e1 e2).shi = true ∧
      tboxOf R k = ⟨(subBox R k e1 e2).r3lo, (subBox R k e1 e2).r3hi, (subBox R k e1 e2).slo,
        (subBox R k e1 e2).shi⟩ := by
  obtain ⟨f1, f2, f3, f4⟩ := F.fr
  obtain ⟨mf, m1, m2⟩ := midIn_bounds f1 f2 F.r3.2
  obtain ⟨nf, n1, n2⟩ := midIn_bounds f3 f4 F.s.2
  fin_cases k
  · exact ⟨le_rfl, m2, le_rfl, n2, rfl, rfl, m1, n1, f1, mf, f3, nf, rfl⟩
  · exact ⟨m1, le_rfl, le_rfl, n2, rfl, rfl, m2, n1, mf, f2, f3, nf, rfl⟩
  · exact ⟨le_rfl, m2, n1, le_rfl, rfl, rfl, m1, n2, f1, mf, nf, f4, rfl⟩
  · exact ⟨m1, le_rfl, n1, le_rfl, rfl, rfl, m2, n2, mf, f2, nf, f4, rfl⟩

/-! ## One sub-cell -/

theorem tabsOf_getD (C : Cfg α) (L : LevelC α) (R : Row α) (k : Fin 4) :
    (#[tabsOf C L (tboxOf R 0), tabsOf C L (tboxOf R 1), tabsOf C L (tboxOf R 2),
      tabsOf C L (tboxOf R 3)] : Array (Tabs α)).getD k.val ⟨false, false, (zeroDn, false), []⟩ =
      tabsOf C L (tboxOf R k) := by
  fin_cases k <;> rfl

/-- **One sub-cell (Proposition 3.9 with Theorem O9)**: a valid sub-cell value is at most
`cellVal` of its open box. -/
theorem sub_sound {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hM : MainRowsHyp L κ c t)
    (hO : C.ovl = true → OvlHyp C Lv κ c t) (hcfg : cfgOK C = true) {blo bhi : α} {R : Row α}
    (hR : rowOK blo bhi R = true) {rows : List (Row α)} (hRr : R ∈ rows) {bs : List (CBox α)}
    (hbs : bs = [] ∨ bs = cboxesOf C Lv false rows)
    {P : Pre α} (hP : P ∈ presOf C L R) (hv : (subVal C bs P).2 = true) :
    val (subVal C bs P).1 ≤ cellVal κ c t (oSet P.box) := by
  -- global checks
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨hzu, hzd, hzle⟩ := leFin_sound hz
  have hz0 : val (zeroDn : α) = 0 :=
    le_antisymm (val_zeroDn_le hzd) ((zero_le_val_zeroUp hzu).trans hzle)
  have hzu0 : val (zeroUp : α) = val (zeroDn : α) :=
    le_antisymm hzle (hz0 ▸ zero_le_val_zeroUp hzu)
  have F := rowFacts hR
  -- the sub-cell
  simp only [presOf, MainFastEq.cellBoundsF_eq, List.mem_flatMap, List.mem_map] at hP
  obtain ⟨e, he, k, -, rfl⟩ := hP
  rw [tabsOf_getD] at hv ⊢
  set T := tabsOf C L (tboxOf R k) with hT
  set SB := subBox R k e.1 e.2 with hSB
  set r := (cellBounds L ⟨R.r3lo, R.r3hi, R.slo, R.shi, e.1, e.2⟩).1.getD (k.val + 1) zeroRow
    with hr
  obtain ⟨sb1, sb2, sb3, sb4, sb5, sb6, sb7, sb8, sbf1, sbf2, sbf3, sbf4, sbT⟩ :=
    subBox_facts F k e.1 e.2
  have he1 : e.1 ∈ R.phE := (mem_pairsL he).1
  have he2 : e.2 ∈ R.phE := (mem_pairsL he).2
  have hee : val e.1 ≤ val e.2 := pair_le F.srt he
  have hph1 := F.ph e.1 he1
  have hph2 := F.ph e.2 he2
  have hCell : CellOK (⟨R.r3lo, R.r3hi, R.slo, R.shi, e.1, e.2⟩ : MBox α) :=
    ⟨⟨F.fr.1, F.fr.2.1, F.fr.2.2.1, F.fr.2.2.2, F.finE _ he1, F.finE _ he2⟩, F.r3, F.s, F.sr,
      ⟨hph1.1, hee, hph2.2⟩⟩
  -- the bits
  set Z := gather T SB.phlo SB.phhi with hZdef
  set cr := corrG (wantC C (preOf T SB r)) C false bs SB with hcr
  set useC := (C.ovl && cr.2.1 && cr.2.2 && isNonneg cr.1 && isFin r.Dm &&
    isNonneg (mulDn cr.1 r.Dm)) with huseC
  set D : α := if useC = true then mulDn (mulDn cr.1 r.Dm) halfDn else zeroDn with hD
  set pp := posOf Z r with hpp
  set nn := negOf Z T.tau.1 r with hnn
  set d := subDn pp.1 nn.1 with hd
  have hsv : subVal C bs (preOf T SB r) = (addDn (mulDn d halfDn) D,
      ((Z.ok && r.ok && pp.2 && nn.2 && isFin pp.1 && isFin nn.1 && isNonneg r.M &&
        isFin (oneDn : α) && isNonneg d) && isFin (mulDn d halfDn) && isFin D &&
        isFin (addDn (mulDn d halfDn) D) && isFin (halfDn : α) &&
        (!useC || (isFin (mulDn cr.1 r.Dm) && isFin (halfDn : α))))) := rfl
  rw [hsv] at hv ⊢
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZ, hrok⟩, hp2⟩, hn2⟩, hpf⟩, hnf⟩, hMn⟩, h1f⟩, hdn⟩, hLf⟩, hDf⟩, hvf⟩,
    hhf⟩, hcf⟩ := hv
  obtain ⟨hfok, hbok, htau, htaun, hnng, hu1, -⟩ := gather_spec hZ
  -- the table constants
  let TC : TabC := ⟨fun a b => val (Z.u.get a b), fun a b => val (Z.k.get a b),
    fun a b => val (Z.p.get a b), val T.tau.1, if useC = true then val cr.1 else 0⟩
  have hu00 : val (Z.u.get false false) ≤ 1 := by
    obtain ⟨-, h1, hle⟩ := leFin_sound hu1
    exact hle.trans (val_oneDn_le h1)
  have hcr0 : 0 ≤ (if useC = true then val cr.1 else 0) := by
    split_ifs with hc
    · simp only [huseC, Bool.and_eq_true] at hc
      exact (isNonneg_sound hc.1.1.2).2
    · exact le_rfl
  have hS : TC.Signs := ⟨hu00, fun a b => (isNonneg_sound (hnng a b).1).2,
    fun a b => (isNonneg_sound (hnng a b).2.1).2, fun a b => (isNonneg_sound (hnng a b).2.2).2,
    (isNonneg_sound htaun).2, hcr0⟩
  have hU : 0 ≤ val (farUmax (gridOf C L (tboxOf R k))) := by
    have h := htau
    simp only [hT, tabsOf, tailTau, Bool.and_eq_true] at h
    exact (isNonneg_sound h.1.2).2
  -- validity at every configuration of the open sub-cell
  have hTv : ∀ q ∈ oSet SB, RhoSupp q →
      TC.Valid κ c t (val (farUmax (gridOf C L (tboxOf R k)))) (cfg q).1 (cfg q).2 := by
    rintro ⟨r3, s, φ⟩ hq ⟨hs0, hsr, hφ0, hφπ⟩
    rw [mem_oSet] at hq
    obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩⟩ := hq
    simp only at q1 q2 q3 q4 q5 q6 hs0 hsr hφ0 hφπ
    have hIB : InBox (tboxOf R k) r3 s := by
      rw [sbT]
      exact ⟨⟨q1.le, q2.le⟩, ⟨q3.le, q4.le⟩, by linarith, by linarith, hs0.le,
        lt_of_lt_of_le F.r3.1 sb1⟩
    obtain ⟨hIQ, hKm, hPs, htl⟩ := tabs_valid hL hK hcfg hZ hIB ⟨q5, q6⟩ hφ0.le hφπ.le
    refine ⟨hIQ, hKm, hPs, htl, ?_⟩
    show FarCorr κ c t (pt2 r3 s φ) (pt3 r3) (if useC = true then val cr.1 else 0)
    split_ifs with hc
    · have hc' := hc
      simp only [huseC, Bool.and_eq_true] at hc'
      obtain ⟨⟨⟨⟨⟨hov, hc1⟩, hc2⟩, -⟩, -⟩, -⟩ := hc'
      have hbs' : bs = cboxesOf C Lv false rows := by
        rcases hbs with hb | hb
        · rw [hcr, hb, corrG_nil] at hc2
          exact absurd hc2 (by simp)
        · exact hb
      obtain ⟨sl, hsel, hcrs⟩ := corrG_spec hc1
      obtain ⟨g1, g2, g3⟩ := selOf_spec hsel
      obtain ⟨i, i1, i2, hi, pr1, pr2⟩ := runOK_cover g1 q1.le q2.le
      obtain ⟨j, j1, j2, hj, ps1, ps2⟩ := runOK_cover g2 q3.le q4.le
      obtain ⟨p, p1, p2, hp, pq1, pq2⟩ := runOK_cover g3 q5.le q6.le
      have noff : ∀ (a b lo hi : α) (x : ℝ), val a ≤ x → x ≤ val b → val lo < x → x < val hi →
          offB a b lo hi = false := by
        intro a b lo hi x h1 h2 h3 h4
        rcases hx : offB a b lo hi
        · rfl
        · simp only [offB, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · linarith [(leFin_sound hx).2.2]
          · linarith [(leFin_sound hx).2.2]
      let X : CBox α := gridCB C Lv false i j p
      have hX : X ∈ bs := by
        rw [hbs']
        simp only [cboxesOf, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
        refine ⟨i, hi, j, ⟨hj, ?_⟩, p, hp, rfl⟩
        refine List.any_eq_true.2 ⟨R, hRr, ?_⟩
        rw [noff _ _ _ _ r3 pr1 pr2 (lt_of_le_of_lt sb1 q1) (lt_of_lt_of_le q2 sb2),
          noff _ _ _ _ s ps1 ps2 (lt_of_le_of_lt sb3 q3) (lt_of_lt_of_le q4 sb4)]
        rfl
      have hXoff : X.off sl = false := by
        simp [X, gridCB, CBox.off, mkCB, i1, i2, j1, j2, p1, p2]
      have hc1' : (corrOf bs sl).2.1 = true := by rw [← hcrs]; exact hc1
      obtain ⟨-, hcv, hle⟩ := (corrOf_spec hc1').2 X hX hXoff
      rw [show X.cv.get = _ from gridCB_cv C Lv false i j p] at hcv hle
      have hle' : val cr.1 ≤ val (TSPCheckL2.Gap2.Ovl.corrBoxM Lv (ivAt (ivsOf false C.cR) i).1
          (ivAt (ivsOf false C.cR) i).2 (ivAt (ivsOf false C.cS) j).1 (ivAt (ivsOf false C.cS) j).2
          (ivAt (ivsOf false C.cP) p).1 (ivAt (ivsOf false C.cP) p).2 C.ugrid C.nth C.nsub C.nsplit
          (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).1
          (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).2).val.1 := by
        rw [show cr = corrOf bs sl from hcrs]; exact hle
      have hfc := hO hov (ivAt (ivsOf false C.cR) i).1 (ivAt (ivsOf false C.cR) i).2 (ivAt (ivsOf false C.cS) j).1
        (ivAt (ivsOf false C.cS) j).2 (ivAt (ivsOf false C.cP) p).1 (ivAt (ivsOf false C.cP) p).2 r3 s φ hcv pr1 pr2
        ps1 ps2 pq1 pq2 hs0.le (by linarith)
      exact farCorr_mono hfc hle'
    · exact farCorr_zero hK.pos hK.lt1 (by rw [nrm_pt2' (by linarith)]; linarith)
  -- main-cell bounds and the value of the sub-cell
  set v00 := ∫ q in oSet SB, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false with hv00
  have hBv : (MainCell.mainCOf r v00).Valid κ c t (oSet SB) := hM hz _ k hCell hrok v00 le_rfl
  have hLv : Lval TC (MainCell.mainCOf r v00) ≤ cellVal κ c t (oSet SB) :=
    Lval_le_cellVal hK.pos hK.lt1 hU (MainCell.measurableSet_obox _ _) TC (MainCell.mainCOf r v00) hS
      hTv hBv
  have hLval : Lval TC (MainCell.mainCOf r v00) = (1 / 2) * ((1 - val (Z.u.get false false)) * val r.M +
      ∑ a : Bool, ∑ b : Bool,
        (val (Z.k.get a b) * val (r.W (MainCell.wCol a b)) + val (Z.p.get a b) * val (r.W (MainCell.wCol a b))) -
      (val (Z.u.get true false) * val (r.V 0) + val (Z.u.get false true) * val (r.V 1) +
        val (Z.u.get true true) * val (r.V 2)) - val T.tau.1 * val r.Dp +
      (if useC = true then val cr.1 else 0) * val r.Dm) := rfl
  have hfu : isFin (Z.u.get false false) = true := (leFin_sound hu1).1
  have hpos : val pp.1 ≤ (1 - val (Z.u.get false false)) * val r.M +
      ∑ a : Bool, ∑ b : Bool,
        (val (Z.k.get a b) * val (r.W (wIx a b)) + val (Z.p.get a b) * val (r.W (wIx a b))) :=
    posOf_le hp2 hz0 hfu hu00 (isNonneg_sound hMn).2 h1f
  have hneg : val (Z.u.get true false) * val (r.V 0) + val (Z.u.get false true) * val (r.V 1) +
      val (Z.u.get true true) * val (r.V 2) + val T.tau.1 * val r.Dp ≤ val nn.1 := negOf_ge hn2
  have hdle : val d ≤ val pp.1 - val nn.1 := subDn_le pp.1 nn.1 hpf hnf (isNonneg_sound hdn).1
  have hd0 := (isNonneg_sound hdn).2
  have hhalf : val (halfDn : α) ≤ 1 / 2 := by
    have := ofDyadicDn_le (α := α) 1 1 hhf
    norm_num at this
    exact this
  have hL1 := mulDn_le d halfDn (isNonneg_sound hdn).1 hhf hLf
  have hL2 : val d * val (halfDn : α) ≤ val d * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hd0
  have hDle : val D ≤ (1 / 2) * ((if useC = true then val cr.1 else 0) * val r.Dm) := by
    rw [hD]
    split_ifs with hc
    · have hc' := hc
      simp only [huseC, Bool.and_eq_true] at hc'
      obtain ⟨⟨⟨-, hcn⟩, hDmf⟩, hmn⟩ := hc'
      simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hcf
      have m1 := mulDn_le _ _ (isNonneg_sound hcn).1 hDmf hcf.1
      have m2 := mulDn_le _ _ hcf.1 hhf (by rw [hD, if_pos hc] at hDf; exact hDf)
      have m3 : val (mulDn cr.1 r.Dm) * val (halfDn : α) ≤ val (mulDn cr.1 r.Dm) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hhalf (isNonneg_sound hmn).2
      linarith
    · rw [hz0]; simp
  have hv1 := addDn_le _ _ hLf hDf hvf
  simp only [Fintype.sum_bool, wIx, MainCell.wCol] at hpos hLval
  show val (addDn (mulDn d halfDn) D) ≤ cellVal κ c t (oSet SB)
  linarith

/-! ## Rows -/

/-- The open rectangle of a row. -/
def rowSet (R : Row α) : Set MainCell.P3 :=
  {q | val R.r3lo < q.1 ∧ q.1 < val R.r3hi ∧ val R.slo < q.2.1 ∧ q.2.1 < val R.shi}

theorem subBox_ph (R : Row α) (k : Fin 4) (e1 e2 : α) :
    (subBox R k e1 e2).phlo = e1 ∧ (subBox R k e1 e2).phhi = e2 := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

theorem subBox_disj (R : Row α) (e1 e2 : α) {k k' : Fin 4} (h : k ≠ k') :
    Disjoint (oSet (subBox R k e1 e2)) (oSet (subBox R k' e1 e2)) := by
  fin_cases k <;> fin_cases k' <;>
    first
    | exact absurd rfl h
    | exact disj_sep 0 (Or.inl (le_of_eq rfl))
    | exact disj_sep 0 (Or.inr (le_of_eq rfl))
    | exact disj_sep 1 (Or.inl (le_of_eq rfl))
    | exact disj_sep 1 (Or.inr (le_of_eq rfl))

/-- **One row**: its valid sub-cells give disjoint cells inside the row with `L ≤ cellVal`, and
the value of the row is at most their positive sum. -/
theorem rowVal_sound {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hM : MainRowsHyp L κ c t)
    (hO : C.ovl = true → OvlHyp C Lv κ c t) (hcfg : cfgOK C = true) {blo bhi : α} {R : Row α}
    (hR : rowOK blo bhi R = true) {rows : List (Row α)} (hRr : R ∈ rows) {bs : List (CBox α)}
    (hbs : bs = [] ∨ bs = cboxesOf C Lv false rows) (hv : (rowVal C L bs R).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ), PieceOK κ c t (rowSet R) es ∧
      val (rowVal C L bs R).1 ≤ posSum es := by
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨hzu, hzd, hzle⟩ := leFin_sound hz
  have hz0 : val (zeroDn : α) = 0 :=
    le_antisymm (val_zeroDn_le hzd) ((zero_le_val_zeroUp hzu).trans hzle)
  have F := rowFacts hR
  set ps := presOf C L R with hps
  have hrv : rowVal C L bs R = sumPos (ps.map (subVal C bs)) := rfl
  rw [hrv] at hv ⊢
  refine ⟨(ps.filter fun P => (subVal C bs P).2).map fun P => (oSet P.box, val (subVal C bs P).1),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 he
    obtain ⟨hP1, hP2⟩ := List.mem_filter.1 hP
    exact ⟨MainCell.measurableSet_obox _ _, sub_sound hL hK hM hO hcfg hR hRr hbs hP1 hP2⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [hps]
    unfold presOf
    refine List.pairwise_flatMap.2 ⟨fun e _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange 4).imp fun hne => subBox_disj R e.1 e.2 hne
    · refine (pairs_sep val R.phE F.srt).imp fun {e e'} hee' => ?_
      intro P hP P' hP'
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hP
      obtain ⟨k', -, rfl⟩ := List.mem_map.1 hP'
      refine disj_sep 2 (Or.inl ?_)
      show val (subBox R k e.1 e.2).phhi ≤ val (subBox R k' e'.1 e'.2).phlo
      rw [(subBox_ph R k e.1 e.2).2, (subBox_ph R k' e'.1 e'.2).1]
      exact hee'
  · intro e he
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 he
    have hP1 := (List.mem_filter.1 hP).1
    rw [hps] at hP1
    simp only [presOf, List.mem_flatMap, List.mem_map] at hP1
    obtain ⟨e, -, k, -, rfl⟩ := hP1
    obtain ⟨sb1, sb2, sb3, sb4, -⟩ := subBox_facts F k e.1 e.2
    intro q hq
    rw [mem_oSet] at hq
    exact ⟨lt_of_le_of_lt sb1 hq.1.1, lt_of_lt_of_le hq.1.2 sb2, lt_of_le_of_lt sb3 hq.2.1.1,
      lt_of_lt_of_le hq.2.1.2 sb4⟩
  · refine (sumPos_le hv hz0).trans (le_of_eq ?_)
    unfold posPart posSum
    rw [List.filter_map, List.map_map, List.map_map]
    rfl

/-! ## Pieces -/

theorem sumDn_fin_foldl : ∀ (l : List (α × Bool)) (acc : α × Bool), (l.foldl dStep acc).2 = true →
    (acc.2 = true → isFin acc.1 = true) → isFin (l.foldl dStep acc).1 = true
  | [], acc, h, hf => hf h
  | x :: l, acc, h, _ => by
    rw [List.foldl_cons] at h ⊢
    exact sumDn_fin_foldl l _ h fun h' => by
      simp only [dStep, Bool.and_eq_true] at h'
      exact h'.2

theorem sumDn_fin {l : List (α × Bool)} (h : (sumDn l).2 = true) : isFin (sumDn l).1 = true :=
  sumDn_fin_foldl l _ h fun h => h

theorem levels_facts {ts : List α} (h : levelsOK ts = true) :
    isPos (ts.headD zeroDn) = true ∧
      ∀ i, i + 1 < ts.length → ltB (levelT ts i) (levelT ts (i + 1)) = true := by
  simp only [levelsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

/-- The open `r₃` range of a piece. -/
def bandSet (P : Piece α) : Set MainCell.P3 := {q | val P.blo < q.1 ∧ q.1 < val P.bhi}

/-- The real levels of a level list. -/
def tOf (ts : List α) (j : ℕ) : ℝ := val (levelT ts j)

/-- **One piece of box cells**: its rows give disjoint cells in its `r₃` range with `L ≤ cellVal`, and the value
of the piece is at most the weight times their positive sum. -/
theorem pieceValR_sound {C : Cfg α} {kF cF : α} {ts : List α} {P : Piece α}
    (hK : KapOk (val kF)) (H : LevelHyps C kF cF (levelT ts P.j))
    (h : (pieceValR C kF cF ts P).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (tOf ts P.j) (bandSet P) es ∧
        val (pieceValR C kF cF ts P).1 ≤ wOf (tOf ts) P.j * posSum es := by
  set tF := levelT ts P.j
  set L := levelOf kF cF tF
  set Lv := ovlOf kF cF tF
  set bs := (if C.ovl && C.rowOvl then cboxesOf C Lv false P.rows else []) with hbsdef
  have hbs : bs = [] ∨ bs = cboxesOf C Lv false P.rows := by
    rw [hbsdef]; split_ifs <;> simp
  have hpv : pieceValR C kF cF ts P = (mulDn (weightOf ts P.j) (sumDn (P.rows.map (rowVal C L bs))).1,
      cfgOK C && levelsOK ts && decide (P.j < ts.length) && isNonneg (weightOf ts P.j) &&
        (sumDn (P.rows.map (rowVal C L bs))).2 &&
        isFin (mulDn (weightOf ts P.j) (sumDn (P.rows.map (rowVal C L bs))).1) &&
        P.rows.all (rowOK P.blo P.bhi) && pairwiseB rowSep P.rows) := rfl
  rw [hpv] at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hcfg, hlev⟩, hj⟩, hw⟩, hs⟩, hvf⟩, hrows⟩, hsep⟩ := h
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨hzu, hzd, hzle⟩ := leFin_sound hz
  have hz0 : val (zeroDn : α) = 0 :=
    le_antisymm (val_zeroDn_le hzd) ((zero_le_val_zeroUp hzu).trans hzle)
  have hL := levelOf_valid kF cF tF
  have hflags := sumDn_flags (P.rows.map (rowVal C L bs)) _ hs
  have hrow : ∀ R ∈ P.rows, ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (val tF) (rowSet R) es ∧ val (rowVal C L bs R).1 ≤ posSum es :=
    fun R hR => rowVal_sound hL hK H.main H.ovl hcfg (hrows R hR) hR hbs
      (hflags _ (List.mem_map.2 ⟨R, hR, rfl⟩))
  choose! f hf using hrow
  refine ⟨P.rows.flatMap f, ⟨fun e he => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨R, hR, he⟩ := List.mem_flatMap.1 he
    exact (hf R hR).1.ok e he
  · refine List.pairwise_flatMap.2 ⟨fun R hR => (hf R hR).1.disj, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (pairwiseB_sound hsep)
    intro R R' hR hR' hsep' e he e' he'
    refine Set.disjoint_of_subset ((hf R hR).1.sub e he) ((hf R' hR').1.sub e' he') ?_
    rw [Set.disjoint_left]
    rintro q ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    simp only [rowSep, Bool.or_eq_true] at hsep'
    rcases hsep' with ((h | h) | h) | h <;> linarith [(leFin_sound h).2.2]
  · obtain ⟨R, hR, he⟩ := List.mem_flatMap.1 he
    have F := rowFacts (hrows R hR)
    intro q hq
    obtain ⟨a1, a2, -, -⟩ := (hf R hR).1.sub e he hq
    exact ⟨lt_of_le_of_lt F.band.1 a1, lt_of_lt_of_le a2 F.band.2⟩
  · -- the sum and the weight
    have hsum := sumDn_le hs hz0
    have hrs : ((P.rows.map (rowVal C L bs)).map fun x => val x.1).sum ≤
        ((P.rows.map fun R => posSum (f R))).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun R hR => (hf R hR).2
    rw [← posSum_flatMap] at hrs
    have hw' := isNonneg_sound hw
    have hsf := sumDn_fin hs
    have hm := mulDn_le _ _ hw'.1 hsf hvf
    have hS0 := posSum_nonneg (P.rows.flatMap f)
    have hwle : val (weightOf ts P.j) ≤ wOf (tOf ts) P.j := by
      by_cases hj0 : P.j = 0
      · have e : weightOf ts P.j = levelT ts 0 := by simp [weightOf, hj0]
        rw [e]
        simp [wOf, tOf, hj0]
      · have e : weightOf ts P.j = subDn (levelT ts P.j) (levelT ts (P.j - 1)) := by
          simp [weightOf, hj0]
        have hlt := (levels_facts hlev).2 (P.j - 1) (by omega)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)] at hlt
        simp only [ltB, Bool.and_eq_true] at hlt
        have hwf := hw'.1
        rw [e] at hwf ⊢
        have := subDn_le _ _ hlt.1.2 hlt.1.1 hwf
        simp only [wOf, tOf, hj0, ite_false]
        exact this
    calc val (mulDn (weightOf ts P.j) (sumDn (P.rows.map (rowVal C L bs))).1)
        ≤ val (weightOf ts P.j) * val (sumDn (P.rows.map (rowVal C L bs))).1 := hm
      _ ≤ val (weightOf ts P.j) * posSum (P.rows.flatMap f) :=
        mul_le_mul_of_nonneg_left (hsum.trans hrs) hw'.2
      _ ≤ wOf (tOf ts) P.j * posSum (P.rows.flatMap f) := mul_le_mul_of_nonneg_right hwle hS0

/-! ## Levels and the final assembly -/

theorem levels_facts' {ts : List α} (h : levelsOK ts = true) :
    0 < tOf ts 0 ∧ ∀ i, i + 1 < ts.length → tOf ts i < tOf ts (i + 1) := by
  obtain ⟨h0, h1⟩ := levels_facts h
  refine ⟨?_, fun i hi => ltB_sound (h1 i hi)⟩
  have := (isPos_sound h0).2
  cases ts with
  | nil => simpa [tOf, levelT] using this
  | cons a l => simpa [tOf, levelT] using this

theorem levels_mono {ts : List α} (h : levelsOK ts = true) :
    ∀ i j, i < j → j < ts.length → tOf ts i < tOf ts j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := (levels_facts' h).2 j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | e
    · exact (ih hlt (by omega)).trans hs
    · rw [e]; exact hs

theorem levels_pos {ts : List α} (h : levelsOK ts = true) : ∀ j < ts.length, 0 < tOf ts j := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact (levels_facts' h).1
  · exact (levels_facts' h).1.trans (levels_mono h 0 j hj0 hj)

end Band

end Gap2

end

end TSPConstantL2
