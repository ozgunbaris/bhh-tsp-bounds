/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandSound
import TSPConstantL2.Gap2Cert.CellsRefineU
import TSPConstantL2.Gap2Cert.CellsDisj

/-!
# Band checker, soundness part 3: aligned cells

* `sub_soundG`: `sub_sound` for any measurable set `S` inside the open box `B` that selects the
  bins, with the correction boxes selected by the runs of a box `Bc` that contains the
  configurations of `S`, the main-cell bounds of `S` as a hypothesis and the grid boxes of the
  configurations of `S` in the box list (`GridIn`).
* The real parameters of a checker cell (`xOf`: star edges are `r₃*`, a constant face is the
  point of its interval nearest to `π`), `cellRel_of` (`CellRel` from `cellTest`), `ctx_of`.
* The set of an aligned sub-cell is its image set `subCellSet` intersected with the open hull box
  (`setA`); it differs from `subCellSet` by a null set (`AlignedHullHyp`), so the bounds of
  `alignedCells_sound` hold on it.
* Disjointness: sub-cells of a cell (`Ctx.sub_disjoint`), cells of a row (`chain_disjoint` in `φ`
  with `phiNext`), rows of a column (`chain_disjoint` in `s` with `rowNext`), columns
  (`chain_disjoint` in `r₃`).
* **`pieceValA_sound`**: a checked piece of aligned columns gives disjoint cells in its `r₃` range
  with `L ≤ cellVal`, and its value is at most the weight times their positive sum.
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
open TSPCheckL2.Gap2.Cells (CellP Face Edge CellOut cellBoundsC subcellHulls columnEdges
  columnCells rStar eqA rankF)

local notation "MBox" => TSPCheckL2.Gap2.MainCell.Box

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## One sub-cell on any set -/

/-- The configuration `q` lies in the closed correction box `(i, j, p)`. -/
def InCB (C : Cfg α) (wid : Bool) (q : MainCell.P3) (i j p : ℕ) : Prop :=
  val (ivAt (ivsOf wid C.cR) i).1 ≤ q.1 ∧ q.1 ≤ val (ivAt (ivsOf wid C.cR) i).2 ∧
    val (ivAt (ivsOf wid C.cS) j).1 ≤ q.2.1 ∧ q.2.1 ≤ val (ivAt (ivsOf wid C.cS) j).2 ∧
    val (ivAt (ivsOf wid C.cP) p).1 ≤ q.2.2 ∧ q.2.2 ≤ val (ivAt (ivsOf wid C.cP) p).2

/-- The grid boxes that contain the configurations of a set lie in `bs`. -/
def GridIn (C : Cfg α) (Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α) (wid : Bool) (F : Set MainCell.P3)
    (bs : List (CBox α)) : Prop :=
  ∀ q ∈ F, RhoSupp q → ∀ i < (ivsOf wid C.cR).size, ∀ j < (ivsOf wid C.cS).size,
    ∀ p < (ivsOf wid C.cP).size, InCB C wid q i j p → gridCB C Lv wid i j p ∈ bs

theorem noff_of (a b lo hi : α) (x : ℝ) (h1 : val a ≤ x) (h2 : x ≤ val b) (h3 : val lo < x)
    (h4 : x < val hi) : offB a b lo hi = false := by
  rcases hx : offB a b lo hi
  · rfl
  · simp only [offB, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · linarith [(leFin_sound hx).2.2]
    · linarith [(leFin_sound hx).2.2]

/-- **One sub-cell on a set `S`** (Proposition 3.9 with Theorem O9): `sub_sound` with the bins
selected by the open box `B ⊇ S`, the correction boxes by `Bc`, and the main-cell bounds of `S`
as the hypothesis `hM`. -/
theorem sub_soundG {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hO : C.ovl = true → OvlHyp C Lv κ c t)
    (hcfg : cfgOK C = true) {TB : Box α} {B Bc : MBox α} {r : MRow α} {S : Set MainCell.P3}
    (hSm : MeasurableSet S) (hSB : S ⊆ oSet B) (hSc : ∀ q ∈ S, RhoSupp q → q ∈ oSet Bc)
    (hTB : ∀ q ∈ S, RhoSupp q → InBox TB q.1 q.2.1)
    {wid : Bool} {bs : List (CBox α)} (hbs : bs = [] ∨ GridIn C Lv wid S bs)
    (hM : r.ok = true → ∀ v00 : ℝ, ∫ q in S, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00 →
      (MainCell.mainCOf r v00).Valid κ c t S)
    (hv : (subValB C wid bs Bc (preOf (tabsOf C L TB) B r)).2 = true) :
    val (subValB C wid bs Bc (preOf (tabsOf C L TB) B r)).1 ≤ cellVal κ c t S := by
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
  set T := tabsOf C L TB with hT
  set SB := B with hSBd
  -- the bits
  set Z := gather T SB.phlo SB.phhi with hZdef
  set cr := corrG (wantC C (preOf T SB r)) C wid bs Bc with hcr
  set useC := (C.ovl && cr.2.1 && cr.2.2 && isNonneg cr.1 && isFin r.Dm &&
    isNonneg (mulDn cr.1 r.Dm)) with huseC
  set D : α := if useC = true then mulDn (mulDn cr.1 r.Dm) halfDn else zeroDn with hD
  set pp := posOf Z r with hpp
  set nn := negOf Z T.tau.1 r with hnn
  set d := subDn pp.1 nn.1 with hd
  have hsv : subValB C wid bs Bc (preOf T SB r) = (addDn (mulDn d halfDn) D,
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
  have hU : 0 ≤ val (farUmax (gridOf C L TB)) := by
    have h := htau
    simp only [hT, tabsOf, tailTau, Bool.and_eq_true] at h
    exact (isNonneg_sound h.1.2).2
  -- validity at every configuration of the open sub-cell
  have hTv : ∀ q ∈ S, RhoSupp q →
      TC.Valid κ c t (val (farUmax (gridOf C L TB))) (cfg q).1 (cfg q).2 := by
    rintro ⟨r3, s, φ⟩ hqS ⟨hs0, hsr, hφ0, hφπ⟩
    have hIB : InBox TB r3 s := hTB _ hqS ⟨hs0, hsr, hφ0, hφπ⟩
    have hqc := hSc _ hqS ⟨hs0, hsr, hφ0, hφπ⟩
    have hq := hSB hqS
    rw [mem_oSet] at hq hqc
    obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩⟩ := hq
    obtain ⟨⟨c1', c2'⟩, ⟨c3', c4'⟩, ⟨c5', c6'⟩⟩ := hqc
    simp only at q1 q2 q3 q4 q5 q6 c1' c2' c3' c4' c5' c6' hs0 hsr hφ0 hφπ
    obtain ⟨hIQ, hKm, hPs, htl⟩ := tabs_valid hL hK hcfg hZ hIB ⟨q5, q6⟩ hφ0.le hφπ.le
    refine ⟨hIQ, hKm, hPs, htl, ?_⟩
    show FarCorr κ c t (pt2 r3 s φ) (pt3 r3) (if useC = true then val cr.1 else 0)
    split_ifs with hc
    · have hc' := hc
      simp only [huseC, Bool.and_eq_true] at hc'
      obtain ⟨⟨⟨⟨⟨hov, hc1⟩, hc2⟩, -⟩, -⟩, -⟩ := hc'
      have hb : GridIn C Lv wid S bs := by
        rcases hbs with hb | hb
        · rw [hcr, hb, corrG_nil] at hc2
          exact absurd hc2 (by simp)
        · exact hb
      obtain ⟨sl, hsel, hcrs⟩ := corrG_spec hc1
      obtain ⟨g1, g2, g3⟩ := selOf_spec hsel
      obtain ⟨i, i1, i2, hi, x1, x2⟩ := runOK_cover g1 c1'.le c2'.le
      obtain ⟨j, j1, j2, hj, x3, x4⟩ := runOK_cover g2 c3'.le c4'.le
      obtain ⟨p, p1, p2, hp, x5, x6⟩ := runOK_cover g3 c5'.le c6'.le
      have hX := hb _ hqS ⟨hs0, hsr, hφ0, hφπ⟩ i hi j hj p hp ⟨x1, x2, x3, x4, x5, x6⟩
      have hXoff : (gridCB C Lv wid i j p).off sl = false := by
        simp [gridCB, CBox.off, mkCB, i1, i2, j1, j2, p1, p2]
      have hc1' : (corrOf bs sl).2.1 = true := by rw [← hcrs]; exact hc1
      obtain ⟨-, hcv, hle⟩ := (corrOf_spec hc1').2 _ hX hXoff
      rw [gridCB_cv] at hcv hle
      have hle' : val cr.1 ≤ val (TSPCheckL2.Gap2.Ovl.corrBoxM Lv (ivAt (ivsOf wid C.cR) i).1
          (ivAt (ivsOf wid C.cR) i).2 (ivAt (ivsOf wid C.cS) j).1 (ivAt (ivsOf wid C.cS) j).2
          (ivAt (ivsOf wid C.cP) p).1 (ivAt (ivsOf wid C.cP) p).2 C.ugrid C.nth C.nsub C.nsplit
          (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).1
          (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).2).val.1 := by
        rw [show cr = corrOf bs sl from hcrs]; exact hle
      have hfc := hO hov (ivAt (ivsOf wid C.cR) i).1 (ivAt (ivsOf wid C.cR) i).2 (ivAt (ivsOf wid C.cS) j).1
        (ivAt (ivsOf wid C.cS) j).2 (ivAt (ivsOf wid C.cP) p).1 (ivAt (ivsOf wid C.cP) p).2 r3 s φ hcv x1 x2
        x3 x4 x5 x6 hs0.le (by linarith)
      exact farCorr_mono hfc hle'
    · exact farCorr_zero hK.pos hK.lt1 (by rw [nrm_pt2' (by linarith)]; linarith)
  -- main-cell bounds and the value of the sub-cell
  set v00 := ∫ q in S, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false with hv00
  have hBv : (MainCell.mainCOf r v00).Valid κ c t S := hM hrok v00 le_rfl
  have hLv : Lval TC (MainCell.mainCOf r v00) ≤ cellVal κ c t S :=
    Lval_le_cellVal hK.pos hK.lt1 hU hSm TC (MainCell.mainCOf r v00) hS hTv hBv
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
  show val (addDn (mulDn d halfDn) D) ≤ cellVal κ c t S
  linarith


/-! ## Small facts -/

theorem mem_cSet {B : MBox α} {q : MainCell.P3} :
    q ∈ cSet B ↔ (val B.r3lo ≤ q.1 ∧ q.1 ≤ val B.r3hi) ∧ (val B.slo ≤ q.2.1 ∧ q.2.1 ≤ val B.shi) ∧
      (val B.phlo ≤ q.2.2 ∧ q.2.2 ≤ val B.phhi) := by
  rw [cSet, MainCell.cbox]
  simp only [mem_prod, mem_Icc]
  simp [loV, hiV]

/-- `MainC.Valid` depends on the set only up to a null set. -/
theorem valid_congr {B : MainC} {κ c t : ℝ} {S S' : Set MainCell.P3} (h : S =ᵐ[volume] S')
    (hv : B.Valid κ c t S) : B.Valid κ c t S' := by
  unfold MainC.Valid at *
  simp only [setIntegral_congr_set h] at hv
  exact hv

/-- A set inside a closed box agrees with its part in the open box up to a null set. -/
theorem inter_oSet_ae {S : Set MainCell.P3} {B : MBox α} (h : S ⊆ cSet B) :
    S ∩ oSet B =ᵐ[volume] S := by
  have h1 := (ae_eq_set.1 (obox_ae_eq_cbox (loV B) (hiV B))).2
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
  · refine measure_mono_null ?_ h1
    intro q ⟨hq, hn⟩
    exact ⟨h hq, fun ho => hn ⟨hq, ho⟩⟩

/-- Sets in consecutive bands are pairwise disjoint (`Cells.chain_disjoint` with the hypotheses
only on the members of the list). -/
theorem chain_head_mem {β : Type*} (lo hi : β → MainCell.P3 → ℝ) (D : Set MainCell.P3) :
    ∀ (l : List β) (a : β), (∀ b ∈ l, ∀ q ∈ D, lo b q ≤ hi b q) →
      Consec (fun x y => ∀ q ∈ D, hi x q ≤ lo y q) (a :: l) →
      ∀ y ∈ l, ∀ q ∈ D, hi a q ≤ lo y q
  | [], _, _, _, y, hy, _, _ => by simp at hy
  | b :: l, a, hle, h, y, hy, q, hq => by
    obtain ⟨hab, hrest⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hab q hq
    · exact (hab q hq).trans ((hle b List.mem_cons_self q hq).trans
        (chain_head_mem lo hi D l b (fun b' hb' => hle b' (List.mem_cons_of_mem _ hb')) hrest y hy
          q hq))

theorem chain_disj_mem {β : Type*} (A : β → Set MainCell.P3) (key : MainCell.P3 → ℝ)
    (lo hi : β → MainCell.P3 → ℝ) (D : Set MainCell.P3) :
    ∀ l : List β, (∀ b ∈ l, ∀ q ∈ A b, q ∈ D ∧ lo b q < key q ∧ key q < hi b q) →
      (∀ b ∈ l, ∀ q ∈ D, lo b q ≤ hi b q) →
      Consec (fun x y => ∀ q ∈ D, hi x q ≤ lo y q) l →
      l.Pairwise fun x y => Disjoint (A x) (A y)
  | [], _, _, _ => List.Pairwise.nil
  | a :: l, hA, hle, h => by
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, chain_disj_mem A key lo hi D l
      (fun b hb => hA b (List.mem_cons_of_mem _ hb)) (fun b hb => hle b (List.mem_cons_of_mem _ hb))
      ?_⟩
    · rw [Set.disjoint_left]
      intro q hqa hqy
      obtain ⟨hD, -, h1⟩ := hA a List.mem_cons_self q hqa
      obtain ⟨-, h2, -⟩ := hA y (List.mem_cons_of_mem _ hy) q hqy
      have := chain_head_mem lo hi D l a (fun b hb => hle b (List.mem_cons_of_mem _ hb)) h y hy q hD
      linarith
    · cases l with
      | nil => trivial
      | cons b l => exact h.2

/-- `Consec` from `chainB`. -/
theorem consec_of_chainB {β : Type} {p : β → β → Bool} {r : β → β → Prop} :
    ∀ (l : List β), (∀ a ∈ l, ∀ b ∈ l, p a b = true → r a b) → chainB p l = true → Consec r l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hr, h => by
    simp only [chainB, Bool.and_eq_true] at h
    refine ⟨hr a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) h.1, ?_⟩
    exact consec_of_chainB (b :: rest)
      (fun x hx y hy => hr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2

/-! ## Flags and the real parameters of a cell -/

theorem alOK_spec {kF : α} (hK : KapOk (val kF)) (h : alOK kF = true) :
    Cells.UnitOK α ∧ Cells.halfOK α = true ∧ Cells.KapR (val kF) := by
  simp only [alOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨h1, h2⟩, ?_, ⟨?_, hK.lt1⟩⟩
  · simp only [Cells.halfOK, Bool.and_eq_true]
    exact h3
  · have a := ltB_sound h4
    have hf : isFin (ofDyadicUp 1 1 : α) = true := by
      simp only [ltB, Bool.and_eq_true] at h4
      exact h4.1.1
    have b := le_ofDyadicUp (α := α) 1 1 hf
    norm_num at b
    linarith

/-- The real edge: `r₃*` for a star edge, the lower end otherwise. -/
def realE (κ c t : ℝ) (p : α × α) (st : Bool) : ℝ := if st then Cells.rStarR κ c t else val p.1

theorem edgeOK_spec {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : Cells.KapR κ)
    {p : α × α} {st : Bool} (h : edgeOK L p st = true) :
    val p.1 ≤ realE κ c t p st ∧ realE κ c t p st ≤ val p.2 := by
  cases st
  · simp only [edgeOK, realE, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨le_rfl, (leFin_sound h).2.2⟩
  · simp only [edgeOK, realE, ↓reduceIte, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hok, h1⟩, h2⟩ := h
    have E := Cells.rStar_encl hL hk
    exact ⟨(leFin_sound h1).2.2.trans (E.lo_le hok), (E.le_hi hok).trans (leFin_sound h2).2.2⟩

/-- The real face of a checker face: a constant face is the point of its interval nearest to
`π`. -/
def realFace : Face α → Cells.FaceR
  | .const lo hi => .const (max (val lo) (min Real.pi (val hi)))
  | .c2 => .c2
  | .c3 => .c3

theorem faceOK_rel {F : Face α} (h : faceOK F = true) : Cells.FaceRel F (realFace F) := by
  cases F with
  | c2 => simp [realFace, Cells.FaceRel]
  | c3 => simp [realFace, Cells.FaceRel]
  | const lo hi =>
    simp only [faceOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, hlh⟩, hpl⟩, hph⟩, hlp⟩ := h
    have a0 := (isNonneg_sound h0).2
    have a1 := (leFin_sound hlh).2.2
    have a2 := (leFin_sound hlp).2.2
    have pl := (piLo_sound (α := α) hpl).2
    have ph := (piHi_sound (α := α) hph).2
    have lp : val lo ≤ Real.pi := a2.trans pl
    simp only [realFace, Cells.FaceRel]
    refine ⟨le_max_left _ _, max_le a1 (min_le_right _ _), a0.trans (le_max_left _ _),
      max_le lp (min_le_left _ _), fun hr => ?_⟩
    have e : eqA hi (piHi : α × Bool).1 = true := by
      simp only [rankF] at hr
      split_ifs at hr with g1 g2 <;> first | omega | (simp only [Bool.and_eq_true] at g2; exact g2.2)
    rw [Cells.eqA_spec e, min_eq_left ph]
    exact max_eq_right lp

/-- The real parameters of a checker cell. -/
def xOf (κ c t : ℝ) (P : CellP α) : Cells.CellR :=
  ⟨realE κ c t P.r3a P.r3aStar, realE κ c t P.r3b P.r3bStar, P.sln, P.sld, val P.slc, P.shn, P.shd,
    val P.shc, realFace P.tlo, realFace P.thi, P.fln, P.fld, P.fhn, P.fhd⟩

theorem cellTest_spec {L : LevelC α} {ea eb : Edge α} {P : CellP α}
    (h : cellTest L ea eb P = true) :
    P.r3aStar = ea.2.1 ∧ val P.r3a.1 = val ea.1.1 ∧ P.r3bStar = eb.2.1 ∧
      val P.r3b.1 = val eb.1.1 ∧ edgeOK L P.r3a P.r3aStar = true ∧
      edgeOK L P.r3b P.r3bStar = true ∧ faceOK P.tlo = true ∧ faceOK P.thi = true := by
  simp only [cellTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, Cells.eqA_spec h2, h3, Cells.eqA_spec h4, h5, h6, h7, h8⟩

theorem cellRel_of {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : Cells.KapR κ)
    {ea eb : Edge α} {P : CellP α} (h : cellTest L ea eb P = true) :
    Cells.CellRel κ c t P (xOf κ c t P) := by
  obtain ⟨-, -, -, -, ha, hb, hlo, hhi⟩ := cellTest_spec h
  obtain ⟨a1, a2⟩ := edgeOK_spec hL hk ha
  obtain ⟨b1, b2⟩ := edgeOK_spec hL hk hb
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, fun hs => by simp [xOf, realE, hs], fun hs => by simp [xOf, realE, hs],
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, faceOK_rel hlo, faceOK_rel hhi, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem ctx_of {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : Cells.KapR κ)
    (hu : Cells.UnitOK α) {ea eb : Edge α} {P : CellP α} (h : cellTest L ea eb P = true)
    (hb : (cellBoundsC L P).badp = false) : Cells.Ctx L κ c t P (xOf κ c t P) :=
  ⟨hL, hk, hu, cellRel_of hL hk h, Cells.checkStructure_of_badp hb⟩

theorem realE_col {κ c t : ℝ} {L : LevelC α} {ea eb : Edge α} {P : CellP α}
    (h : cellTest L ea eb P = true) :
    (xOf κ c t P).r3a = realE κ c t ea.1 ea.2.1 ∧ (xOf κ c t P).r3b = realE κ c t eb.1 eb.2.1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := cellTest_spec h
  exact ⟨by simp only [xOf, realE, h1, h2], by simp only [xOf, realE, h3, h4]⟩

theorem sameS_spec {P Q : CellP α} (h : sameS P Q = true) (κ c t : ℝ) :
    Cells.slF κ c t (xOf κ c t P) = Cells.slF κ c t (xOf κ c t Q) ∧
      Cells.swF κ c t (xOf κ c t P) = Cells.swF κ c t (xOf κ c t Q) := by
  simp only [sameS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e3 := Cells.eqA_spec h3
  have e6 := Cells.eqA_spec h6
  constructor <;> funext r <;> simp only [Cells.slF, Cells.swF, xOf, h1, h2, h4, h5, e3, e6]

theorem rowNext_spec {P Q : CellP α} (h : rowNext P Q = true) (hP : 0 < P.shd) (hQ : 0 < Q.sld)
    (κ c t r : ℝ) :
    Cells.slF κ c t (xOf κ c t P) r + Cells.swF κ c t (xOf κ c t P) r =
      Cells.slF κ c t (xOf κ c t Q) r := by
  simp only [rowNext, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e := Cells.eqA_spec h2
  have hq : (P.shn / P.shd : ℝ) = Q.sln / Q.sld := by
    rw [div_eq_div_iff (by exact_mod_cast hP.ne') (by exact_mod_cast hQ.ne')]
    exact_mod_cast h1
  simp only [Cells.slF, Cells.swF, xOf]
  rw [← hq, ← e]
  ring

theorem faceEq_spec {F G : Face α} (h : faceEq F G = true) : realFace F = realFace G := by
  cases F <;> cases G <;> simp only [faceEq, Bool.false_eq_true, Bool.and_eq_true] at h <;>
    try rfl
  obtain ⟨h1, h2⟩ := h
  simp only [realFace, Cells.eqA_spec h1, Cells.eqA_spec h2]

theorem phiNext_spec {P Q : CellP α} (h : phiNext P Q = true) (hP : 0 < P.fhd) (hQ : 0 < Q.fld)
    (κ c t : ℝ) (q : MainCell.P3) :
    Cells.phiHi κ c t (xOf κ c t P) q = Cells.phiLo κ c t (xOf κ c t Q) q := by
  simp only [phiNext, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have e1 := faceEq_spec h1
    have e2 := faceEq_spec h2
    have hq : (P.fhn / P.fhd : ℝ) = Q.fln / Q.fld := by
      rw [div_eq_div_iff (by exact_mod_cast hP.ne') (by exact_mod_cast hQ.ne')]
      exact_mod_cast h3
    simp only [Cells.phiHi, Cells.phiLo, xOf, e1, e2, hq]
  · have e := faceEq_spec h3
    have a : (P.fhn / P.fhd : ℝ) = 1 := by
      rw [h1, div_self]
      exact_mod_cast hP.ne'
    simp only [Cells.phiHi, Cells.phiLo, xOf, e, a, h2, Nat.cast_zero, zero_div, zero_mul,
      one_mul, add_zero, add_sub_cancel]

/-! ## A cell: `pw > 0` on its `(r₃, s)` region, measurability -/

section CtxA

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : Cells.CellR}

theorem _root_.TSPConstantL2.Gap2.Cells.Ctx.pw_pos (C : Cells.Ctx L κ c t P X) {r s : ℝ} (hr : r ∈ Ioo X.r3a X.r3b)
    (hs1 : Cells.slF κ c t X r < s) (hs2 : s < Cells.slF κ c t X r + Cells.swF κ c t X r) :
    0 < Cells.faceFn κ c t X.hi (r, s) - Cells.faceFn κ c t X.lo (r, s) := by
  have hh := C.h_pos
  have hsw := C.sw_pos hr
  have hd : 0 < X.r3b - X.r3a := by linarith
  set u1 := (r - X.r3a) / (X.r3b - X.r3a) with hu1d
  set u2 := (s - Cells.slF κ c t X r) / Cells.swF κ c t X r with hu2d
  have hR : Cells.Rf X u1 = r := by
    simp only [Cells.Rf, hu1d]
    field_simp
    ring
  have hu1 : u1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hr.1]) hd, (div_lt_one hd).2 (by linarith [hr.2])⟩
  have hu2 : u2 ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hsw, (div_lt_one hsw).2 (by linarith)⟩
  have hS : Cells.Sf κ c t X u1 u2 = s := by
    simp only [Cells.Sf, hR, hu2d]
    field_simp
    ring
  have hu : ((u1, u2, 1 / 2) : MainCell.P3) ∈ MainCell.obox (Cells.subLo 0) (Cells.subHi 0) := by
    rw [Cells.subLo_zero, Cells.subHi_zero]
    exact ⟨hu1, hu2, by norm_num, by norm_num⟩
  have := C.side.pw _ hu
  change 0 < Cells.faceFn κ c t X.hi (Cells.Rf X u1, Cells.Sf κ c t X u1 u2) -
    Cells.faceFn κ c t X.lo (Cells.Rf X u1, Cells.Sf κ c t X u1 u2) at this
  rwa [hS, hR] at this

theorem _root_.TSPConstantL2.Gap2.Cells.Ctx.phi_le (C : Cells.Ctx L κ c t P X) {q : MainCell.P3} (hr : q.1 ∈ Ioo X.r3a X.r3b)
    (hs1 : Cells.slF κ c t X q.1 < q.2.1)
    (hs2 : q.2.1 < Cells.slF κ c t X q.1 + Cells.swF κ c t X q.1) :
    Cells.phiLo κ c t X q ≤ Cells.phiHi κ c t X q := by
  have hp := C.pw_pos hr hs1 hs2
  have hd := C.df_pos
  unfold Cells.phiLo Cells.phiHi
  nlinarith [mul_pos hd hp]

theorem _root_.TSPConstantL2.Gap2.Cells.Ctx.measurableSet_sub (C : Cells.Ctx L κ c t P X) (k : Fin 5) :
    MeasurableSet (Cells.subCellSet κ c t X k) := by
  have S := C.side
  refine (MainCell.measurableSet_obox _ _).image_of_continuousOn_injOn ?_
    (C.injOn.mono fun _ h => Cells.obox_sub_unit h)
  intro u hu
  exact (Cells.CMap.differentiableAt_map
    (S.diff u (Cells.cbox_sub_unit (MainCell.obox_subset_cbox _ _ hu)))).continuousAt.continuousWithinAt

end CtxA

/-! ## Sets of a column -/

/-- The open `r₃` strip of a column. -/
def colStrip (κ c t : ℝ) (ea eb : Edge α) : Set MainCell.P3 :=
  {q | realE κ c t ea.1 ea.2.1 < q.1 ∧ q.1 < realE κ c t eb.1 eb.2.1}

/-- The region of a row of a column (the `s` faces of the cell `X`). -/
def rowReg (κ c t : ℝ) (ea eb : Edge α) (X : Cells.CellR) : Set MainCell.P3 :=
  {q | q ∈ colStrip κ c t ea eb ∧ Cells.slF κ c t X q.1 < q.2.1 ∧
    q.2.1 < Cells.slF κ c t X q.1 + Cells.swF κ c t X q.1}

/-- The region of the cell `X` in the row of `Xh`. -/
def cellReg (κ c t : ℝ) (ea eb : Edge α) (Xh X : Cells.CellR) : Set MainCell.P3 :=
  {q | q ∈ rowReg κ c t ea eb Xh ∧ Cells.phiLo κ c t X q < q.2.2 ∧ q.2.2 < Cells.phiHi κ c t X q}

/-- The set of sub-cell `k + 1` of an aligned cell in `GapData2`: the sub-cell in the open hull
box. -/
def setA (κ c t : ℝ) (a : ACell α) (k : Fin 4) : Set MainCell.P3 :=
  match hullOf a k with
  | some B => Cells.subCellSet κ c t (xOf κ c t a.P) k.succ ∩ oSet B
  | none => ∅

theorem setA_sub_cell (κ c t : ℝ) (a : ACell α) (k : Fin 4) :
    setA κ c t a k ⊆ Cells.subCellSet κ c t (xOf κ c t a.P) k.succ := by
  unfold setA
  split
  · exact inter_subset_left
  · exact empty_subset _

theorem setA_sub {L : LevelC α} {κ c t : ℝ} {a : ACell α}
    (C : Cells.Ctx L κ c t a.P (xOf κ c t a.P)) {ea eb : Edge α} (ht : cellTest L ea eb a.P = true)
    {h : CellP α} (hs : sameS h a.P = true) (k : Fin 4) :
    setA κ c t a k ⊆ cellReg κ c t ea eb (xOf κ c t h) (xOf κ c t a.P) := by
  intro q hq
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := C.mem_cell (C.sub_subset k.succ (setA_sub_cell κ c t a k hq))
  obtain ⟨e1, e2⟩ := realE_col (κ := κ) (c := c) (t := t) ht
  obtain ⟨f1, f2⟩ := sameS_spec hs κ c t
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, m5, m6⟩
  · rw [← e1]; exact m1
  · rw [← e2]; exact m2
  · rw [f1]; exact m3
  · rw [f1, f2]; exact m4

theorem clampB_mem {B : MBox α} {q : MainCell.P3} (hz : val (zeroDn : α) = 0) (hq : q ∈ oSet B)
    (hs : RhoSupp q) : q ∈ oSet (clampB B) := by
  rw [mem_oSet] at hq ⊢
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩⟩ := hq
  refine ⟨⟨q1, q2⟩, ⟨?_, q4⟩, ⟨?_, q6⟩⟩
  · show val (if isNonneg B.slo = true then B.slo else zeroDn) < q.2.1
    split_ifs
    · exact q3
    · rw [hz]; exact hs.1
  · show val (if isNonneg B.phlo = true then B.phlo else zeroDn) < q.2.2
    split_ifs
    · exact q5
    · rw [hz]; exact hs.2.2.1

theorem tbA_getD (row : List (ACell α)) (k : Fin 4) :
    (tboxesRow row).getD k.val ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩ = tboxRow row k := by
  fin_cases k <;> rfl

theorem tA_getD (C : Cfg α) (L : LevelC α) (TBA : Array (Box α)) (k : Fin 4) :
    (#[tabsOf C L (TBA.getD 0 ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩),
      tabsOf C L (TBA.getD 1 ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩),
      tabsOf C L (TBA.getD 2 ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩),
      tabsOf C L (TBA.getD 3 ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩)] : Array (Tabs α)).getD k.val
      ⟨false, false, (zeroDn, false), []⟩ = tabsOf C L (TBA.getD k.val ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩) := by
  fin_cases k <;> rfl

theorem mem_tboxes (row : List (ACell α)) (k : Fin 4) : tboxRow row k ∈ (tboxesRow row).toList := by
  fin_cases k <;> simp [tboxesRow]

/-- The real content of `inTB` at a configuration of the hull box. -/
theorem inTB_spec {TB : Box α} {B : MBox α} (h : inTB TB B = true) {q : MainCell.P3}
    (hz : val (zeroDn : α) = 0) (hq : q ∈ oSet B) (hs : RhoSupp q) :
    InBox TB q.1 q.2.1 ∧ val TB.r3lo < q.1 ∧ q.1 < val TB.r3hi ∧ val TB.slo < q.2.1 ∧
      q.2.1 < val TB.shi := by
  simp only [inTB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  rw [mem_oSet] at hq
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, -⟩ := hq
  obtain ⟨hs0, hsr, -, -⟩ := hs
  have a1 := (leFin_sound h1).2.2
  have a2 := (leFin_sound h2).2.2
  have a4 := (leFin_sound h4).2.2
  have a3 : val TB.slo < q.2.1 := by
    rcases h3 with h3 | h3
    · exact lt_of_le_of_lt (leFin_sound h3).2.2 q3
    · exact lt_of_le_of_lt (isNonpos_sound h3).2 hs0
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨a3.le, by linarith⟩, by linarith, by linarith, hs0.le,
    (isPos_sound h0).2⟩, by linarith, by linarith, a3, by linarith⟩

/-! ## One aligned sub-cell -/

theorem hullOf_some {L : LevelC α} {P : CellP α} {k : Fin 4} {B : MBox α}
    (h : hullOf (mkACell L P) k = some B) :
    ∃ H, subcellHulls L P = some H ∧ H[k.val + 1]? = some B := by
  unfold hullOf mkACell at h
  dsimp only at h
  split at h
  · next H hH => exact ⟨H, hH, h⟩
  · exact absurd h (by simp)

theorem colStrip_of_sub {L : LevelC α} {κ c t : ℝ} {P : CellP α}
    (C : Cells.Ctx L κ c t P (xOf κ c t P)) {ea eb : Edge α} (ht : cellTest L ea eb P = true)
    {k : Fin 5} {q : MainCell.P3} (hq : q ∈ Cells.subCellSet κ c t (xOf κ c t P) k) :
    q ∈ colStrip κ c t ea eb := by
  obtain ⟨m1, m2, -⟩ := C.mem_cell (C.sub_subset k hq)
  obtain ⟨e1, e2⟩ := realE_col (κ := κ) (c := c) (t := t) ht
  exact ⟨e1 ▸ m1, e2 ▸ m2⟩

/-- **One aligned sub-cell**: `subValA` is at most `cellVal` of its set `setA`. -/
theorem subValA_sound {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hk : Cells.KapR κ) (hu : Cells.UnitOK α)
    (hAl : Cells.AlignedRowsHypC L κ c t ∧ Cells.AlignedHullHyp L κ c t)
    (hO : C.ovl = true → OvlHyp C Lv κ c t) (hcfg : cfgOK C = true) {ea eb : Edge α}
    {P : CellP α} (hb : (cellBoundsC L P).badp = false) (ht : cellTest L ea eb P = true)
    (k : Fin 4) {TB : Box α} {bsr : List (CBox α)}
    (hbs : bsr = [] ∨ ∀ q ∈ colStrip κ c t ea eb, RhoSupp q → ∀ i < (ivsOf true C.cR).size,
      ∀ j < (ivsOf true C.cS).size, ∀ p < (ivsOf true C.cP).size, InCB C true q i j p → val TB.r3lo < q.1 →
        q.1 < val TB.r3hi → val TB.slo < q.2.1 → q.2.1 < val TB.shi → gridCB C Lv true i j p ∈ bsr)
    (hv : (subValA C bsr TB (tabsOf C L TB) (mkACell L P) k).2 = true) :
    MeasurableSet (setA κ c t (mkACell L P) k) ∧
      val (subValA C bsr TB (tabsOf C L TB) (mkACell L P) k).1 ≤
        cellVal κ c t (setA κ c t (mkACell L P) k) := by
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
  have CX := ctx_of hL hk hu ht hb
  have hR := cellRel_of (κ := κ) (c := c) (t := t) hL hk ht
  obtain ⟨hRows, hHull⟩ := hAl
  unfold subValA at hv ⊢
  simp only [mkACell_out] at hv ⊢
  unfold setA
  rcases hh : hullOf (mkACell L P) k with _ | B
  · simp [hh] at hv
  simp only [hh, Bool.and_eq_true] at hv ⊢
  obtain ⟨hv1, hin⟩ := hv
  obtain ⟨H, hH, hHB⟩ := hullOf_some hh
  set S := Cells.subCellSet κ c t (xOf κ c t P) k.succ with hSd
  have hsubc : S ⊆ cSet B := by
    intro q hq
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hHull P (xOf κ c t P) H hR hb hH k.succ q hq B
      (by rw [Option.mem_def]; exact hHB)
    exact mem_cSet.2 ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩
  have hae := inter_oSet_ae hsubc
  have hSm : MeasurableSet (S ∩ oSet B) :=
    (CX.measurableSet_sub k.succ).inter (MainCell.measurableSet_obox _ _)
  refine ⟨hSm, sub_soundG hL hK hO hcfg hSm inter_subset_right
    (fun q hq hs => clampB_mem hz0 hq.2 hs) (fun q hq hs => (inTB_spec hin hz0 hq.2 hs).1) ?_
    ?_ hv1⟩
  · rcases hbs with hb' | hb'
    · exact Or.inl hb'
    refine Or.inr fun q hq hs i hi j hj p hp hin' => ?_
    obtain ⟨-, t1, t2, t3, t4⟩ := inTB_spec hin hz0 hq.2 hs
    exact hb' q (colStrip_of_sub CX ht hq.1) hs i hi j hj p hp hin' t1 t2 t3 t4
  · intro hok v00 hv0
    rw [setIntegral_congr_set hae] at hv0
    exact valid_congr hae.symm (hRows P (xOf κ c t P) hR hb k hok v00 hv0)

/-! ## Rows -/

theorem mem_row {L : LevelC α} {rowP : List (CellP α)} {a : ACell α}
    (h : a ∈ rowP.map (mkACell L)) : ∃ P ∈ rowP, a = mkACell L P := by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
  exact ⟨P, hP, rfl⟩

/-- **One aligned row**: its valid sub-cells give disjoint sets in the region of the row with
`L ≤ cellVal`, and the value of the row is at most their positive sum. -/
theorem rowValA_sound {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hk : Cells.KapR κ) (hu : Cells.UnitOK α)
    (hAl : Cells.AlignedRowsHypC L κ c t ∧ Cells.AlignedHullHyp L κ c t)
    (hO : C.ovl = true → OvlHyp C Lv κ c t) (hcfg : cfgOK C = true)
    {ea eb : Edge α} {h : CellP α} {rowP : List (CellP α)}
    (hcells : ∀ P ∈ rowP, (cellBoundsC L P).badp = false ∧ cellTest L ea eb P = true ∧
      sameS h P = true)
    (hchain : chainB (fun a b => phiNext a.P b.P) (rowP.map (mkACell L)) = true)
    {bs : List (CBox α)}
    (hbs : bs = [] ∨ GridIn C Lv true (colStrip κ c t ea eb) bs)
    (hv : (rowValA C L bs (rowP.map (mkACell L))).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ), PieceOK κ c t (rowReg κ c t ea eb (xOf κ c t h)) es ∧
      val (rowValA C L bs (rowP.map (mkACell L))).1 ≤ posSum es := by
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨hzu, hzd, hzle⟩ := leFin_sound hz
  have hz0 : val (zeroDn : α) = 0 :=
    le_antisymm (val_zeroDn_le hzd) ((zero_le_val_zeroUp hzu).trans hzle)
  have hctx : ∀ a ∈ rowP.map (mkACell L), Cells.Ctx L κ c t a.P (xOf κ c t a.P) := by
    intro a ha
    obtain ⟨P, hP, rfl⟩ := mem_row ha
    exact ctx_of hL hk hu (hcells P hP).2.1 (hcells P hP).1
  have hcellsA : ∀ a ∈ rowP.map (mkACell L), cellTest L ea eb a.P = true ∧ sameS h a.P = true := by
    intro a ha
    obtain ⟨P, hP, rfl⟩ := mem_row ha
    exact (hcells P hP).2
  set row := rowP.map (mkACell L) with hrowd
  set TBA := tboxesRow row with hTBA
  set bsr := cbFilter bs TBA.toList with hbsr
  let G : ACell α → Fin 4 → α × Bool := fun a k =>
    subValA C bsr (TBA.getD k.val ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩)
      (tabsOf C L (TBA.getD k.val ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩)) a k
  have hrv : rowValA C L bs row = sumPos ((row.flatMap fun a => (List.finRange 4).map fun k =>
      (a, k)).map fun x => G x.1 x.2) := by
    rw [List.map_flatMap]
    simp only [List.map_map]
    unfold rowValA
    dsimp only
    congr 1
  rw [hrv] at hv ⊢
  -- every valid entry
  have hent : ∀ a ∈ row, ∀ k : Fin 4, (G a k).2 = true →
      MeasurableSet (setA κ c t a k) ∧ val (G a k).1 ≤ cellVal κ c t (setA κ c t a k) := by
    intro a ha k hgk
    obtain ⟨P, hP, rfl⟩ := mem_row ha
    obtain ⟨hb, ht, -⟩ := hcells P hP
    refine subValA_sound hL hK hk hu hAl hO hcfg hb ht k ?_ hgk
    rcases hbs with hb' | hb'
    · left
      rw [hbsr, hb']
      rfl
    · right
      intro q hq hs i hi j hj p hp hin' t1 t2 t3 t4
      refine List.mem_filter.2 ⟨hb' q hq hs i hi j hj p hp hin', ?_⟩
      obtain ⟨a1, a2, a3, a4, -, -⟩ := hin'
      refine List.any_eq_true.2 ⟨TBA.getD k.val ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩, ?_, ?_⟩
      · rw [hTBA, tbA_getD]
        exact mem_tboxes _ k
      · show (!offB (ivAt (ivsOf true C.cR) i).1 (ivAt (ivsOf true C.cR) i).2 _ _ &&
          !offB (ivAt (ivsOf true C.cS) j).1 (ivAt (ivsOf true C.cS) j).2 _ _) = true
        rw [noff_of _ _ _ _ q.1 a1 a2 t1 t2, noff_of _ _ _ _ q.2.1 a3 a4 t3 t4]
        rfl
  refine ⟨((row.flatMap fun a => (List.finRange 4).map fun k => (a, k)).filter
      fun x => (G x.1 x.2).2).map fun x => (setA κ c t x.1 x.2, val (G x.1 x.2).1),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    obtain ⟨a, ha, hx1⟩ := List.mem_flatMap.1 hx1
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx1
    exact hent a ha k hx2
  · rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    refine List.pairwise_flatMap.2 ⟨fun a ha => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_finRange 4).imp fun {k k'} hne => ?_
      exact ((hctx a ha).sub_disjoint (Fin.succ_ne_zero k) (Fin.succ_ne_zero k')
        (fun e => hne (Fin.succ_inj.1 e))).mono (setA_sub_cell κ c t a k)
        (setA_sub_cell κ c t a k')
    · have hle : ∀ b ∈ row, ∀ q ∈ rowReg κ c t ea eb (xOf κ c t h),
          Cells.phiLo κ c t (xOf κ c t b.P) q ≤ Cells.phiHi κ c t (xOf κ c t b.P) q := by
        intro b hb q hq
        obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
        obtain ⟨e1, e2⟩ := realE_col (κ := κ) (c := c) (t := t) (hcellsA b hb).1
        obtain ⟨f1, f2⟩ := sameS_spec (hcellsA b hb).2 κ c t
        refine (hctx b hb).phi_le ⟨e1 ▸ hq1, e2 ▸ hq2⟩ ?_ ?_
        · rw [← f1]; exact hq3
        · rw [← f1, ← f2]; exact hq4
      have hcon : Consec (fun x y : ACell α => ∀ q ∈ rowReg κ c t ea eb (xOf κ c t h),
          Cells.phiHi κ c t (xOf κ c t x.P) q ≤ Cells.phiLo κ c t (xOf κ c t y.P) q) row :=
        consec_of_chainB row (fun a ha b hb hab q _ => le_of_eq
          (phiNext_spec hab (hctx a ha).fr.2.2.2.2.2.2.1 (hctx b hb).fr.2.2.2.2.1 κ c t q)) hchain
      have hD : row.Pairwise fun a a' : ACell α =>
          Disjoint (cellReg κ c t ea eb (xOf κ c t h) (xOf κ c t a.P))
            (cellReg κ c t ea eb (xOf κ c t h) (xOf κ c t a'.P)) :=
        chain_disj_mem (fun a : ACell α => cellReg κ c t ea eb (xOf κ c t h) (xOf κ c t a.P))
          (fun q => q.2.2) (fun a => Cells.phiLo κ c t (xOf κ c t a.P))
          (fun a => Cells.phiHi κ c t (xOf κ c t a.P)) (rowReg κ c t ea eb (xOf κ c t h)) row
          (fun _ _ _ hq => hq) hle hcon
      refine List.Pairwise.imp_of_mem ?_ hD
      intro a a' ha ha' hd x hx y hy
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k', -, rfl⟩ := List.mem_map.1 hy
      exact hd.mono (setA_sub (hctx a ha) (hcellsA a ha).1 (hcellsA a ha).2 k)
        (setA_sub (hctx a' ha') (hcellsA a' ha').1 (hcellsA a' ha').2 k')
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨hx1, -⟩ := List.mem_filter.1 hx
    obtain ⟨a, ha, hx1⟩ := List.mem_flatMap.1 hx1
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx1
    intro q hq
    exact (setA_sub (hctx a ha) (hcellsA a ha).1 (hcellsA a ha).2 k hq).1
  · refine (sumPos_le hv hz0).trans (le_of_eq ?_)
    unfold posPart posSum
    rw [List.filter_map, List.map_map, List.map_map]
    rfl

/-! ## Columns -/

/-- The cell parameters of the head of a row (the `s` faces of the row). -/
def headX (κ c t : ℝ) : List (ACell α) → Cells.CellR
  | a :: _ => xOf κ c t a.P
  | [] => ⟨0, 0, 0, 1, 0, 0, 1, 0, .const 0, .const 0, 0, 1, 1, 1⟩

/-- **One aligned column**: its valid sub-cells give disjoint sets in its `r₃` strip with
`L ≤ cellVal`, and the value of the column is at most their positive sum. -/
theorem colVal_sound {C : Cfg α} {L : LevelC α} {Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hK : KapOk κ) (hk : Cells.KapR κ) (hu : Cells.UnitOK α)
    (hAl : Cells.AlignedRowsHypC L κ c t ∧ Cells.AlignedHullHyp L κ c t)
    (hO : C.ovl = true → OvlHyp C Lv κ c t) (hcfg : cfgOK C = true) (A : ASpec)
    (E : Array (Edge α)) (i : ℕ) {bs : List (CBox α)}
    (hbs : bs = [] ∨ GridIn C Lv true (colStrip κ c t (edgeAt E i) (edgeAt E (i + 1))) bs)
    (hv : (colVal C L A E bs i).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK κ c t (colStrip κ c t (edgeAt E i) (edgeAt E (i + 1))) es ∧
        val (colVal C L A E bs i).1 ≤ posSum es := by
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨hzu, hzd, hzle⟩ := leFin_sound hz
  have hz0 : val (zeroDn : α) = 0 :=
    le_antisymm (val_zeroDn_le hzd) ((zero_le_val_zeroUp hzu).trans hzle)
  set ea := edgeAt E i with hea
  set eb := edgeAt E (i + 1) with heb
  set G := colCells L A E i with hG
  have hcv : colVal C L A E bs i = if colOK L ea eb G = true then sumDn (G.map (rowValA C L bs))
      else (zeroDn, isFin (zeroDn : α)) := rfl
  rw [hcv] at hv ⊢
  split_ifs at hv ⊢ with hok
  swap
  · refine ⟨[], ⟨fun e he => absurd he List.not_mem_nil, List.Pairwise.nil,
      fun e he => absurd he List.not_mem_nil⟩, ?_⟩
    simp only [posSum, List.map_nil, List.sum_nil]
    exact val_zeroDn_le hv
  simp only [colOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hrows, hchainR⟩ := hok
  -- the rows of the column
  have hrowP : ∀ row ∈ G, ∃ h : CellP α, ∃ rest : List (CellP α),
      row = (h :: rest).map (mkACell L) ∧
      (∀ P ∈ h :: rest, (cellBoundsC L P).badp = false ∧ cellTest L ea eb P = true ∧
        sameS h P = true) ∧ chainB (fun a b => phiNext a.P b.P) ((h :: rest).map (mkACell L)) = true := by
    intro row hrow
    obtain ⟨rowP, -, rfl⟩ := List.mem_map.1 hrow
    have h1 := hrows _ hrow
    cases rowP with
    | nil => simp at h1
    | cons h0 rest =>
      simp only [List.map_cons, Bool.and_eq_true, List.all_eq_true] at h1
      obtain ⟨h2, h3⟩ := h1
      refine ⟨h0, rest, rfl, fun P hP => ?_, by simpa using h3⟩
      have := h2 (mkACell L P) (List.mem_map.2 ⟨P, hP, rfl⟩)
      simp only [Bool.and_eq_true, Bool.not_eq_true', mkACell_out] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
  -- facts of the head of a row
  have hhd : ∀ row ∈ G, ∃ h : CellP α, Cells.Ctx L κ c t h (xOf κ c t h) ∧
      cellTest L ea eb h = true ∧ headX κ c t row = xOf κ c t h := by
    intro row hrow
    obtain ⟨h, rest, rfl, hcells, -⟩ := hrowP row hrow
    obtain ⟨hb, ht, -⟩ := hcells h List.mem_cons_self
    exact ⟨h, ctx_of hL hk hu ht hb, ht, rfl⟩
  have hflags := sumDn_flags (G.map (rowValA C L bs)) _ hv
  have hrow : ∀ row ∈ G, ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK κ c t (rowReg κ c t ea eb (headX κ c t row)) es ∧
        val (rowValA C L bs row).1 ≤ posSum es := by
    intro row hrow
    have hfl := hflags _ (List.mem_map.2 ⟨_, hrow, rfl⟩)
    obtain ⟨h, rest, rfl, hcells, hchain⟩ := hrowP row hrow
    exact rowValA_sound hL hK hk hu hAl hO hcfg hcells hchain hbs hfl
  choose! f hf using hrow
  have hle : ∀ row ∈ G, ∀ q ∈ colStrip κ c t ea eb,
      Cells.slF κ c t (headX κ c t row) q.1 ≤
        Cells.slF κ c t (headX κ c t row) q.1 + Cells.swF κ c t (headX κ c t row) q.1 := by
    intro row hrow q hq
    obtain ⟨h, Ch, ht, hX⟩ := hhd row hrow
    rw [hX]
    obtain ⟨e1, e2⟩ := realE_col (κ := κ) (c := c) (t := t) ht
    have := Ch.sw_pos ⟨e1 ▸ hq.1, e2 ▸ hq.2⟩
    linarith
  have hcon : Consec (fun r r' : List (ACell α) => ∀ q ∈ colStrip κ c t ea eb,
      Cells.slF κ c t (headX κ c t r) q.1 + Cells.swF κ c t (headX κ c t r) q.1 ≤
        Cells.slF κ c t (headX κ c t r') q.1) G := by
    refine consec_of_chainB G (fun r hr r' hr' hp q _ => le_of_eq ?_) hchainR
    obtain ⟨h, rest, rfl, hcells, -⟩ := hrowP r hr
    obtain ⟨h', rest', rfl, hcells', -⟩ := hrowP r' hr'
    obtain ⟨hb, ht, -⟩ := hcells h List.mem_cons_self
    obtain ⟨hb', ht', -⟩ := hcells' h' List.mem_cons_self
    have Ch := ctx_of (κ := κ) (c := c) (t := t) hL hk hu ht hb
    have Ch' := ctx_of (κ := κ) (c := c) (t := t) hL hk hu ht' hb'
    exact rowNext_spec hp Ch.fr.2.2.1 Ch'.fr.1 κ c t q.1
  have hD : G.Pairwise fun r r' : List (ACell α) =>
      Disjoint (rowReg κ c t ea eb (headX κ c t r)) (rowReg κ c t ea eb (headX κ c t r')) :=
    chain_disj_mem (fun r : List (ACell α) => rowReg κ c t ea eb (headX κ c t r)) (fun q => q.2.1)
      (fun r q => Cells.slF κ c t (headX κ c t r) q.1)
      (fun r q => Cells.slF κ c t (headX κ c t r) q.1 + Cells.swF κ c t (headX κ c t r) q.1)
      (colStrip κ c t ea eb) G (fun _ _ _ hq => hq) hle hcon
  refine ⟨G.flatMap f, ⟨fun e he => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    exact (hf r hr).1.ok e he
  · refine List.pairwise_flatMap.2 ⟨fun r hr => (hf r hr).1.disj, ?_⟩
    exact hD.imp_of_mem fun hr hr' hd e he e' he' =>
      hd.mono ((hf _ hr).1.sub e he) ((hf _ hr').1.sub e' he')
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    intro q hq
    exact ((hf r hr).1.sub e he hq).1
  · have hsum := sumDn_le hv hz0
    have hrs : ((G.map (rowValA C L bs)).map fun x => val x.1).sum ≤
        ((G.map fun r => posSum (f r))).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun r hr => (hf r hr).2
    rw [← posSum_flatMap] at hrs
    exact hsum.trans hrs

/-! ## Pieces of aligned columns -/

theorem consec_range' (r : ℕ → ℕ → Prop) (hr : ∀ i, r i (i + 1)) :
    ∀ a n, Consec r (List.range' a n)
  | _, 0 => trivial
  | _, 1 => trivial
  | a, n + 2 => ⟨hr a, consec_range' r hr (a + 1) (n + 1)⟩

/-- **One piece of aligned columns**: its columns give disjoint sets in its `r₃` range with
`L ≤ cellVal`, and the value of the piece is at most the weight times their positive sum. -/
theorem pieceValA_sound {C : Cfg α} {kF cF : α} {ts : List α} {P : Piece α} {A : ASpec}
    (hK : KapOk (val kF)) (H : LevelHyps C kF cF (levelT ts P.j))
    (h : (pieceValA C kF cF ts P A).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (tOf ts P.j) (bandSet P) es ∧
        val (pieceValA C kF cF ts P A).1 ≤ wOf (tOf ts) P.j * posSum es := by
  set tF := levelT ts P.j
  set L := levelOf kF cF tF
  set Lv := ovlOf kF cF tF
  set E := columnEdges L A.tF A.ndiv A.rmaxF with hE
  set cols := List.range' A.i0 (A.i1 - A.i0) with hcols
  set bs := (if C.ovl then cboxesOf C Lv true (cols.map (colBox E)) else []) with hbsdef
  have hpv : pieceValA C kF cF ts P A =
      (mulDn (weightOf ts P.j) (sumDn (cols.map (colVal C L A E bs))).1,
        cfgOK C && levelsOK ts && decide (P.j < ts.length) && isNonneg (weightOf ts P.j) &&
          (sumDn (cols.map (colVal C L A E bs))).2 &&
          isFin (mulDn (weightOf ts P.j) (sumDn (cols.map (colVal C L A E bs))).1) &&
          alOK kF && cols.all (colEdgeOK L E P.blo P.bhi)) := rfl
  rw [hpv] at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hcfg, hlev⟩, hj⟩, hw⟩, hs⟩, hvf⟩, hal⟩, hce⟩ := h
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
  obtain ⟨hu, hH, hk⟩ := alOK_spec hK hal
  have hAl := Cells.alignedCells_sound hL hk hu hH
  have hedge : ∀ i ∈ cols,
      val P.blo ≤ realE (val kF) (val cF) (val tF) (edgeAt E i).1 (edgeAt E i).2.1 ∧
      realE (val kF) (val cF) (val tF) (edgeAt E i).1 (edgeAt E i).2.1 ≤
        realE (val kF) (val cF) (val tF) (edgeAt E (i + 1)).1 (edgeAt E (i + 1)).2.1 ∧
      realE (val kF) (val cF) (val tF) (edgeAt E (i + 1)).1 (edgeAt E (i + 1)).2.1 ≤ val P.bhi ∧
      val (edgeAt E i).1.1 ≤ realE (val kF) (val cF) (val tF) (edgeAt E i).1 (edgeAt E i).2.1 ∧
      realE (val kF) (val cF) (val tF) (edgeAt E (i + 1)).1 (edgeAt E (i + 1)).2.1 ≤
        val (edgeAt E (i + 1)).1.2 := by
    intro i hi
    have h1 := hce i hi
    simp only [colEdgeOK, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := h1
    obtain ⟨a1, a2⟩ := edgeOK_spec hL hk e1
    obtain ⟨b1, b2⟩ := edgeOK_spec hL hk e2
    have c3 := (leFin_sound e3).2.2
    have c4 := (leFin_sound e4).2.2
    have c5 := (leFin_sound e5).2.2
    exact ⟨c4.trans a1, a2.trans (c3.trans b1), b2.trans c5, a1, b2⟩
  have hgrid : ∀ i ∈ cols, bs = [] ∨
      GridIn C Lv true (colStrip (val kF) (val cF) (val tF) (edgeAt E i) (edgeAt E (i + 1))) bs := by
    intro i hi
    rw [hbsdef]
    split_ifs
    · right
      intro q hq hs ir hir js hjs kp hkp hin'
      obtain ⟨a1, a2, a3, a4, -, -⟩ := hin'
      obtain ⟨-, -, -, f1, f2⟩ := hedge i hi
      simp only [cboxesOf, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
      refine ⟨ir, hir, js, ⟨hjs, List.any_eq_true.2 ⟨colBox E i, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩⟩,
        kp, hkp, rfl⟩
      show (!offB (ivAt (ivsOf true C.cR) ir).1 (ivAt (ivsOf true C.cR) ir).2 (edgeAt E i).1.1
          (edgeAt E (i + 1)).1.2 &&
        !offB (ivAt (ivsOf true C.cS) js).1 (ivAt (ivsOf true C.cS) js).2 zeroDn (edgeAt E (i + 1)).1.2) = true
      rw [noff_of _ _ _ _ q.1 a1 a2 (lt_of_le_of_lt f1 hq.1) (lt_of_lt_of_le hq.2 f2),
        noff_of _ _ _ _ q.2.1 a3 a4 (by rw [hz0]; exact hs.1) (by linarith [hs.2.1, hq.2, f2])]
      rfl
    · left
      rfl
  have hflags := sumDn_flags (cols.map (colVal C L A E bs)) _ hs
  have hcol : ∀ i ∈ cols, ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (val tF)
        (colStrip (val kF) (val cF) (val tF) (edgeAt E i) (edgeAt E (i + 1))) es ∧
        val (colVal C L A E bs i).1 ≤ posSum es :=
    fun i hi => colVal_sound hL hK hk hu hAl H.ovl hcfg A E i (hgrid i hi)
      (hflags _ (List.mem_map.2 ⟨i, hi, rfl⟩))
  choose! f hf using hcol
  refine ⟨cols.flatMap f, ⟨fun e he => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    exact (hf i hi).1.ok e he
  · refine List.pairwise_flatMap.2 ⟨fun i hi => (hf i hi).1.disj, ?_⟩
    have hD : cols.Pairwise fun i i' : ℕ =>
        Disjoint (colStrip (val kF) (val cF) (val tF) (edgeAt E i) (edgeAt E (i + 1)))
          (colStrip (val kF) (val cF) (val tF) (edgeAt E i') (edgeAt E (i' + 1))) :=
      chain_disj_mem (fun i : ℕ => colStrip (val kF) (val cF) (val tF) (edgeAt E i) (edgeAt E (i + 1)))
        (fun q => q.1) (fun i _ => realE (val kF) (val cF) (val tF) (edgeAt E i).1 (edgeAt E i).2.1)
        (fun i _ => realE (val kF) (val cF) (val tF) (edgeAt E (i + 1)).1 (edgeAt E (i + 1)).2.1)
        univ cols (fun _ _ _ hq => ⟨mem_univ _, hq.1, hq.2⟩) (fun i hi _ _ => (hedge i hi).2.1)
        (consec_range' _ (fun _ _ _ => le_rfl) _ _)
    exact hD.imp_of_mem fun hi hi' hd e he e' he' =>
      hd.mono ((hf _ hi).1.sub e he) ((hf _ hi').1.sub e' he')
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    intro q hq
    obtain ⟨b1, -, b3, -⟩ := hedge i hi
    have := (hf i hi).1.sub e he hq
    exact ⟨lt_of_le_of_lt b1 this.1, lt_of_lt_of_le this.2 b3⟩
  · have hsum := sumDn_le hs hz0
    have hrs : ((cols.map (colVal C L A E bs)).map fun x => val x.1).sum ≤
        ((cols.map fun i => posSum (f i))).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun i hi => (hf i hi).2
    rw [← posSum_flatMap] at hrs
    have hw' := isNonneg_sound hw
    have hsf := sumDn_fin hs
    have hm := mulDn_le _ _ hw'.1 hsf hvf
    have hS0 := posSum_nonneg (cols.flatMap f)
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
    calc val (mulDn (weightOf ts P.j) (sumDn (cols.map (colVal C L A E bs))).1)
        ≤ val (weightOf ts P.j) * val (sumDn (cols.map (colVal C L A E bs))).1 := hm
      _ ≤ val (weightOf ts P.j) * posSum (cols.flatMap f) :=
        mul_le_mul_of_nonneg_left (hsum.trans hrs) hw'.2
      _ ≤ wOf (tOf ts) P.j * posSum (cols.flatMap f) := mul_le_mul_of_nonneg_right hwle hS0

end Band

end Gap2

end

end TSPConstantL2
