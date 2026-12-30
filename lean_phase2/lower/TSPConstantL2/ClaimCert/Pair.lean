/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Sym

/-!
# Soundness of the claim checker: the bins, the levels and a pair of squares

The analogs of phase-1 `binLoop_sound`, `levelLoop_sound` and `pairVal_sound`
(`TSPConstant/Cert/MbarSound/Pair.lean`, `MbarQuickSound/Pair.lean`) for the claim checker in
mode `1`: `binLoopC` adds the values `w Ψ` of cells of one level with disjoint bins
(`claimCell_of_bin` for each cell it adds), `levelLoopC` those of cells with disjoint levels and
bins, and `pairValC_sound` shows that the value of a pair of squares is a lower bound of the sum of
`(η_l - η_{l-1}) Ψ` over cells of the pair (`PairCellC`, `CellAtC`) whose level and size parts are
pairwise disjoint.
-/

open MeasureTheory Set
open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b TSPConstant.WP_N8c
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

/-! ## The level and size parts of the cells -/

/-- The level and size part of the region of a cell. -/
def etaDC {κ c : ℝ} (C : ClaimCell κ c) : Set (ℝ × ℝ) :=
  Ioc C.ηlo C.ηhi ×ˢ {D | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'}

theorem regionC_eq {κ c : ℝ} (C : ClaimCell κ c) :
    C.region = (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ etaDC C := rfl

/-- The cell `C` lies at the level `l` and in the bin `b`. -/
def CellAtC {κ c : ℝ} (θ w : ℚ) (C : ClaimCell κ c) (l b : ℕ) : Prop :=
  C.ηlo = w * ((l : ℝ) - 1) ∧ C.ηhi = w * l ∧ C.Dlo = Dr θ b ∧ C.Dhi = DrHi θ b

/-- Cells at different levels or bins have disjoint level and size parts. -/
theorem etaDC_disj {κ c : ℝ} {θ w : ℚ} (hθ : 0 < θ) (hw : 0 < w) {C C' : ClaimCell κ c}
    {l b l' b' : ℕ} (h : CellAtC θ w C l b) (h' : CellAtC θ w C' l' b') (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (hne : l ≠ l' ∨ b ≠ b') : Disjoint (etaDC C) (etaDC C') := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨e1, e2, e3, e4⟩ := h
  obtain ⟨e1', e2', e3', e4'⟩ := h'
  unfold etaDC
  rw [Set.disjoint_prod]
  rcases hne with hl | hb2
  · left
    rw [e1, e2, e1', e2', Set.Ioc_disjoint_Ioc]
    rcases Nat.lt_or_gt_of_ne hl with hl | hl
    · have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast hl
      have h3 : (w : ℝ) * l ≤ w * ((l' : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hw'.le
      exact (min_le_left _ _).trans (h3.trans (le_max_right _ _))
    · have : (l' : ℝ) + 1 ≤ l := by exact_mod_cast hl
      have h3 : (w : ℝ) * l' ≤ w * ((l : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hw'.le
      exact (min_le_right _ _).trans (h3.trans (le_max_left _ _))
  · right
    rw [Set.disjoint_left]
    rintro D ⟨h1, h2⟩ ⟨h1', h2'⟩
    rw [e3] at h1
    rw [e3'] at h1'
    rw [e4] at h2
    rw [e4'] at h2'
    rcases Nat.lt_or_gt_of_ne hb2 with hlt | hlt
    · have hne1 : b' ≠ 1 := by omega
      have := h2' (Dr θ (b' - 1)) (by simp [DrHi, hne1])
      have := Dr_anti hθ hb (by omega : b ≤ b' - 1)
      linarith
    · have hne1 : b ≠ 1 := by omega
      have := h2 (Dr θ (b - 1)) (by simp [DrHi, hne1])
      have := Dr_anti hθ hb' (by omega : b' ≤ b - 1)
      linarith

/-- The value of a list of cells of one pair without the factor `μ₁ μ₂`. -/
def pairSumC {κ c : ℝ} (L : List (ClaimCell κ c)) : ℝ :=
  (L.map fun C => (C.ηhi - C.ηlo) * C.Ψ).sum

/-- The fields that all cells of one pair of squares share. -/
def PairCellC {κ c : ℝ} (x1 y1 x2 y2 h μ1 μ2 : ℝ) (C : ClaimCell κ c) : Prop :=
  C.x1 = x1 ∧ C.y1 = y1 ∧ C.x2 = x2 ∧ C.y2 = y2 ∧ C.h = h ∧ C.μ1 = μ1 ∧ C.μ2 = μ2 ∧ 0 < C.Ψ

theorem pairSumC_nonneg {κ c : ℝ} {L : List (ClaimCell κ c)} (hL : ∀ C ∈ L, 0 < C.Ψ) :
    0 ≤ pairSumC L := by
  unfold pairSumC
  refine List.sum_nonneg fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨C, hC, rfl⟩ := hx
  exact mul_nonneg (by linarith [C.η_le.2]) (hL C hC).le

/-! ## The bins of one level -/

variable {α : Type} [DirArith α]

/-- The cell of the bin `b` that `binLoopC` evaluates. -/
def cellCB (κ c : α) (g : Cfg) (ops : Ops α) (bMin : ℕ) (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α) (bl : List (ℕ × ℕ × ℕ))
    (z1 z2 : Ival α) (b : ℕ) : ℕ × Option (α × Bool) :=
  let sh := (Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta)
  let z2s := z2.add sh
  let z1s := z1.add sh
  let sH := fun (rk : Ival α) => (z2s.add rk).sub Ival.one
  let sF := fun (rk : Ival α) => (z1s.add rk).sub Ival.one
  let dlo := binEdge κ c g.theta b
  let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
  cellC ops a1x a1y a2x a2y n0 n1 V C W bl (sH K.rk0) (sH K.rk1) (sH K.rk2)
    (sF K.rk0) (sF K.rk1) (sF K.rk2) dlo dhi (!decide (b < bMin))

/-- The accumulator after the cell `r` of `binLoopC`. -/
def accAfter (w : Ival α) (acc : α × Bool) (r : Option (α × Bool)) : α × Bool :=
  match r with
  | some v => if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v) else acc
  | none => acc

/-- One step of `binLoopC`. -/
theorem binLoopC_succ (κ c : α) (g : Cfg) (ops : Ops α) (bMin : ℕ) (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α) (bl : List (ℕ × ℕ × ℕ))
    (w z1 z2 : Ival α) (f b : ℕ) (acc : α × Bool) :
    binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 (f + 1) b acc =
      if (cellCB κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b).1 == 0 then
        (acc, b == 1)
      else binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f (b + 1)
        (accAfter w acc (cellCB κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b).2) :=
  rfl

variable [DirArithModel α]

/-- **The bins of one level** (mode `1`): `binLoopC` adds the values of cells of this level with
disjoint bins. -/
theorem binLoopC_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (Mbar.geo a1x a1y a2x a2y δ).ok = true)
    (hC : (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ
      (geoV (Mbar.geo a1x a1y a2x a2y δ))).ok = true)
    {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width) {l : ℕ} (hl : 1 ≤ l)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ) (n0 n1 : α) :
    ∀ (f b : ℕ) (acc : α × Bool) (A : ℝ), 1 ≤ b → Elem.Lo acc A →
      ∃ L : List (ClaimCell kappa0 c0),
        (∀ Cc ∈ L, PairCellC x1 y1 x2 y2 h μ1 μ2 Cc ∧
          ∃ b', b ≤ b' ∧ CellAtC g.theta g.width Cc l b') ∧
        L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
        Elem.Lo (binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1
          (geoV (Mbar.geo a1x a1y a2x a2y δ))
          (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
          (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
            (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
          (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
            (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
            ((Ival.ofNat l).mul (Ival.ofRat g.width))
            ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)))
          (boxList 1
            (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
          (Ival.ofRat g.width) ((Ival.ofNat l).mul (Ival.ofRat g.width))
          ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) f b acc).1 (A + pairSumC L) := by
  have hw' : (0 : ℝ) < g.width := by exact_mod_cast hw
  intro f
  induction f with
  | zero =>
    intro b acc A _ hacc
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [binLoopC, pairSumC] using hacc⟩
  | succ f ih =>
    intro b acc A hb hacc
    rw [binLoopC_succ]
    split
    · exact ⟨[], by simp, List.Pairwise.nil, by simpa [pairSumC] using hacc⟩
    · -- the cell is not dead: its value enters when it is positive
      have keep :
          ∃ L : List (ClaimCell kappa0 c0),
            (∀ Cc ∈ L, PairCellC x1 y1 x2 y2 h μ1 μ2 Cc ∧
              ∃ b', b ≤ b' ∧ CellAtC g.theta g.width Cc l b') ∧
            L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
            Elem.Lo (binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1
              (geoV (Mbar.geo a1x a1y a2x a2y δ))
              (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
              (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
                (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
              (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
                (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
                ((Ival.ofNat l).mul (Ival.ofRat g.width))
                ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)))
              (boxList 1
                (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
              (Ival.ofRat g.width) ((Ival.ofNat l).mul (Ival.ofRat g.width))
              ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) f (b + 1) acc).1
              (A + pairSumC L) := by
        obtain ⟨L, hL1, hL2, hL3⟩ := ih (b + 1) acc A (by omega) hacc
        refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3⟩
        obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
        exact ⟨b', by omega, hC'⟩
      unfold accAfter
      split
      · rename_i v hv
        split
        · rename_i hvp
          simp only [Bool.and_eq_true] at hvp
          obtain ⟨hf, hp⟩ := Elem.pos_spec hvp.2
          obtain ⟨C0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
            claimCell_of_bin hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hC hθ hw hl hb hops n0 n1
              (!decide (b < bMin)) hv hvp.1
          have hwl : Elem.Lo ((Ival.ofRat g.width : Ival α).lo, (Ival.ofRat g.width : Ival α).ok)
              (g.width : ℝ) := (Elem.lo_hi_of_encl (Encl.ofRat _)).1
          have hvl : Elem.Lo v (val v.1) := fun _ => ⟨hf, le_rfl⟩
          have hacc' := Elem.lo_add hacc (Elem.lo_mul hwl hvl hw'.le hp.le)
          obtain ⟨L, hL1, hL2, hL3⟩ := ih (b + 1) _ _ (by omega) hacc'
          have hC0 : CellAtC g.theta g.width C0 l b := ⟨e8, e9, e10, e11⟩
          refine ⟨C0 :: L, ?_, ?_, ?_⟩
          · intro C hC
            rcases List.mem_cons.1 hC with rfl | hC
            · exact ⟨⟨e1, e2, e3, e4, e5, e6, e7, by rw [e12]; exact hp⟩, b, le_rfl, hC0⟩
            · obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
              exact ⟨(hL1 C hC).1, b', by omega, hC'⟩
          · refine List.Pairwise.cons (fun C hC => ?_) hL2
            obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
            exact etaDC_disj hθ hw hC0 hC' hb (by omega) (Or.inr (by omega))
          · have e : A + g.width * val v.1 + pairSumC L = A + pairSumC (C0 :: L) := by
              simp only [pairSumC, List.map_cons, List.sum_cons, e8, e9, e12]
              ring
            rw [← e]
            exact hL3
        · exact keep
      · exact keep

/-! ## The levels of a pair of squares -/

omit [DirArithModel α] in
/-- One step of `levelLoopC`. -/
theorem levelLoopC_succ (κ c : α) (g : Cfg) (ops : Ops α) (bMin : ℕ)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (K : PairK α)
    (bl : List (ℕ × ℕ × ℕ)) (f l : ℕ) (acc : α × Bool) :
    levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K bl (f + 1) l acc =
      if (binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K
          (levU K ((Ival.ofNat l).mul (Ival.ofRat g.width))
            ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width))) bl
          (Ival.ofRat g.width) ((Ival.ofNat l).mul (Ival.ofRat g.width))
          ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) g.nBins 1 acc).2 then
        (binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K
          (levU K ((Ival.ofNat l).mul (Ival.ofRat g.width))
            ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width))) bl
          (Ival.ofRat g.width) ((Ival.ofNat l).mul (Ival.ofRat g.width))
          ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) g.nBins 1 acc).1
      else levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K bl f (l + 1)
        (binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K
          (levU K ((Ival.ofNat l).mul (Ival.ofRat g.width))
            ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width))) bl
          (Ival.ofRat g.width) ((Ival.ofNat l).mul (Ival.ofRat g.width))
          ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) g.nBins 1 acc).1 :=
  rfl

/-- **The levels of a pair of squares** (mode `1`): `levelLoopC` adds the values of cells with
disjoint levels and bins. -/
theorem levelLoopC_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (Mbar.geo a1x a1y a2x a2y δ).ok = true)
    (hC : (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ
      (geoV (Mbar.geo a1x a1y a2x a2y δ))).ok = true)
    {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ) (n0 n1 : α) :
    ∀ (f l : ℕ) (acc : α × Bool) (A : ℝ), 1 ≤ l → Elem.Lo acc A →
      ∃ L : List (ClaimCell kappa0 c0),
        (∀ Cc ∈ L, PairCellC x1 y1 x2 y2 h μ1 μ2 Cc ∧
          ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAtC g.theta g.width Cc l' b') ∧
        L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
        Elem.Lo (levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1
          (geoV (Mbar.geo a1x a1y a2x a2y δ))
          (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
          (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
            (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
          (boxList 1
            (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
          f l acc) (A + pairSumC L) := by
  intro f
  induction f with
  | zero =>
    intro l acc A _ hacc
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [levelLoopC, pairSumC] using hacc⟩
  | succ f ih =>
    intro l acc A hl hacc
    rw [levelLoopC_succ]
    obtain ⟨L1, hL1, hP1, hS1⟩ := binLoopC_sound hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hC hθ hw
      hl hops bMin n0 n1 g.nBins 1 acc A le_rfl hacc
    have hL1' : ∀ C ∈ L1, PairCellC x1 y1 x2 y2 h μ1 μ2 C ∧
        ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAtC g.theta g.width C l' b' := by
      intro C hC
      obtain ⟨hp, b', hb', hC'⟩ := hL1 C hC
      exact ⟨hp, l, b', le_rfl, hb', hC'⟩
    split
    · exact ⟨L1, hL1', hP1, hS1⟩
    · obtain ⟨L2, hL2, hP2, hS2⟩ := ih (l + 1) _ _ (by omega) hS1
      refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_append.1 hC with hC | hC
        · exact hL1' C hC
        · obtain ⟨hp, l', b', hl', hb', hC'⟩ := hL2 C hC
          exact ⟨hp, l', b', by omega, hb', hC'⟩
      · refine List.pairwise_append.2 ⟨hP1, hP2, fun C hC C' hC' => ?_⟩
        obtain ⟨-, b, hb, hCb⟩ := hL1 C hC
        obtain ⟨-, l', b', hl', hb', hC'b⟩ := hL2 C' hC'
        exact etaDC_disj hθ hw hCb hC'b (by omega) hb' (Or.inl (by omega))
      · have e : A + pairSumC L1 + pairSumC L2 = A + pairSumC (L1 ++ L2) := by
          simp only [pairSumC, List.map_append, List.sum_append]
          ring
        rw [← e]
        exact hS2

/-! ## A pair of squares -/

omit [DirArithModel α] in
theorem pairValC_eq (κ c : α) (g : Cfg) (ops : Ops α) (bMin : ℕ) (ixa : ℤ) (iya : ℕ)
    (ixb iyb : ℤ) :
    pairValC κ c g ops 1 bMin ixa iya ixb iyb =
      if exactB (α := α) g ixa iya ixb iyb && (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi).ok &&
          (TSPCheckL2.Claim.cgeo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi
          (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))).ok then
        levelLoopC κ c g ops bMin (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1))
          ((((pt (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)).sqr.add
            (pt (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1) : α)).sqr).sqrt).hi)
          ((((pt (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1) : α)).sqr.add
            (pt (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1) : α)).sqr).sqrt).hi)
          (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))
          (TSPCheckL2.Claim.cgeo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi
          (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi)))
          (pairK κ (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))
          (TSPCheckL2.Claim.cgeo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi
          (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))))
          (boxList 1 (TSPCheckL2.Claim.cgeo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi
          (geoV (Mbar.geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))))
          g.nLevels 1 Elem.zLo
      else Elem.zLo :=
  rfl

/-- **The cells of a pair of squares** (mode `1`): `pairValC` is a lower bound of the sum of
`(η_l - η_{l-1}) Ψ` over cells of the pair with disjoint levels and bins. -/
theorem pairValC_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ) (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ}
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR g) (iya * hR g) (hR g) ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR g) (iyb * hR g) (hR g) ∩ cdisk (0, 0) 1)) :
    ∃ L : List (ClaimCell kappa0 c0),
      (∀ C ∈ L, PairCellC (ixa * hR g) (iya * hR g) (ixb * hR g) (iyb * hR g) (hR g) μ1 μ2 C ∧
        ∃ l b, 1 ≤ l ∧ 1 ≤ b ∧ CellAtC g.theta g.width C l b) ∧
      L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
      Elem.Lo (pairValC κ c g ops 1 bMin ixa iya ixb iyb) (pairSumC L) := by
  rw [pairValC_eq]
  split
  · rename_i hcond
    simp only [exactB, Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ex1, ex2⟩, ex3⟩, ex4⟩, ex5⟩, ex6⟩, hδok⟩, hθ⟩, hw⟩, hG⟩, hC⟩ := hcond
    have hh : 0 < hR g := by unfold hR; positivity
    have h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1 := by rw [dyadic_exact ex5]; simp
    obtain ⟨fu, fd, hle⟩ := leFin_sound ex6
    have hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0 :=
      ⟨fd, le_antisymm (val_zeroDn_le fd) ((zero_le_val_zeroUp fu).trans hle)⟩
    have hδ : Encl (deltaIv (α := α) g) (((1 : ℤ) : ℝ) / 2 ^ (g.hExp + 1) * √((2 : ℕ) : ℝ)) :=
      (Encl.ofDyadic (α := α) 1 (g.hExp + 1)).mul (Encl.ofNat (α := α) 2).sqrt
    have hδv : hR g / 2 * Real.sqrt 2 ≤ val (deltaIv (α := α) g).hi := by
      have := Encl.le_hi hδ hδok
      convert this using 1
      unfold hR
      push_cast
      rw [pow_succ]
      field_simp
    have hδ0 : 0 ≤ val (deltaIv (α := α) g).hi :=
      le_trans (by have := hh.le; positivity) hδv
    have hcen : ∀ (m : ℤ) (h : DirArith.leFin (DirArith.ofDyadicUp (2 * m + 1) (g.hExp + 1))
        (DirArith.ofDyadicDn (2 * m + 1) (g.hExp + 1) : α) = true),
        val (DirArith.ofDyadicDn (2 * m + 1) (g.hExp + 1) : α) = m * hR g + hR g / 2 := by
      intro m h
      rw [dyadic_exact h]
      unfold hR
      push_cast
      rw [pow_succ]
      field_simp
    have hc1 : ∀ ξ ∈ csqr (ixa * hR g) (iya * hR g) (hR g),
        nrm (ξ - WP_N8b.siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : WP_N8b.siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0 =
          (ixa * hR g + hR g / 2, iya * hR g + hR g / 2) := by
        simp only [WP_N8b.siteR, siteX, siteY]
        rw [hcen ixa ex1, hcen (iya : ℤ) ex2]
        simp
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    have hc2 : ∀ ξ ∈ csqr (ixb * hR g) (iyb * hR g) (hR g),
        nrm (ξ - WP_N8b.siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : WP_N8b.siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1 =
          (ixb * hR g + hR g / 2, iyb * hR g + hR g / 2) := by
        simp only [WP_N8b.siteR, siteX, siteY]
        rw [hcen ixb ex3, hcen iyb ex4]
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    obtain ⟨L, hL, hP, hS⟩ := levelLoopC_sound hκ hc hh hμ1 hμ2 hz h1 hδ0 hc1 hc2 hG hC hθ hw
      hops bMin _ _ g.nLevels 1 Elem.zLo 0 le_rfl (Elem.lo_zLo le_rfl)
    refine ⟨L, fun C hC => ?_, hP, by simpa using hS⟩
    obtain ⟨hp, l, b, hl, hb, hC'⟩ := hL C hC
    exact ⟨hp, l, b, hl, hb, hC'⟩
  · exact ⟨[], by simp, List.Pairwise.nil, by simpa [pairSumC] using Elem.lo_zLo le_rfl⟩

end

end ClaimCert

end TSPConstantL2
