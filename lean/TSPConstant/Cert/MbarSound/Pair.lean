/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Cell
import TSPConstant.Limit.Bounds


/-!
# Soundness of the value of a pair of squares

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: the cells of one
pair of squares of Proposition 8.32 (`prop:Mcells`, paper:2310-2383). `cell_of_bin` turns a cell
of status `2` at the level `l` and the bin `b` into an `MCell` (the level cell
`(w (l - 1), w l]`, the size bin `(D_b, D_{b-1}]` with `D_b = -c₀/(2 κ₀ b ϑ)`, `Ψ` the value of
`Mbar.cellVal`), with `adm` from `geo_sound`, `radii_sound` and `cellVal_sound`.
`binLoop_sound`, `levelLoop_sound` and `pairVal_sound` show that `Mbar.pairVal` is a lower bound
of the sum of `(η_l - η_{l-1}) Ψ` over cells of the pair whose levels and bins are disjoint.
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 TSPCheck.Mbar DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-! ## The cell of one level and one bin -/

/-- The radii of a cell of status `1` or `2` satisfy the hypotheses of `cellVal_sound`. -/
theorem radOK_of {κ : α} {G : Geo α} {s2 z2 : Ival α} (h : (radii κ G s2 z2).1 ≠ 0) :
    RadOK (radii κ G s2 z2).2 := by
  have hA : (List.range 3).all (okjB κ G s2 z2) = true := by
    cases ha : (List.range 3).all (okjB κ G s2 z2) with
    | true => rfl
    | false =>
      simp only [radii_eq, ha, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd rfl h
  simp only [List.all_eq_true, List.mem_range] at hA
  rw [radii_snd]
  refine ⟨fun j hj hp => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hA j hj
    simp only [okjB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    have hp' : presB κ G s2 j = true := hp
    rcases this.1.2 with h' | h'
    · rw [hp'] at h'; exact absurd h' (by simp)
    · exact (isPos_sound h'.1.2).2.le
  · have := hA j hj
    simp only [okjB, Bool.and_eq_true] at this
    exact (isPos_sound this.1.1.2).2.le
  · have := hA j hj
    simp only [okjB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- The bin edge `D_b = -c₀/(2 κ₀ b ϑ)` (paper:2387-2392). -/
def Dr (θ : ℚ) (b : ℕ) : ℝ := -c0 / (2 * kappa0 * ((b : ℝ) * θ))

theorem binEdge_encl {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (θ : ℚ) (b : ℕ) :
    Encl (binEdge κ c θ b) (Dr θ b) := by
  refine ((pt_sound c).neg.div (((Encl.ofNat 2).mul (pt_sound κ)).mul
    ((Encl.ofNat b).mul (Encl.ofRat θ)))).congr ?_
  rw [hκ, hc, Dr]
  push_cast
  ring

theorem Dr_pos {θ : ℚ} (hθ : 0 < θ) {b : ℕ} (hb : 1 ≤ b) : 0 < Dr θ b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  unfold Dr
  have := c0_neg
  have := kappa0_pos
  apply div_pos (by linarith)
  positivity

theorem Dr_lt {θ : ℚ} (hθ : 0 < θ) {b : ℕ} (hb : 2 ≤ b) : Dr θ b < Dr θ (b - 1) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  have e : ((b - 1 : ℕ) : ℝ) = b - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  unfold Dr
  rw [e]
  have := c0_neg
  have := kappa0_pos
  apply div_lt_div_of_pos_left (by linarith)
  · have : (0 : ℝ) < (b - 1) * θ := mul_pos (by linarith) hθ'
    positivity
  · have : (b - 1 : ℝ) * θ < b * θ := by nlinarith
    nlinarith

/-- `-c₀/(κ₀ D) ≤ 2 b ϑ` for `D ≥ D_b`. -/
theorem tau_le {θ : ℚ} (hθ : 0 < θ) {b : ℕ} (hb : 1 ≤ b) {Dsz : ℝ} (hD : Dr θ b ≤ Dsz) :
    -c0 / (kappa0 * Dsz) ≤ 2 * b * θ := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hc := c0_neg
  have hk := kappa0_pos
  have hpos := Dr_pos hθ hb
  have e : -c0 / (kappa0 * Dr θ b) = 2 * b * θ := by
    unfold Dr
    field_simp
    exact div_self hc.ne
  rw [← e]
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left hD hk.le

/-- `z2 = 2 l w` of `Mbar.binLoop`. -/
def z2Iv (l : ℕ) (w : ℚ) : Ival α := (Ival.ofNat (2 * l)).mul (Ival.ofRat w)

/-- `s2 = 2 l w + 2 b ϑ` of `Mbar.binLoop`. -/
def s2Iv (l b : ℕ) (w θ : ℚ) : Ival α :=
  (z2Iv l w).add ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))

/-- `dhi` of `Mbar.binLoop`. -/
def dhiIv (κ c : α) (θ : ℚ) (b : ℕ) : Option (Ival α) :=
  if b == 1 then none else some (binEdge κ c θ (b - 1))

/-- The upper edge of the bin `b`. -/
def DrHi (θ : ℚ) (b : ℕ) : Option ℝ := if b = 1 then none else some (Dr θ (b - 1))

theorem hS_aux {η Dsz : ℝ} {w θ : ℚ} {l b : ℕ} (hlw : η ≤ (l : ℝ) * w)
    (ht : -(c0 / (kappa0 * Dsz)) ≤ 2 * b * θ) :
    2 * η - c0 / (kappa0 * Dsz) ≤ ((2 * l : ℕ) : ℝ) * (w : ℝ) + ((2 * b : ℕ) : ℝ) * (θ : ℝ) := by
  push_cast
  linarith

theorem hZ_aux {η : ℝ} {w : ℚ} {l : ℕ} (hlw : η ≤ (l : ℝ) * w) :
    2 * η ≤ ((2 * l : ℕ) : ℝ) * (w : ℝ) := by
  push_cast
  linarith

/-- **The cell of one level and one bin** (Proposition 8.32): a cell of status `2` with the
value `v` of `Mbar.cellVal` gives an `MCell` with `Ψ = v`. -/
theorem cell_of_bin {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) {a1x a1y a2x a2y δ : α}
    {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (geo a1x a1y a2x a2y δ).ok = true) {θ w : ℚ} (hθ : 0 < θ) (hw : 0 < w) {l b : ℕ}
    (hl : 1 ≤ l) (hb : 1 ≤ b)
    (hst : (radii κ (geo a1x a1y a2x a2y δ) (s2Iv l b w θ) (z2Iv l w)).1 = 2)
    (hv : (cellVal a1x a1y a2x a2y (radii κ (geo a1x a1y a2x a2y δ) (s2Iv l b w θ)
      (z2Iv l w)).2 (binEdge κ c θ b) (dhiIv κ c θ b)).2 = true) :
    ∃ C : MCell kappa0 c0, C.x1 = x1 ∧ C.y1 = y1 ∧ C.x2 = x2 ∧ C.y2 = y2 ∧ C.h = h ∧
      C.μ1 = μ1 ∧ C.μ2 = μ2 ∧ C.ηlo = w * ((l : ℝ) - 1) ∧ C.ηhi = w * l ∧ C.Dlo = Dr θ b ∧
      C.Dhi = DrHi θ b ∧
      C.Ψ = val (cellVal a1x a1y a2x a2y (radii κ (geo a1x a1y a2x a2y δ) (s2Iv l b w θ)
        (z2Iv l w)).2 (binEdge κ c θ b) (dhiIv κ c θ b)).1 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hDpos := Dr_pos hθ hb
  have hDD : ∀ D ∈ DrHi θ b, Dr θ b < D := by
    intro D hD
    by_cases hb1 : b = 1
    · simp [DrHi, hb1] at hD
    · simp only [DrHi, hb1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hD
      rw [← hD]
      exact Dr_lt hθ (by omega)
  have hdhi : Option.Rel Encl (dhiIv κ c θ b) (DrHi θ b) := by
    unfold dhiIv DrHi
    by_cases hb1 : b = 1
    · simp only [hb1, beq_self_eq_true, ↓reduceIte]
      exact Option.Rel.none
    · have : (b == 1) = false := by simpa using hb1
      simp only [this, hb1, Bool.false_eq_true, ↓reduceIte]
      exact Option.Rel.some (binEdge_encl hκ hc θ (b - 1))
  have hR := radOK_of (by rw [hst]; norm_num : (radii κ (geo a1x a1y a2x a2y δ) (s2Iv l b w θ)
    (z2Iv l w)).1 ≠ 0)
  have hPsi := cellVal_sound (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y) hz h1 hR
    (binEdge_encl hκ hc θ b) hdhi hDpos.le (fun D hD => (hDD D hD).le)
  refine ⟨⟨x1, y1, x2, y2, h, μ1, μ2, w * ((l : ℝ) - 1), w * l, Dr θ b, DrHi θ b, _, hh,
    ⟨by nlinarith, by nlinarith⟩, ⟨hDpos, hDD⟩, hμ1, hμ2, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 hξ1 ξ2 hξ2 η hη
  refine ⟨toMD a1x a1y a2x a2y (radii κ (geo a1x a1y a2x a2y δ) (s2Iv l b w θ) (z2Iv l w)).2,
    fun Dsz hD1 _ => ?_, (hPsi hv).2⟩
  have ha2 : siteR a1x a1y a2x a2y 2 = (1, 0) := by simp [siteR, siteX, siteY, h1, hz.2]
  have hdl : ∀ j < 3, 0 ≤ val ((geo a1x a1y a2x a2y δ).dl j) ∧
      nrm (xiN ξ1 ξ2 j - siteR a1x a1y a2x a2y j) ≤ val ((geo a1x a1y a2x a2y δ).dl j) := by
    intro j hj
    change 0 ≤ val (dlv δ j) ∧ nrm (xiN ξ1 ξ2 j - siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)
    interval_cases j
    · simp only [dlv, xiN]
      exact ⟨hδ, hc1 ξ1 hξ1.1⟩
    · simp only [dlv, xiN]
      exact ⟨hδ, hc2 ξ2 hξ2.1⟩
    · simp only [dlv, xiN, ha2]
      simp [hz.2, nrm]
  have hGB := geo_sound h1 hz.2 hδ hG (fun j hj => (hdl j hj).2)
  have hs2 : Encl (s2Iv l b w θ : Ival α) ((2 * l : ℕ) * (w : ℝ) + (2 * b : ℕ) * (θ : ℝ)) :=
    ((Encl.ofNat _).mul (Encl.ofRat _)).add ((Encl.ofNat _).mul (Encl.ofRat _))
  have hz2 : Encl (z2Iv l w : Ival α) ((2 * l : ℕ) * (w : ℝ)) :=
    (Encl.ofNat _).mul (Encl.ofRat _)
  have hηhi : η ≤ w * l := hη.2
  have ht := tau_le hθ hb hD1
  rw [neg_div] at ht
  have hlw : η ≤ (l : ℝ) * w := by linarith [mul_comm (w : ℝ) l]
  have hS := hS_aux hlw ht
  rw [← hκ, ← hc] at hS
  have := radii_sound (κ := κ) (c := c) (by rw [hκ]; exact kappa0_pos) ha2 hGB hdl hs2
    hS hz2 (hZ_aux hlw) hst
  rwa [hκ, hc] at this

/-! ## The cells of a pair of squares -/

/-- The level and size part of the region of a cell. -/
def etaD {κ c : ℝ} (C : MCell κ c) : Set (ℝ × ℝ) :=
  Ioc C.ηlo C.ηhi ×ˢ {D | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'}

theorem region_eq {κ c : ℝ} (C : MCell κ c) :
    C.region = (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ etaD C := rfl

/-- The cell `C` lies at the level `l` and in the bin `b`. -/
def CellAt {κ c : ℝ} (θ w : ℚ) (C : MCell κ c) (l b : ℕ) : Prop :=
  C.ηlo = w * ((l : ℝ) - 1) ∧ C.ηhi = w * l ∧ C.Dlo = Dr θ b ∧ C.Dhi = DrHi θ b

theorem Dr_anti {θ : ℚ} (hθ : 0 < θ) {b b' : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b') :
    Dr θ b' ≤ Dr θ b := by
  induction b', hbb using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (Dr_lt hθ (by omega : 2 ≤ n + 1)).le.trans (by simpa using ih)

/-- Cells at different levels or bins have disjoint level and size parts. -/
theorem etaD_disj {κ c : ℝ} {θ w : ℚ} (hθ : 0 < θ) (hw : 0 < w) {C C' : MCell κ c}
    {l b l' b' : ℕ} (h : CellAt θ w C l b) (h' : CellAt θ w C' l' b') (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (hne : l ≠ l' ∨ b ≠ b') : Disjoint (etaD C) (etaD C') := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨e1, e2, e3, e4⟩ := h
  obtain ⟨e1', e2', e3', e4'⟩ := h'
  unfold etaD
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
def pairSum {κ c : ℝ} (L : List (MCell κ c)) : ℝ := (L.map fun C => (C.ηhi - C.ηlo) * C.Ψ).sum

/-- The fields that all cells of one pair of squares share. -/
def PairCell {κ c : ℝ} (x1 y1 x2 y2 h μ1 μ2 : ℝ) (C : MCell κ c) : Prop :=
  C.x1 = x1 ∧ C.y1 = y1 ∧ C.x2 = x2 ∧ C.y2 = y2 ∧ C.h = h ∧ C.μ1 = μ1 ∧ C.μ2 = μ2 ∧ 0 < C.Ψ

omit [DirArithModel α] in
theorem binLoop_succ (κ c : α) (g : Cfg) (a1x a1y a2x a2y : α) (G : Geo α) (l : ℕ)
    (w : Ival α) (f b : ℕ) (acc : α × Bool) :
    binLoop κ c g a1x a1y a2x a2y G l w (f + 1) b acc =
      if (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).1 == 0 then (acc, b == 1)
      else if (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).1 == 1 then
        binLoop κ c g a1x a1y a2x a2y G l w f (b + 1) acc
      else binLoop κ c g a1x a1y a2x a2y G l w f (b + 1)
        (if (cellVal a1x a1y a2x a2y (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2
            (binEdge κ c g.theta b) (dhiIv κ c g.theta b)).2 &&
          Elem.pos (cellVal a1x a1y a2x a2y (radii κ G (s2Iv l b g.width g.theta)
            (z2Iv l g.width)).2 (binEdge κ c g.theta b) (dhiIv κ c g.theta b)).1
        then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) (cellVal a1x a1y a2x a2y
          (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2 (binEdge κ c g.theta b)
          (dhiIv κ c g.theta b)))
        else acc) := rfl

omit [DirArithModel α] in
theorem radii_status (κ : α) (G : Geo α) (s2 z2 : Ival α) :
    (radii κ G s2 z2).1 = 0 ∨ (radii κ G s2 z2).1 = 1 ∨ (radii κ G s2 z2).1 = 2 := by
  rw [radii_eq]
  split_ifs <;> simp

/-- **The bins of one level**: `Mbar.binLoop` adds the values of cells of this level with
disjoint bins. -/
theorem binLoop_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (geo a1x a1y a2x a2y δ).ok = true) {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width)
    {l : ℕ} (hl : 1 ≤ l) :
    ∀ (f b : ℕ) (acc : α × Bool) (A : ℝ), 1 ≤ b → Elem.Lo acc A →
      ∃ L : List (MCell kappa0 c0),
        (∀ C ∈ L, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧ ∃ b', b ≤ b' ∧ CellAt g.theta g.width C l b') ∧
        L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (binLoop κ c g a1x a1y a2x a2y (geo a1x a1y a2x a2y δ) l (Ival.ofRat g.width)
          f b acc).1 (A + pairSum L) := by
  have hw' : (0 : ℝ) < g.width := by exact_mod_cast hw
  intro f
  induction f with
  | zero =>
    intro b acc A _ hacc
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [binLoop, pairSum] using hacc⟩
  | succ f ih =>
    intro b acc A hb hacc
    rw [binLoop_succ]
    rcases radii_status κ (geo a1x a1y a2x a2y δ) (s2Iv l b g.width g.theta) (z2Iv l g.width)
      with hs | hs | hs
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact ⟨[], by simp, List.Pairwise.nil, by simpa [pairSum] using hacc⟩
    · simp only [hs, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      obtain ⟨L, hL1, hL2, hL3⟩ := ih (b + 1) acc A (by omega) hacc
      refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3⟩
      obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
      exact ⟨b', by omega, hC'⟩
    · simp only [hs, OfNat.ofNat_ne_zero, beq_iff_eq, ↓reduceIte, OfNat.ofNat_ne_one]
      set v := cellVal a1x a1y a2x a2y (radii κ (geo a1x a1y a2x a2y δ)
        (s2Iv l b g.width g.theta) (z2Iv l g.width)).2 (binEdge κ c g.theta b)
        (dhiIv κ c g.theta b) with hvdef
      by_cases hv : (v.2 && Elem.pos v.1) = true
      · simp only [hv, ↓reduceIte]
        simp only [Bool.and_eq_true] at hv
        obtain ⟨hf, hp⟩ := Elem.pos_spec hv.2
        obtain ⟨C0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
          cell_of_bin hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hθ hw hl hb hs hv.1
        have hwl : Elem.Lo ((Ival.ofRat g.width : Ival α).lo, (Ival.ofRat g.width : Ival α).ok)
            (g.width : ℝ) := (Elem.lo_hi_of_encl (Encl.ofRat _)).1
        have hvl : Elem.Lo v (val v.1) := fun _ => ⟨hf, le_rfl⟩
        have hacc' := Elem.lo_add hacc (Elem.lo_mul hwl hvl hw'.le hp.le)
        obtain ⟨L, hL1, hL2, hL3⟩ := ih (b + 1) _ _ (by omega) hacc'
        have hC0 : CellAt g.theta g.width C0 l b := ⟨e8, e9, e10, e11⟩
        refine ⟨C0 :: L, ?_, ?_, ?_⟩
        · intro C hC
          rcases List.mem_cons.1 hC with rfl | hC
          · exact ⟨⟨e1, e2, e3, e4, e5, e6, e7, by rw [e12]; exact hp⟩, b, le_rfl, hC0⟩
          · obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
            exact ⟨(hL1 C hC).1, b', by omega, hC'⟩
        · refine List.Pairwise.cons (fun C hC => ?_) hL2
          obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
          exact etaD_disj hθ hw hC0 hC' hb (by omega) (Or.inr (by omega))
        · convert hL3 using 1
          simp only [pairSum, List.map_cons, List.sum_cons, e8, e9, e12]
          ring
      · have hv' : (v.2 && Elem.pos v.1) = false := by simpa using hv
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨L, hL1, hL2, hL3⟩ := ih (b + 1) acc A (by omega) hacc
        refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3⟩
        obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
        exact ⟨b', by omega, hC'⟩

omit [DirArithModel α] in
theorem levelLoop_succ (κ c : α) (g : Cfg) (a1x a1y a2x a2y : α) (G : Geo α) (f l : ℕ)
    (acc : α × Bool) :
    levelLoop κ c g a1x a1y a2x a2y G (f + 1) l acc =
      if (binLoop κ c g a1x a1y a2x a2y G l (Ival.ofRat g.width) g.nBins 1 acc).2 then
        (binLoop κ c g a1x a1y a2x a2y G l (Ival.ofRat g.width) g.nBins 1 acc).1
      else levelLoop κ c g a1x a1y a2x a2y G f (l + 1)
        (binLoop κ c g a1x a1y a2x a2y G l (Ival.ofRat g.width) g.nBins 1 acc).1 := rfl

/-- **The levels of a pair of squares**: `Mbar.levelLoop` adds the values of cells with
disjoint levels and bins. -/
theorem levelLoop_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (geo a1x a1y a2x a2y δ).ok = true) {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width) :
    ∀ (f l : ℕ) (acc : α × Bool) (A : ℝ), 1 ≤ l → Elem.Lo acc A →
      ∃ L : List (MCell kappa0 c0),
        (∀ C ∈ L, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧
          ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAt g.theta g.width C l' b') ∧
        L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (levelLoop κ c g a1x a1y a2x a2y (geo a1x a1y a2x a2y δ) f l acc)
          (A + pairSum L) := by
  intro f
  induction f with
  | zero =>
    intro l acc A _ hacc
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [levelLoop, pairSum] using hacc⟩
  | succ f ih =>
    intro l acc A hl hacc
    rw [levelLoop_succ]
    obtain ⟨L1, hL1, hP1, hS1⟩ := binLoop_sound hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hθ hw hl
      g.nBins 1 acc A le_rfl hacc
    have hL1' : ∀ C ∈ L1, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧
        ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAt g.theta g.width C l' b' := by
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
        exact etaD_disj hθ hw hCb hC'b (by omega) hb' (Or.inl (by omega))
      · convert hS2 using 1
        simp only [pairSum, List.map_append, List.sum_append]
        ring

/-- The side `h = 2^-hExp` of the squares. -/
def hR (g : Cfg) : ℝ := ((2 : ℝ) ^ g.hExp)⁻¹

/-- `δ` of `Mbar.pairVal`. -/
def deltaIv (g : Cfg) : Ival α := (Ival.ofDyadic 1 (g.hExp + 1)).mul (Ival.ofNat 2).sqrt

/-- The test `exact` of `Mbar.pairVal`. -/
def exactB (g : Cfg) (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) : Bool :=
  DirArith.leFin (DirArith.ofDyadicUp (2 * ixa + 1) (g.hExp + 1))
      (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α) &&
    DirArith.leFin (DirArith.ofDyadicUp (2 * (iya : ℤ) + 1) (g.hExp + 1))
      (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1) : α) &&
    DirArith.leFin (DirArith.ofDyadicUp (2 * ixb + 1) (g.hExp + 1))
      (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1) : α) &&
    DirArith.leFin (DirArith.ofDyadicUp (2 * iyb + 1) (g.hExp + 1))
      (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1) : α) &&
    DirArith.leFin (DirArith.ofDyadicUp 1 0) (DirArith.ofDyadicDn 1 0 : α) &&
    DirArith.leFin (DirArith.zeroUp : α) DirArith.zeroDn && (deltaIv (α := α) g).ok &&
    decide (0 < g.theta) && decide (0 < g.width)

omit [DirArithModel α] in
theorem pairVal_eq (κ c : α) (g : Cfg) (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) :
    pairVal κ c g ixa iya ixb iyb =
      if exactB (α := α) g ixa iya ixb iyb && (geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi).ok then
        levelLoop κ c g (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi)
          g.nLevels 1 Elem.zLo
      else Elem.zLo := rfl

theorem dyadic_exact {m : ℤ} {k : ℕ}
    (h : DirArith.leFin (DirArith.ofDyadicUp m k) (DirArith.ofDyadicDn m k : α) = true) :
    val (DirArith.ofDyadicDn m k : α) = m / 2 ^ k := by
  obtain ⟨hu, hd, hle⟩ := leFin_sound h
  have := le_ofDyadicUp (α := α) m k hu
  have := ofDyadicDn_le (α := α) m k hd
  linarith

theorem csqr_dist {x y h : ℝ} (hh : 0 < h) {ξ : Pt} (hξ : ξ ∈ csqr x y h) :
    nrm (ξ - (x + h / 2, y + h / 2)) ≤ h / 2 * Real.sqrt 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hξ
  have e : h / 2 * Real.sqrt 2 = Real.sqrt (2 * (h / 2) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    ring
  rw [e, nrm]
  apply Real.sqrt_le_sqrt
  simp only [Prod.fst_sub, Prod.snd_sub]
  nlinarith

/-- **The cells of a pair of squares** (Proposition 8.32): `Mbar.pairVal` is a lower bound of
the sum of `(η_l - η_{l-1}) Ψ` over cells of the pair with disjoint levels and bins. -/
theorem pairVal_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg) (ixa : ℤ)
    (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ}
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR g) (iya * hR g) (hR g) ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR g) (iyb * hR g) (hR g) ∩ cdisk (0, 0) 1)) :
    ∃ L : List (MCell kappa0 c0),
      (∀ C ∈ L, PairCell (ixa * hR g) (iya * hR g) (ixb * hR g) (iyb * hR g) (hR g) μ1 μ2 C ∧
        ∃ l b, 1 ≤ l ∧ 1 ≤ b ∧ CellAt g.theta g.width C l b) ∧
      L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
      Elem.Lo (pairVal κ c g ixa iya ixb iyb) (pairSum L) := by
  rw [pairVal_eq]
  split
  · rename_i hcond
    simp only [exactB, Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ex1, ex2⟩, ex3⟩, ex4⟩, ex5⟩, ex6⟩, hδok⟩, hθ⟩, hw⟩, hG⟩ := hcond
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
        nrm (ξ - siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0 =
          (ixa * hR g + hR g / 2, iya * hR g + hR g / 2) := by
        simp only [siteR, siteX, siteY]
        rw [hcen ixa ex1, hcen (iya : ℤ) ex2]
        simp
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    have hc2 : ∀ ξ ∈ csqr (ixb * hR g) (iyb * hR g) (hR g),
        nrm (ξ - siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1 =
          (ixb * hR g + hR g / 2, iyb * hR g + hR g / 2) := by
        simp only [siteR, siteX, siteY]
        rw [hcen ixb ex3, hcen iyb ex4]
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    obtain ⟨L, hL, hP, hS⟩ := levelLoop_sound hκ hc hh hμ1 hμ2 hz h1 hδ0 hc1 hc2 hG hθ hw
      g.nLevels 1 Elem.zLo 0 le_rfl (Elem.lo_zLo le_rfl)
    refine ⟨L, fun C hC => ?_, hP, by simpa using hS⟩
    obtain ⟨hp, l, b, hl, hb, hC'⟩ := hL C hC
    exact ⟨hp, l, b, hl, hb, hC'⟩
  · exact ⟨[], by simp, List.Pairwise.nil, by simpa [pairSum] using Elem.lo_zLo le_rfl⟩

end

end WP_N8b

end TSPConstant
