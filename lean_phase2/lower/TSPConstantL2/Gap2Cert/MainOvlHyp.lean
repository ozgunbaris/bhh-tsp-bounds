/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBoxSem
import TSPConstantL2.Gap2Cert.OvlMainSound

/-!
# The main-cell hypotheses of the overlap checker, on geometric boxes

`OvlMainSound.lean` states `GeoRowsHyp` and `D23Hyp` for every checker box. The main-cell jets
are sound on boxes with `GeomBox` (finite ordered ends, `0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`); the rows of
`geomBox` also need positive widths (mean-value form about the centre) and `Good` (`r₂ > 0`,
`w₂, w₃ ≥ 0`) at every point of the box. This file proves both statements under these box
conditions:

* `geomBox_rows` (`GeoRowsHyp` for one box), from `TriAGHyp`;
* `memRanges_d23` (`D23Hyp` for one box);
* `good_of_ranges` (`MainBoxSem`) gives `Good` on the box from `r₃^lo > s^hi` and `w2Range`,
  `w3Range` with lower ends `≥ 0`, which `mainGate` certifies.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Geo geomJets baseJets Box centreBox hwOf w2Range w3Range
  memRanges d23sqRange)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Ovl (geomBox rows7)
open TSPConstantL2.Gap2.Ovl (trueRows piT)
open TSPConstantL2.Overlap (gR D1 patReg)
open BHHBounds (Pt euclidDist)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem inBox_mem {B : Box α} {r3 s φ : ℝ} (h : TSPConstantL2.Gap2.Ovl.InBox B r3 s φ) :
    ((r3, s, φ) : P3) ∈ cbox (boxLo B) (boxHi B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

/-! ## The pattern fractions -/

theorem piF_eq_area {κ c t : ℝ} {q : P3} (G : Good κ c t q) (i : Fin 4) :
    piF κ c t i q = area (cdisk ((0 : ℝ), (0 : ℝ)) (r2F q) ∩
      patReg (cdisk (cfg q).1 (w2F κ c t q)) (cdisk (cfg q).2 (w3F κ c t q))
        (TSPConstantL2.Gap2.Ovl.patOf i.val)) * (1 / d1F q) := by
  set D := cdisk ((0 : ℝ), (0 : ℝ)) (r2F q)
  set B2 := cdisk (cfg q).1 (w2F κ c t q)
  set B3 := cdisk (cfg q).2 (w3F κ c t q)
  have hD : volume D ≠ ⊤ := volume_cdisk_ne_top _ _
  have m2 : MeasurableSet B2 := measurableSet_cdisk' _ _
  have m3 : MeasurableSet B3 := measurableSet_cdisk' _ _
  have e0 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).1 = r2F q := by
    rw [euclidDist_comm']; exact nrm_cfg1 G.r2
  have e1 : euclidDist ((0 : ℝ), (0 : ℝ)) (cfg q).2 = crd q 0 := by
    rw [euclidDist_comm']; exact nrm_cfg2 G.r3
  have aq2 : area (D ∩ B2) = q2F κ c t q := by rw [area_cdisk_inter, e0]; rfl
  have aq3 : area (D ∩ B3) = q3F κ c t q := by rw [area_cdisk_inter, e1]; rfl
  have aq23 : area (D ∩ B2 ∩ B3) = q23F κ c t q := by rw [← tri_xq]; rfl
  have ad : area D = d1F q := by rw [area_D _ G.r2.le]; rfl
  have hd : 0 < d1F q := by unfold d1F; have := G.r2; positivity
  fin_cases i
  · have s0 : D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 0) = (D \ B2) \ B3 := by
      ext x; simp [patReg, TSPConstantL2.Gap2.Ovl.patOf]; tauto
    show _ = area (D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 0)) * _
    rw [s0]
    have k1 := area_sdiff_eq (s := D \ B2) (ne_top_of_le_ne_top hD (measure_mono sdiff_subset)) m3
    have k2 := area_sdiff_eq (s := D) hD m2
    have k3 := area_sdiff_eq (s := D ∩ B3) (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m2
    have s1 : (D \ B2) ∩ B3 = (D ∩ B3) \ B2 := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    have s2 : D ∩ B3 ∩ B2 = D ∩ B2 ∩ B3 := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [s1, k3, s2] at k1
    rw [k1, k2, aq2, aq3, aq23, ad]
    show 1 - _ = _
    field_simp
    ring
  · have s0 : D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 1) = (D ∩ B2) \ B3 := by
      ext x; simp [patReg, TSPConstantL2.Gap2.Ovl.patOf]; tauto
    show _ = area (D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 1)) * _
    rw [s0, area_sdiff_eq (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m3, aq2, aq23]
    rfl
  · have s0 : D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 2) = (D ∩ B3) \ B2 := by
      ext x; simp [patReg, TSPConstantL2.Gap2.Ovl.patOf]; tauto
    have s2 : D ∩ B3 ∩ B2 = D ∩ B2 ∩ B3 := by
      ext x; simp only [mem_inter_iff]; tauto
    show _ = area (D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 2)) * _
    rw [s0, area_sdiff_eq (ne_top_of_le_ne_top hD (measure_mono inter_subset_left)) m2, s2, aq3,
      aq23]
    rfl
  · have s0 : D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 3) = D ∩ B2 ∩ B3 := by
      ext x; simp [patReg, TSPConstantL2.Gap2.Ovl.patOf]; tauto
    show _ = area (D ∩ patReg B2 B3 (TSPConstantL2.Gap2.Ovl.patOf 3)) * _
    rw [s0, aq23]
    rfl

/-- `π_i` of `geomFromBase` is the pattern fraction `piT` of the overlap checker. -/
theorem piF_eq_piT {κ c t : ℝ} {q : P3} (G : Good κ c t q) (i : Fin 4) :
    piF κ c t i q = piT (nrm (cfg q).1) (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) (TSPConstantL2.Gap2.Ovl.patOf i.val) := by
  rw [piF_eq_area G i]
  unfold piT
  rw [gdisk2_eq G, gdisk3_eq G, nrm_cfg1 G.r2]
  have e := area_odisk_inter (r2F q) (patReg (cdisk (cfg q).1 (w2F κ c t q))
    (cdisk (cfg q).2 (w3F κ c t q)) (TSPConstantL2.Gap2.Ovl.patOf i.val))
  have ed : d1F q = Real.pi * r2F q ^ 2 := by unfold d1F; ring
  rw [← e, ed, mul_comm, one_div]
  rfl

theorem piF_eq_piT' {κ c t : ℝ} {q : P3} (G : Good κ c t q) (i : Fin 4) (n : ℕ) (hn : i.val = n) :
    piF κ c t i q = piT (nrm (cfg q).1) (gdisk κ c t (nrm (cfg q).2) (cfg q).1)
      (gdisk κ c t (nrm (cfg q).2) (cfg q).2) (TSPConstantL2.Gap2.Ovl.patOf n) := by
  subst hn; exact piF_eq_piT G i

/-! ## `GeoRowsHyp` and `D23Hyp` on one box -/

/-- **`GeoRowsHyp` on a box** with `GeomBox`, positive widths and `Good` at every point. -/
theorem geomBox_rows (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (hlt : ∀ i, boxLo B i < boxHi B i)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) {r3 s φ : ℝ} (hin : TSPConstantL2.Gap2.Ovl.InBox B r3 s φ) :
    ∀ k < 7, Encl ((rows7 (geomBox L B)).getD k (Ival.point zeroDn))
      ((trueRows κ c t r3 s φ).getD k 0) := by
  have hq := inBox_mem hin
  have G := hG _ hq
  have S := geomCentre_sem1 hAG hL hκ hκ1 hB hlt hG 1 ⟨zeroUp, zeroUp, zeroUp⟩
  have e : geomBox L B = geomJets L B 1
      (some (geomJets L (centreBox B) 0 none ⟨zeroUp, zeroUp, zeroUp⟩).centre) (hwOf B) := rfl
  rw [e]
  generalize geomJets L B 1 (some (geomJets L (centreBox B) 0 none ⟨zeroUp, zeroUp, zeroUp⟩).centre)
    (hwOf B) = X at S ⊢
  intro k hk
  interval_cases k
  ·
    show Encl X.a2.v (areaA κ c t (cfg (r3, s, φ)).1 (cfg (r3, s, φ)).2)
    rw [areaA_eq_a2F G]; exact S.a2.1 _ hq
  ·
    show Encl X.a3.v (areaB κ c t (cfg (r3, s, φ)).1 (cfg (r3, s, φ)).2)
    rw [areaB_eq_a3F G]; exact S.a3.1 _ hq
  ·
    show Encl X.U.v (areaU κ c t (cfg (r3, s, φ)).1 (cfg (r3, s, φ)).2)
    rw [areaU_eq_UF G]; exact S.U.1 _ hq
  ·
    show Encl X.pi00.v (piT (nrm (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).2) (TSPConstantL2.Gap2.Ovl.patOf 0))
    rw [← piF_eq_piT' G 0 0 rfl]; exact (S.pi 0).1 _ hq
  ·
    show Encl X.pi10.v (piT (nrm (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).2) (TSPConstantL2.Gap2.Ovl.patOf 1))
    rw [← piF_eq_piT' G 1 1 rfl]; exact (S.pi 1).1 _ hq
  ·
    show Encl X.pi01.v (piT (nrm (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).2) (TSPConstantL2.Gap2.Ovl.patOf 2))
    rw [← piF_eq_piT' G 2 2 rfl]; exact (S.pi 2).1 _ hq
  ·
    show Encl X.pi11.v (piT (nrm (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).1)
      (gdisk κ c t (nrm (cfg (r3, s, φ)).2) (cfg (r3, s, φ)).2) (TSPConstantL2.Gap2.Ovl.patOf 3))
    rw [← piF_eq_piT' G 3 3 rfl]; exact (S.pi 3).1 _ hq

/-- `GeoRowsHyp` for the boxes with `GeomBox`, positive widths and `Good` at every point. -/
theorem geoRows_of (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∀ (B : Box α), GeomBox B → (∀ i, boxLo B i < boxHi B i) →
      (∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) → ∀ r3 s φ : ℝ, TSPConstantL2.Gap2.Ovl.InBox B r3 s φ →
      ∀ k < 7, Encl ((rows7 (geomBox L B)).getD k (Ival.point zeroDn))
        ((trueRows κ c t r3 s φ).getD k 0) :=
  fun _ hB hlt hG _ _ _ hin => geomBox_rows hAG hL hκ hκ1 hB hlt hG hin

/-- **`D23Hyp` on a box** with `GeomBox`. -/
theorem memRanges_d23 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) {r3 s φ : ℝ} (hin : TSPConstantL2.Gap2.Ovl.InBox B r3 s φ) :
    Encl (memRanges L B 2) (euclidDist (pt3 r3) (pt2 r3 s φ) - gR κ c t r3 (r3 - s)) ∧
      Encl (memRanges L B 3) (euclidDist (pt2 r3 s φ) (pt3 r3) - gR κ c t r3 r3) := by
  have hq := inBox_mem hin
  have hd : Encl (d23sqRange B).sqrt (d23F (r3, s, φ)) :=
    (d23sqRangeP_sound hB (sc2_lo _ _) (sc2_hi _ _) hq).sqrt
  have h2 : Encl (w2Range L B) (w2F κ c t (r3, s, φ)) := (w2J_sem2 hL hκ hκ1 B).1 _ hq
  have h3 : Encl (w3Range L B) (w3F κ c t (r3, s, φ)) := (w3J_sem2 hL hκ hκ1 B).1 _ hq
  have e1 : euclidDist (pt2 r3 s φ) (pt3 r3) = d23F (r3, s, φ) := dist_cfg (r3, s, φ)
  have e2 : euclidDist (pt3 r3) (pt2 r3 s φ) = d23F (r3, s, φ) := by
    rw [euclidDist_comm']; exact e1
  have m2 : memRanges L B 2 = (d23sqRange B).sqrt.sub (w2Range L B) := rfl
  have m3 : memRanges L B 3 = (d23sqRange B).sqrt.sub (w3Range L B) := rfl
  have g2 : gR κ c t r3 (r3 - s) = w2F κ c t (r3, s, φ) := by unfold gR w2F; rfl
  have g3 : gR κ c t r3 r3 = w3F κ c t (r3, s, φ) := by unfold gR w3F; rfl
  rw [m2, m3, g2, g3, e1, e2]
  exact ⟨hd.sub h2, hd.sub h3⟩

end MainCell

end

end Gap2

end TSPConstantL2
