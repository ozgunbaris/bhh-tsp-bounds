/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainOvlHyp

/-!
# The main-cell hypotheses of `corrBoxM`, proved

`OvlMainSound.lean` states `GeoRowsHyp` and `D23Hyp` for the boxes that pass `mainGate`. Such a
box is a `GeomBox` (`GateFacts.geomBox`), `Good` holds at each of its points (`GateFacts.good`,
from `good_of_ranges`), and each of its `n³` sub-boxes is a `GeomBox` of positive widths inside
it (`GateFacts.sub`). The main-cell theorems `geomBox_rows` and `memRanges_d23`
(`MainOvlHyp.lean`) then give both hypotheses (`geoRowsHyp_of`, `d23Hyp_of`), and
`corrBoxM_farCorr` states `FarCorr` for a value of `corrBoxM` with `TriAGHyp` (three-disc areas)
as its only named hypothesis.

This module imports the main-cell chain (`MainOvlHyp`), which imports `OvlMainSound`; it is
therefore not imported by `OvlAll.lean`.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (gR)
open BHHBounds (Pt euclidDist)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

section Gate

variable {L : LevelC α} {B : TSPCheckL2.Gap2.MainCell.Box α} {n : ℕ}

/-- The ends of a box that passes `mainGate` are finite and increase strictly. -/
theorem GateFacts.ends (G : GateFacts L B n) :
    MainCell.BoxOK B ∧ ∀ i, MainCell.boxLo B i < MainCell.boxHi B i := by
  obtain ⟨a1, -, a3, a4, a5⟩ := edge_sub G.e1 G.hn
  obtain ⟨b1, -, b3, b4, b5⟩ := edge_sub G.e2 G.hn
  obtain ⟨c1, -, c3, c4, c5⟩ := edge_sub G.e3 G.hn
  obtain ⟨f0, f1⟩ := edgesOK_fin G.hn G.e1
  obtain ⟨f2, f3⟩ := edgesOK_fin G.hn G.e2
  obtain ⟨f4, f5⟩ := edgesOK_fin G.hn G.e3
  have hlt : ∀ i, MainCell.boxLo B i < MainCell.boxHi B i := by
    intro i
    fin_cases i
    · exact lt_of_le_of_lt a3 (lt_of_lt_of_le a4 a5)
    · exact lt_of_le_of_lt b3 (lt_of_lt_of_le b4 b5)
    · exact lt_of_le_of_lt c3 (lt_of_lt_of_le c4 c5)
  exact ⟨⟨f0, f1, f2, f3, f4, f5, fun i => (hlt i).le⟩, hlt⟩

/-- A box that passes `mainGate` is a `GeomBox` (`0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`). -/
theorem GateFacts.geomBox (G : GateFacts L B n) : MainCell.GeomBox B :=
  ⟨G.ends.1, G.s0, G.sr.le, G.p0, G.ppi⟩

/-- `Good` (`r₃ ≥ 0`, `r₂ > 0`, `w₂ ≥ 0`, `w₃ ≥ 0`) at every point of a box that passes
`mainGate`. -/
theorem GateFacts.good {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (G : GateFacts L B n) :
    ∀ q ∈ MainCell.cbox (MainCell.boxLo B) (MainCell.boxHi B), MainCell.Good κ c t q :=
  MainCell.good_of_ranges hL hκ hκ1 G.geomBox G.sr G.w2ok G.w2pos.le G.w3ok G.w3pos.le

/-- A sub-box of a box that passes `mainGate` is a `GeomBox` of positive widths inside it. -/
theorem GateFacts.sub (G : GateFacts L B n) {i1 i2 i3 : ℕ} (h1 : i1 < n) (h2 : i2 < n)
    (h3 : i3 < n) :
    MainCell.GeomBox (subBox B n i1 i2 i3) ∧
      (∀ i, MainCell.boxLo (subBox B n i1 i2 i3) i < MainCell.boxHi (subBox B n i1 i2 i3) i) ∧
      MainCell.SubBox (MainCell.boxLo B) (MainCell.boxHi B) (MainCell.boxLo (subBox B n i1 i2 i3))
        (MainCell.boxHi (subBox B n i1 i2 i3)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := edge_sub G.e1 h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := edge_sub G.e2 h2
  obtain ⟨c1, c2, c3, c4, c5⟩ := edge_sub G.e3 h3
  have hlt : ∀ i, MainCell.boxLo (subBox B n i1 i2 i3) i <
      MainCell.boxHi (subBox B n i1 i2 i3) i := by
    intro i
    fin_cases i
    · exact a4
    · exact b4
    · exact c4
  refine ⟨⟨⟨a1, a2, b1, b2, c1, c2, fun i => (hlt i).le⟩, G.s0.trans b3,
    (b5.trans G.sr.le).trans a3, G.p0.trans c3, c5.trans G.ppi⟩, hlt, ?_⟩
  intro i
  fin_cases i
  · exact ⟨a3, a5⟩
  · exact ⟨b3, b5⟩
  · exact ⟨c3, c5⟩

end Gate

/-- **`GeoRowsHyp` holds** under `TriAGHyp` (three-disc areas), for `0 < κ ≤ 1`. -/
theorem geoRowsHyp_of (hAG : MainCell.TriAGHyp α) {L : LevelC α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) : GeoRowsHyp L κ c t := by
  intro B n hg i1 i2 i3 h1 h2 h3 r3 s φ hin
  have G := mainGate_facts hg
  obtain ⟨hGB, hlt, hsub⟩ := G.sub h1 h2 h3
  exact MainCell.geomBox_rows hAG hL hκ hκ1 hGB hlt
    (fun q hq => G.good hL hκ hκ1 q (MainCell.cbox_mono hsub hq)) hin

/-- **`D23Hyp` holds** for `0 < κ ≤ 1`. -/
theorem d23Hyp_of {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) : D23Hyp L κ c t := by
  intro B n hg r3 s φ hin
  exact MainCell.memRanges_d23 hL hκ hκ1 (mainGate_facts hg).geomBox hin

/-- **Proposition O8 for one box without Python input**: under `TriAGHyp` (the named hypothesis
of the three-disc areas), a value of `corrBoxM` with its flag set gives `FarCorr` at every
configuration `(r₃, s, φ)` of the box `[r₃^lo, r₃^hi] × [s^lo, s^hi] × [φ^lo, φ^hi]` with
`r₃ - s > 0`. -/
theorem corrBoxM_farCorr (hAG : MainCell.TriAGHyp α) {Lv : OvlLevel α} {κ c t : ℝ}
    (hK : KapOk κ) (hL : LevelValid Lv.L κ c t) (homk : Encl Lv.omk (1 - κ)) {ang : Array α}
    {CS : Array (Ival α × Ival α)} (hT : TableOK ang CS) {r3lo r3hi slo shi phlo phhi : α}
    {ugrid : Array α} {nth nsub nsplit : ℕ} {r3 s φ : ℝ}
    (hB : InBox (⟨r3lo, r3hi, slo, shi, phlo, phhi⟩ : TSPCheckL2.Gap2.MainCell.Box α) r3 s φ)
    (hr2 : 0 < r3 - s)
    (hv : (corrBoxM Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS).val.2 = true) :
    FarCorr κ c t (pt2 r3 s φ) (pt3 r3)
      (vl (corrBoxM Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS).val.1) :=
  corrBoxM_farCorr_hyp (geoRowsHyp_of hAG hL hK.pos hK.lt1.le) (d23Hyp_of hL hK.pos hK.lt1.le)
    hK hL homk hT hB hr2 hv

end Gap2.Ovl

end

end TSPConstantL2
