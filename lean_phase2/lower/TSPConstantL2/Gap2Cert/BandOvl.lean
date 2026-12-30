/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandPiece
import TSPConstantL2.Gap2Cert.OvlHyp

/-!
# Band checker: the overlap adapter

`OvlHyp` (the hypothesis of the band soundness on the correction boxes) follows from
`Gap2.Ovl.corrBoxM_farCorr` (`OvlHyp.lean`), whose only named hypothesis is `TriAGHyp`
(three-disc areas). A change of the statement of `corrBoxM_farCorr` changes only this file.

`exists_gapData2_of_bands_tri` is `exists_gapData2_of_bands` with the overlap hypothesis
discharged: its named hypotheses are `TriAGHyp` and `MainRowsHyp` (item 7 of `RECORD_S2_main.md`).
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2.Band

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **The overlap adapter**: `OvlHyp` at every level from `TriAGHyp`. -/
theorem ovlHyp_of (hAG : MainCell.TriAGHyp α) (C : Cfg α) (kF cF tF : α) (hK : KapOk (val kF)) :
    OvlHyp C (ovlOf kF cF tF) (val kF) (val cF) (val tF) := by
  intro x1 x2 x3 x4 x5 x6 r3 s φ hv h1 h2 h3 h4 h5 h6 _ hr2
  exact Gap2.Ovl.corrBoxM_farCorr hAG hK (levelOf_valid kF cF tF) (ovlOf_omk kF cF tF)
    (Gap2.Ovl.sectorTable_ok C.msec) ⟨h1, h2, h3, h4, h5, h6⟩ hr2 hv

/-- **Checked pieces give a `GapData2`**, with the overlap hypothesis discharged: the named
hypotheses are `TriAGHyp` (three-disc areas) and `MainRowsHyp` at every level (item 7 of
`RECORD_S2_main.md`). -/
theorem exists_gapData2_of_bands_tri (hAG : MainCell.TriAGHyp α) (C : Cfg α) (kF cF : α)
    (ts : List α) (hK : KapOk (val kF))
    (HM : ∀ j < ts.length,
      MainRowsHyp (levelOf kF cF (levelT ts j)) (val kF) (val cF) (val (levelT ts j)))
    (Ps : List (Piece α)) (vs : Piece α → α)
    (hchk : ∀ P ∈ Ps, bandCheck C kF cF ts P (vs P) = true)
    (hsep : pairwiseB pieceSep Ps = true) :
    ∃ A : GapData2 (val kF) (val cF), (Ps.map fun P => val (vs P)).sum ≤ A.value :=
  exists_gapData2_of_bands C kF cF ts hK
    (fun j hj => ⟨HM j hj, fun _ => ovlHyp_of hAG C kF cF (levelT ts j) hK⟩) Ps vs hchk hsep

end Band

end Gap2

end

end TSPConstantL2
