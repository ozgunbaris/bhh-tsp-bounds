/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandAligned

/-!
# Band checker, soundness part 4: pieces and `GapData2`

`pieceVal_sound`: a checked piece (box rows, `pieceValR_sound` of `BandSound.lean`, or aligned
columns, `pieceValA_sound` of `BandAligned.lean`) gives disjoint cells in its `r₃` range with
`L ≤ cellVal`; **`exists_gapData2_of_bands`**: checked pieces give a `GapData2` whose value is at
least the sum of the checked bounds.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2.Band

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **One piece**: its cells (box rows or aligned columns) are disjoint, lie in its `r₃` range and
have `L ≤ cellVal`, and the value of the piece is at most the weight times their positive sum. -/
theorem pieceVal_sound {C : Cfg α} {kF cF : α} {ts : List α} {P : Piece α}
    (hK : KapOk (val kF)) (H : LevelHyps C kF cF (levelT ts P.j))
    (h : (pieceVal C kF cF ts P).2 = true) :
    ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (tOf ts P.j) (bandSet P) es ∧
        val (pieceVal C kF cF ts P).1 ≤ wOf (tOf ts) P.j * posSum es := by
  rcases hA : P.al with _ | A
  · have e : pieceVal C kF cF ts P = pieceValR C kF cF ts P := by simp [pieceVal, hA]
    rw [e] at h ⊢
    exact pieceValR_sound hK H h
  · have e : pieceVal C kF cF ts P = pieceValA C kF cF ts P A := by simp [pieceVal, hA]
    rw [e] at h ⊢
    exact pieceValA_sound hK H h

theorem levels_of_pieceVal {C : Cfg α} {kF cF : α} {ts : List α} {P : Piece α}
    (h : (pieceVal C kF cF ts P).2 = true) : levelsOK ts = true ∧ P.j < ts.length := by
  rcases hA : P.al with _ | A
  · have e : pieceVal C kF cF ts P = pieceValR C kF cF ts P := by simp [pieceVal, hA]
    rw [e] at h
    simp only [pieceValR, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩
  · have e : pieceVal C kF cF ts P = pieceValA C kF cF ts P A := by simp [pieceVal, hA]
    rw [e] at h
    simp only [pieceValA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-- **Checked pieces give a `GapData2`** (Theorem 3.10 with Theorem O9 for box and aligned cells): under the
named hypotheses of every level, pieces that pass `bandCheck` and whose `r₃` ranges are separated
within each level give a `GapData2` whose value is at least the sum of their bounds. -/
theorem exists_gapData2_of_bands (C : Cfg α) (kF cF : α) (ts : List α) (hK : KapOk (val kF))
    (H : ∀ j < ts.length, LevelHyps C kF cF (levelT ts j)) (Ps : List (Piece α))
    (vs : Piece α → α) (hchk : ∀ P ∈ Ps, bandCheck C kF cF ts P (vs P) = true)
    (hsep : pairwiseB pieceSep Ps = true) :
    ∃ A : GapData2 (val kF) (val cF), (Ps.map fun P => val (vs P)).sum ≤ A.value := by
  have hP : ∀ P ∈ Ps, (pieceVal C kF cF ts P).2 = true ∧
      val (vs P) ≤ val (pieceVal C kF cF ts P).1 := by
    intro P hP
    have h := hchk P hP
    simp only [bandCheck, Bool.and_eq_true] at h
    exact ⟨h.1, (leFin_sound h.2).2.2⟩
  have hlev : ∀ P ∈ Ps, levelsOK ts = true ∧ P.j < ts.length :=
    fun P hP' => levels_of_pieceVal (hP P hP').1
  have hex : ∀ P ∈ Ps, ∃ es : List (Set MainCell.P3 × ℝ),
      PieceOK (val kF) (val cF) (tOf ts P.j) (bandSet P) es ∧
        val (pieceVal C kF cF ts P).1 ≤ wOf (tOf ts) P.j * posSum es :=
    fun P hP' => pieceVal_sound hK (H P.j (hlev P hP').2) (hP P hP').1
  choose! g hg using hex
  rcases Ps with _ | ⟨P0, Ps'⟩
  · exact ⟨GapData2.empty _ _, by simp [GapData2.value_empty]⟩
  have hL0 := (hlev P0 List.mem_cons_self).1
  obtain ⟨A, hA⟩ := exists_gapData2_of_pieces (κ := val kF) (c := val cF) ts.length (tOf ts)
    (levels_pos hL0) (levels_mono hL0) (P0 :: Ps') Piece.j bandSet g
    (fun P hP' => (hlev P hP').2) (fun P hP' => (hg P hP').1) (by
      refine (pairwiseB_sound hsep).imp fun {P P'} h hj => ?_
      refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      rintro q ⟨a1, a2⟩ ⟨b1, b2⟩
      simp only [pieceSep, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with (h | h) | h
      · exact h hj
      · linarith [(leFin_sound h).2.2]
      · linarith [(leFin_sound h).2.2])
  refine ⟨A, le_trans ?_ hA⟩
  exact List.sum_le_sum fun P hP' => ((hP P hP').2).trans (hg P hP').2

end Band

end Gap2

end

end TSPConstantL2
