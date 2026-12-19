/-
Phase-2 library, task L2 (8 December 2026): soundness of the U2 check. A passed `certifyU2 P lay …`
gives the certificate inequality (9.3) at every state, for every layout `lay`, hence the eventual
bound `E L_n / √n ≤ gNum / 10^E + ε` (Theorem 9.11) and `β ≤ gNum / 10^E`.
Uses the general theorem `certOp_le_of_blockBound` (`BlockSound.lean`), the gather lemma
`gatherNext_spec` (`Gather.lean`) and `checkParU_spec` (`CheckSpec.lean`). Written from the task B5
prototype `lean_plan/proto/U2Sound.lean` (never elaborated); the proof of `certOp_le_of_certifyU2`
is split into `certOp_le_of_checkParU` (any stored table) and a three-line step that unfolds
`certifyU2`, so that it never names the sweep function: replacing `iterateU` by another sweep in
`certifyU2` (FROZEN.md, rule 3) needs no change of this file.
The eventual and L forms are the phase-1 `expectedTourLength_le_of_certifySpur` and
`upper_of_certifySpur` (`TSPConstant/Upper/Spur/TablesSound.lean:237-251`) with `certifyU2`.
-/
import TSPConstant2.Upper.BlockSound
import TSPConstant2.Upper.CheckSpec
import TSPConstant2.Upper.Gather
import TSPCheck2.Upper.Sweep

open MeasureTheory Set Real Filter

namespace TSPConstant2

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck2.Upper TSPConstant.WP_U5

/-- **Soundness of the check of a stored table**: for every layout `lay` and every stored table
`Vst`, a passed `checkParU` gives a table with the certificate inequality (9.3) at every state.
The table is the full table that `Vst` stands for,
`V (f, c) = rd32 Vst (lpos lay (digits (cIdx c)) (e f)) / 10^E`. -/
theorem certOp_le_of_checkParU (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (hok0 : setupSOk P = true) (lay : Layout) (Vst : ByteArray) (gNum tasks : ℕ)
    (h : checkParU (setupSInst P) lay Vst gNum tasks = true) :
    ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + (gNum : ℝ) / 10 ^ P.scaleExp := by
  have hchk := checkParU_spec (setupSInst P) lay Vst gNum tasks h
  refine certOp_le_of_blockBound Q P hP hok0
    (fun t c' => rd32 Vst (lpos lay (decodeList c' (setupInst P).rad).toArray t))
    (fun c => gatherNext (setupInst P) lay Vst (c % (setupInst P).NL)) (fun _ => 0) gNum ?_ ?_
  · intro c _ ab hab t ht
    simp only [Nat.zero_mul, Nat.zero_add]
    exact gatherNext_spec (setupInst P) lay Vst (c % (setupInst P).NL) hab ht
  · intro c hc f hf
    exact hchk c hc f hf

/-- **Soundness of the U2 check**: for every layout, a passed `certifyU2` gives a table with the
certificate inequality (9.3) at every state, the table being the full table that the stored table
of the U2 iteration stands for. -/
theorem certOp_le_of_certifyU2 (Q : SpurProblem) (P : UInst) (hP : Represents P Q) (lay : Layout)
    (sweeps tasks gNum : ℕ) (h : certifyU2 P lay sweeps tasks gNum = true) :
    ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + (gNum : ℝ) / 10 ^ P.scaleExp := by
  unfold certifyU2 at h
  split_ifs at h with hok0
  exact certOp_le_of_checkParU Q P hP hok0 lay _ gNum tasks h

/-- **Theorem 9.11 for a passed U2 check**, eventual form: `E L_n / √n ≤ g + ε` for all large `n`,
with `g = gNum / 10^E`. Uses `expectedTourLength_div_sqrt_le_of_cert` (Theorem 9.11, phase 1). -/
theorem expectedTourLength_le_of_certifyU2 (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (lay : Layout) (sweeps tasks gNum : ℕ) (h : certifyU2 P lay sweeps tasks gNum = true) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ (gNum : ℝ) / 10 ^ P.scaleExp + ε := by
  obtain ⟨V, hV⟩ := certOp_le_of_certifyU2 Q P hP lay sweeps tasks gNum h
  obtain ⟨S, -, -, -, hc⟩ := hP.cost_eq
  exact expectedTourLength_div_sqrt_le_of_cert Q (hc ▸ kappaBar_isEdgeBound S) V _ hV

/-- `β ≤ gNum / 10^E` for a passed U2 check. -/
theorem upper_of_certifyU2 (Q : SpurProblem) (P : UInst) (hP : Represents P Q) (lay : Layout)
    (sweeps tasks gNum : ℕ) (h : certifyU2 P lay sweeps tasks gNum = true) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ P.scaleExp :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_of_certifyU2 Q P hP lay sweeps tasks gNum h ε hε)

/-- The limit form: if `E L_n / √n` converges, its limit is at most `gNum / 10^E` for a passed
U2 check. -/
theorem limit_le_of_certifyU2 (Q : SpurProblem) (P : UInst) (hP : Represents P Q) (lay : Layout)
    (sweeps tasks gNum : ℕ) (h : certifyU2 P lay sweeps tasks gNum = true) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ)) atTop
      (nhds L)) : L ≤ (gNum : ℝ) / 10 ^ P.scaleExp :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto hL (expectedTourLength_le_of_certifyU2 Q P hP lay sweeps tasks gNum h ε hε)

end TSPConstant2
