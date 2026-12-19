/-
Phase-2 library, task L2 (8 December 2026): the check `checkParU` covers every state of the full
table. The four lemmas are the phase-1 lemmas `checkFS_spec`, `checkHiS_spec`, `checkLS_spec` and
`checkParS_spec` (`TSPConstant/Upper/Spur/TablesSound/Check.lean:208-258` of the phase-1 folder)
with the loops of `checkParU` (`TSPCheck2/Upper/Check.lean`, frozen) in place of those of
`checkParS`: the same induction over the number of states, configurations and low groups, and the
same choice of the task chunk by `exists_chunk`. The differences: the table value of a state is
read through the layout, `rd32 Vst (lpos lay dg f)`, and `stateSumS` reads the gathered block
`gatherNext S.I lay Vst (c % NL)` with the configuration data `{ prepCfg S.I c with L := 0 }`.
-/
import TSPConstant.Upper.CertSound
import TSPCheck2.Upper.Check

namespace TSPConstant2

open TSPConstant TSPCheck.Upper TSPCheck2.Upper TSPConstant.WP_U5

/-- The loop over the frontier states `f0, …, f0 + n - 1` of one configuration. -/
theorem checkFU_spec (S : SInst) (lay : Layout) (cf : Cfg) (rc : Array ℕ) (Vn Vst : ByteArray)
    (dg : Array ℕ) (G : ℕ) :
    ∀ n f0, checkFU S lay cf rc Vn Vst dg G f0 n = true → ∀ f, f0 ≤ f → f < f0 + n →
      stateSumS S cf rc Vn f ≤ S.I.P * (rd32 Vst (lpos lay dg f) + G)
  | 0, _, _, f, h1, h2 => by omega
  | n + 1, f0, h, f, h1, h2 => by
    rw [checkFU, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkFU_spec S lay cf rc Vn Vst dg G n (f0 + 1) h.2 f (by omega) (by omega)

/-- The loop over the configurations `hi NL + L`, `hi0 ≤ hi < hi0 + n`, of the low group `L`. -/
theorem checkHiU_spec (S : SInst) (lay : Layout) (Vn Vst : ByteArray) (G L : ℕ) :
    ∀ n hi0, checkHiU S lay Vn Vst G L hi0 n = true → ∀ hi, hi0 ≤ hi → hi < hi0 + n →
      checkCfgU S lay Vn Vst G (hi * S.I.NL + L) = true
  | 0, _, _, hi, h1, h2 => by omega
  | n + 1, hi0, h, hi, h1, h2 => by
    rw [checkHiU, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkHiU_spec S lay Vn Vst G L n (hi0 + 1) h.2 hi (by omega) (by omega)

/-- The loop over the low groups `L0, …, L0 + n - 1`; each low group is checked on its own
gathered block. -/
theorem checkLU_spec (S : SInst) (lay : Layout) (Vst : ByteArray) (G : ℕ) :
    ∀ n L0, checkLU S lay Vst G L0 n = true → ∀ L, L0 ≤ L → L < L0 + n →
      checkHiU S lay (gatherNext S.I lay Vst L) Vst G L 0 S.I.P = true
  | 0, _, _, L, h1, h2 => by omega
  | n + 1, L0, h, L, h1, h2 => by
    rw [checkLU, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkLU_spec S lay Vst G n (L0 + 1) h.2 L (by omega) (by omega)

/-- **The U2 check covers every state of the full table**: a passed `checkParU` gives the
inequality of the phase-1 check at every state `(c, f)`, `c < NL P`, `f < F`, with the table
value read through the layout and the next-state values read from the gathered block. -/
theorem checkParU_spec (S : SInst) (lay : Layout) (Vst : ByteArray) (G T : ℕ)
    (h : checkParU S lay Vst G T = true) :
    ∀ c < S.I.NL * S.I.P, ∀ f < S.I.F,
      stateSumS S { prepCfg S.I c with L := 0 } (rowsOfCfg S c)
          (gatherNext S.I lay Vst (c % S.I.NL)) f ≤
        S.I.P * (rd32 Vst (lpos lay (decodeList c S.I.rad).toArray f) + G) := by
  intro c hc f hf
  have hNL : 0 < S.I.NL := by
    rcases Nat.eq_zero_or_pos S.I.NL with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  unfold checkParU at h
  rw [List.all_eq_true] at h
  obtain ⟨t, ht, h1, h2⟩ := exists_chunk (T := max T 1) (by omega) (Nat.mod_lt c hNL)
  have hslice := h _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  simp only [Task.spawn] at hslice
  have hL := checkLU_spec S lay Vst G _ _ hslice (c % S.I.NL) h1 (by omega)
  have hhi := checkHiU_spec S lay _ Vst G (c % S.I.NL) S.I.P 0 hL (c / S.I.NL) (Nat.zero_le _) (by
    rw [Nat.zero_add, Nat.div_lt_iff_lt_mul hNL]; rw [Nat.mul_comm]; exact hc)
  rw [show c / S.I.NL * S.I.NL + c % S.I.NL = c from Nat.div_add_mod' c S.I.NL] at hhi
  unfold checkCfgU at hhi
  exact checkFU_spec S lay _ _ _ Vst _ G S.I.F 0 hhi f (Nat.zero_le _) (by omega)

end TSPConstant2
