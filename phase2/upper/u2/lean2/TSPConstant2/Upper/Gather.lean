/-
Split into the lean2 library in task S0 (8 December 2026) from `lean_plan/proto/Gather.lean`;
only the import lines changed. Task F1 (9 December 2026) replaced the names `if_pos` and
`if_neg`, deprecated in Lean 4.36, by `ite_eq_left` and `ite_eq_right` (same statements).
The namespace stays `TSPCheck2.Upper`, as in the prototype
(the prototype soundness files `BlockSound.lean`, `U2Sound.lean` and `Axioms.lean` name it).
The gathered block of the U2 check holds the next-state values (task B5). Core Lean only.
-/
import TSPConstant2.Upper.Bytes
import TSPCheck2.Upper.Check

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-- `gatherT` writes the entries `ab F + t`, `t0 ≤ t < t0 + n`, and keeps every other entry. -/
theorem gatherT_spec (lay : Layout) (Vst : ByteArray) (F ab : Nat) (dg : Array Nat) :
    ∀ (n t0 : Nat) (buf : ByteArray), 4 * (ab * F + t0 + n) ≤ buf.size →
      (gatherT lay Vst F ab dg t0 n buf).size = buf.size ∧
      ∀ j, rd32 (gatherT lay Vst F ab dg t0 n buf) j =
        if ab * F + t0 ≤ j ∧ j < ab * F + t0 + n then rd32 Vst (lpos lay dg (j - ab * F))
        else rd32 buf j
  | 0, t0, buf, _ => by
    refine ⟨rfl, fun j => ?_⟩
    simp only [gatherT]
    rw [ite_eq_right (by omega)]
  | n + 1, t0, buf, hs => by
    have hs' : 4 * (ab * F + (t0 + 1) + n) ≤ (wr32 buf (ab * F + t0) (rd32 Vst (lpos lay dg t0))).size := by
      rw [size_wr32]; omega
    obtain ⟨h1, h2⟩ := gatherT_spec lay Vst F ab dg n (t0 + 1) _ hs'
    simp only [gatherT]
    refine ⟨by rw [h1, size_wr32], fun j => ?_⟩
    rw [h2 j]
    by_cases hj : ab * F + (t0 + 1) ≤ j ∧ j < ab * F + (t0 + 1) + n
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj]
      by_cases hj0 : j = ab * F + t0
      · subst hj0
        rw [rd32_wr32_self (by omega) (rd32_lt _ _), ite_eq_left (by omega)]
        congr 2; omega
      · rw [rd32_wr32_ne (Ne.symm hj0), ite_eq_right (by omega)]

/-- `gatherAB` writes the blocks of the class pairs `ab0 ≤ ab < ab0 + n` and keeps every other
entry. -/
theorem gatherAB_spec (lay : Layout) (Vst : ByteArray) (rad : List Nat) (L P F : Nat) :
    ∀ (n ab0 : Nat) (buf : ByteArray), 4 * ((ab0 + n) * F) ≤ buf.size →
      (gatherAB lay Vst rad L P F ab0 n buf).size = buf.size ∧
      (∀ ab t, ab0 ≤ ab → ab < ab0 + n → t < F →
        rd32 (gatherAB lay Vst rad L P F ab0 n buf) (ab * F + t) =
          rd32 Vst (lpos lay (decodeList (L * P + ab) rad).toArray t)) ∧
      (∀ j, (j < ab0 * F ∨ (ab0 + n) * F ≤ j) →
        rd32 (gatherAB lay Vst rad L P F ab0 n buf) j = rd32 buf j)
  | 0, ab0, buf, _ => by
    refine ⟨rfl, fun ab t h1 h2 _ => by omega, fun j _ => rfl⟩
  | n + 1, ab0, buf, hs => by
    have hT := gatherT_spec lay Vst F ab0 (decodeList (L * P + ab0) rad).toArray F 0 buf
      (by
        have : (ab0 + 1) * F ≤ (ab0 + (n + 1)) * F := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega)
    obtain ⟨hT1, hT2⟩ := hT
    have hs' : 4 * ((ab0 + 1 + n) * F) ≤
        (gatherT lay Vst F ab0 (decodeList (L * P + ab0) rad).toArray 0 F buf).size := by
      rw [hT1, show ab0 + 1 + n = ab0 + (n + 1) by omega]; exact hs
    obtain ⟨h1, h2, h3⟩ := gatherAB_spec lay Vst rad L P F n (ab0 + 1) _ hs'
    simp only [gatherAB]
    refine ⟨by rw [h1, hT1], fun ab t ha1 ha2 ht => ?_, fun j hj => ?_⟩
    · by_cases hab : ab = ab0
      · subst hab
        rw [h3 _ (Or.inl (by rw [Nat.add_mul]; omega)), hT2]
        rw [ite_eq_left (by omega)]
        congr 2; omega
      · exact h2 ab t (by omega) (by omega) ht
    · rw [h3 j (by
          rcases hj with hj | hj
          · left; rw [Nat.add_mul]; omega
          · right; rw [show ab0 + 1 + n = ab0 + (n + 1) by omega]; exact hj), hT2]
      rw [ite_eq_right (by
        rcases hj with hj | hj
        · omega
        · have : (ab0 + 1) * F ≤ (ab0 + (n + 1)) * F := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul] at this; omega)]

/-- **The gathered block**: entry `ab F + t` of `gatherNext I lay Vst L` is the value of the next
state `t` at the configuration `L P + ab` of the full table. -/
theorem gatherNext_spec (I : Inst) (lay : Layout) (Vst : ByteArray) (L : Nat) {ab t : Nat}
    (hab : ab < I.P) (ht : t < I.F) :
    rd32 (gatherNext I lay Vst L) (ab * I.F + t) =
      rd32 Vst (lpos lay (decodeList (L * I.P + ab) I.rad).toArray t) := by
  unfold gatherNext
  have hs : 4 * ((0 + I.P) * I.F) ≤ (zeroBytes (4 * (I.P * I.F))).size := by
    rw [size_zeroBytes, Nat.zero_add]; exact Nat.le_refl _
  exact (gatherAB_spec lay Vst I.rad L I.P I.F I.P 0 _ hs).2.1 ab t (Nat.zero_le _) (by omega) ht

end TSPCheck2.Upper
