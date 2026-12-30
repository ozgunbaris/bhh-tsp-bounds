/-
Lookahead package (task B1, 16 December 2026): the loop lemmas of the check `checkParY`
(`TSPCheck3/Upper/CheckY.lean`). The gathered block holds the next-state values (`gatherNextY_spec`);
the two minima of `minPair` are candidates of choices of the state (`minPair_spec`); the state sum is
the sum of the terms of the outcomes (`stateSumY_eq`); a passed `checkParY` gives the inequality at
every state of the full table (`checkParY_spec`). The proofs follow lean2's `Gather.lean` and
`CheckSpec.lean` and phase-1 `minCand_spec`, `sumAB_eq` (`TSPConstant/Upper/CertSound.lean`).
-/
import TSPConstant.Upper.CertSound
import TSPCheck3.Upper.CheckY

namespace TSPConstant3

open TSPConstant TSPCheck.Upper TSPCheck2.Upper TSPCheck3.Upper TSPConstant.WP_U5

/-! ## Arrays -/

theorem getD_push_nat (a : Array ℕ) (x j : ℕ) :
    (a.push x).getD j 0 = if j < a.size then a.getD j 0 else if j = a.size then x else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h1 : j < a.size
  · rw [if_pos h1, if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : j = a.size
    · subst h2; simp
    · rw [if_neg h2, if_neg h2]
      simp only [Array.getElem?_eq_none (by omega : a.size ≤ j), Option.getD_none]

/-! ## The gathered block -/

theorem getD_push2_nat (a : Array ℕ) (x y j : ℕ) :
    ((a.push x).push y).getD j 0 =
      if j < a.size then a.getD j 0 else if j = a.size then x else if j = a.size + 1 then y else 0 := by
  rw [getD_push_nat, getD_push_nat, Array.size_push]
  split_ifs <;> first | rfl | omega

theorem gatherTY_spec (ly : LayoutY) (Vst : ByteArray) (dg : Array ℕ) :
    ∀ (n t0 : ℕ) (acc : Array ℕ),
      (gatherTY ly Vst dg t0 n acc).size = acc.size + 2 * n ∧
      ∀ j, (gatherTY ly Vst dg t0 n acc).getD j 0 =
        if j < acc.size then acc.getD j 0
        else if j < acc.size + 2 * n then
          rd32 Vst (lposY ly dg (t0 + (j - acc.size) / 2) ((j - acc.size) % 2))
        else 0
  | 0, t0, acc => by
    refine ⟨by simp [gatherTY], fun j => ?_⟩
    simp only [gatherTY, Nat.mul_zero, Nat.add_zero]
    split_ifs with h
    · rfl
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : acc.size ≤ j),
        Option.getD_none]
  | n + 1, t0, acc => by
    set acc' := (acc.push (rd32 Vst (lposY ly dg t0 0))).push (rd32 Vst (lposY ly dg t0 1))
    have hs : acc'.size = acc.size + 2 := by simp [acc']
    obtain ⟨h1, h2⟩ := gatherTY_spec ly Vst dg n (t0 + 1) acc'
    rw [show gatherTY ly Vst dg t0 (n + 1) acc = gatherTY ly Vst dg (t0 + 1) n acc' from rfl]
    refine ⟨by rw [h1, hs]; ring, fun j => ?_⟩
    rw [h2 j, hs]
    simp only [acc', getD_push2_nat]
    by_cases hj0 : j < acc.size
    · simp only [hj0, if_true, show j < acc.size + 2 by omega]
    · by_cases hj1 : j = acc.size
      · subst hj1; simp
      · by_cases hj2 : j = acc.size + 1
        · subst hj2
          simp only [show acc.size + 1 < acc.size + 2 by omega, if_true, hj0, hj1, if_false,
            show ¬ (acc.size + 1 < acc.size) by omega, show acc.size + 1 < acc.size + 2 * (n + 1) by omega]
          simp
        · have h3 : ¬ j < acc.size + 2 := by omega
          simp only [h3, if_false, hj0]
          by_cases hj4 : j < acc.size + 2 + 2 * n
          · rw [if_pos hj4, if_pos (by omega),
              show t0 + 1 + (j - (acc.size + 2)) / 2 = t0 + (j - acc.size) / 2 by omega,
              show (j - (acc.size + 2)) % 2 = (j - acc.size) % 2 by omega]
          · rw [if_neg hj4, if_neg (by omega)]

theorem gatherABY_spec (ly : LayoutY) (Vst : ByteArray) (rad : List ℕ) (L P F : ℕ) :
    ∀ (n ab0 : ℕ) (acc : Array ℕ),
      (gatherABY ly Vst rad L P F ab0 n acc).size = acc.size + 2 * F * n ∧
      (∀ j, j < acc.size → (gatherABY ly Vst rad L P F ab0 n acc).getD j 0 = acc.getD j 0) ∧
      ∀ ab t l2, ab0 ≤ ab → ab < ab0 + n → t < F → l2 < 2 →
        (gatherABY ly Vst rad L P F ab0 n acc).getD
            (acc.size + 2 * (F * (ab - ab0) + t) + l2) 0 =
          rd32 Vst (lposY ly (decodeList (L * P + ab) rad).toArray t l2)
  | 0, ab0, acc => by
    refine ⟨by simp [gatherABY], fun j _ => rfl, fun ab t l2 h1 h2 _ _ => by omega⟩
  | n + 1, ab0, acc => by
    obtain ⟨hT1, hT2⟩ := gatherTY_spec ly Vst (decodeList (L * P + ab0) rad).toArray F 0 acc
    obtain ⟨h1, h2, h3⟩ := gatherABY_spec ly Vst rad L P F n (ab0 + 1)
      (gatherTY ly Vst (decodeList (L * P + ab0) rad).toArray 0 F acc)
    simp only [gatherABY]
    refine ⟨by rw [h1, hT1]; ring, fun j hj => ?_, fun ab t l2 ha1 ha2 ht hl => ?_⟩
    · rw [h2 j (by rw [hT1]; omega), hT2 j, if_pos hj]
    · by_cases hab : ab = ab0
      · subst hab
        rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, h2 _ (by rw [hT1]; omega), hT2,
          if_neg (by omega), if_pos (by omega),
          show (acc.size + 2 * t + l2 - acc.size) / 2 = t by omega,
          show (acc.size + 2 * t + l2 - acc.size) % 2 = l2 by omega, Nat.zero_add]
      · have := h3 ab t l2 (by omega) (by omega) ht hl
        rw [hT1] at this
        rw [← this]
        congr 1
        have : F * (ab - ab0) = F * (ab - (ab0 + 1)) + F := by
          rw [show ab - ab0 = ab - (ab0 + 1) + 1 by omega, Nat.mul_succ]
        omega

/-- **The gathered block**: entry `2 (ab F + t) + l2` of `gatherNextY I ly Vst L` is the value of the
state `(t, L P + ab, l2)` of the full table. -/
theorem gatherNextY_spec (I : Inst) (ly : LayoutY) (Vst : ByteArray) (L : ℕ) {ab t l2 : ℕ}
    (hab : ab < I.P) (ht : t < I.F) (hl : l2 < 2) :
    (gatherNextY I ly Vst L).getD (2 * (ab * I.F + t) + l2) 0 =
      rd32 Vst (lposY ly (decodeList (L * I.P + ab) I.rad).toArray t l2) := by
  unfold gatherNextY
  have := (gatherABY_spec ly Vst I.rad L I.P I.F I.P 0 (Array.emptyWithCapacity (2 * (I.P * I.F)))).2.2
    ab t l2 (Nat.zero_le _) (by omega) ht hl
  have h0 : (Array.emptyWithCapacity (2 * (I.P * I.F)) : Array ℕ).size = 0 := rfl
  rw [h0, Nat.zero_add, Nat.sub_zero] at this
  rw [← this, Nat.mul_comm I.F ab]

/-! ## The two minima -/

theorem minPairLoop_spec (I : Inst) (cw rows Vn : Array ℕ) (vb ab : ℕ) :
    ∀ n q b0 b1,
      (∃ r, (minPairLoop I cw rows Vn vb ab q n b0 b1).1 = b0 ∨
        (q ≤ r ∧ r < q + n ∧ (minPairLoop I cw rows Vn vb ab q n b0 b1).1 =
          cw.getD r 0 + rows.getD (I.rowB.getD r 0 + ab) 0 +
            Vn.getD (2 * (vb + I.chNext.getD r 0)) 0)) ∧
      (∃ r, (minPairLoop I cw rows Vn vb ab q n b0 b1).2 = b1 ∨
        (q ≤ r ∧ r < q + n ∧ (minPairLoop I cw rows Vn vb ab q n b0 b1).2 =
          cw.getD r 0 + rows.getD (I.rowB.getD r 0 + ab) 0 +
            Vn.getD (2 * (vb + I.chNext.getD r 0) + 1) 0))
  | 0, q, b0, b1 => ⟨⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩⟩
  | n + 1, q, b0, b1 => by
    set c := cw.getD q 0 + rows.getD (I.rowB.getD q 0 + ab) 0
    set t := 2 * (vb + I.chNext.getD q 0)
    obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩ := minPairLoop_spec I cw rows Vn vb ab n (q + 1)
      (if c + Vn.getD t 0 < b0 then c + Vn.getD t 0 else b0)
      (if c + Vn.getD (t + 1) 0 < b1 then c + Vn.getD (t + 1) 0 else b1)
    rw [minPairLoop]
    refine ⟨?_, ?_⟩
    · rcases hr0 with h | ⟨h1, h2, h3⟩
      · rw [h]
        split_ifs
        · exact ⟨q, Or.inr ⟨le_rfl, by omega, rfl⟩⟩
        · exact ⟨0, Or.inl rfl⟩
      · exact ⟨r0, Or.inr ⟨by omega, by omega, h3⟩⟩
    · rcases hr1 with h | ⟨h1, h2, h3⟩
      · rw [h]
        split_ifs
        · exact ⟨q, Or.inr ⟨le_rfl, by omega, rfl⟩⟩
        · exact ⟨0, Or.inl rfl⟩
      · exact ⟨r1, Or.inr ⟨by omega, by omega, h3⟩⟩

/-- Each of the two minima of `minPair` is the candidate of one of the choices of `f` for the next
lookahead cell `l2`. -/
theorem minPair_spec (I : Inst) (cw rows Vn : Array ℕ) (f ab : ℕ)
    (hlt : I.chPtr.getD f 0 < I.chPtr.getD (f + 1) 0) (l2 : ℕ) (hl : l2 < 2) :
    ∃ q, I.chPtr.getD f 0 ≤ q ∧ q < I.chPtr.getD (f + 1) 0 ∧
      (if l2 = 0 then (minPair I cw rows Vn f ab).1 else (minPair I cw rows Vn f ab).2) =
        cw.getD q 0 + rows.getD (I.rowB.getD q 0 + ab) 0 +
          Vn.getD (2 * (ab * I.F + I.chNext.getD q 0) + l2) 0 := by
  obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩ := minPairLoop_spec I cw rows Vn (ab * I.F) ab
    (I.chPtr.getD (f + 1) 0 - I.chPtr.getD f 0 - 1) (I.chPtr.getD f 0 + 1)
    (cw.getD (I.chPtr.getD f 0) 0 + rows.getD (I.rowB.getD (I.chPtr.getD f 0) 0 + ab) 0 +
      Vn.getD (2 * (ab * I.F + I.chNext.getD (I.chPtr.getD f 0) 0)) 0)
    (cw.getD (I.chPtr.getD f 0) 0 + rows.getD (I.rowB.getD (I.chPtr.getD f 0) 0 + ab) 0 +
      Vn.getD (2 * (ab * I.F + I.chNext.getD (I.chPtr.getD f 0) 0) + 1) 0)
  have e : minPair I cw rows Vn f ab = minPairLoop I cw rows Vn (ab * I.F) ab
      (I.chPtr.getD f 0 + 1) (I.chPtr.getD (f + 1) 0 - I.chPtr.getD f 0 - 1)
      (cw.getD (I.chPtr.getD f 0) 0 + rows.getD (I.rowB.getD (I.chPtr.getD f 0) 0 + ab) 0 +
        Vn.getD (2 * (ab * I.F + I.chNext.getD (I.chPtr.getD f 0) 0)) 0)
      (cw.getD (I.chPtr.getD f 0) 0 + rows.getD (I.rowB.getD (I.chPtr.getD f 0) 0 + ab) 0 +
        Vn.getD (2 * (ab * I.F + I.chNext.getD (I.chPtr.getD f 0) 0) + 1) 0) := rfl
  rw [e]
  rcases Nat.lt_or_ge l2 1 with h0 | h1
  · have hl0 : l2 = 0 := by omega
    subst hl0
    simp only [if_true, Nat.add_zero]
    rcases hr0 with h | ⟨h1, h2, h3⟩
    · exact ⟨_, le_rfl, hlt, h⟩
    · exact ⟨r0, by omega, by omega, h3⟩
  · have hl1 : l2 = 1 := by omega
    subst hl1
    simp only [one_ne_zero, if_false]
    rcases hr1 with h | ⟨h1, h2, h3⟩
    · exact ⟨_, le_rfl, hlt, h⟩
    · exact ⟨r1, by omega, by omega, h3⟩

/-! ## The state sum -/

theorem sumBY_eq (D : YData) (cw rows rc Vn : Array ℕ) (f a : ℕ) :
    ∀ n b acc, sumBY D cw rows rc Vn f a b n acc =
      acc + ∑ x ∈ Finset.range n, termPair D cw rows rc Vn f (a * D.S.I.Ny + (b + x))
  | 0, b, acc => by simp [sumBY]
  | n + 1, b, acc => by
    rw [sumBY, sumBY_eq D cw rows rc Vn f a n (b + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Finset.sum_congr rfl fun x _ => show termPair D cw rows rc Vn f (a * D.S.I.Ny + (b + 1 + x)) =
      termPair D cw rows rc Vn f (a * D.S.I.Ny + (b + (x + 1))) by rw [show b + 1 + x = b + (x + 1) by omega]]
    ring

theorem sumAY_eq (D : YData) (cw rows rc Vn : Array ℕ) (f b0 : ℕ) :
    ∀ n a acc, sumAY D cw rows rc Vn f b0 a n acc =
      acc + ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range D.Nh,
        termPair D cw rows rc Vn f ((a + x) * D.S.I.Ny + (b0 + y))
  | 0, a, acc => by simp [sumAY]
  | n + 1, a, acc => by
    rw [sumAY, sumAY_eq D cw rows rc Vn f b0 n (a + 1), sumBY_eq, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      show termPair D cw rows rc Vn f ((a + 1 + x) * D.S.I.Ny + (b0 + y)) =
        termPair D cw rows rc Vn f ((a + (x + 1)) * D.S.I.Ny + (b0 + y)) by
          rw [show a + 1 + x = a + (x + 1) by omega]]
    ring

theorem sumLamY_eq (D : YData) (cf : CfgY) (rc Vn : Array ℕ) (f b0 : ℕ) :
    ∀ n lam acc, sumLamY D cf rc Vn f b0 lam n acc =
      acc + ∑ z ∈ Finset.range n, ∑ x ∈ Finset.range D.S.I.Ng, ∑ y ∈ Finset.range D.Nh,
        termPair D (cf.cw.getD (lam + z) #[]) (cf.rows.getD (lam + z) #[]) rc Vn f
          (x * D.S.I.Ny + (b0 + y))
  | 0, lam, acc => by simp [sumLamY]
  | n + 1, lam, acc => by
    rw [sumLamY, sumLamY_eq D cf rc Vn f b0 n (lam + 1), sumAY_eq, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.zero_add]
    rw [Finset.sum_congr rfl fun z _ => show
      ∑ x ∈ Finset.range D.S.I.Ng, ∑ y ∈ Finset.range D.Nh,
        termPair D (cf.cw.getD (lam + 1 + z) #[]) (cf.rows.getD (lam + 1 + z) #[]) rc Vn f
          (x * D.S.I.Ny + (b0 + y)) =
      ∑ x ∈ Finset.range D.S.I.Ng, ∑ y ∈ Finset.range D.Nh,
        termPair D (cf.cw.getD (lam + (z + 1)) #[]) (cf.rows.getD (lam + (z + 1)) #[]) rc Vn f
          (x * D.S.I.Ny + (b0 + y)) by rw [show lam + 1 + z = lam + (z + 1) by omega]]
    ring

/-- **The state sum** is the sum of `termPair` over the fine cells, gap classes and height classes
of the lookahead cell `l`. -/
theorem stateSumY_eq (D : YData) (cf : CfgY) (rc Vn : Array ℕ) (f l : ℕ) :
    stateSumY D cf rc Vn f l =
      ∑ z ∈ Finset.range D.r, ∑ x ∈ Finset.range D.S.I.Ng, ∑ y ∈ Finset.range D.Nh,
        termPair D (cf.cw.getD z #[]) (cf.rows.getD z #[]) rc Vn f (x * D.S.I.Ny + (l * D.Nh + y)) := by
  unfold stateSumY
  rw [sumLamY_eq]
  simp

/-! ## The check -/

theorem checkLY_spec (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array ℕ) (Vst : ByteArray)
    (dg : Array ℕ) (G f : ℕ) :
    ∀ n l0, checkLY D ly cf rc Vn Vst dg G f l0 n = true → ∀ l, l0 ≤ l → l < l0 + n →
      stateSumY D cf rc Vn f l ≤ D.K * (rd32 Vst (lposY ly dg f l) + G)
  | 0, _, _, l, h1, h2 => by omega
  | n + 1, l0, h, l, h1, h2 => by
    rw [checkLY, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkLY_spec D ly cf rc Vn Vst dg G f n (l0 + 1) h.2 l (by omega) (by omega)

theorem checkFY_spec (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array ℕ) (Vst : ByteArray)
    (dg : Array ℕ) (G : ℕ) :
    ∀ n f0, checkFY D ly cf rc Vn Vst dg G f0 n = true → ∀ f, f0 ≤ f → f < f0 + n → ∀ l < D.nLY,
      stateSumY D cf rc Vn f l ≤ D.K * (rd32 Vst (lposY ly dg f l) + G)
  | 0, _, _, f, h1, h2 => by omega
  | n + 1, f0, h, f, h1, h2 => by
    rw [checkFY, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact fun l hl => checkLY_spec D ly cf rc Vn Vst dg G f0 D.nLY 0 h.1 l (Nat.zero_le _) (by omega)
    · exact checkFY_spec D ly cf rc Vn Vst dg G n (f0 + 1) h.2 f (by omega) (by omega)

theorem checkHiY_spec (D : YData) (ly : LayoutY) (Vn : Array ℕ) (Vst : ByteArray) (G L : ℕ) :
    ∀ n hi0, checkHiY D ly Vn Vst G L hi0 n = true → ∀ hi, hi0 ≤ hi → hi < hi0 + n →
      checkCfgY D ly Vn Vst G (hi * D.S.I.NL + L) = true
  | 0, _, _, hi, h1, h2 => by omega
  | n + 1, hi0, h, hi, h1, h2 => by
    rw [checkHiY, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkHiY_spec D ly Vn Vst G L n (hi0 + 1) h.2 hi (by omega) (by omega)

theorem checkLowY_spec (D : YData) (ly : LayoutY) (Vst : ByteArray) (G : ℕ) :
    ∀ n L0, checkLowY D ly Vst G L0 n = true → ∀ L, L0 ≤ L → L < L0 + n →
      checkHiY D ly (gatherNextY D.S.I ly Vst L) Vst G L 0 D.S.I.P = true
  | 0, _, _, L, h1, h2 => by omega
  | n + 1, L0, h, L, h1, h2 => by
    rw [checkLowY, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkLowY_spec D ly Vst G n (L0 + 1) h.2 L (by omega) (by omega)

/-- **The check covers every state of the full table**: a passed `checkParY` gives
`stateSumY ≤ K (V(f, c, l) + G)` at every state `(f, c, l)`, `c < NL P`, `f < F`, `l < nLY`, with the
next-state values read from the gathered block of `c mod NL`. -/
theorem checkParY_spec (D : YData) (ly : LayoutY) (Vst : ByteArray) (G T : ℕ)
    (h : checkParY D ly Vst G T = true) :
    ∀ c < D.S.I.NL * D.S.I.P, ∀ f < D.S.I.F, ∀ l < D.nLY,
      stateSumY D (prepCfgY D (decodeList c D.S.I.rad).toArray) (rowsOfCfg D.S c)
          (gatherNextY D.S.I ly Vst (c % D.S.I.NL)) f l ≤
        D.K * (rd32 Vst (lposY ly (decodeList c D.S.I.rad).toArray f l) + G) := by
  intro c hc f hf l hl
  have hNL : 0 < D.S.I.NL := by
    rcases Nat.eq_zero_or_pos D.S.I.NL with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  unfold checkParY at h
  rw [List.all_eq_true] at h
  obtain ⟨t, ht, h1, h2⟩ := exists_chunk (T := max T 1) (by omega) (Nat.mod_lt c hNL)
  have hslice := h _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  simp only [Task.spawn] at hslice
  have hL := checkLowY_spec D ly Vst G _ _ hslice (c % D.S.I.NL) h1 (by omega)
  have hhi := checkHiY_spec D ly _ Vst G (c % D.S.I.NL) D.S.I.P 0 hL (c / D.S.I.NL) (Nat.zero_le _) (by
    rw [Nat.zero_add, Nat.div_lt_iff_lt_mul hNL]; rw [Nat.mul_comm]; exact hc)
  rw [show c / D.S.I.NL * D.S.I.NL + c % D.S.I.NL = c from Nat.div_add_mod' c D.S.I.NL] at hhi
  unfold checkCfgY at hhi
  exact checkFY_spec D ly _ _ _ Vst _ G D.S.I.F 0 hhi f (Nat.zero_le _) (by omega) l hl

end TSPConstant3
