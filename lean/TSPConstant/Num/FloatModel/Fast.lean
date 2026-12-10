/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel
import TSPConstant.Limit.Bounds
import TSPCheck.Arith.FloatDir.Fast

/-!
# The fast `Float` instance equals the instance of WP-N11

Helper module of package WP-N11b: the conversions `ofDyadicDnF` and `ofDyadicUpF` of
`TSPCheck/Arith/FloatDir/Fast.lean` return the same double as `ofDyadicDn` and `ofDyadicUp` of
WP-N11 on every input (`ofDyadicDnF_eq`, `ofDyadicUpF_eq`), so the instance `instFast` is
`instDirArithFloat` (`instFast_eq`). On the fast path, `0 < n < 2^53` and `k ≤ 1022`, both
functions of WP-N11 return `dyExact n k` (`dyDnNat_small`, `dyUpNat_small`), and `dyExactF n k`
builds the same bit pattern with `UInt64` shifts (`dyExactF_eq`). The directed rounding of the
paper's paragraph "Arithmetic" (paper:1016-1027) is unchanged; only its speed differs. The doubles
`kappa0Fast` and `c0Fast` are `κ₀` and `c₀` of Proposition 7.1 (`val_kappa0Fast`,
`val_c0Fast`).
-/

namespace TSPConstant
namespace WP_N11b
open TSPCheck TSPCheck.FloatDir WP_N11

/-- The test of the fast path: `n >>> 53 = 0` means `n < 2^53`. -/
theorem shr53_iff (n : ℕ) : (n >>> 53 == 0) = true ↔ n < 2 ^ 53 := by
  rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (by positivity)
    · exact h
  · exact Or.inr

/-- The scaled numerator `n · 2^(52 - log2 n)` of a number `0 < n < 2^53` lies in
`[2^52, 2^53)`. -/
theorem scaled_bounds (n : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53) :
    2 ^ 52 ≤ n * 2 ^ (52 - n.log2) ∧ n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
  have hl1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le h0
  have hl2 : n.log2 < 53 := (Nat.log2_lt h0).mpr h1
  have hl3 := Nat.lt_log2_self (n := n)
  constructor
  · calc 2 ^ 52 = 2 ^ n.log2 * 2 ^ (52 - n.log2) := by rw [← pow_add]; congr 1; omega
      _ ≤ n * 2 ^ (52 - n.log2) := Nat.mul_le_mul_right _ hl1
  · calc n * 2 ^ (52 - n.log2) < 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) :=
          Nat.mul_lt_mul_of_pos_right hl3 (by positivity)
      _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega

/-- The mantissa field of `dyExactF n k` is that of `dyExact n k`. -/
theorem dyExactF_bits (n : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53) :
    n.toUInt64 <<< (52 - n.log2).toUInt64 - 0x10000000000000 =
      (n <<< (52 - n.log2) - 2 ^ 52).toUInt64 := by
  have hl2 : n.log2 < 53 := (Nat.log2_lt h0).mpr h1
  obtain ⟨hq1, hq2⟩ := scaled_bounds n h0 h1
  apply UInt64.toNat_inj.mp
  have e1 : (n.toUInt64 <<< (52 - n.log2).toUInt64).toNat = n * 2 ^ (52 - n.log2) := by
    rw [UInt64.toNat_shiftLeft]
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : 52 - n.log2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 52 - n.log2 < 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (0x10000000000000 : UInt64).toNat = 2 ^ 52 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1, e2]; exact hq1), e1, e2]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  omega

/-- `dyExactF` builds the bit pattern of `dyExact` for `0 < n < 2^53`. -/
theorem dyExactF_eq (n k : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53) :
    dyExactF n k = dyExact n k := by
  simp only [dyExactF, dyExact, dyExactF_bits n h0 h1]

/-- On the fast path `dyDnNat` returns `dyExact`. -/
theorem dyDnNat_small (n k : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53) (hk : k ≤ 1022) :
    dyDnNat n k = dyExact n k := by
  have hl : n.log2 < 53 := (Nat.log2_lt h0).mpr h1
  have hs : n.log2 - 62 = 0 := by omega
  have hc : n < 2 ^ 53 ∧ k ≤ n.log2 + 1022 := ⟨h1, by omega⟩
  unfold dyDnNat dyDnBase
  simp only [hs, Nat.zero_le, ite_true, Nat.shiftRight_zero, Nat.sub_zero, h0, ite_false, hc,
    and_self]

/-- On the fast path `dyUpNat` returns `dyExact`. -/
theorem dyUpNat_small (n k : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53) (hk : k ≤ 1022) :
    dyUpNat n k = dyExact n k := by
  have hl : n.log2 < 53 := (Nat.log2_lt h0).mpr h1
  have hs : n.log2 - 62 = 0 := by omega
  have hc : n < 2 ^ 53 ∧ k ≤ n.log2 + 1022 := ⟨h1, by omega⟩
  unfold dyUpNat dyUpBase
  simp only [hs, Nat.zero_le, ite_true, Nat.sub_zero, h0, ite_false, hc, and_self]

/-- The condition of the fast path. -/
theorem fast_cond {n k : ℕ} (h : (n >>> 53 == 0 && decide (k ≤ 1022)) = true) :
    n < 2 ^ 53 ∧ k ≤ 1022 := by
  rw [Bool.and_eq_true, shr53_iff, decide_eq_true_iff] at h
  exact h

/-- `ofDyadicDnF` is `ofDyadicDn` of WP-N11. -/
theorem ofDyadicDnF_eq (m : ℤ) (k : ℕ) : ofDyadicDnF m k = ofDyadicDn m k := by
  unfold ofDyadicDnF
  split_ifs with h1 h2 h3 h4
  · obtain ⟨hn, hk⟩ := fast_cond h2
    have h0 : m.toNat ≠ 0 := by omega
    unfold ofDyadicDn
    simp only [show (0 : ℤ) ≤ m by omega, ite_true]
    rw [dyDnNat_small _ _ h0 hn hk, dyExactF_eq _ _ h0 hn]
  · rfl
  · rw [beq_iff_eq] at h3
    subst h3
    unfold ofDyadicDn dyDnNat dyDnBase
    simp
  · obtain ⟨hn, hk⟩ := fast_cond h4
    rw [beq_iff_eq] at h3
    have h0 : (-m).toNat ≠ 0 := by omega
    have hf := (dyExact_spec _ k h0 ⟨hn, by omega⟩).1
    unfold ofDyadicDn
    simp only [show ¬((0 : ℤ) ≤ m) by omega, ite_false]
    rw [dyUpNat_small _ _ h0 hn hk, dyExactF_eq _ _ h0 hn]
    simp [hf]
  · rfl

/-- `ofDyadicUpF` is `ofDyadicUp` of WP-N11. -/
theorem ofDyadicUpF_eq (m : ℤ) (k : ℕ) : ofDyadicUpF m k = ofDyadicUp m k := by
  unfold ofDyadicUpF
  split_ifs with h1 h2 h3 h4
  · obtain ⟨hn, hk⟩ := fast_cond h2
    have h0 : m.toNat ≠ 0 := by omega
    unfold ofDyadicUp
    simp only [show (0 : ℤ) ≤ m by omega, ite_true]
    rw [dyUpNat_small _ _ h0 hn hk, dyExactF_eq _ _ h0 hn]
  · rfl
  · rw [beq_iff_eq] at h3
    subst h3
    unfold ofDyadicUp dyUpNat dyUpBase
    simp
  · obtain ⟨hn, hk⟩ := fast_cond h4
    rw [beq_iff_eq] at h3
    have h0 : (-m).toNat ≠ 0 := by omega
    have hf := (dyExact_spec _ k h0 ⟨hn, by omega⟩).1
    unfold ofDyadicUp
    simp only [show ¬((0 : ℤ) ≤ m) by omega, ite_false]
    rw [dyDnNat_small _ _ h0 hn hk, dyExactF_eq _ _ h0 hn]
    simp [hf]
  · rfl

/-- **The fast instance is the instance of WP-N11**, so every soundness theorem of
`TSPConstant/Cert/*` at `α := Float` applies to a check evaluated with `instFast`. -/
theorem instFast_eq : instFast = instDirArithFloat := by
  have h1 : ofDyadicDnF = FloatDir.ofDyadicDn := funext fun m => funext (ofDyadicDnF_eq m)
  have h2 : ofDyadicUpF = FloatDir.ofDyadicUp := funext fun m => funext (ofDyadicUpF_eq m)
  unfold instFast instDirArithFloat
  rw [h1, h2]

/-- The double `kappa0Fast` is `κ₀`. -/
theorem val_kappa0Fast : fval kappa0Fast = kappa0 := by
  rw [kappa0Fast, fval_ofBits _ (by simp), bval_pos _ (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [kappa0]

/-- The double `c0Fast` is `c₀`. -/
theorem val_c0Fast : fval c0Fast = c0 := by
  rw [c0Fast, fval_ofBits _ (by simp), bval_neg _ (by simp) (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [c0]

end WP_N11b
end TSPConstant
