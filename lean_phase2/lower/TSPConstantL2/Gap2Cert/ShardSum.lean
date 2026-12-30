/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandFloat
import TSPConstant.Cert.Lower

/-!
# Shards of the band checker: from shard facts to a `GapData2`

A shard of the gap term (`TSPShardsL2/Gap2Prod/SNNNN.lean`, stage S3) states
`(ps.all fun P => bandCheckFloat C ts P (vs P)) = true` for a list `ps` of pieces; the combination
joins the lists with `forall_mem_append_of` and applies `exists_gapData2_of_shards`: with the
separation of the pieces and the bounds `vs P = Float.ofBits (f P)` (bit patterns of finite
nonnegative doubles), an inequality of natural numbers `a · 2^1075 ≤ (∑ dyNum (f P)) · 10^d`, which
the kernel decides, gives a `GapData2 κ₀ c₀` with value at least `a / 10^d`. This is
`exists_gapData2_of_bandsFloat` with the exact sum of the bounds of `WP_N10c.sum_fval_ge`.
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Band

/-- A property of all pieces of two lists holds on their concatenation. -/
theorem forall_mem_append_of {p : Piece Float → Prop} {l₁ l₂ : List (Piece Float)}
    (h₁ : ∀ P ∈ l₁, p P) (h₂ : ∀ P ∈ l₂, p P) : ∀ P ∈ l₁ ++ l₂, p P := by
  intro P hP
  rcases List.mem_append.1 hP with h | h
  · exact h₁ P h
  · exact h₂ P h

/-- The Boolean shard fact gives the band check of each of its pieces. -/
theorem forall_of_all {C : Cfg Float} {ts : List Float} {vs : Piece Float → Float}
    {l : List (Piece Float)} (h : (l.all fun P => bandCheckFloat C ts P (vs P)) = true) :
    ∀ P ∈ l, bandCheckFloat C ts P (vs P) = true :=
  fun P hP => List.all_eq_true.1 h P hP

/-- The sum of the values of finite nonnegative doubles given by bit patterns is the sum of
`dyNum` over `2^1075`. -/
theorem sum_val_ofBits (f : Piece Float → UInt64) (l : List (Piece Float))
    (hl : (l.all fun P => decide ((f P).toNat < 2047 * 2 ^ 52)) = true) :
    (l.map fun P => val (Float.ofBits (f P))).sum =
      (((l.map f).map WP_N10c.dyNum).sum : ℝ) / 2 ^ 1075 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    have ha : val (Float.ofBits (f a)) = (WP_N10c.dyNum (f a) : ℝ) / 2 ^ 1075 :=
      WP_N10c.fval_ofBits_dyNum (f a) hl.1
    simp only [List.map_cons, List.sum_cons, ha, ih hl.2, Nat.cast_add, add_div]

/-- **Shards of the band checker give a `GapData2`**: if every piece of `Ps` passes the band check
at its bound `vs P = Float.ofBits (f P)`, the pieces are separated, every bound is a finite
nonnegative double and `a · 2^1075 ≤ (∑ dyNum (f P)) · 10^d`, then a `GapData2 κ₀ c₀` has value at
least `a / 10^d`. -/
theorem exists_gapData2_of_shards (C : Cfg Float) (ts : List Float) (Ps : List (Piece Float))
    (vs : Piece Float → Float) (f : Piece Float → UInt64) (hvs : ∀ P, vs P = Float.ofBits (f P))
    (hchk : ∀ P ∈ Ps, bandCheckFloat C ts P (vs P) = true)
    (hsep : piecesSepFloat Ps = true)
    (hl : (Ps.all fun P => decide ((f P).toNat < 2047 * 2 ^ 52)) = true) (a d : ℕ)
    (h : a * 2 ^ 1075 ≤ ((Ps.map f).map WP_N10c.dyNum).sum * 10 ^ d) :
    ∃ A : GapData2 kappa0 c0, (a : ℝ) / 10 ^ d ≤ A.value := by
  obtain ⟨A, hA⟩ := exists_gapData2_of_bandsFloat C ts Ps vs hchk hsep
  refine ⟨A, le_trans ?_ hA⟩
  have e : (Ps.map fun P => val (vs P)) = Ps.map fun P => val (Float.ofBits (f P)) :=
    List.map_congr_left fun P _ => by rw [hvs P]
  rw [e, sum_val_ofBits f Ps hl, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

end Band

end Gap2

end

end TSPConstantL2
