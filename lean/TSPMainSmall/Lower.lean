/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.Lower
-- BEGIN gen_shards ci064 imports
import TSPShardsSmall.Lower.J768S0
import TSPShardsSmall.Lower.J768S1
import TSPShardsSmall.Lower.TaS0
import TSPShardsSmall.Lower.TaS1
import TSPShardsSmall.Lower.TaS2
import TSPShardsSmall.Lower.TaS3
-- END gen_shards ci064 imports
-- BEGIN gen_shards ci0653 imports
import TSPShardsSmall.Lower.JF3072S0
import TSPShardsSmall.Lower.JF3072S1
import TSPShardsSmall.Lower.TFaS0
import TSPShardsSmall.Lower.T2h4S0
import TSPShardsSmall.Lower.T3h4S0
import TSPShardsSmall.Lower.Ah6S0
import TSPShardsSmall.Lower.Mh3S0
import TSPShardsSmall.Lower.Mh3S1
import TSPShardsSmall.Lower.Wn10S0
-- END gen_shards ci0653 imports

/-!
# The checked lower bound of the CI instance

Frozen shapes (BLUEPRINT.md Section 5.8), owned by WP-N10. `expectedTourLength_ge_064` is
milestone M1 on the CI instance (J 768 × 512 and grid T-a, `B = 0.6415506`, BLUEPRINT.md
Section 7.2) in eventual form: `0.64 - ε ≤ E L_n/√n` for all large `n` (REVIEW_1.md finding 2).
The L form `lower_064` follows from it for every BHH constant by
`BHHBounds.le_of_eventually_expectedTourLength`.

The proof combines the shard theorems of `TSPShardsSmall/Lower`, one `native_decide` each of the
check of Proposition 5.3 (`TSPCheck.J.rowsFix64`, two shards of 384 rows of the grid 768 × 512)
and of the check of Proposition 6.7 (`TSPCheck.T.rangeFix64`, four shards of the levels of grid
T-a, `⟨1/50, 21/20, 11/2, 10223/10000, 5, 4, 1/50⟩`), with
`TSPConstant.eventually_lower_of_checks` (Theorem 4.1 with Propositions 5.3 and 6.7). The block
between the markers `gen_shards ci064` is written by `scripts/gen_shards.py` (`write ci064`, then
`install ci064`) from the bounds that the checker itself computed (`eval ci064`); the cuts, the
shard bounds and the shard statements come from the same numbers. The bounds give
`J ≤ 0.6111713794450154 + 10^-20` and `T ≥ 0.0146360900148210`, so
`15/8 κ₀ + c₀ - (J + 10^-20)/2 + T ≥ 0.6415504`; the constant `0.64` is a planning value that the
integrator fixes when the checks have passed.

WP-N10c adds the CI instance `ci0653` of all seven terms of Theorem 8.49 with the checks on
doubles: `TSPCheck.J.rowsFast` (J 3,072 × 2,048), `TSPCheck.T.rangeFast` (grid T-a),
`TSPCheck.T2.rangeFloat` and `TSPCheck.T3.rangeFloat` (h = 2^-4),
`TSPCheck.GapFast.blockLevelsFloat` (gap term, h = 2^-6, slices 0 to 19),
`TSPCheck.Mbar.rangeFast` (h = 2^-3, θ = 0.04) and
`TSPCheck.WFast.rangeFloat` (n = 10), nine shards of `TSPShardsSmall/Lower/` in all. The bounds give
`B = 0.6537015`, and `TSPConstant.WP_N10c.ci0653_eventually` and `ci0653_lower` state
`0.653 - ε ≤ E L_n/√n` for all large `n` and `0.653 ≤ β`, by
`TSPConstant.WP_N10c.eventually_lower_B5_of_bounds`. The block between the markers
`gen_shards ci0653` is written by `scripts/gen_shards.py` (`eval ci0653`, `write ci0653`,
`install ci0653`).
-/

-- BEGIN gen_shards ci064 data
namespace TSPConstant.WP_N10

open TSPCheck DirArithModel

/-- Row cuts of the J shards of `ci064` (Proposition 5.3 on the grid `768 × 512`). -/
def ci064CutJ (k : ℕ) : ℕ :=
  List.getD
    [0, 384, 768] k 768

/-- Bounds of the J shards of `ci064`, numerators over `2^64`. -/
def ci064BJ (k : ℕ) : Fix 64 :=
  ⟨List.getD
    [11274122021798160625, 69869] k 0⟩

/-- Level cuts of the T shards of `ci064` (Proposition 6.7 on the grid T-a). -/
def ci064CutT (k : ℕ) : ℕ :=
  List.getD
    [0, 14, 21, 30, 58] k 58

/-- Bounds of the T shards of `ci064`, numerators over `2^64`. -/
def ci064BT (k : ℕ) : Fix 64 :=
  ⟨List.getD
    [117223050321271027, 83673174826040230, 48811663336638295, 20280318259229109] k 0⟩

/-- The row cuts of `ci064` are monotone. -/
theorem ci064CutJ_mono : Monotone ci064CutJ :=
  monotone_getD _ _ (by decide) (by decide)

/-- The level cuts of `ci064` are monotone. -/
theorem ci064CutT_mono : Monotone ci064CutT :=
  monotone_getD _ _ (by decide) (by decide)

/-- The 2 J shards of `ci064` pass. -/
theorem ci064_hJ : ∀ k < 2, TSPCheck.J.rows kappa0Fix64 c0Fix64 ⟨768, 512⟩
    (ci064CutJ k) (ci064CutJ (k + 1)) (ci064BJ k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.J768.s0
  · exact TSPShardsSmall.Lower.J768.s1

/-- The 4 T shards of `ci064` pass. -/
theorem ci064_hT : ∀ k < 4, TSPCheck.T.range kappa0Fix64 c0Fix64
    ⟨1/50, 21/20, 11/2, 10223/10000, 5, 4, 1/50⟩ (ci064CutT k) (ci064CutT (k + 1))
    (ci064BT k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.Ta.s0
  · exact TSPShardsSmall.Lower.Ta.s1
  · exact TSPShardsSmall.Lower.Ta.s2
  · exact TSPShardsSmall.Lower.Ta.s3

/-- The constant of `ci064` (Theorem 4.1 with Propositions 5.3 and 6.7): `64 / 100 ≤ 15/8 κ₀ + c₀ -
(J + 10^-20)/2 + T` with the sums of the shard bounds, which give `B = 0.6415504003`. -/
theorem ci064_value : (64 : ℝ) / 100 ≤ 15 / 8 * kappa0 + c0 -
    (∑ k ∈ Finset.range 2, val (ci064BJ k) + 1 / 10 ^ 20) / 2 +
      ∑ k ∈ Finset.range 4, val (ci064BT k) := by
  rw [sum_val_getD ci064BJ _ (fun _ => rfl) 2 rfl,
    sum_val_getD ci064BT _ (fun _ => rfl) 4 rfl]
  norm_num [kappa0, c0]

/-- Eventual form of `ci064`: `64 / 100 - ε ≤ E L_n / √n` for all large `n`, from the shards by
`eventually_lower_of_checks`. -/
theorem ci064_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    (64 : ℝ) / 100 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_of_checks val_kappa0Fix64 val_c0Fix64 ⟨768, 512⟩
    ⟨1/50, 21/20, 11/2, 10223/10000, 5, 4, 1/50⟩ 2 4 ci064CutJ ci064CutT ci064BJ ci064BT
    (by norm_num) rfl rfl ci064CutJ_mono ci064CutT_mono ci064_hJ ci064_hT ci064_value

end TSPConstant.WP_N10
-- END gen_shards ci064 data

-- BEGIN gen_shards ci0653 data
namespace TSPConstant.WP_N10c

open TSPCheck

/-- Cuts of the J shards of `ci0653` (Proposition 5.3 (`prop:Jcells`) on J 3,072 × 2,048). -/
def ci0653CutJ (k : ℕ) : ℕ :=
  List.getD
    [0, 2304, 3072] k 3072

/-- Bounds of the J shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BJ (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4603519768604014809, 4079847037102625585] k 0)

/-- The cuts of the J shards of `ci0653` are monotone. -/
theorem ci0653CutJ_mono : Monotone ci0653CutJ :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 2 J shards of `ci0653` pass. -/
theorem ci0653_hJ : ∀ k < 2,
    TSPCheck.J.rowsFast ⟨3072, 2048⟩ (ci0653CutJ k) (ci0653CutJ (k + 1)) (ci0653BJ k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.JF3072.s0
  · exact TSPShardsSmall.Lower.JF3072.s1

/-- The sum of the J bounds of `ci0653` is at most `5933641421250072101045703 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumJ :
    ∑ k ∈ Finset.range 2, WP_N11.fval (ci0653BJ k) ≤ (5933641421250072101045703 : ℝ) / 10 ^ 25 :=
  sum_fval_le _ _ (fun _ => rfl) 2 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The J bound of `ci0653` (Proposition 5.3 (`prop:Jcells`) with Lemma 5.2). -/
theorem ci0653_J : J_def kappa0 c0 ≤ (5933641421250072101045703 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20 := by
  have h :=
    J_def_le_of_rowsFast ⟨3072, 2048⟩ 2 ci0653CutJ ci0653BJ (by norm_num) rfl rfl ci0653CutJ_mono
      ci0653_hJ
  linarith [ci0653_sumJ]

/-- Cuts of the T shards of `ci0653` (Proposition 6.7 (`prop:Tcells`) on T-a). -/
def ci0653CutT (k : ℕ) : ℕ :=
  List.getD
    [2, 57] k 57

/-- Bounds of the T shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BT (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4579590753233335243] k 0)

/-- The cuts of the T shards of `ci0653` are monotone. -/
theorem ci0653CutT_mono : Monotone ci0653CutT :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The T shard of `ci0653` passes. -/
theorem ci0653_hT : ∀ k < 1,
    TSPCheck.T.rangeFast ⟨1/50, 21/20, 11/2, 10223/10000, 5, 4, 1/50⟩ (ci0653CutT k)
      (ci0653CutT (k + 1)) (ci0653BT k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.TFa.s0

/-- The sum of the T bounds of `ci0653` is at least `146360900001755358385002 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumT :
    (146360900001755358385002 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ci0653BT k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T bound of `ci0653` (Proposition 6.7 (`prop:Tcells`)). -/
theorem ci0653_T : ∃ C : TCells kappa0 c0, (146360900001755358385002 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    TCells_of_rangesFast ⟨1/50, 21/20, 11/2, 10223/10000, 5, 4, 1/50⟩ 1 ci0653CutT ci0653BT
      ci0653CutT_mono ci0653_hT
  exact ⟨C, le_trans ci0653_sumT hC⟩

/-- Cuts of the T2 shards of `ci0653` (Proposition 8.12 (`prop:cells2`) on T2 h = 2^-4). -/
def ci0653CutT2 (k : ℕ) : ℕ :=
  List.getD
    [2, 12] k 12

/-- Bounds of the T2 shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BT2 (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4568331535718926488] k 0)

/-- The cuts of the T2 shards of `ci0653` are monotone. -/
theorem ci0653CutT2_mono : Monotone ci0653CutT2 :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The T2 shard of `ci0653` passes. -/
theorem ci0653_hT2 : ∀ k < 1,
    TSPCheck.T2.rangeFloat ⟨4, 1/20, 23/40, 1/50, 192⟩ (ci0653CutT2 k) (ci0653CutT2 (k + 1))
      (ci0653BT2 k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.T2h4.s0

/-- The sum of the T2 bounds of `ci0653` is at least `26823652642003585622187 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumT2 :
    (26823652642003585622187 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ci0653BT2 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T2 bound of `ci0653` (Proposition 8.12 (`prop:cells2`)). -/
theorem ci0653_T2 : ∃ C : T2Cells kappa0 c0, (26823652642003585622187 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T2Cells_of_rangesFloat ⟨4, 1/20, 23/40, 1/50, 192⟩ 1 ci0653CutT2 ci0653BT2 ci0653CutT2_mono
      ci0653_hT2
  exact ⟨C, le_trans ci0653_sumT2 hC⟩

/-- Cuts of the T3 shards of `ci0653` (Proposition 8.18 (`prop:cells3`) on T3 h = 2^-4). -/
def ci0653CutT3 (k : ℕ) : ℕ :=
  List.getD
    [2, 11] k 11

/-- Bounds of the T3 shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BT3 (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4556473775055004419] k 0)

/-- The cuts of the T3 shards of `ci0653` are monotone. -/
theorem ci0653CutT3_mono : Monotone ci0653CutT3 :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The T3 shard of `ci0653` passes. -/
theorem ci0653_hT3 : ∀ k < 1,
    TSPCheck.T3.rangeFloat ⟨4, 1/20, 1/2, 1/200, 1/25, 12⟩ (ci0653CutT3 k) (ci0653CutT3 (k + 1))
      (ci0653BT3 k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.T3h4.s0

/-- The sum of the T3 bounds of `ci0653` is at least `4249070393931715888639 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumT3 :
    (4249070393931715888639 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ci0653BT3 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T3 bound of `ci0653` (Proposition 8.18 (`prop:cells3`)). -/
theorem ci0653_T3 : ∃ C : T3Cells kappa0 c0, (4249070393931715888639 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T3Cells_of_rangesFloat ⟨4, 1/20, 1/2, 1/200, 1/25, 12⟩ 1 ci0653CutT3 ci0653BT3 ci0653CutT3_mono
      ci0653_hT3
  exact ⟨C, le_trans ci0653_sumT3 hC⟩

/-- Cuts of the A shards of `ci0653` (Proposition 8.24 (`prop:gapcells`) with (8.15) on gap h =
2^-6, slices 0 to 19). -/
def ci0653CutA (k : ℕ) : ℕ :=
  List.getD
    [0, 35200] k 35200

/-- Bounds of the A shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BA (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4534154209841635805] k 0)

/-- The cuts of the A shards of `ci0653` are monotone. -/
theorem ci0653CutA_mono : Monotone ci0653CutA :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The A shard of `ci0653` passes. -/
theorem ci0653_hA : ∀ k < 1,
    TSPCheck.GapFast.blockLevelsFloat ⟨4, 40, 44, 48, 6, 20, 30, [(7, 128)]⟩ (ci0653CutA k)
      (ci0653CutA (k + 1)) 0 (TSPCheck.Gap.nlev ⟨4, 40, 44, 48, 6, 20, 30, [(7, 128)]⟩) (ci0653BA k)
      = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.Ah6.s0

/-- The sum of the A bounds of `ci0653` is at least `136145034290582643213 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumA :
    (136145034290582643213 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ci0653BA k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The A bound of `ci0653` (Proposition 8.24 (`prop:gapcells`) with (8.15)). -/
theorem ci0653_A : ∃ C : GapData kappa0 c0, (136145034290582643213 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    GapData_of_fastBlocksFloat ⟨4, 40, 44, 48, 6, 20, 30, [(7, 128)]⟩ 1 ci0653CutA ci0653BA
      ci0653CutA_mono ci0653_hA
  exact ⟨C, le_trans ci0653_sumA hC⟩

/-- Cuts of the M shards of `ci0653` (Proposition 8.32 (`prop:Mcells`) on M h = 2^-3, 15 levels, θ =
0.04). -/
def ci0653CutM (k : ℕ) : ℕ :=
  List.getD
    [0, 56, 112] k 112

/-- Bounds of the M shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BM (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4537477188735476571, 4537533061920786852] k 0)

/-- The cuts of the M shards of `ci0653` are monotone. -/
theorem ci0653CutM_mono : Monotone ci0653CutM :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 2 M shards of `ci0653` pass. -/
theorem ci0653_hM : ∀ k < 2,
    TSPCheck.Mbar.rangeFast ⟨3, 3, 1/50, 15, 1/25, 400⟩ (ci0653CutM k) (ci0653CutM (k + 1))
      (ci0653BM k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.Mh3.s0
  · exact TSPShardsSmall.Lower.Mh3.s1

/-- The sum of the M bounds of `ci0653` is at least `466471221554466999295 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumM :
    (466471221554466999295 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 2, WP_N11.fval (ci0653BM k) :=
  sum_fval_ge _ _ (fun _ => rfl) 2 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The M bound of `ci0653` (Proposition 8.32 (`prop:Mcells`)). -/
theorem ci0653_M : ∃ C : MCells kappa0 c0, (466471221554466999295 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    WP_N8b.MCells_of_rangesFast ⟨3, 3, 1/50, 15, 1/25, 400⟩ 2 ci0653CutM ci0653BM ci0653CutM_mono
      ci0653_hM
  exact ⟨C, le_trans ci0653_sumM hC⟩

/-- Cuts of the W shards of `ci0653` (Proposition 8.47 (`prop:cells4`) on W n = 10). -/
def ci0653CutW (k : ℕ) : ℕ :=
  List.getD
    [0, 100] k 100

/-- Bounds of the W shards of `ci0653`, as bit patterns of doubles. -/
def ci0653BW (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4545523914623308808] k 0)

/-- The cuts of the W shards of `ci0653` are monotone. -/
theorem ci0653CutW_mono : Monotone ci0653CutW :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The W shard of `ci0653` passes. -/
theorem ci0653_hW : ∀ k < 1,
    TSPCheck.WFast.rangeFloat ⟨10, 2, 2, 3/25, 103/100, 2⟩ (ci0653CutW k) (ci0653CutW (k + 1))
      (ci0653BW k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsSmall.Lower.Wn10.s0

/-- The sum of the W bounds of `ci0653` is at least `798987914925748362107 / 10^25` (exact in
natural numbers). -/
theorem ci0653_sumW :
    (798987914925748362107 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ci0653BW k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The W bound of `ci0653` (Proposition 8.47 (`prop:cells4`)). -/
theorem ci0653_W : (798987914925748362107 : ℝ) / 10 ^ 25 ≤ W_def kappa0 c0 :=
  le_trans ci0653_sumW (
    W_def_ge_of_rangesFast ⟨10, 2, 2, 3/25, 103/100, 2⟩ 1 ci0653CutW ci0653BW ci0653CutW_mono
      ci0653_hW)

/-- The constant of `ci0653` (Theorem 8.49 with the bounds of the shards): `653 / 1000 ≤ 15/8 κ₀ +
c₀ - (J + 10^-20)/2 + ...`, which gives `B = 0.6537014517`. -/
theorem ci0653_value : (653 : ℝ) / 1000 ≤ 15 / 8 * kappa0 + c0 -
    ((5933641421250072101045703 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20) / 2 +
      ((146360900001755358385002 : ℝ) / 10 ^ 25 +
        (26823652642003585622187 : ℝ) / 10 ^ 25 +
        (4249070393931715888639 : ℝ) / 10 ^ 25 +
        (136145034290582643213 : ℝ) / 10 ^ 25 +
        (466471221554466999295 : ℝ) / 10 ^ 25 +
        (798987914925748362107 : ℝ) / 10 ^ 25) := by
  norm_num [kappa0, c0]

/-- Eventual form of `ci0653`: `653 / 1000 - ε ≤ E L_n / √n` for all large `n`, from the shards by
`eventually_lower_B5_of_bounds`. -/
theorem ci0653_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    (653 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5_of_bounds ci0653_J ci0653_T ci0653_T2 ci0653_T3 ci0653_A ci0653_M ci0653_W
    (by linarith [ci0653_value])

/-- L form of `ci0653`: `653 / 1000 ≤ β` for every BHH constant `β`, from the eventual form. -/
theorem ci0653_lower (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (653 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ ci0653_eventually

end TSPConstant.WP_N10c
-- END gen_shards ci0653 data

namespace TSPMain

open Filter

/-- CI, milestone M1, eventual form: `0.64 - ε ≤ E L_n / √n` for all large `n`. -/
theorem expectedTourLength_ge_064 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (64 : ℝ) / 100 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  -- BEGIN gen_shards ci064 proof
  exact TSPConstant.WP_N10.ci064_eventually
  -- END gen_shards ci064 proof

/-- CI, milestone M1: `0.64 ≤ β` with no hypothesis, from the eventual form. -/
theorem lower_064 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (64 : ℝ) / 100 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_064

end TSPMain
