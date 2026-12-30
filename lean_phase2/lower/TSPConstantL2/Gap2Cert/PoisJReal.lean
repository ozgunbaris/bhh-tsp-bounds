/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.PoissonBridge

/-!
# G12: `J`, the masses `v_ab` and their derivatives as sums of products of one-mean factors

The rules of `gap2/verified_proto/vp_poisson.py` (task A1) in real numbers. The one-mean factors
are the point factors `ptF i k A` (`pw`, `dpw`, `d2pw` for `i = 0, 1, 2`) and the tail factors
`tlF i m A` (`ptail`, `dtail`, `d2tail`); `tlF i m - tlF i (m + 1) = ptF i m` (`tlF_sub_succ`).

* `Gs iU ia ib N m₂ m₃ a b U = Σ_{k<N} ptF iU k U · tlF ia (m₂ - k) a · tlF ib (m₃ - k) b`
  (plus `tlF iU N U` when `ia = ib = 0`) does not depend on `N ≥ max m₂ m₃` (`Gs_eq`); with
  `N = max m₂ m₃` it gives `Jexp` and its nine partial derivatives of `PoissonJ.lean`
  (`Jexp_eq_JF` to `JUU_eq_JF`).
* The Möbius differences of `Gs` in the thresholds are the sums `T10`, `T01`, `T11` of
  `vp_poisson._vpart` (`Gs_dec2`, `Gs_dec3`, `Gs_dec23`, collected in `mob_JF`), so `v_ab`
  (`vexp`) and all its derivatives are such sums with nonnegative point and tail factors.
* A derivative in `a` or `b` of `Gs` lowers a tail factor to a point factor (`Gs_shift_a`,
  `Gs_shift_b`, `Gs_shift_ab`); a derivative in `U` is the Möbius difference in both thresholds
  (`Gs_shift_U`, by summation by parts). So `∂J/∂a = v₁₀`, `∂J/∂b = v₀₁`, `∂J/∂U = v₁₀ + v₀₁ + v₁₁`
  and the second derivatives are the sums used by `J_hess_tabs`.
* Box rules for one mean: `ptail m` is nondecreasing on `[0, ∞)`, `pw · k` is nondecreasing on
  `[0, k]` and nonincreasing on `[k, ∞)`, so `pw x k ≤ pw k k` (`pw_le_mode`);
  `dpw (k+1) x = pw x k ((k+1) - x)/(k+1)` and `d2pw` in the form of `pois_tab_iv`.
* `Jexp` is nondecreasing in each mean on `[0, ∞)³` (`Jexp_box`), the corner rule of `J_tabs`.
-/

open Set

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

/-! ## The one-mean factors -/

/-- The point factors `pw`, `dpw`, `d2pw` (`i = 0, 1, ≥ 2`). -/
def ptF : ℕ → ℕ → ℝ → ℝ
  | 0, k, A => pw A k
  | 1, k, A => dpw k A
  | _ + 2, k, A => d2pw k A

/-- The tail factors `ptail`, `dtail`, `d2tail` (`i = 0, 1, ≥ 2`). -/
def tlF : ℕ → ℕ → ℝ → ℝ
  | 0, m, A => ptail m A
  | 1, m, A => dtail m A
  | _ + 2, m, A => d2tail m A

theorem tlF_sub_succ (i m : ℕ) (A : ℝ) : tlF i m A - tlF i (m + 1) A = ptF i m A := by
  match i with
  | 0 => simp only [tlF, ptF, ptail, Finset.sum_range_succ]; ring
  | 1 => cases m <;> simp [tlF, ptF, dtail, dpw]
  | i + 2 => cases m <;> simp [tlF, ptF, d2tail, d2pw]

theorem tlF_zero_eq (i : ℕ) (A : ℝ) : tlF i 0 A = if i = 0 then 1 else 0 := by
  match i with
  | 0 => simp [tlF, ptail_zero]
  | 1 => simp [tlF, dtail]
  | i + 2 => simp [tlF, d2tail]

/-- A tail factor of order `i + 1 ≤ 2` is the point factor of order `i` one index lower. -/
theorem tlF_succ_shift {i : ℕ} (hi : i ≤ 1) (m : ℕ) (A : ℝ) :
    tlF (i + 1) m A = if m = 0 then 0 else ptF i (m - 1) A := by
  interval_cases i <;> cases m <;> simp [tlF, ptF, dtail, d2tail]

/-- The point factor of order `i + 1 ≤ 2` is the backward difference of the order `i`. -/
theorem ptF_succ_eq {i : ℕ} (hi : i ≤ 1) (k : ℕ) (A : ℝ) :
    ptF (i + 1) k A = (if k = 0 then 0 else ptF i (k - 1) A) - ptF i k A := by
  interval_cases i <;> cases k <;> simp [ptF, dpw, d2pw]

theorem ptF_zero_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ ptF 0 k A := pw_nonneg hA k

theorem ptail_nonneg' {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : 0 ≤ ptail m A :=
  ptail_nonneg ⟨A, hA⟩ m

theorem ptail_le_one {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : ptail m A ≤ 1 := by
  unfold ptail
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) => pw_nonneg hA j]

theorem tlF_zero_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : 0 ≤ tlF 0 m A := ptail_nonneg' hA m

/-! ## The sums `Gs`, `T10`, `T01`, `T11` -/

/-- `Σ_{k<N} ptF iU k U · tlF ia (m₂ - k) a · tlF ib (m₃ - k) b`, plus `tlF iU N U` when
`ia = ib = 0`. -/
def Gs (iU ia ib N m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - k) b +
    if ia = 0 ∧ ib = 0 then tlF iU N U else 0

/-- `Σ_{k<m₂} ptF iU k U · ptF ia (m₂ - 1 - k) a · tlF ib (m₃ - k) b` (`_vpart` for `v₁₀`). -/
def T10 (iU ia ib m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m2, ptF iU k U * ptF ia (m2 - 1 - k) a * tlF ib (m3 - k) b

/-- `Σ_{k<m₃} ptF iU k U · tlF ia (m₂ - k) a · ptF ib (m₃ - 1 - k) b` (`_vpart` for `v₀₁`). -/
def T01 (iU ia ib m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m3, ptF iU k U * tlF ia (m2 - k) a * ptF ib (m3 - 1 - k) b

/-- `Σ_{k<min m₂ m₃} ptF iU k U · ptF ia (m₂ - 1 - k) a · ptF ib (m₃ - 1 - k) b` (`v₁₁`). -/
def T11 (iU ia ib m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (min m2 m3), ptF iU k U * ptF ia (m2 - 1 - k) a * ptF ib (m3 - 1 - k) b

theorem Gs_succ {iU ia ib N m2 m3 : ℕ} (h2 : m2 ≤ N) (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs iU ia ib (N + 1) m2 m3 a b U = Gs iU ia ib N m2 m3 a b U := by
  unfold Gs
  rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le h2, Nat.sub_eq_zero_of_le h3,
    tlF_zero_eq, tlF_zero_eq]
  have ht := tlF_sub_succ iU N U
  by_cases h : ia = 0 ∧ ib = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [if_true, and_self, mul_one]
    linarith
  · rw [if_neg h, if_neg h]
    have : (if ia = 0 then (1 : ℝ) else 0) * (if ib = 0 then 1 else 0) = 0 := by
      by_cases ha : ia = 0
      · have hb : ib ≠ 0 := fun hb => h ⟨ha, hb⟩
        simp [hb]
      · simp [ha]
    rw [mul_assoc, this]
    ring

/-- `Gs` does not depend on `N ≥ max m₂ m₃`. -/
theorem Gs_eq {iU ia ib N N' m2 m3 : ℕ} (h2 : m2 ≤ N) (h3 : m3 ≤ N) (hN : N ≤ N') (a b U : ℝ) :
    Gs iU ia ib N' m2 m3 a b U = Gs iU ia ib N m2 m3 a b U := by
  induction N', hN using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Gs_succ (h2.trans hn) (h3.trans hn), ih]

theorem tlF_pred_sub (i m k : ℕ) (A : ℝ) :
    tlF i (m - 1 - k) A - tlF i (m - k) A = if k < m then ptF i (m - 1 - k) A else 0 := by
  split_ifs with hk
  · have e : m - k = m - 1 - k + 1 := by omega
    rw [e, tlF_sub_succ]
  · rw [show m - 1 - k = 0 by omega, show m - k = 0 by omega, sub_self]

theorem sum_range_ite_lt {f : ℕ → ℝ} {m N : ℕ} (h : m ≤ N) :
    ∑ k ∈ Finset.range N, (if k < m then f k else 0) = ∑ k ∈ Finset.range m, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **The Möbius difference in `m₂`** is `T10`. -/
theorem Gs_dec2 {iU ia ib N m2 m3 : ℕ} (h2 : m2 ≤ N) (a b U : ℝ) :
    Gs iU ia ib N (m2 - 1) m3 a b U - Gs iU ia ib N m2 m3 a b U = T10 iU ia ib m2 m3 a b U := by
  unfold Gs T10
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rw [← sum_range_ite_lt h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := tlF_pred_sub ia m2 k a
  split_ifs at this ⊢ with hk
  · rw [← this]; ring
  · have e : tlF ia (m2 - 1 - k) a = tlF ia (m2 - k) a := by linarith
    rw [e]; ring

/-- **The Möbius difference in `m₃`** is `T01`. -/
theorem Gs_dec3 {iU ia ib N m2 m3 : ℕ} (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs iU ia ib N m2 (m3 - 1) a b U - Gs iU ia ib N m2 m3 a b U = T01 iU ia ib m2 m3 a b U := by
  unfold Gs T01
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rw [← sum_range_ite_lt h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := tlF_pred_sub ib m3 k b
  split_ifs at this ⊢ with hk
  · rw [← this]; ring
  · have e : tlF ib (m3 - 1 - k) b = tlF ib (m3 - k) b := by linarith
    rw [e]; ring

/-- **The Möbius difference in both thresholds** is `T11`. -/
theorem Gs_dec23 {iU ia ib N m2 m3 : ℕ} (h2 : m2 ≤ N) (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs iU ia ib N (m2 - 1) (m3 - 1) a b U - Gs iU ia ib N (m2 - 1) m3 a b U -
        Gs iU ia ib N m2 (m3 - 1) a b U + Gs iU ia ib N m2 m3 a b U =
      T11 iU ia ib m2 m3 a b U := by
  unfold Gs T11
  have hm : min m2 m3 ≤ N := (min_le_left _ _).trans h2
  rw [← sum_range_ite_lt hm]
  have key : ∀ k ∈ Finset.range N,
      ptF iU k U * tlF ia (m2 - 1 - k) a * tlF ib (m3 - 1 - k) b -
          ptF iU k U * tlF ia (m2 - 1 - k) a * tlF ib (m3 - k) b -
          ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - 1 - k) b +
          ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - k) b =
        if k < min m2 m3 then ptF iU k U * ptF ia (m2 - 1 - k) a * ptF ib (m3 - 1 - k) b
        else 0 := by
    intro k _
    have ha := tlF_pred_sub ia m2 k a
    have hb := tlF_pred_sub ib m3 k b
    have e : ptF iU k U * tlF ia (m2 - 1 - k) a * tlF ib (m3 - 1 - k) b -
          ptF iU k U * tlF ia (m2 - 1 - k) a * tlF ib (m3 - k) b -
          ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - 1 - k) b +
          ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - k) b =
        ptF iU k U * (tlF ia (m2 - 1 - k) a - tlF ia (m2 - k) a) *
          (tlF ib (m3 - 1 - k) b - tlF ib (m3 - k) b) := by ring
    rw [e, ha, hb]
    by_cases h2' : k < m2 <;> by_cases h3' : k < m3 <;> simp [h2', h3', lt_min_iff]
  rw [← Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ## Shifts: derivatives of `Gs` -/

/-- A derivative in `a`: `Gs iU (ia + 1) ib = T10 iU ia ib`. -/
theorem Gs_shift_a {iU ia ib N m2 m3 : ℕ} (hia : ia ≤ 1) (h2 : m2 ≤ N) (a b U : ℝ) :
    Gs iU (ia + 1) ib N m2 m3 a b U = T10 iU ia ib m2 m3 a b U := by
  unfold Gs T10
  rw [if_neg (by omega), add_zero, ← sum_range_ite_lt h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tlF_succ_shift hia]
  by_cases hk : k < m2
  · rw [if_neg (by omega), if_pos hk, show m2 - k - 1 = m2 - 1 - k by omega]
  · rw [if_pos (by omega), if_neg hk]; ring

/-- A derivative in `b`: `Gs iU ia (ib + 1) = T01 iU ia ib`. -/
theorem Gs_shift_b {iU ia ib N m2 m3 : ℕ} (hib : ib ≤ 1) (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs iU ia (ib + 1) N m2 m3 a b U = T01 iU ia ib m2 m3 a b U := by
  unfold Gs T01
  rw [if_neg (by omega), add_zero, ← sum_range_ite_lt h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tlF_succ_shift hib]
  by_cases hk : k < m3
  · rw [if_neg (by omega), if_pos hk, show m3 - k - 1 = m3 - 1 - k by omega]
  · rw [if_pos (by omega), if_neg hk]; ring

/-- Derivatives in `a` and `b`: `Gs iU (ia + 1) (ib + 1) = T11 iU ia ib`. -/
theorem Gs_shift_ab {iU ia ib N m2 m3 : ℕ} (hia : ia ≤ 1) (hib : ib ≤ 1) (h2 : m2 ≤ N)
    (a b U : ℝ) : Gs iU (ia + 1) (ib + 1) N m2 m3 a b U = T11 iU ia ib m2 m3 a b U := by
  unfold Gs T11
  rw [if_neg (by omega), add_zero, ← sum_range_ite_lt ((min_le_left _ _).trans h2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tlF_succ_shift hia, tlF_succ_shift hib]
  by_cases hk : k < min m2 m3
  · rw [lt_min_iff] at hk
    rw [if_neg (by omega), if_neg (by omega), if_pos (lt_min hk.1 hk.2),
      show m2 - k - 1 = m2 - 1 - k by omega, show m3 - k - 1 = m3 - 1 - k by omega]
  · rw [if_neg hk]
    rw [lt_min_iff, not_and_or] at hk
    rcases hk with hk | hk
    · rw [if_pos (by omega)]; ring
    · rw [if_pos (show m3 - k = 0 by omega)]; ring

/-- Summation by parts for `q k = p (k - 1) - p k` (`p (-1) = 0`). -/
theorem sum_parts (F p q : ℕ → ℝ) (hq : ∀ k, q k = (if k = 0 then 0 else p (k - 1)) - p k) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, q k * F k =
      ∑ k ∈ Finset.range N, p k * (F (k + 1) - F k) - (if N = 0 then 0 else p (N - 1) * F N)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_parts F p q hq N, hq N]
    cases N with
    | zero => simp; ring
    | succ n => simp only [Nat.add_one_sub_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        if_false]; ring

/-- A derivative in `U`: `Gs (iU + 1) 0 0` is the difference of `Gs iU 0 0` at both thresholds
lowered by one and at `(m₂, m₃)`. -/
theorem Gs_shift_U {iU N m2 m3 : ℕ} (hiU : iU ≤ 1) (h2 : m2 ≤ N) (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs (iU + 1) 0 0 N m2 m3 a b U =
      Gs iU 0 0 N (m2 - 1) (m3 - 1) a b U - Gs iU 0 0 N m2 m3 a b U := by
  set F : ℕ → ℝ := fun k => tlF 0 (m2 - k) a * tlF 0 (m3 - k) b with hF
  have hpar := sum_parts F (fun k => ptF iU k U) (fun k => ptF (iU + 1) k U)
    (fun k => ptF_succ_eq hiU k U) N
  have hFN : F N = 1 := by
    simp only [hF, Nat.sub_eq_zero_of_le h2, Nat.sub_eq_zero_of_le h3, tlF_zero_eq, if_true,
      mul_one]
  unfold Gs
  simp only [and_self, if_true]
  have e1 : ∑ k ∈ Finset.range N, ptF (iU + 1) k U * tlF 0 (m2 - k) a * tlF 0 (m3 - k) b =
      ∑ k ∈ Finset.range N, ptF (iU + 1) k U * F k :=
    Finset.sum_congr rfl fun k _ => by simp only [hF]; ring
  have e2 : ∑ k ∈ Finset.range N, ptF iU k U * tlF 0 (m2 - 1 - k) a * tlF 0 (m3 - 1 - k) b -
      ∑ k ∈ Finset.range N, ptF iU k U * tlF 0 (m2 - k) a * tlF 0 (m3 - k) b =
      ∑ k ∈ Finset.range N, ptF iU k U * (F (k + 1) - F k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, show m2 - (k + 1) = m2 - 1 - k by omega, show m3 - (k + 1) = m3 - 1 - k by omega]
    ring
  rw [e1, hpar, tlF_succ_shift hiU, hFN, mul_one]
  have e3 : ∀ x y z : ℝ, x + z - (y + z) = x - y := fun x y z => by ring
  rw [e3, e2]
  split_ifs <;> ring

/-! ## `Jexp` and its derivatives as `Gs` -/

/-- `Gs` with `N = max m₂ m₃`. -/
def JF (iU ia ib m2 m3 : ℕ) (a b U : ℝ) : ℝ := Gs iU ia ib (max m2 m3) m2 m3 a b U

theorem Jexp_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jexp m2 m3 a b U = JF 0 0 0 m2 m3 a b U := by
  simp [JF, Gs, Jexp, ptF, tlF]

theorem Jda_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jda m2 m3 a b U = JF 0 1 0 m2 m3 a b U := by
  simp [JF, Gs, Jda, ptF, tlF]

theorem Jdb_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jdb m2 m3 a b U = JF 0 0 1 m2 m3 a b U := by
  simp [JF, Gs, Jdb, ptF, tlF]

theorem JdU_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : JdU m2 m3 a b U = JF 1 0 0 m2 m3 a b U := by
  simp [JF, Gs, JdU, ptF, tlF]

theorem Jaa_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jaa m2 m3 a b U = JF 0 2 0 m2 m3 a b U := by
  simp [JF, Gs, Jaa, ptF, tlF]

theorem Jab_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jab m2 m3 a b U = JF 0 1 1 m2 m3 a b U := by
  simp [JF, Gs, Jab, ptF, tlF]

theorem JaU_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : JaU m2 m3 a b U = JF 1 1 0 m2 m3 a b U := by
  simp [JF, Gs, JaU, ptF, tlF]

theorem Jbb_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : Jbb m2 m3 a b U = JF 0 0 2 m2 m3 a b U := by
  simp [JF, Gs, Jbb, ptF, tlF]

theorem JbU_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : JbU m2 m3 a b U = JF 1 0 1 m2 m3 a b U := by
  simp [JF, Gs, JbU, ptF, tlF]

theorem JUU_eq_JF (m2 m3 : ℕ) (a b U : ℝ) : JUU m2 m3 a b U = JF 2 0 0 m2 m3 a b U := by
  simp [JF, Gs, JUU, ptF, tlF]

theorem JF_eq_Gs3 {iU ia ib m2 m3 : ℕ} (h2 : m2 ≤ 3) (h3 : m3 ≤ 3) (a b U : ℝ) :
    JF iU ia ib m2 m3 a b U = Gs iU ia ib 3 m2 m3 a b U :=
  (Gs_eq (le_max_left _ _) (le_max_right _ _) (max_le h2 h3) a b U).symm

/-- The value of a Möbius coefficient: `JF` itself for `ab = 00`, else `T10`, `T01`, `T11`. -/
def vT (iU ia ib : ℕ) : Bool → Bool → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | false, false => JF iU ia ib
  | true, false => T10 iU ia ib
  | false, true => T01 iU ia ib
  | true, true => T11 iU ia ib

/-- **The Möbius coefficients of `JF` at the counts `n₂, n₃`** (thresholds `3 - n`). -/
theorem mob_JF (iU ia ib n2 n3 : ℕ) (e2 e3 : Bool) (a b U : ℝ) :
    mob (fun n2 n3 => JF iU ia ib (3 - n2) (3 - n3) a b U) n2 n3 e2 e3 =
      vT iU ia ib e2 e3 (3 - n2) (3 - n3) a b U := by
  have s2 : 3 - (n2 + 1) = 3 - n2 - 1 := by omega
  have s3 : 3 - (n3 + 1) = 3 - n3 - 1 := by omega
  have l2 : 3 - n2 ≤ 3 := Nat.sub_le 3 n2
  have l3 : 3 - n3 ≤ 3 := Nat.sub_le 3 n3
  have l2' : 3 - n2 - 1 ≤ 3 := by omega
  have l3' : 3 - n3 - 1 ≤ 3 := by omega
  cases e2 <;> cases e3 <;> simp only [mob, vT, s2, s3]
  · rw [JF_eq_Gs3 l2 l3', JF_eq_Gs3 l2 l3]; exact Gs_dec3 l3 a b U
  · rw [JF_eq_Gs3 l2' l3, JF_eq_Gs3 l2 l3]; exact Gs_dec2 l2 a b U
  · rw [JF_eq_Gs3 l2' l3', JF_eq_Gs3 l2' l3, JF_eq_Gs3 l2 l3', JF_eq_Gs3 l2 l3]
    exact Gs_dec23 l2 l3 a b U

/-- `vexp` is the Möbius coefficient of `JF 0 0 0`. -/
theorem vexp_eq_vT (n2 n3 : ℕ) (e2 e3 : Bool) (a b U : ℝ) :
    vexp n2 n3 a b U e2 e3 = vT 0 0 0 e2 e3 (3 - n2) (3 - n3) a b U := by
  rw [← mob_JF]
  unfold vexp JexpN
  simp only [Jexp_eq_JF]

/-! ## The derivatives of `J` as sums -/

theorem JF_010 (m2 m3 : ℕ) (a b U : ℝ) : JF 0 1 0 m2 m3 a b U = T10 0 0 0 m2 m3 a b U :=
  Gs_shift_a (by norm_num) (le_max_left _ _) a b U

theorem JF_001 (m2 m3 : ℕ) (a b U : ℝ) : JF 0 0 1 m2 m3 a b U = T01 0 0 0 m2 m3 a b U :=
  Gs_shift_b (by norm_num) (le_max_right _ _) a b U

theorem JF_011 (m2 m3 : ℕ) (a b U : ℝ) : JF 0 1 1 m2 m3 a b U = T11 0 0 0 m2 m3 a b U :=
  Gs_shift_ab (by norm_num) (by norm_num) (le_max_left _ _) a b U

theorem JF_020 (m2 m3 : ℕ) (a b U : ℝ) : JF 0 2 0 m2 m3 a b U = T10 0 1 0 m2 m3 a b U :=
  Gs_shift_a (ia := 1) le_rfl (le_max_left _ _) a b U

theorem JF_002 (m2 m3 : ℕ) (a b U : ℝ) : JF 0 0 2 m2 m3 a b U = T01 0 0 1 m2 m3 a b U :=
  Gs_shift_b (ib := 1) le_rfl (le_max_right _ _) a b U

theorem JF_110 (m2 m3 : ℕ) (a b U : ℝ) : JF 1 1 0 m2 m3 a b U = T10 1 0 0 m2 m3 a b U :=
  Gs_shift_a (by norm_num) (le_max_left _ _) a b U

theorem JF_101 (m2 m3 : ℕ) (a b U : ℝ) : JF 1 0 1 m2 m3 a b U = T01 1 0 0 m2 m3 a b U :=
  Gs_shift_b (by norm_num) (le_max_right _ _) a b U

/-- The sum `T10 + T01 + T11` of the three Möbius differences. -/
def T3 (iU ia ib m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  T10 iU ia ib m2 m3 a b U + T01 iU ia ib m2 m3 a b U + T11 iU ia ib m2 m3 a b U

theorem Gs_pred_sub {iU ia ib N m2 m3 : ℕ} (h2 : m2 ≤ N) (h3 : m3 ≤ N) (a b U : ℝ) :
    Gs iU ia ib N (m2 - 1) (m3 - 1) a b U - Gs iU ia ib N m2 m3 a b U =
      T3 iU ia ib m2 m3 a b U := by
  have d2 := Gs_dec2 (iU := iU) (ia := ia) (ib := ib) (m3 := m3) h2 a b U
  have d3 := Gs_dec3 (iU := iU) (ia := ia) (ib := ib) (m2 := m2) h3 a b U
  have d23 := Gs_dec23 (iU := iU) (ia := ia) (ib := ib) h2 h3 a b U
  unfold T3
  linarith

theorem JF_100 (m2 m3 : ℕ) (a b U : ℝ) : JF 1 0 0 m2 m3 a b U = T3 0 0 0 m2 m3 a b U := by
  unfold JF
  rw [Gs_shift_U (iU := 0) (by norm_num) (le_max_left _ _) (le_max_right _ _)]
  exact Gs_pred_sub (le_max_left _ _) (le_max_right _ _) a b U

theorem JF_200 (m2 m3 : ℕ) (a b U : ℝ) : JF 2 0 0 m2 m3 a b U = T3 1 0 0 m2 m3 a b U := by
  unfold JF
  rw [Gs_shift_U (iU := 1) le_rfl (le_max_left _ _) (le_max_right _ _)]
  exact Gs_pred_sub (le_max_left _ _) (le_max_right _ _) a b U

/-! ## Signs and the corner rule for `J` -/

theorem T10_nonneg {m2 m3 : ℕ} {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) :
    0 ≤ T10 0 0 0 m2 m3 a b U :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pw_nonneg hU _) (pw_nonneg ha _))
    (ptail_nonneg' hb _)

theorem T01_nonneg {m2 m3 : ℕ} {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) :
    0 ≤ T01 0 0 0 m2 m3 a b U :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pw_nonneg hU _) (ptail_nonneg' ha _))
    (pw_nonneg hb _)

theorem T11_nonneg {m2 m3 : ℕ} {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) :
    0 ≤ T11 0 0 0 m2 m3 a b U :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pw_nonneg hU _) (pw_nonneg ha _))
    (pw_nonneg hb _)

theorem monotoneOn_Ici_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : ∀ x, 0 < x → 0 ≤ f' x) : MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact h0 x hx

theorem Jexp_mono_a (m2 m3 : ℕ) {b U : ℝ} (hb : 0 ≤ b) (hU : 0 ≤ U) :
    MonotoneOn (fun x => Jexp m2 m3 x b U) (Ici 0) := by
  refine monotoneOn_Ici_of_deriv (f' := fun x => Jda m2 m3 x b U) (fun x => ?_) (fun x hx => ?_)
  · have h := hasDerivAt_Jexp_comp (hasDerivAt_id x) (hasDerivAt_const x b) (hasDerivAt_const x U)
      m2 m3
    simpa using h
  · rw [Jda_eq_JF, JF_010]; exact T10_nonneg hx.le hb hU

theorem Jexp_mono_b (m2 m3 : ℕ) {a U : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U) :
    MonotoneOn (fun x => Jexp m2 m3 a x U) (Ici 0) := by
  refine monotoneOn_Ici_of_deriv (f' := fun x => Jdb m2 m3 a x U) (fun x => ?_) (fun x hx => ?_)
  · have h := hasDerivAt_Jexp_comp (hasDerivAt_const x a) (hasDerivAt_id x) (hasDerivAt_const x U)
      m2 m3
    simpa using h
  · rw [Jdb_eq_JF, JF_001]; exact T01_nonneg ha hx.le hU

theorem Jexp_mono_U (m2 m3 : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MonotoneOn (fun x => Jexp m2 m3 a b x) (Ici 0) := by
  refine monotoneOn_Ici_of_deriv (f' := fun x => JdU m2 m3 a b x) (fun x => ?_) (fun x hx => ?_)
  · have h := hasDerivAt_Jexp_comp (hasDerivAt_const x a) (hasDerivAt_const x b) (hasDerivAt_id x)
      m2 m3
    simpa using h
  · rw [JdU_eq_JF, JF_100]
    unfold T3
    have := T10_nonneg (m2 := m2) (m3 := m3) ha hb hx.le
    have := T01_nonneg (m2 := m2) (m3 := m3) ha hb hx.le
    have := T11_nonneg (m2 := m2) (m3 := m3) ha hb hx.le
    linarith

theorem Jexp_nonneg {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    0 ≤ Jexp m2 m3 a b U := by
  unfold Jexp
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pw_nonneg hU k)
    (ptail_nonneg' ha _)) (ptail_nonneg' hb _)) (ptail_nonneg' hU _)

theorem prodPoisson_le_one (a b U : NNReal) (s : Set (ℕ × ℕ × ℕ)) :
    ((ProbabilityTheory.poissonMeasure a).prod
      ((ProbabilityTheory.poissonMeasure b).prod (ProbabilityTheory.poissonMeasure U))) s ≤ 1 :=
  MeasureTheory.prob_le_one

/-- `J` is a probability (`prodPoisson_eq_Jexp`), so at most `1`. -/
theorem Jexp_le_one {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    Jexp m2 m3 a b U ≤ 1 :=
  calc Jexp m2 m3 a b U = _ := (prodPoisson_eq_Jexp ⟨a, ha⟩ ⟨b, hb⟩ ⟨U, hU⟩ m2 m3).symm
    _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((prodPoisson_le_one _ _ _ _).trans_eq ENNReal.ofReal_one.symm)

theorem T3_le_one {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    T3 0 0 0 m2 m3 a b U ≤ 1 := by
  have h2 : m2 ≤ max m2 m3 := le_max_left _ _
  have h3 : m3 ≤ max m2 m3 := le_max_right _ _
  rw [← Gs_pred_sub h2 h3,
    Gs_eq (N := max (m2 - 1) (m3 - 1)) (le_max_left _ _) (le_max_right _ _) (by omega)]
  have e : ∀ n2 n3, Gs 0 0 0 (max n2 n3) n2 n3 a b U = Jexp n2 n3 a b U :=
    fun n2 n3 => (Jexp_eq_JF n2 n3 a b U).symm
  rw [e, e]
  linarith [Jexp_le_one ha hb hU (m2 - 1) (m3 - 1), Jexp_nonneg ha hb hU m2 m3]

theorem T10_le_one {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    T10 0 0 0 m2 m3 a b U ≤ 1 := by
  have := T3_le_one ha hb hU m2 m3
  unfold T3 at this
  linarith [T01_nonneg (m2 := m2) (m3 := m3) ha hb hU, T11_nonneg (m2 := m2) (m3 := m3) ha hb hU]

theorem T01_le_one {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    T01 0 0 0 m2 m3 a b U ≤ 1 := by
  have := T3_le_one ha hb hU m2 m3
  unfold T3 at this
  linarith [T10_nonneg (m2 := m2) (m3 := m3) ha hb hU, T11_nonneg (m2 := m2) (m3 := m3) ha hb hU]

theorem T11_le_one {a b U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U) (m2 m3 : ℕ) :
    T11 0 0 0 m2 m3 a b U ≤ 1 := by
  have := T3_le_one ha hb hU m2 m3
  unfold T3 at this
  linarith [T10_nonneg (m2 := m2) (m3 := m3) ha hb hU, T01_nonneg (m2 := m2) (m3 := m3) ha hb hU]

/-- **The corner rule of `J_tabs`**: over a box of nonnegative means `J` lies between its values
at the two corners. -/
theorem Jexp_box (m2 m3 : ℕ) {La Ha Lb Hb LU HU a b U : ℝ} (hLa : 0 ≤ La) (hLb : 0 ≤ Lb)
    (hLU : 0 ≤ LU) (ha : a ∈ Icc La Ha) (hb : b ∈ Icc Lb Hb) (hU : U ∈ Icc LU HU) :
    Jexp m2 m3 La Lb LU ≤ Jexp m2 m3 a b U ∧ Jexp m2 m3 a b U ≤ Jexp m2 m3 Ha Hb HU := by
  have a0 : 0 ≤ a := hLa.trans ha.1
  have b0 : 0 ≤ b := hLb.trans hb.1
  have U0 : 0 ≤ U := hLU.trans hU.1
  have Ha0 : 0 ≤ Ha := a0.trans ha.2
  have Hb0 : 0 ≤ Hb := b0.trans hb.2
  constructor
  · calc Jexp m2 m3 La Lb LU ≤ Jexp m2 m3 a Lb LU :=
          Jexp_mono_a m2 m3 hLb hLU (mem_Ici.2 hLa) (mem_Ici.2 a0) ha.1
      _ ≤ Jexp m2 m3 a b LU := Jexp_mono_b m2 m3 a0 hLU (mem_Ici.2 hLb) (mem_Ici.2 b0) hb.1
      _ ≤ Jexp m2 m3 a b U := Jexp_mono_U m2 m3 a0 b0 (mem_Ici.2 hLU) (mem_Ici.2 U0) hU.1
  · calc Jexp m2 m3 a b U ≤ Jexp m2 m3 Ha b U :=
          Jexp_mono_a m2 m3 b0 U0 (mem_Ici.2 a0) (mem_Ici.2 Ha0) ha.2
      _ ≤ Jexp m2 m3 Ha Hb U := Jexp_mono_b m2 m3 Ha0 U0 (mem_Ici.2 b0) (mem_Ici.2 Hb0) hb.2
      _ ≤ Jexp m2 m3 Ha Hb HU :=
          Jexp_mono_U m2 m3 Ha0 Hb0 (mem_Ici.2 U0) (mem_Ici.2 (U0.trans hU.2)) hU.2

/-! ## One mean: monotonicity, unimodality, the derivative factors -/

theorem dtail_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : 0 ≤ dtail m A := by
  cases m with
  | zero => simp [dtail]
  | succ m => exact pw_nonneg hA m

theorem ptail_mono (m : ℕ) : MonotoneOn (ptail m) (Ici 0) :=
  monotoneOn_Ici_of_deriv (fun x => hasDerivAt_ptail m x) fun x hx => dtail_nonneg hx.le m

theorem dpw_succ_eq (k : ℕ) (x : ℝ) :
    dpw (k + 1) x = pw x k * (((k : ℝ) + 1) - x) / ((k : ℝ) + 1) := by
  show pw x k - pw x (k + 1) = _
  rw [pw_succ]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem d2pw_zero_eq (x : ℝ) : d2pw 0 x = pw x 0 := by
  simp [d2pw, dpw]

theorem d2pw_one_eq (x : ℝ) : d2pw 1 x = pw x 0 * (x - 2) := by
  show dpw 0 x - dpw 1 x = _
  simp only [dpw]
  rw [show pw x 1 = pw x (0 + 1) from rfl, pw_succ]
  push_cast
  ring

theorem d2pw_add_two_eq (k : ℕ) (x : ℝ) :
    d2pw (k + 2) x = pw x k * ((x - ((k : ℝ) + 2)) ^ 2 - ((k : ℝ) + 2)) /
      (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  show dpw (k + 1) x - dpw (k + 2) x = _
  simp only [dpw]
  rw [show k + 2 = (k + 1) + 1 from rfl, pw_succ x (k + 1), pw_succ x k]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem pw_mono_low (k : ℕ) : MonotoneOn (fun x => pw x k) (Icc 0 k) := by
  cases k with
  | zero =>
    intro x hx y hy _
    have : x = y := by
      have := hx.2; have := hy.2; have := hx.1; have := hy.1; push_cast at *; linarith
    rw [this]
  | succ k =>
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 _)
      (fun x _ => (hasDerivAt_pw (k + 1) x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_pw (k + 1) x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [dpw_succ_eq]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have := hx.2
    push_cast at this
    exact div_nonneg (mul_nonneg (pw_nonneg hx.1.le k) (by linarith)) hk.le

theorem pw_anti_high (k : ℕ) : AntitoneOn (fun x => pw x k) (Ici (k : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x _ => (hasDerivAt_pw k x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_pw k x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hx.le
  cases k with
  | zero => simp only [dpw, neg_nonpos]; exact pw_nonneg hx0 0
  | succ k =>
    rw [dpw_succ_eq]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have := mem_Ioi.1 hx
    push_cast at this
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pw_nonneg hx0 k) (by linarith)) hk.le

/-- **The mode bound**: `pw x k ≤ pw k k` for `x ≥ 0`. -/
theorem pw_le_mode {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : pw x k ≤ pw (k : ℝ) k := by
  rcases le_total x k with h | h
  · exact pw_mono_low k ⟨hx, h⟩ ⟨Nat.cast_nonneg k, le_rfl⟩ h
  · exact pw_anti_high k (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

end Gap2

end

end TSPConstantL2
