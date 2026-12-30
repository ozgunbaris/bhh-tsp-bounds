/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlPoisSound
import TSPCheckL2.Gap2.OvlGeom
import TSPConstant.Num.ElemSound.Trig

/-!
# Soundness of the overlap checker: sine and cosine

For `TSPCheckL2/Gap2/OvlGeom.lean`, in every model `DirArithModel`:

* `cosSum_bound`, `sinSum_bound`: the partial sums of the cosine and sine series are within twice
  the next term of `cos a`, `sin a` for `|a| ≤ 4` and at least four terms (`Complex.exp_bound'`);
* `trigSer_encl`, `cosPt_encl`, `sinPt_encl`: the point enclosures;
* `cos_le_max_ends`, `min_ends_le_cos`: on `[a, b]` without a multiple `2kπ` (an odd multiple
  `(2k + 1)π`) the cosine is at most (at least) its larger (smaller) end value;
* `cosIv_encl`, `cosRange_encl`: the range enclosures over an interval.

`ConstOK` is the run-time check that `zeroDn`, `zeroUp` are exact and that the bounds of `π` are
valid; the box checker performs it once.
-/

open scoped NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Constants -/

/-- The constants used by the geometry are valid: `0` exact, `π` bounded. -/
def constOK (α : Type) [DirArith α] : Bool :=
  isNonneg (zeroDn : α) && isNonpos (zeroUp : α) && (piLo (α := α)).2 && (piHi (α := α)).2

theorem constOK_spec (h : constOK α = true) :
    fin (zeroDn : α) = true ∧ vl (zeroDn : α) = 0 ∧ fin (zeroUp : α) = true ∧
      vl (zeroUp : α) = 0 ∧ fin (piL : α) = true ∧ vl (piL : α) ≤ Real.pi ∧
      fin (piH : α) = true ∧ Real.pi ≤ vl (piH : α) := by
  simp only [constOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f1, v1⟩ := DirArithModel.isNonneg_sound h1
  obtain ⟨f2, v2⟩ := DirArithModel.isNonpos_sound h2
  have v1' := DirArithModel.val_zeroDn_le (α := α) f1
  have v2' := DirArithModel.zero_le_val_zeroUp (α := α) f2
  exact ⟨f1, le_antisymm v1' v1, f2, le_antisymm v2 v2', (piLo_sound h3).1, (piLo_sound h3).2,
    (piHi_sound h4).1, (piHi_sound h4).2⟩

/-! ## Small rules -/

theorem ivOf_encl {l h : α × Bool} {x : ℝ} (hl : Lo l x) (hh : Hi h x) : Encl (ivOf l h) x :=
  Encl.mkChk fun hok _ _ => by
    simp only [Bool.and_eq_true] at hok
    exact ⟨(hl hok.1).2, (hh hok.2).2⟩

theorem ivPM1_encl {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : Encl (ivPM1 : Ival α) x :=
  ivOf_encl ((lo_cDn (α := α) (-1) 0).mono (by norm_num; exact h1))
    ((hi_cUp (α := α) 1 0).mono (by norm_num; exact h2))

theorem lo_ofEncl {I : Ival α} {x : ℝ} (h : Encl I x) : Lo (I.lo, I.ok) x := fun hok =>
  ⟨h.fin_lo hok, h.lo_le hok⟩

theorem hi_ofEncl {I : Ival α} {x : ℝ} (h : Encl I x) : Hi (I.hi, I.ok) x := fun hok =>
  ⟨h.fin_hi hok, h.le_hi hok⟩

theorem clip1_encl {I : Ival α} {x : ℝ} (hI : Encl I x) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    Encl (clip1 I) x := by
  unfold clip1
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hIo, hl⟩, hh⟩ := hok
  have L := lo_max (lo_ofEncl hI) ((lo_cDn (α := α) (-1) 0).mono (by norm_num; exact h1))
  have H := hi_min (hi_ofEncl hI) ((hi_cUp (α := α) 1 0).mono (by norm_num; exact h2))
  exact ⟨(L hl).2, (H hh).2⟩

theorem hi_maxUB {a b : α × Bool} {x y : ℝ} (ha : Hi a x) (hb : Hi b y) :
    Hi (maxUB a b) (max x y) := by
  intro hf
  simp only [maxUB, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  obtain ⟨-, -, f, v⟩ := DirArithModel.maxChk_spec h3
  refine ⟨f, ?_⟩
  simp only [maxUB]
  rw [v]
  exact max_le_max (ha h1).2 (hb h2).2

theorem lo_maxUB {a b : α × Bool} {x y : ℝ} (ha : Lo a x) (hb : Lo b y) :
    Lo (maxUB a b) (max x y) := by
  intro hf
  simp only [maxUB, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  obtain ⟨-, -, f, v⟩ := DirArithModel.maxChk_spec h3
  refine ⟨f, ?_⟩
  simp only [maxUB]
  rw [v]
  exact max_le_max (ha h1).2 (hb h2).2

theorem lo_minLB {a b : α × Bool} {x y : ℝ} (ha : Lo a x) (hb : Lo b y) :
    Lo (minLB a b) (min x y) := by
  intro hf
  simp only [minLB, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  obtain ⟨-, -, f, v⟩ := DirArithModel.minChk_spec h3
  refine ⟨f, ?_⟩
  simp only [minLB]
  rw [v]
  exact min_le_min (ha h1).2 (hb h2).2

theorem hi_minLB {a b : α × Bool} {x y : ℝ} (ha : Hi a x) (hb : Hi b y) :
    Hi (minLB a b) (min x y) := by
  intro hf
  simp only [minLB, Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  obtain ⟨-, -, f, v⟩ := DirArithModel.minChk_spec h3
  refine ⟨f, ?_⟩
  simp only [minLB]
  rw [v]
  exact min_le_min (ha h1).2 (hb h2).2

/-- `ltC a b` certifies `a < b`. -/
theorem ltC_spec {a b : α} (h : ltC a b = true) : fin a = true ∧ fin b = true ∧ vl a < vl b := by
  simp only [ltC, Bool.and_eq_true] at h
  obtain ⟨⟨fa, fb⟩, hp⟩ := h
  obtain ⟨fs, ps⟩ := DirArithModel.isPos_sound hp
  have := DirArithModel.subDn_le b a fb fa fs
  exact ⟨fa, fb, by linarith⟩

theorem le4_spec {x : α} (h : le4 x = true) : fin x = true ∧ -4 ≤ vl x ∧ vl x ≤ 4 := by
  simp only [le4, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨f1, f2, v1⟩ := leC_spec h1
  obtain ⟨f3, f4, v2⟩ := leC_spec h2
  have a1 : (-4 : ℝ) ≤ vl (ofDyadicUp (-4) 0 : α) := by
    have := DirArithModel.le_ofDyadicUp (α := α) (-4) 0 f1; simpa using this
  have a2 : vl (ofDyadicDn 4 0 : α) ≤ 4 := by
    have := DirArithModel.ofDyadicDn_le (α := α) 4 0 f4; simpa using this
  exact ⟨f2, by linarith, by linarith⟩

/-- `x · x` rounded down at a point, as a lower bound of `x²` (`0` unless `x ≥ 0` is certified). -/
theorem lo_sqPt (z : α) : Lo (mulLo (chk z) (chk z)) (vl z ^ 2) := by
  unfold mulLo
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have h0 := (nonneg_spec h.1).2
    have := lo_mul (lo_chk z) (lo_chk z) h0 h0
    unfold mulLo at this
    rw [if_pos (by simp [h.1])] at this
    simpa [sq] using this
  · exact lo_zLo (sq_nonneg _)

theorem hi_sqPt (z : α) : Hi (mulHi (chk z) (chk z)) (vl z ^ 2) := by
  intro hf
  simp only [mulHi, chk, Bool.and_eq_true] at hf
  obtain ⟨⟨f1, -⟩, f2⟩ := hf
  refine ⟨f2, ?_⟩
  show vl z ^ 2 ≤ vl (mulUp z z)
  rw [sq]
  exact DirArithModel.le_mulUp z z f1 f1 f2

/-! ## The cosine and sine series -/

/-- `C_k(a) = Σ_{j ≤ k} (-1)^j a^{2j}/(2j)!`. -/
def cosSum (a : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1) ^ j * a ^ (2 * j) / ((2 * j).factorial : ℝ)

/-- `S_k(a) = Σ_{j ≤ k} (-1)^j a^{2j+1}/(2j+1)!`. -/
def sinSum (a : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1) ^ j * a ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

open Complex in
/-- `Σ_{m < 2k + 2} (a i)^m / m! = C_k(a) + S_k(a) i`. -/
theorem expSum_eq (a : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 2), ((a : ℂ) * I) ^ m / (m.factorial : ℂ) =
      (cosSum a k : ℂ) + (sinSum a k : ℂ) * I := by
  have hE : ∀ j : ℕ, ((a : ℂ) * I) ^ (2 * j) = (((-1) ^ j * a ^ (2 * j) : ℝ) : ℂ) := by
    intro j
    rw [mul_pow, pow_mul I, I_sq]
    push_cast
    ring
  have hO : ∀ j : ℕ, ((a : ℂ) * I) ^ (2 * j + 1) = (((-1) ^ j * a ^ (2 * j + 1) : ℝ) : ℂ) * I := by
    intro j
    rw [pow_succ, hE j]
    push_cast
    ring
  unfold cosSum sinSum
  induction k with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ k ih =>
    have h2 : ((a : ℂ) * I) ^ (2 * k + 2) = (((-1) ^ (k + 1) * a ^ (2 * k + 2) : ℝ) : ℂ) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact hE (k + 1)
    have h3 : ((a : ℂ) * I) ^ (2 * k + 2 + 1) =
        (((-1) ^ (k + 1) * a ^ (2 * k + 2 + 1) : ℝ) : ℂ) * I := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact hO (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, h2, h3, Finset.sum_range_succ (n := k + 1),
      Finset.sum_range_succ (n := k + 1)]
    simp only [show 2 * (k + 1) = 2 * k + 2 by ring]
    push_cast
    ring

theorem cosSum_bound {a : ℝ} {k : ℕ} (ha : |a| ≤ 4) (hk : 3 ≤ k) :
    |Real.cos a - cosSum a k| ≤ 2 * (|a| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
  have hx : ‖(a : ℂ) * Complex.I‖ / ((2 * k + 2).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  have hb := Complex.exp_bound' hx
  rw [expSum_eq] at hb
  have hre := Complex.abs_re_le_norm (Complex.exp (↑a * Complex.I) -
    (((cosSum a k : ℝ) : ℂ) + ((sinSum a k : ℝ) : ℂ) * Complex.I))
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at hre
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  linarith

theorem sinSum_bound {a : ℝ} {k : ℕ} (ha : |a| ≤ 4) (hk : 3 ≤ k) :
    |Real.sin a - sinSum a k| ≤ 2 * (|a| ^ (2 * k + 3) / ((2 * k + 3).factorial : ℝ)) := by
  have hx : ‖(a : ℂ) * Complex.I‖ / ((2 * k + 3).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  have hb := Complex.exp_bound' hx
  rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, expSum_eq] at hb
  have hE : ((a : ℂ) * Complex.I) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℂ) =
      (((-1) ^ (k + 1) * a ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) : ℝ) : ℂ) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast
    ring
  rw [hE] at hb
  have him := Complex.abs_im_le_norm (Complex.exp (↑a * Complex.I) -
    (((cosSum a k : ℝ) : ℂ) + ((sinSum a k : ℝ) : ℂ) * Complex.I +
      (((-1) ^ (k + 1) * a ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) : ℝ) : ℂ)))
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.add_im,
    Complex.ofReal_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add, add_zero] at him
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    show 2 * k + 2 + 1 = 2 * k + 3 by ring] at hb
  linarith

/-- The term `t_k` of the cosine (`odd = false`) or sine (`odd = true`) series. -/
def tmS (odd : Bool) (a : ℝ) (k : ℕ) : ℝ :=
  if odd then a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) else
    a ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- The partial sum `C_k` or `S_k`. -/
def smS (odd : Bool) (a : ℝ) (k : ℕ) : ℝ := if odd then sinSum a k else cosSum a k

/-- `cos` or `sin`. -/
def fnS (odd : Bool) (a : ℝ) : ℝ := if odd then Real.sin a else Real.cos a

theorem tmS_nonneg (odd : Bool) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ tmS odd a k := by
  unfold tmS; split_ifs <;> positivity

theorem tmS_succ (odd : Bool) (a : ℝ) (k : ℕ) :
    tmS odd a (k + 1) = tmS odd a k * a ^ 2 /
      ((if odd then (2 * k + 2) * (2 * k + 3) else (2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) := by
  unfold tmS
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp only [↓reduceIte]
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1),
      Nat.factorial_succ (2 * k + 1)]
    push_cast
    field_simp
    ring

theorem smS_succ (odd : Bool) (a : ℝ) (k : ℕ) :
    smS odd a (k + 1) = smS odd a k + (-1) ^ (k + 1) * tmS odd a (k + 1) := by
  unfold smS tmS cosSum sinSum
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ (n := k + 1)]
    ring
  · simp only [↓reduceIte]
    rw [Finset.sum_range_succ (n := k + 1)]
    ring

theorem fnS_bound (odd : Bool) {a : ℝ} (h0 : 0 ≤ a) (h4 : a ≤ 4) {k : ℕ} (hk : 3 ≤ k) :
    |fnS odd a - smS odd a k| ≤ 2 * tmS odd a (k + 1) := by
  have ha : |a| ≤ 4 := by rw [abs_of_nonneg h0]; exact h4
  unfold fnS smS tmS
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := cosSum_bound ha hk
    rw [abs_of_nonneg h0, show 2 * k + 2 = 2 * (k + 1) by ring] at this
    exact this
  · simp only [↓reduceIte]
    have := sinSum_bound ha hk
    rw [abs_of_nonneg h0, show 2 * k + 3 = 2 * (k + 1) + 1 by ring] at this
    exact this

/-- **The series loop** encloses `cos a` (`sin a`) from valid bounds of the partial sum and the
term at `k`. -/
theorem trigSer_encl {x2lo x2hi : α × Bool} (odd : Bool) (eps : α) {a : ℝ} (h0 : 0 ≤ a)
    (h4 : a ≤ 4) (hlo : Lo x2lo (a ^ 2)) (hhi : Hi x2hi (a ^ 2)) :
    ∀ (fuel k : ℕ) (slo shi tlo thi : α × Bool), Lo slo (smS odd a k) → Hi shi (smS odd a k) →
      Lo tlo (tmS odd a k) → Hi thi (tmS odd a k) →
      Encl (trigSer x2lo x2hi odd eps fuel k slo shi tlo thi) (fnS odd a) := by
  intro fuel
  induction fuel with
  | zero => intro k slo shi tlo thi _ _ _ _; exact Encl.of_not_ok rfl
  | succ fuel ih =>
    intro k slo shi tlo thi hsl hsh htl hth
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have ht0 := tmS_nonneg odd h0 k
    have ht1 := tmS_nonneg odd h0 (k + 1)
    set d : ℕ := if odd then (2 * k + 2) * (2 * k + 3) else (2 * k + 1) * (2 * k + 2) with hd
    have hdpos : 0 < d := by rw [hd]; split_ifs <;> positivity
    have htl' : Lo (lo0 (divNatLo (mulL tlo x2lo) d)) (tmS odd a (k + 1)) := by
      rw [tmS_succ, ← hd]
      exact lo_lo0 (lo_divNat (lo_mulL htl hlo ht0 ha2) (mul_nonneg ht0 ha2) hdpos)
        (div_nonneg (mul_nonneg ht0 ha2) (Nat.cast_nonneg _))
    have hth' : Hi (divNatHi (mulHi thi x2hi) d) (tmS odd a (k + 1)) := by
      rw [tmS_succ, ← hd]
      exact hi_divNat (hi_mul hth hhi ht0 ha2) (mul_nonneg ht0 ha2) d
    unfold trigSer
    dsimp only
    rw [← hd]
    split_ifs with hstop hpar
    · -- the stop: `k ≥ 3`, remainder at most `2 t_{k+1}`
      have hk : 3 ≤ k := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstop
        omega
      have hb := fnS_bound odd h0 h4 hk
      have he : Hi (mulHi (cUp 2 0) (divNatHi (mulHi thi x2hi) d)) (2 * tmS odd a (k + 1)) :=
        hi_mul ((hi_cUp (α := α) 2 0).mono (by norm_num)) hth' (by norm_num) ht1
      refine ivOf_encl ((lo_sub hsl he).mono ?_) ((hi_add hsh he).mono ?_)
      · have := (abs_le.1 hb).1; linarith
      · have := (abs_le.1 hb).2; linarith
    · -- `k + 1` odd: subtract
      refine ih (k + 1) _ _ _ _ ?_ ?_ htl' hth'
      · rw [smS_succ, Odd.neg_one_pow (Nat.odd_iff.2 hpar)]
        have := lo_sub hsl hth'; simpa [sub_eq_add_neg] using this
      · rw [smS_succ, Odd.neg_one_pow (Nat.odd_iff.2 hpar)]
        have := hi_sub hsh htl'; simpa [sub_eq_add_neg] using this
    · have hev : Even (k + 1) := Nat.even_iff.2 (by omega)
      refine ih (k + 1) _ _ _ _ ?_ ?_ htl' hth'
      · rw [smS_succ, hev.neg_one_pow, one_mul]; exact lo_add hsl htl'
      · rw [smS_succ, hev.neg_one_pow, one_mul]; exact hi_add hsh hth'

theorem fin_of_le4 {x : α} (h : le4 x = true) : fin x = true := (le4_spec h).1

/-- **`cos_pt`** encloses `cos x`. -/
theorem cosPt_encl (x : α) : Encl (cosPt x) (Real.cos (vl x)) := by
  unfold cosPt
  split_ifs with hz h4
  · simp only [Bool.and_eq_true] at hz
    obtain ⟨f1, f2, v1⟩ := leC_spec hz.1
    obtain ⟨f3, f4, v2⟩ := leC_spec hz.2
    have a1 := DirArithModel.val_zeroDn_le (α := α) f2
    have a2 := DirArithModel.zero_le_val_zeroUp (α := α) f3
    have : vl x = 0 := le_antisymm (by linarith) (by linarith)
    rw [this, Real.cos_zero]
    exact Encl.one
  · exact ivPM1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _)
  · have h4' : le4 x = true := by simpa using h4
    obtain ⟨fx, l4, u4⟩ := le4_spec h4'
    have hax : vl (absPt x) ^ 2 = |vl x| ^ 2 := by
      unfold absPt
      split_ifs
      · exact (sq_abs _).symm
      · rw [(DirArithModel.val_neg x fx).2, neg_sq, sq_abs]
    have hlo : Lo (lo0 (mulLo (chk (absPt x)) (chk (absPt x)))) (|vl x| ^ 2) :=
      lo_lo0 (hax ▸ lo_sqPt _) (sq_nonneg _)
    have hhi : Hi (mulHi (chk (absPt x)) (chk (absPt x))) (|vl x| ^ 2) := hax ▸ hi_sqPt _
    have h := trigSer_encl false (ofDyadicDn 1 60) (abs_nonneg (vl x))
      (abs_le.2 ⟨by linarith, by linarith⟩) hlo hhi 40 0 (cDn 1 0) (cUp 1 0) (cDn 1 0) (cUp 1 0)
      (by simpa [smS, cosSum] using lo_one (α := α)) (by simpa [smS, cosSum] using hi_one (α := α))
      (by simpa [tmS] using lo_one (α := α)) (by simpa [tmS] using hi_one (α := α))
    simp only [fnS, Bool.false_eq_true, ↓reduceIte, Real.cos_abs] at h
    exact clip1_encl h (Real.neg_one_le_cos _) (Real.cos_le_one _)

theorem sinSer_encl {x : α} (h0 : 0 ≤ vl x) (h4 : vl x ≤ 4) :
    Encl (sinSer x) (Real.sin (vl x)) := by
  unfold sinSer
  have hlo : Lo (lo0 (mulLo (chk x) (chk x))) (vl x ^ 2) := lo_lo0 (lo_sqPt _) (sq_nonneg _)
  have h := trigSer_encl true (mulDn x (ofDyadicDn 1 60)) h0 h4 hlo (hi_sqPt x) 40 0
    (chk x) (chk x) (chk x) (chk x)
    (by simpa [smS, sinSum] using lo_chk x) (by simpa [smS, sinSum] using hi_chk x)
    (by simpa [tmS] using lo_chk x) (by simpa [tmS] using hi_chk x)
  simp only [fnS, ↓reduceIte] at h
  exact clip1_encl h (Real.neg_one_le_sin _) (Real.sin_le_one _)

/-- **`sin_pt`** encloses `sin x`. -/
theorem sinPt_encl (x : α) : Encl (sinPt x) (Real.sin (vl x)) := by
  unfold sinPt
  split_ifs with hz h4 hn hp
  · simp only [Bool.and_eq_true] at hz
    obtain ⟨f1, f2, v1⟩ := leC_spec hz.1
    obtain ⟨f3, f4, v2⟩ := leC_spec hz.2
    have a1 := DirArithModel.val_zeroDn_le (α := α) f2
    have a2 := DirArithModel.zero_le_val_zeroUp (α := α) f3
    have : vl x = 0 := le_antisymm (by linarith) (by linarith)
    rw [this, Real.sin_zero]
    exact Encl.zero
  · exact ivPM1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)
  · have h4' : le4 x = true := by simpa using h4
    obtain ⟨fx, l4, u4⟩ := le4_spec h4'
    exact sinSer_encl (DirArithModel.isNonneg_sound hn).2 u4
  · have h4' : le4 x = true := by simpa using h4
    obtain ⟨fx, l4, u4⟩ := le4_spec h4'
    have hv := (DirArithModel.val_neg x fx).2
    have hx0 := (DirArithModel.isNonpos_sound hp).2
    have := (sinSer_encl (x := neg x) (by rw [hv]; linarith) (by rw [hv]; linarith)).neg
    rwa [hv, Real.sin_neg, neg_neg] at this
  · exact ivPM1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)

/-! ## The range of the cosine -/

/-- On `[a, b]` without a point `2kπ`, `cos ≤ max(cos a, cos b)`. -/
theorem cos_le_max_ends {a b y : ℝ} (hy1 : a ≤ y) (hy2 : y ≤ b)
    (h : ∀ k : ℤ, ¬ (a ≤ 2 * k * Real.pi ∧ 2 * k * Real.pi ≤ b)) :
    Real.cos y ≤ max (Real.cos a) (Real.cos b) := by
  have hπ := Real.pi_pos
  set k : ℤ := ⌊a / (2 * Real.pi)⌋ with hk
  have h1 : (k : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
  have h2 : a / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hk0 : 2 * k * Real.pi < a := by
    rcases lt_or_eq_of_le (show 2 * k * Real.pi ≤ a by linarith) with h' | h'
    · exact h'
    · exact absurd ⟨h'.ge, by linarith⟩ (h k)
  have hk1 : b < 2 * (k + 1 : ℤ) * Real.pi := by
    by_contra hc
    push_neg at hc
    exact h (k + 1) ⟨by push_cast; linarith, hc⟩
  push_cast at hk1
  have e : ∀ z : ℝ, Real.cos z = Real.cos (z - k * (2 * Real.pi)) := fun z =>
    (Real.cos_sub_int_mul_two_pi z k).symm
  rw [e y, e a, e b]
  set a' := a - k * (2 * Real.pi)
  set y' := y - k * (2 * Real.pi)
  set b' := b - k * (2 * Real.pi)
  rcases le_total y' Real.pi with hy | hy
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hy (by linarith)).trans
      (le_max_left _ _)
  · have c1 : Real.cos y' = Real.cos (2 * Real.pi - y') := (Real.cos_two_pi_sub y').symm
    have c2 : Real.cos b' = Real.cos (2 * Real.pi - b') := (Real.cos_two_pi_sub b').symm
    rw [c1, c2]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)).trans
      (le_max_right _ _)

/-- On `[a, b]` without a point `(2k + 1)π`, `cos ≥ min(cos a, cos b)`. -/
theorem min_ends_le_cos {a b y : ℝ} (hy1 : a ≤ y) (hy2 : y ≤ b)
    (h : ∀ k : ℤ, ¬ (a ≤ (2 * k + 1) * Real.pi ∧ (2 * k + 1) * Real.pi ≤ b)) :
    min (Real.cos a) (Real.cos b) ≤ Real.cos y := by
  have hπ := Real.pi_pos
  set k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋ with hk
  have h1 : (k : ℝ) ≤ (a + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (a + Real.pi) / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hk0 : (2 * k - 1) * Real.pi < a := by
    rcases lt_or_eq_of_le (show (2 * k - 1) * Real.pi ≤ a by linarith) with h' | h'
    · exact h'
    · exact absurd ⟨by push_cast; linarith, by push_cast; linarith⟩ (h (k - 1))
  have hk1 : b < (2 * k + 1) * Real.pi := by
    by_contra hc
    push_neg at hc
    exact h k ⟨by linarith, hc⟩
  have e : ∀ z : ℝ, Real.cos z = Real.cos (z - k * (2 * Real.pi)) := fun z =>
    (Real.cos_sub_int_mul_two_pi z k).symm
  rw [e y, e a, e b]
  set a' := a - k * (2 * Real.pi)
  set y' := y - k * (2 * Real.pi)
  set b' := b - k * (2 * Real.pi)
  rcases le_total y' 0 with hy | hy
  · rw [← Real.cos_neg y', ← Real.cos_neg a']
    exact (min_le_left _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
  · exact (min_le_right _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hy (by linarith) (by linarith))

theorem pi_bounds_of (hC : constOK α = true) :
    vl (piL : α) ≤ Real.pi ∧ Real.pi ≤ vl (piH : α) ∧ fin (piL : α) = true ∧ fin (piH : α) = true :=
  ⟨(constOK_spec hC).2.2.2.2.2.1, (constOK_spec hC).2.2.2.2.2.2.2, (constOK_spec hC).2.2.2.2.1,
    (constOK_spec hC).2.2.2.2.2.2.1⟩

/-- No `2kπ` lies in `[a, b] ⊆ [-4, 4]` when `0` is certified outside. -/
theorem no_2kpi_4 {a b : ℝ} (ha : -4 ≤ a) (hb : b ≤ 4) (h0 : b < 0 ∨ 0 < a) :
    ∀ k : ℤ, ¬ (a ≤ 2 * k * Real.pi ∧ 2 * k * Real.pi ≤ b) := by
  intro k hk
  have hπ3 := Real.pi_gt_three
  rcases le_or_gt k (-1) with hk2 | hk2
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk2
    nlinarith [hk.1]
  rcases le_or_gt 1 k with hk3 | hk3
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith [hk.2]
  have : k = 0 := by omega
  subst this
  push_cast at hk
  rcases h0 with h0 | h0 <;> linarith [hk.1, hk.2]

/-- No `(2k + 1)π` lies in `[a, b] ⊆ [-4, 4]` when `±π` are certified outside. -/
theorem no_oddpi_4 {a b : ℝ} (ha : -4 ≤ a) (hb : b ≤ 4) (h1 : b < -Real.pi ∨ -Real.pi < a)
    (h2 : b < Real.pi ∨ Real.pi < a) :
    ∀ k : ℤ, ¬ (a ≤ (2 * k + 1) * Real.pi ∧ (2 * k + 1) * Real.pi ≤ b) := by
  intro k hk
  have hπ3 := Real.pi_gt_three
  rcases le_or_gt k (-2) with hk2 | hk2
  · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
    nlinarith [hk.1]
  rcases le_or_gt 1 k with hk3 | hk3
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith [hk.2]
  have hk' : k = -1 ∨ k = 0 := by omega
  rcases hk' with rfl | rfl
  · push_cast at hk
    rcases h1 with h | h <;> linarith [hk.1, hk.2]
  · push_cast at hk
    rcases h2 with h | h <;> linarith [hk.1, hk.2]

theorem cosIv_lo_part (hC : constOK α = true) {a b : α} {y : ℝ} (h1 : vl a ≤ y) (h2 : y ≤ vl b)
    (la : -4 ≤ vl a) (ub : vl b ≤ 4)
    (hl : ((ltC b (neg piH) || ltC (neg piL) a) && (ltC b piL || ltC piH a)) = true) :
    Lo (minLB ((cosPt a).lo, (cosPt a).ok) ((cosPt b).lo, (cosPt b).ok)) (Real.cos y) := by
  obtain ⟨-, -, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  refine (lo_minLB (lo_ofEncl (cosPt_encl a)) (lo_ofEncl (cosPt_encl b))).mono
    (min_ends_le_cos h1 h2 ?_)
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hl
  obtain ⟨hl1, hl2⟩ := hl
  have hneg : vl (neg (piH : α)) = -vl (piH : α) := (DirArithModel.val_neg _ fpH).2
  have hnegL : vl (neg (piL : α)) = -vl (piL : α) := (DirArithModel.val_neg _ fpL).2
  refine no_oddpi_4 (by linarith) (by linarith) ?_ ?_
  · rcases hl1 with h' | h'
    · have := (ltC_spec h').2.2; rw [hneg] at this; left; linarith
    · have := (ltC_spec h').2.2; rw [hnegL] at this; right; linarith
  · rcases hl2 with h' | h'
    · have := (ltC_spec h').2.2; left; linarith
    · have := (ltC_spec h').2.2; right; linarith

theorem cosIv_hi_part (hC : constOK α = true) {a b : α} {y : ℝ} (h1 : vl a ≤ y) (h2 : y ≤ vl b)
    (la : -4 ≤ vl a) (ub : vl b ≤ 4) (hh : (ltC b zeroDn || ltC zeroUp a) = true) :
    Hi (maxUB ((cosPt a).hi, (cosPt a).ok) ((cosPt b).hi, (cosPt b).ok)) (Real.cos y) := by
  obtain ⟨-, z0, -, z1, -, -, -, -⟩ := constOK_spec hC
  refine (hi_maxUB (hi_ofEncl (cosPt_encl a)) (hi_ofEncl (cosPt_encl b))).mono
    (cos_le_max_ends h1 h2 ?_)
  simp only [Bool.or_eq_true] at hh
  refine no_2kpi_4 (by linarith) (by linarith) ?_
  rcases hh with h' | h'
  · have := (ltC_spec h').2.2; left; linarith
  · have := (ltC_spec h').2.2; right; linarith

/-- **`iv_cos`** encloses `cos y` for `y ∈ [a, b]`. -/
theorem cosIv_encl (hC : constOK α = true) {a b : α} {y : ℝ} (h1 : vl a ≤ y) (h2 : y ≤ vl b) :
    Encl (cosIv a b) (Real.cos y) := by
  have L1 : Lo (cDn (α := α) (-1) 0) (Real.cos y) :=
    (lo_cDn (α := α) (-1) 0).mono (by norm_num; exact Real.neg_one_le_cos _)
  have H1 : Hi (cUp (α := α) 1 0) (Real.cos y) :=
    (hi_cUp (α := α) 1 0).mono (by norm_num; exact Real.cos_le_one _)
  unfold cosIv
  split_ifs with h4 hh hl hl
  · exact ivPM1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _)
  all_goals
    have h4' : le4 a = true ∧ le4 b = true := by simpa using h4
    have la := (le4_spec h4'.1).2.1
    have ub := (le4_spec h4'.2).2.2
  · exact ivOf_encl (cosIv_lo_part hC h1 h2 la ub hl) (cosIv_hi_part hC h1 h2 la ub hh)
  · exact ivOf_encl L1 (cosIv_hi_part hC h1 h2 la ub hh)
  · exact ivOf_encl (cosIv_lo_part hC h1 h2 la ub hl) H1
  · exact ivOf_encl L1 H1

end Gap2.Ovl

end

end TSPConstantL2
