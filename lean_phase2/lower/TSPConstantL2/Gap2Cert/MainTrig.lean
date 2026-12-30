/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainJetSound
import TSPConstant.Num.ElemSound.Trig

/-!
# G12 (iv): soundness of the sine and cosine enclosures (`TSPCheckL2/Gap2/MainJet.lean`)

* `alt_bound`: for an antitone sequence `f` with `Σ (-1)ⁿ fₙ = l`, every partial sum is within
  `f_N` of `l` (Mathlib `Antitone.alternating_series_le_tendsto`,
  `Antitone.tendsto_le_alternating_series`).
* `trigLoop_encl`: the loop `trigLoop` encloses `S_N ± f_N` for `fₙ = y^(2n+e)/(2n+e)!`;
  `cosSer_sound`, `sinSer_sound` with `Real.hasSum_cos`, `Real.hasSum_sin` on `y ∈ [0, 1]`.
* `sinCos2_sound`: the four values at `φ/2` and `φ` from `y = φ/4` and two doublings.
* `cosIvP_sound`, `sinIvP_sound`, `sinHalfIvP_sound`: the interval versions on `[lo, hi] ⊆ [0, π]`
  by monotonicity (`cos` decreasing, `sin` increasing up to `π/2`, decreasing after, concave on
  `[0, π]`), `[-1, 1]` otherwise; `cosIvM_sound`, `sinIvM_sound`, `sinHalfIvM_sound`.
-/

open Set Filter Topology Finset

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (trigLoop trigN unitArg cosSer sinSer dbl sinCos2 SC2 sc2 inPi
  cosIvP sinIvP sinHalfIvP cosIvM sinIvM sinHalfIvM pm1 twoI divZ)
open TSPCheckL2.Gap2 (badIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Alternating series -/

theorem alt_bound {f : ℕ → ℝ} {l : ℝ} (hfa : Antitone f)
    (hs : HasSum (fun n => (-1) ^ n * f n) l) (N : ℕ) :
    |l - ∑ i ∈ range N, (-1) ^ i * f i| ≤ f N := by
  have hfl := hs.tendsto_sum_nat
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 := hfa.alternating_series_le_tendsto hfl k
    have h2 := hfa.tendsto_le_alternating_series hfl k
    rw [show k + k = 2 * k by ring] at hk
    subst hk
    rw [sum_range_succ, pow_mul] at h2
    simp only [neg_one_sq, one_pow, one_mul] at h2
    rw [abs_le]; constructor <;> linarith
  · have h1 := hfa.alternating_series_le_tendsto hfl (k + 1)
    have h2 := hfa.tendsto_le_alternating_series hfl k
    subst hk
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, pow_succ, pow_mul] at h1
    simp only [neg_one_sq, one_pow, one_mul, neg_one_mul] at h1
    rw [abs_le]; constructor <;> linarith

/-- The terms `y^(2n+e)/(2n+e)!`. -/
def tf (y : ℝ) (e n : ℕ) : ℝ := y ^ (2 * n + e) / ((2 * n + e).factorial : ℝ)

theorem tf_succ (y : ℝ) (e n : ℕ) :
    tf y e (n + 1) = tf y e n * y ^ 2 / (((2 * n + 1 + e : ℕ) : ℝ) * ((2 * n + 1 + e : ℕ) + 1)) := by
  unfold tf
  have e1 : 2 * (n + 1) + e = (2 * n + e + 1) + 1 := by ring
  have e2 : 2 * n + 1 + e = 2 * n + e + 1 := by ring
  rw [e1, e2, Nat.factorial_succ, Nat.factorial_succ]
  have : (0 : ℝ) < ((2 * n + e).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring

theorem tf_nonneg {y : ℝ} (h0 : 0 ≤ y) (e n : ℕ) : 0 ≤ tf y e n :=
  div_nonneg (pow_nonneg h0 _) (by positivity)

theorem tf_anti {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (e : ℕ) : Antitone (tf y e) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [tf_succ]
  have hn := tf_nonneg h0 e n
  have hy : y ^ 2 ≤ 1 := by nlinarith
  have hm : (1 : ℝ) ≤ ((2 * n + 1 + e : ℕ) : ℝ) * ((2 * n + 1 + e : ℕ) + 1) := by
    have : (1 : ℝ) ≤ ((2 * n + 1 + e : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1 + e)
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hy hn]

/-- Partial sums. -/
def tS (y : ℝ) (e n : ℕ) : ℝ := ∑ i ∈ range n, (-1) ^ i * tf y e i

/-! ## The loop -/

theorem trigLoop_encl {Y2 : Ival α} {y : ℝ} (hY : Encl Y2 (y ^ 2)) (e : ℕ) :
    ∀ (fuel n : ℕ) {M acc t : Ival α}, Encl M ((2 * n + 1 + e : ℕ) : ℝ) → Encl acc (tS y e n) →
      Encl t (tf y e n) → ∀ z, |z - tS y e (n + fuel)| ≤ tf y e (n + fuel) →
        Encl (trigLoop Y2 fuel n M acc t) z := by
  intro fuel
  induction fuel with
  | zero =>
    intro n M acc t _ hacc ht z hz
    simp only [Nat.add_zero] at hz
    simp only [trigLoop]
    have hd : Encl (Ival.mkChk (neg t.hi) t.hi t.ok) (z - tS y e n) := by
      apply Encl.mkChk
      intro hok fn fh
      obtain ⟨-, -, -, u⟩ := ht hok
      obtain ⟨-, vn⟩ := val_neg t.hi fh
      rw [vn]
      have := abs_le.1 hz
      constructor <;> linarith
    exact (hacc.add hd).congr (by ring)
  | succ fuel ih =>
    intro n M acc t hM hacc ht z hz
    simp only [trigLoop]
    apply ih (n + 1)
    · refine (hM.add (Encl.ofInt (α := α) 2)).congr ?_
      push_cast; ring
    · split_ifs with hn
      · refine (hacc.add ht).congr ?_
        unfold tS; rw [sum_range_succ, (Nat.even_iff.2 hn).neg_one_pow, one_mul]
      · refine (hacc.sub ht).congr ?_
        have ho : Odd n := Nat.odd_iff.2 (by omega)
        unfold tS; rw [sum_range_succ, ho.neg_one_pow]; ring
    · rw [tf_succ]
      exact divZ_encl (ht.mul hY) (hM.mul (hM.add Encl.one))
    · rwa [show n + 1 + fuel = n + (fuel + 1) by ring]

theorem pm1_encl {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) : Encl (pm1 : Ival α) x := by
  apply Encl.mkChk
  intro _ _ fh
  obtain ⟨-, vn⟩ := val_neg (oneUp : α) fh
  rw [vn]
  have := one_le_val_oneUp fh
  constructor <;> linarith

/-! ## Series values -/

theorem unitArg_spec {Y : Ival α} {y : ℝ} (hY : Encl Y y) (h : unitArg Y = true) :
    0 ≤ y ∧ y ≤ 1 := by
  unfold unitArg at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hok, hl⟩, hh⟩ := h
  obtain ⟨-, -, l, u⟩ := hY hok
  obtain ⟨-, vl0⟩ := isNonneg_sound hl
  obtain ⟨-, f1, k⟩ := leFin_sound hh
  have := val_oneDn_le f1
  constructor <;> linarith

/-- **`cos y`** for `y` in a certified subinterval of `[0, 1]`. -/
theorem cosSer_sound {Y : Ival α} {y : ℝ} (hY : Encl Y y) : Encl (cosSer Y) (Real.cos y) := by
  unfold cosSer
  split_ifs with hu
  · obtain ⟨h0, h1⟩ := unitArg_spec hY hu
    refine Encl.meet ?_ (pm1_encl (Real.neg_one_le_cos y) (Real.cos_le_one y))
    have hs : HasSum (fun n => (-1) ^ n * tf y 0 n) (Real.cos y) := by
      have := Real.hasSum_cos y
      convert this using 1
      funext n; unfold tf; simp only [Nat.add_zero]; ring
    apply trigLoop_encl hY.sqr 0 trigN 0
    · exact Encl.one.congr (by norm_num)
    · exact Encl.zero.congr (by simp [tS])
    · exact Encl.one.congr (by simp [tf])
    · exact alt_bound (tf_anti h0 h1 0) hs (0 + trigN)
  · exact Encl.of_not_ok rfl

/-- **`sin y`** for `y` in a certified subinterval of `[0, 1]`. -/
theorem sinSer_sound {Y : Ival α} {y : ℝ} (hY : Encl Y y) : Encl (sinSer Y) (Real.sin y) := by
  unfold sinSer
  split_ifs with hu
  · obtain ⟨h0, h1⟩ := unitArg_spec hY hu
    refine Encl.meet ?_ (pm1_encl (Real.neg_one_le_sin y) (Real.sin_le_one y))
    have hs : HasSum (fun n => (-1) ^ n * tf y 1 n) (Real.sin y) := by
      have := Real.hasSum_sin y
      convert this using 1
      funext n; unfold tf; ring
    apply trigLoop_encl hY.sqr 1 trigN 0
    · exact (Encl.ofInt (α := α) 2).congr (by norm_num)
    · exact Encl.zero.congr (by simp [tS])
    · exact hY.congr (by simp [tf])
    · exact alt_bound (tf_anti h0 h1 1) hs (0 + trigN)
  · exact Encl.of_not_ok rfl

theorem dbl_sound {S C : Ival α} {x : ℝ} (hS : Encl S (Real.sin x)) (hC : Encl C (Real.cos x)) :
    Encl (dbl S C).1 (Real.sin (2 * x)) ∧ Encl (dbl S C).2 (Real.cos (2 * x)) := by
  refine ⟨Encl.meet (((Encl.ofInt (α := α) 2).mul (hS.mul hC)).congr ?_)
      (pm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)),
    Encl.meet ((Encl.one.sub ((Encl.ofInt (α := α) 2).mul hS.sqr)).congr ?_)
      (pm1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _))⟩
  · rw [Real.sin_two_mul]; push_cast; ring
  · rw [Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq x
    push_cast; linarith

/-- The four values of `sinCos2` at `φ/2` and `φ`. -/
def SCEncl (T : (Ival α × Ival α) × (Ival α × Ival α)) (φ : ℝ) : Prop :=
  Encl T.1.1 (Real.sin (φ / 2)) ∧ Encl T.1.2 (Real.cos (φ / 2)) ∧ Encl T.2.1 (Real.sin φ) ∧
    Encl T.2.2 (Real.cos φ)

/-- **`sinCos2`**: `sin`, `cos` at `φ/2` and `φ` (any finite `φ` with `φ/4 ∈ [0, 1]`; otherwise the
intervals are not certified). -/
theorem small_sc {t : α} {x : ℝ} (hf : isFin t = true) (fo : isFin (oneDn : α) = true)
    (hx : |x| ≤ val t) (t1 : val t ≤ 1) :
    Encl (Ival.mkChk (neg t) t (isFin t)) (Real.sin x) ∧
      Encl (Ival.mkChk (subDn oneDn t) oneUp (isFin t)) (Real.cos x) := by
  have h0 : 0 ≤ val t := (abs_nonneg x).trans hx
  constructor
  · apply Encl.mkChk
    intro _ _ _
    have k := (Real.abs_sin_le_abs (x := x)).trans hx
    rw [(val_neg t hf).2]
    exact ⟨by linarith [neg_abs_le (Real.sin x)], (le_abs_self _).trans k⟩
  · apply Encl.mkChk
    intro _ fl fh
    refine ⟨?_, (Real.cos_le_one x).trans (one_le_val_oneUp fh)⟩
    have k1 := subDn_le oneDn t fo hf fl
    have k2 := val_oneDn_le fo
    have k3 := Real.one_sub_sq_div_two_le_cos (x := x)
    have k4 : x ^ 2 ≤ val t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    nlinarith

theorem sinCos2_sound (φ : α) : SCEncl (sinCos2 φ) (val φ) := by
  unfold SCEncl sinCos2
  dsimp only
  split_ifs with hs
  · simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨fφ, a1⟩, a2⟩, a3⟩ := hs
    obtain ⟨ft, fo, t1⟩ := leFin_sound a3
    have t1' := t1.trans (val_oneDn_le fo)
    have fn := (val_neg _ ft).1
    have b1 := le_sound _ _ fn fφ a1
    have b2 := le_sound _ _ fφ ft a2
    rw [(val_neg _ ft).2] at b1
    have hx : |val φ| ≤ val (ofDyadicUp 1 100 : α) := abs_le.2 ⟨b1, b2⟩
    have hx2 : |val φ / 2| ≤ val (ofDyadicUp 1 100 : α) := by
      rw [abs_div, abs_two]; linarith [abs_nonneg (val φ)]
    obtain ⟨s1, c1⟩ := small_sc ft fo hx2 t1'
    obtain ⟨s2, c2⟩ := small_sc ft fo hx t1'
    exact ⟨s1, c1, s2, c2⟩
  have hY : Encl ((Ival.point φ).mul (Ival.ofDyadic 1 2)) (val φ / 4) :=
    ((Encl.point φ).mul (Encl.ofDyadic (α := α) 1 2)).congr (by push_cast; ring)
  obtain ⟨h1, h2⟩ := dbl_sound (sinSer_sound hY) (cosSer_sound hY)
  rw [show 2 * (val φ / 4) = val φ / 2 by ring] at h1 h2
  obtain ⟨h3, h4⟩ := dbl_sound h1 h2
  rw [show 2 * (val φ / 2) = val φ by ring] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ## Interval versions -/

theorem inPi_spec {lo hi : α} (h : inPi lo hi = true) :
    isFin lo = true ∧ isFin hi = true ∧ 0 ≤ val lo ∧ val lo ≤ val hi ∧ val hi ≤ Real.pi := by
  unfold inPi at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨fl, l0⟩ := isNonneg_sound h1
  obtain ⟨-, fh, k1⟩ := leFin_sound h2
  obtain ⟨-, -, k2⟩ := leFin_sound h3
  obtain ⟨-, kp⟩ := TSPConstant.Elem.piLo_sound (α := α) h4
  exact ⟨fl, fh, l0, k1, k2.trans kp⟩

/-- **`iv_cos`** on `[lo, hi]` from the series at the two ends. -/
theorem cosIvP_sound {lo hi : α} {T : SC2 α} (hl : SCEncl T.lo (val lo))
    (hh : SCEncl T.hi (val hi)) {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (cosIvP lo hi T) (Real.cos x) := by
  unfold cosIvP
  dsimp only
  split_ifs with hp
  · obtain ⟨-, -, l0, -, hpi⟩ := inPi_spec hp
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ha, hb⟩ := hok
    obtain ⟨-, -, a1, -⟩ := hh.2.2.2 ha
    obtain ⟨-, -, -, b2⟩ := hl.2.2.2 hb
    constructor
    · exact a1.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hpi hx')
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi l0 (by linarith) hx).trans b2
  · exact pm1_encl (Real.neg_one_le_cos x) (Real.cos_le_one x)

/-- **`iv_sin`** on `[lo, hi]` from the series at the two ends. -/
theorem sinIvP_sound {lo hi : α} {T : SC2 α} (hl : SCEncl T.lo (val lo))
    (hh : SCEncl T.hi (val hi)) {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (sinIvP lo hi T) (Real.sin x) := by
  have hpi0 := Real.pi_pos
  unfold sinIvP
  dsimp only
  split_ifs with hp h1 h2
  · obtain ⟨-, -, l0, -, hpi⟩ := inPi_spec hp
    simp only [Bool.and_eq_true] at h1
    obtain ⟨c1, c2⟩ := h1
    obtain ⟨-, -, k⟩ := leFin_sound c1
    obtain ⟨-, kp⟩ := TSPConstant.Elem.piHalfLo_sound (α := α) c2
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ha, hb⟩ := hok
    obtain ⟨-, -, a1, -⟩ := hl.2.2.1 ha
    obtain ⟨-, -, -, b2⟩ := hh.2.2.1 hb
    constructor
    · exact a1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx)
    · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx').trans b2
  · obtain ⟨-, -, l0, -, hpi⟩ := inPi_spec hp
    simp only [Bool.and_eq_true] at h2
    obtain ⟨c1, c2⟩ := h2
    obtain ⟨-, -, k⟩ := leFin_sound c1
    obtain ⟨-, kp⟩ := TSPConstant.Elem.piHalfHi_sound (α := α) c2
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ha, hb⟩ := hok
    obtain ⟨-, -, -, a2⟩ := hl.2.2.1 ha
    obtain ⟨-, -, b1, -⟩ := hh.2.2.1 hb
    constructor
    · refine b1.trans ?_
      rw [← Real.sin_pi_sub (val hi), ← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    · refine le_trans ?_ a2
      rw [← Real.sin_pi_sub (val lo), ← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · obtain ⟨-, -, l0, lh, hpi⟩ := inPi_spec hp
    apply Encl.mkChk
    intro hok _ fu
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨ha, hb⟩, hm⟩ := hok
    obtain ⟨-, -, a1, -⟩ := hl.2.2.1 ha
    obtain ⟨-, -, b1, -⟩ := hh.2.2.1 hb
    obtain ⟨-, -, -, em⟩ := minChk_spec hm
    have hc := (strictConcaveOn_sin_Icc.concaveOn).min_le_of_mem_Icc
      (⟨l0, by linarith⟩ : val lo ∈ Icc 0 Real.pi) (⟨by linarith, hpi⟩ : val hi ∈ Icc 0 Real.pi)
      (⟨hx, hx'⟩ : x ∈ Icc (val lo) (val hi))
    constructor
    · rw [em]; exact (min_le_min a1 b1).trans hc
    · exact (Real.sin_le_one x).trans (one_le_val_oneUp fu)
  · exact pm1_encl (Real.neg_one_le_sin x) (Real.sin_le_one x)

/-- **`iv_sin` of half angles** on `[lo, hi] ⊆ [0, π]`. -/
theorem sinHalfIvP_sound {lo hi : α} {T : SC2 α} (hl : SCEncl T.lo (val lo))
    (hh : SCEncl T.hi (val hi)) {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (sinHalfIvP lo hi T) (Real.sin (x / 2)) := by
  have hpi0 := Real.pi_pos
  unfold sinHalfIvP
  dsimp only
  split_ifs with hp
  · obtain ⟨-, -, l0, -, hpi⟩ := inPi_spec hp
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ha, hb⟩ := hok
    obtain ⟨-, -, a1, -⟩ := hl.1 ha
    obtain ⟨-, -, -, b2⟩ := hh.1 hb
    constructor
    · exact a1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith))
    · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith)).trans b2
  · exact pm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)

theorem sc2_lo (lo hi : α) : SCEncl (sc2 lo hi).lo (val lo) := sinCos2_sound lo

theorem sc2_hi (lo hi : α) : SCEncl (sc2 lo hi).hi (val hi) := sinCos2_sound hi

theorem cosIvM_sound {lo hi : α} {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (cosIvM lo hi) (Real.cos x) :=
  cosIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx'

theorem sinIvM_sound {lo hi : α} {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (sinIvM lo hi) (Real.sin x) :=
  sinIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx'

theorem sinHalfIvM_sound {lo hi : α} {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) :
    Encl (sinHalfIvM lo hi) (Real.sin (x / 2)) :=
  sinHalfIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx'

end MainCell

end

end Gap2

end TSPConstantL2
