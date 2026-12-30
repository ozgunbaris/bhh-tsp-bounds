/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlDiscSound

/-!
# Soundness of the overlap checker: radial measures

For `ringL`, `ringU` and `meas` of `TSPCheckL2/Gap2/OvlGeom.lean`, in every model `DirArithModel`
that passes `constOK`:

* `IR S = ∫_{(0, ∞) ∩ S} r dr`; `IR_Icc`: `IR [x, y] = (max(x', y')² - x'²)/2`, `x' = max(x, 0)`,
  `y' = max(y, 0)`;
* `IR_diff2`: inclusion and exclusion for `A \ (J₁ ∪ J₂)`;
* `ringL_spec`, `ringU_spec`: lower and upper bounds of `IR [x, y]`;
* `meas_lo`, `meas_hi`: `meas` bounds `IR([lo, hi] \ ⋃ J)` from below (`upper = false`) and from
  above (`upper = true`) for at most two radial intervals `J`.
-/

open MeasureTheory Set Filter

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## `∫ r dr` over radial sets -/

/-- `IR S = ∫_{(0, ∞) ∩ S} r dr`. -/
def IR (S : Set ℝ) : ℝ := ∫ r in Ioi 0 ∩ S, r

theorem integrableOn_id_Icc (a b : ℝ) : IntegrableOn (fun r : ℝ => r) (Icc a b) :=
  (continuous_id.integrableOn_Icc)

theorem IR_nonneg (S : Set ℝ) (hS : MeasurableSet S) : 0 ≤ IR S :=
  setIntegral_nonneg (measurableSet_Ioi.inter hS) fun r hr => le_of_lt hr.1

theorem IR_mono {S T : Set ℝ} {a b : ℝ} (hST : S ⊆ T) (hT : T ⊆ Icc a b)
    (hTm : MeasurableSet T) : IR S ≤ IR T := by
  unfold IR
  refine setIntegral_mono_set ((integrableOn_id_Icc a b).mono_set
    (fun r hr => hT hr.2)) ?_ (Filter.Eventually.of_forall fun r hr => ⟨hr.1, hST hr.2⟩)
  exact (ae_restrict_iff' (measurableSet_Ioi.inter hTm)).2
    (Filter.Eventually.of_forall fun r hr => le_of_lt hr.1)

/-- `IR [x, y]` in closed form. -/
theorem IR_Icc (x y : ℝ) :
    IR (Icc x y) = (max (max y 0) (max x 0) ^ 2 - max x 0 ^ 2) / 2 := by
  set x' := max x 0
  set y' := max y 0
  unfold IR
  rcases le_or_gt x' y' with hxy | hxy
  · rw [max_eq_left hxy]
    have h1 : Ioc x' y' ⊆ Ioi 0 ∩ Icc x y := fun r hr => by
      have : 0 ≤ x' := le_max_right _ _
      refine ⟨lt_of_le_of_lt this hr.1, le_trans (le_max_left _ _) hr.1.le, ?_⟩
      rcases le_total y 0 with hy | hy
      · exfalso
        have : y' = 0 := max_eq_right hy
        linarith [hr.1, hr.2, le_max_right x 0]
      · have : y' = y := max_eq_left hy
        linarith [hr.2]
    have h2 : Ioi 0 ∩ Icc x y ⊆ Icc x' y' := fun r hr =>
      ⟨max_le hr.2.1 hr.1.le, le_trans hr.2.2 (le_max_left _ _)⟩
    have e : ∫ r in Icc x' y', r = (y' ^ 2 - x' ^ 2) / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy, integral_id]
    have e' : ∫ r in Ioc x' y', r = (y' ^ 2 - x' ^ 2) / 2 := by
      rw [← intervalIntegral.integral_of_le hxy, integral_id]
    have hx0 : 0 ≤ x' := le_max_right _ _
    have lo : ∫ r in Ioc x' y', r ≤ ∫ r in Ioi 0 ∩ Icc x y, r :=
      setIntegral_mono_set ((integrableOn_id_Icc x' y').mono_set fun r hr => h2 hr)
        ((ae_restrict_iff' (measurableSet_Ioi.inter measurableSet_Icc)).2
          (Filter.Eventually.of_forall fun r hr => le_of_lt hr.1))
        (Filter.Eventually.of_forall fun r hr => h1 hr)
    have hi : ∫ r in Ioi 0 ∩ Icc x y, r ≤ ∫ r in Icc x' y', r :=
      setIntegral_mono_set (integrableOn_id_Icc x' y')
        ((ae_restrict_iff' measurableSet_Icc).2
          (Filter.Eventually.of_forall fun r hr => le_trans hx0 hr.1))
        (Filter.Eventually.of_forall fun r hr => h2 hr)
    linarith
  · rw [max_eq_right hxy.le, sub_self, zero_div]
    have : Ioi 0 ∩ Icc x y = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h0 hx hy
      have : x' ≤ r := max_le hx h0.le
      have : r ≤ y' := le_trans hy (le_max_left _ _)
      linarith
    rw [this, Measure.restrict_empty, integral_zero_measure]

/-- Inclusion and exclusion for `A \ J`. -/
theorem setIntegral_diff1 {f : ℝ → ℝ} {A J : Set ℝ} (hf : IntegrableOn f A) (hA : MeasurableSet A)
    (hJ : MeasurableSet J) :
    ∫ r in A \ J, f r = (∫ r in A, f r) - ∫ r in A ∩ J, f r := by
  have i1 : ∫ r in A, f r = (∫ r in A \ J, f r) + ∫ r in A ∩ J, f r := by
    conv_lhs => rw [← sdiff_union_inter A J]
    exact setIntegral_union disjoint_sdiff_inter (hA.inter hJ)
      (hf.mono_set sdiff_subset) (hf.mono_set inter_subset_left)
  linarith

/-- Inclusion and exclusion for `A \ (J₁ ∪ J₂)`. -/
theorem setIntegral_diff2 {f : ℝ → ℝ} {A J1 J2 : Set ℝ} (hf : IntegrableOn f A)
    (hA : MeasurableSet A) (hJ1 : MeasurableSet J1) (hJ2 : MeasurableSet J2) :
    ∫ r in A \ (J1 ∪ J2), f r = (∫ r in A, f r) - (∫ r in A ∩ J1, f r) - (∫ r in A ∩ J2, f r) +
      ∫ r in A ∩ J1 ∩ J2, f r := by
  have i1 := setIntegral_diff1 hf hA (hJ1.union hJ2)
  have e2 : A ∩ (J1 ∪ J2) = (A ∩ J1) ∪ ((A ∩ J2) \ J1) := by
    ext r; simp only [mem_inter_iff, mem_union, mem_diff]; tauto
  have i2 : ∫ r in A ∩ (J1 ∪ J2), f r = (∫ r in A ∩ J1, f r) + ∫ r in (A ∩ J2) \ J1, f r := by
    rw [e2]
    exact setIntegral_union (disjoint_sdiff_right.mono_left inter_subset_right)
      ((hA.inter hJ2).diff hJ1) (hf.mono_set inter_subset_left)
      (hf.mono_set fun r hr => hr.1.1)
  have i3 := setIntegral_diff1 (hf.mono_set (inter_subset_left : A ∩ J2 ⊆ A)) (hA.inter hJ2) hJ1
  rw [inter_right_comm A J1 J2]
  linarith

theorem IR_diff1 {A J : Set ℝ} {a b : ℝ} (hA : MeasurableSet A) (hAb : A ⊆ Icc a b)
    (hJ : MeasurableSet J) : IR (A \ J) = IR A - IR (A ∩ J) := by
  unfold IR
  have hf : IntegrableOn (fun r : ℝ => r) (Ioi 0 ∩ A) :=
    (integrableOn_id_Icc a b).mono_set fun r hr => hAb hr.2
  rw [← inter_sdiff_assoc, setIntegral_diff1 hf (measurableSet_Ioi.inter hA) hJ, inter_assoc]

theorem IR_diff2 {A J1 J2 : Set ℝ} {a b : ℝ} (hA : MeasurableSet A) (hAb : A ⊆ Icc a b)
    (hJ1 : MeasurableSet J1) (hJ2 : MeasurableSet J2) :
    IR (A \ (J1 ∪ J2)) = IR A - IR (A ∩ J1) - IR (A ∩ J2) + IR (A ∩ J1 ∩ J2) := by
  unfold IR
  have hf : IntegrableOn (fun r : ℝ => r) (Ioi 0 ∩ A) :=
    (integrableOn_id_Icc a b).mono_set fun r hr => hAb hr.2
  rw [← inter_sdiff_assoc, setIntegral_diff2 hf (measurableSet_Ioi.inter hA) hJ1 hJ2,
    inter_assoc, inter_assoc, inter_assoc, inter_assoc]

/-! ## `ringL`, `ringU` -/

theorem clamp0_spec (hC : constOK α = true) {x : α × Bool} (h : (clamp0 x).2 = true) :
    x.2 = true ∧ fin (clamp0 x).1 = true ∧ vl (clamp0 x).1 = max (vl x.1) 0 := by
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec hC
  obtain ⟨h1, -, f, v1, v2⟩ := maxUB_spec h
  unfold clamp0 at h ⊢
  simp only [maxUB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨-, -⟩, h3⟩ := h
  obtain ⟨-, -, -, v⟩ := DirArithModel.maxChk_spec h3
  refine ⟨h1, f, ?_⟩
  rw [v, z0]

theorem lo_addDnC {a b : α} (fa : fin a = true) (fb : fin b = true) :
    Lo (chk (addDn a b)) (vl a + vl b) := fun h => ⟨h, DirArithModel.addDn_le a b fa fb h⟩

theorem hi_addUpC {a b : α} (fa : fin a = true) (fb : fin b = true) :
    Hi (chk (addUp a b)) (vl a + vl b) := fun h => ⟨h, DirArithModel.le_addUp a b fa fb h⟩

theorem ringLo_spec {a b : α} (fa : fin a = true) (fb : fin b = true) (h0 : 0 ≤ vl a)
    (hab : vl a ≤ vl b) : Lo (ringLo a b) ((vl b ^ 2 - vl a ^ 2) / 2) := by
  unfold ringLo
  have l1 := lo_lo0 (lo_subDnC fb fa) (by linarith : 0 ≤ vl b - vl a)
  have l2 := lo_lo0 (lo_addDnC fb fa) (by linarith : 0 ≤ vl b + vl a)
  have l3 := lo_lo0 (lo_mulL l1 l2 (by linarith) (by linarith))
    (mul_nonneg (by linarith : 0 ≤ vl b - vl a) (by linarith : 0 ≤ vl b + vl a))
  have l4 := lo_mulL ((lo_cDn (α := α) 1 1).mono (le_refl _)) l3 (by norm_num)
    (mul_nonneg (by linarith : 0 ≤ vl b - vl a) (by linarith : 0 ≤ vl b + vl a))
  refine (lo_lo0 l4 (mul_nonneg (by norm_num) (mul_nonneg (by linarith : 0 ≤ vl b - vl a)
    (by linarith : 0 ≤ vl b + vl a)))).mono (le_of_eq ?_)
  norm_num; ring

theorem ringHi_spec {a b : α} (fa : fin a = true) (fb : fin b = true) (h0 : 0 ≤ vl a)
    (hab : vl a ≤ vl b) : Hi (ringHi a b) ((vl b ^ 2 - vl a ^ 2) / 2) := by
  unfold ringHi
  have l1 := hi_subUpC fb fa
  have l2 := hi_addUpC fb fa
  have l3 := hi_mul l1 l2 (by linarith) (by linarith)
  have l4 := hi_mul ((hi_cUp (α := α) 1 1).mono (le_refl _)) l3 (by norm_num)
    (mul_nonneg (by linarith : 0 ≤ vl b - vl a) (by linarith : 0 ≤ vl b + vl a))
  refine l4.mono (le_of_eq ?_)
  norm_num; ring

theorem ringL_spec (hC : constOK α = true) {x y : α × Bool} {X Y : ℝ}
    (hx : x.2 = true → vl x.1 = X) (hy : y.2 = true → vl y.1 = Y) :
    Lo (ringL x y) (IR (Icc X Y)) := by
  unfold ringL
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hx2, fx, vx⟩ := clamp0_spec hC h1
    obtain ⟨hy2, fy, vy⟩ := clamp0_spec hC h2
    have le := DirArithModel.le_sound _ _ fx fy h3
    rw [hx hx2] at vx
    rw [hy hy2] at vy
    rw [IR_Icc, ← vx, ← vy, max_eq_left le]
    exact ringLo_spec fx fy (by rw [vx]; exact le_max_right _ _) le
  · exact lo_zLo (IR_nonneg _ measurableSet_Icc)

theorem ringU_spec (hC : constOK α = true) {x y : α × Bool} {X Y : ℝ}
    (hx : x.2 = true → vl x.1 = X) (hy : y.2 = true → vl y.1 = Y) :
    Hi (ringU x y) (IR (Icc X Y)) := by
  unfold ringU
  dsimp only
  split_ifs with h1 h2 h3
  · intro h; simp at h
  all_goals
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    obtain ⟨hx2, fx, vx⟩ := clamp0_spec hC h1.1
    obtain ⟨hy2, fy, vy⟩ := clamp0_spec hC h1.2
    rw [hx hx2] at vx
    rw [hy hy2] at vy
    rw [IR_Icc, ← vx, ← vy]
  · have le := DirArithModel.le_sound _ _ fy fx h2
    rw [max_eq_right le, sub_self, zero_div]
    exact hi_zHi le_rfl
  · have le := DirArithModel.le_sound _ _ fx fy h3
    rw [max_eq_left le]
    exact ringHi_spec fx fy (by rw [vx]; exact le_max_right _ _) le
  · have h0 : 0 ≤ vl (clamp0 y).1 := by rw [vy]; exact le_max_right _ _
    have hx0 : 0 ≤ vl (clamp0 x).1 := by rw [vx]; exact le_max_right _ _
    have := hi_mul ((hi_cUp (α := α) 1 1).mono (le_refl _)) (hi_sqPt (clamp0 y).1)
      (by norm_num) (sq_nonneg _)
    refine this.mono ?_
    rcases le_total (vl (clamp0 x).1) (vl (clamp0 y).1) with h | h
    · rw [max_eq_left h]; norm_num; nlinarith
    · rw [max_eq_right h]; norm_num; positivity

/-! ## `meas` -/

theorem maxUB_val {a b : α × Bool} (h : (maxUB a b).2 = true) :
    vl (maxUB a b).1 = max (vl a.1) (vl b.1) := by
  simp only [maxUB, Bool.and_eq_true] at h ⊢
  exact (DirArithModel.maxChk_spec h.2).2.2.2

theorem minLB_val {a b : α × Bool} (h : (minLB a b).2 = true) :
    vl (minLB a b).1 = min (vl a.1) (vl b.1) := by
  simp only [minLB, Bool.and_eq_true] at h ⊢
  exact (DirArithModel.minChk_spec h.2).2.2.2

theorem maxUB_val2 {a b c : α × Bool} (h : (maxUB (maxUB a b) c).2 = true) :
    vl (maxUB (maxUB a b) c).1 = max (max (vl a.1) (vl b.1)) (vl c.1) := by
  rw [maxUB_val h, maxUB_val (maxUB_spec h).1]

theorem minLB_val2 {a b c : α × Bool} (h : (minLB (minLB a b) c).2 = true) :
    vl (minLB (minLB a b) c).1 = min (min (vl a.1) (vl b.1)) (vl c.1) := by
  rw [minLB_val h, minLB_val (minLB_spec h).1]

/-- The real radial interval of `I`. -/
def rIcc (I : RIv α) : Set ℝ := Icc (vl I.lo) (vl I.hi)

theorem IR_split1 (L H a b : ℝ) :
    IR (Icc L H \ Icc a b) = IR (Icc L H) - IR (Icc (max L a) (min H b)) := by
  rw [IR_diff1 measurableSet_Icc (subset_refl _) measurableSet_Icc, Icc_inter_Icc]

theorem IR_split2 (L H a1 b1 a2 b2 : ℝ) :
    IR (Icc L H \ (Icc a1 b1 ∪ Icc a2 b2)) = IR (Icc L H) - IR (Icc (max L a1) (min H b1)) -
      IR (Icc (max L a2) (min H b2)) + IR (Icc (max (max L a1) a2) (min (min H b1) b2)) := by
  rw [IR_diff2 measurableSet_Icc (subset_refl _) measurableSet_Icc measurableSet_Icc,
    Icc_inter_Icc, Icc_inter_Icc, Icc_inter_Icc]

theorem meas_lo0 (hC : constOK α = true) (lo hi : α × Bool) :
    Lo (meas lo hi [] false) (IR (Icc (vl lo.1) (vl hi.1))) := by
  simp only [meas, Bool.false_eq_true, ↓reduceIte]
  exact lo_lo0 (ringL_spec hC (fun _ => rfl) (fun _ => rfl)) (IR_nonneg _ measurableSet_Icc)

theorem meas_hi0 (hC : constOK α = true) (lo hi : α × Bool) :
    Hi (meas lo hi [] true) (IR (Icc (vl lo.1) (vl hi.1))) := by
  simp only [meas, ↓reduceIte]
  exact ringU_spec hC (fun _ => rfl) (fun _ => rfl)

theorem meas_lo1 (hC : constOK α = true) (lo hi : α × Bool) (I : RIv α) :
    Lo (meas lo hi [I] false) (IR (Icc (vl lo.1) (vl hi.1) \ rIcc I)) := by
  have hnn := IR_nonneg (Icc (vl lo.1) (vl hi.1) \ rIcc I) (measurableSet_Icc.diff measurableSet_Icc)
  simp only [meas, Bool.false_eq_true, ↓reduceIte]
  refine lo_lo0 ?_ hnn
  unfold rIcc
  rw [IR_split1]
  exact lo_sub (ringL_spec hC (fun _ => rfl) (fun _ => rfl))
    (ringU_spec hC (fun h => maxUB_val h) (fun h => minLB_val h))

theorem meas_hi1 (hC : constOK α = true) (lo hi : α × Bool) (I : RIv α) :
    Hi (meas lo hi [I] true) (IR (Icc (vl lo.1) (vl hi.1) \ rIcc I)) := by
  simp only [meas, ↓reduceIte]
  unfold rIcc
  rw [IR_split1]
  exact hi_sub (ringU_spec hC (fun _ => rfl) (fun _ => rfl))
    (ringL_spec hC (fun h => maxUB_val h) (fun h => minLB_val h))

theorem meas_lo2 (hC : constOK α = true) (lo hi : α × Bool) (I1 I2 : RIv α) :
    Lo (meas lo hi [I1, I2] false) (IR (Icc (vl lo.1) (vl hi.1) \ (rIcc I1 ∪ rIcc I2))) := by
  have hnn := IR_nonneg (Icc (vl lo.1) (vl hi.1) \ (rIcc I1 ∪ rIcc I2))
    (measurableSet_Icc.diff (measurableSet_Icc.union measurableSet_Icc))
  simp only [meas, Bool.false_eq_true, ↓reduceIte]
  refine lo_lo0 ?_ hnn
  unfold rIcc
  rw [IR_split2]
  exact lo_add (lo_sub (lo_sub (ringL_spec hC (fun _ => rfl) (fun _ => rfl))
    (ringU_spec hC (fun h => maxUB_val h) (fun h => minLB_val h)))
    (ringU_spec hC (fun h => maxUB_val h) (fun h => minLB_val h)))
    (ringL_spec hC (fun h => maxUB_val2 h) (fun h => minLB_val2 h))

theorem meas_hi2 (hC : constOK α = true) (lo hi : α × Bool) (I1 I2 : RIv α) :
    Hi (meas lo hi [I1, I2] true) (IR (Icc (vl lo.1) (vl hi.1) \ (rIcc I1 ∪ rIcc I2))) := by
  simp only [meas, ↓reduceIte]
  unfold rIcc
  rw [IR_split2]
  exact hi_add (hi_sub (hi_sub (ringU_spec hC (fun _ => rfl) (fun _ => rfl))
    (ringL_spec hC (fun h => maxUB_val h) (fun h => minLB_val h)))
    (ringL_spec hC (fun h => maxUB_val h) (fun h => minLB_val h)))
    (ringU_spec hC (fun h => maxUB_val2 h) (fun h => minLB_val2 h))

/-! ## `meas` with the flags of its arguments -/

theorem clamp0_flag {x : α × Bool} (h : (clamp0 x).2 = true) : x.2 = true :=
  (maxUB_spec h).1

theorem ringU_flag {x y : α × Bool} (h : (ringU x y).2 = true) : x.2 = true ∧ y.2 = true := by
  by_contra hc
  have h' : ¬ ((clamp0 x).2 = true ∧ (clamp0 y).2 = true) := fun h' =>
    hc ⟨clamp0_flag h'.1, clamp0_flag h'.2⟩
  unfold ringU at h
  dsimp only at h
  have hc' : (!((clamp0 x).2 && (clamp0 y).2)) = true := by
    cases h1 : (clamp0 x).2 <;> cases h2 : (clamp0 y).2 <;> simp_all
  rw [if_pos hc'] at h
  simp at h

theorem addLo_flag {a b : α × Bool} (h : (addLo a b).2 = true) : a.2 = true ∧ b.2 = true := by
  simp only [addLo, Bool.and_eq_true] at h; exact h.1

theorem lo0_lo_of {p : α × Bool} {Y : ℝ} (hY0 : 0 ≤ Y) (h : p.2 = true → Lo p Y) :
    Lo (lo0 p) Y := by
  unfold lo0
  split_ifs with hp
  · simp only [Bool.and_eq_true] at hp; exact h hp.1
  · exact lo_zLo hY0

theorem ringL_noflag {x y : α × Bool} (h : ¬ (x.2 = true ∧ y.2 = true)) : ringL x y = zLo := by
  unfold ringL
  dsimp only
  rw [if_neg]
  intro hc
  simp only [Bool.and_eq_true] at hc
  exact h ⟨clamp0_flag hc.1.1, clamp0_flag hc.1.2⟩

theorem lo0_noflag {p : α × Bool} (h : p.2 = false) : lo0 p = zLo := by
  unfold lo0; simp [h]

theorem lo_zLo0 {x : ℝ} (hx : 0 ≤ x) : Lo (zLo : α × Bool) x := lo_zLo hx

theorem meas_lo0' (hC : constOK α = true) (lo hi : α × Bool) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : lo.2 = true → hi.2 = true → IR (Icc (vl lo.1) (vl hi.1)) ≤ Y) :
    Lo (meas lo hi [] false) Y := by
  by_cases h : lo.2 = true ∧ hi.2 = true
  · exact (meas_lo0 hC lo hi).mono (hY h.1 h.2)
  · simp only [meas, Bool.false_eq_true, ↓reduceIte]
    rw [ringL_noflag h]
    unfold lo0; split_ifs <;> exact lo_zLo hY0

theorem meas_lo1' (hC : constOK α = true) (lo hi : α × Bool) (I : RIv α) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : lo.2 = true → hi.2 = true → I.ok = true → IR (Icc (vl lo.1) (vl hi.1) \ rIcc I) ≤ Y) :
    Lo (meas lo hi [I] false) Y := by
  by_cases h : lo.2 = true ∧ hi.2 = true ∧ I.ok = true
  · exact (meas_lo1 hC lo hi I).mono (hY h.1 h.2.1 h.2.2)
  · simp only [meas, Bool.false_eq_true, ↓reduceIte]
    refine lo0_lo_of hY0 fun hp => absurd ?_ h
    obtain ⟨-, hc⟩ := subLo_flag hp
    obtain ⟨h1, h2⟩ := ringU_flag hc
    obtain ⟨a1, a2, -⟩ := maxUB_spec h1
    obtain ⟨a3, -, -⟩ := minLB_spec h2
    exact ⟨a1, a3, a2⟩

theorem meas_lo2' (hC : constOK α = true) (lo hi : α × Bool) (I1 I2 : RIv α) {Y : ℝ}
    (hY0 : 0 ≤ Y)
    (hY : lo.2 = true → hi.2 = true → I1.ok = true → I2.ok = true →
      IR (Icc (vl lo.1) (vl hi.1) \ (rIcc I1 ∪ rIcc I2)) ≤ Y) :
    Lo (meas lo hi [I1, I2] false) Y := by
  by_cases h : lo.2 = true ∧ hi.2 = true ∧ I1.ok = true ∧ I2.ok = true
  · exact (meas_lo2 hC lo hi I1 I2).mono (hY h.1 h.2.1 h.2.2.1 h.2.2.2)
  · simp only [meas, Bool.false_eq_true, ↓reduceIte]
    refine lo0_lo_of hY0 fun hp => absurd ?_ h
    obtain ⟨hp1, -⟩ := addLo_flag hp
    obtain ⟨hp2, hc2⟩ := subLo_flag hp1
    obtain ⟨-, hc1⟩ := subLo_flag hp2
    obtain ⟨h1, h2⟩ := ringU_flag hc1
    obtain ⟨h3, -⟩ := ringU_flag hc2
    obtain ⟨a1, a2, -⟩ := maxUB_spec h1
    obtain ⟨a3, -, -⟩ := minLB_spec h2
    obtain ⟨-, a4, -⟩ := maxUB_spec h3
    exact ⟨a1, a3, a2, a4⟩

/-- The real set of a sure radial interval (empty unless it is flagged). -/
def sIcc (I : RIv α) : Set ℝ := {r | I.ok = true ∧ r ∈ Icc (vl I.lo) (vl I.hi)}

theorem meas_hi0' (hC : constOK α = true) (lo hi : α × Bool) {Y : ℝ}
    (hY : lo.2 = true → hi.2 = true → Y ≤ IR (Icc (vl lo.1) (vl hi.1))) :
    Hi (meas lo hi [] true) Y := by
  intro hf
  have hf' := hf
  simp only [meas, ↓reduceIte] at hf'
  obtain ⟨a1, a2⟩ := ringU_flag hf'
  exact ((meas_hi0 hC lo hi).mono (hY a1 a2)) hf

theorem meas_hi1' (hC : constOK α = true) (lo hi : α × Bool) (I : RIv α) {Y : ℝ}
    (hY : lo.2 = true → hi.2 = true → Y ≤ IR (Icc (vl lo.1) (vl hi.1) \ sIcc I)) :
    Hi (meas lo hi [I] true) Y := by
  intro hf
  have hf' := hf
  simp only [meas, ↓reduceIte, subHi, addHi, negB, Bool.and_eq_true] at hf'
  obtain ⟨a1, a2⟩ := ringU_flag hf'.1.1
  have hY' := hY a1 a2
  by_cases hI : I.ok = true
  · have e : sIcc I = rIcc I := by
      ext r; simp [sIcc, rIcc, hI]
    rw [e] at hY'
    exact ((meas_hi1 hC lo hi I).mono hY') hf
  · have e : sIcc I = ∅ := by
      ext r; simp [sIcc, hI]
    rw [e, diff_empty] at hY'
    have h0 : Lo (ringL (maxUB lo (I.lo, I.ok)) (minLB hi (I.hi, I.ok))) (0 : ℝ) := by
      rw [ringL_noflag]
      · exact lo_zLo le_rfl
      · rintro ⟨h1, -⟩
        exact hI (maxUB_spec h1).2.1
    have := hi_sub (ringU_spec hC (X := vl lo.1) (Y := vl hi.1) (fun _ => rfl) (fun _ => rfl)) h0
    simp only [meas, ↓reduceIte]
    exact (this.mono (by linarith)) hf

theorem meas_hi2' (hC : constOK α = true) (lo hi : α × Bool) (I1 I2 : RIv α) {Y : ℝ}
    (hY : lo.2 = true → hi.2 = true → I1.ok = true → I2.ok = true →
      Y ≤ IR (Icc (vl lo.1) (vl hi.1) \ (rIcc I1 ∪ rIcc I2))) :
    Hi (meas lo hi [I1, I2] true) Y := by
  intro hf
  have hf' := hf
  simp only [meas, ↓reduceIte, subHi, addHi, negB, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, -⟩, hB⟩, -⟩ := hf'
  obtain ⟨a1, a2⟩ := ringU_flag hA
  obtain ⟨b1, b2⟩ := ringU_flag hB
  obtain ⟨c1, c2, -⟩ := maxUB_spec b1
  obtain ⟨-, c3, -⟩ := maxUB_spec c1
  exact ((meas_hi2 hC lo hi I1 I2).mono (hY a1 a2 c3 c2)) hf

end Gap2.Ovl

end

end TSPConstantL2
