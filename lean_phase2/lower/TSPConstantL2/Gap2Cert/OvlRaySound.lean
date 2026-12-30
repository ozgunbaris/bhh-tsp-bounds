/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlMeasSound
import TSPConstantL2.Overlap.Sector

/-!
# Soundness of the overlap checker: rays through a sector (Lemma O5)

For `discRel`, `bEnds`, `sectorB`, `sureIv` and `possIv` of `TSPCheckL2/Gap2/OvlGeom.lean`, in
every model `DirArithModel` that passes `constOK`:

* `sinus_min`, `sinus_max`: `b(ψ) = dx cos ψ + dy sin ψ` on `[ψ_a, ψ_b]` (width `≤ 3`) lies between
  its end values when the sign of `b'` at an end says so;
* `sectorB_lo`, `sectorB_hi`: the bounds of `sector_b`;
* `RIv.In`, `RIv.Out`: a radial interval lies in, or contains, a radial set;
* `sureIv_in`, `possIv_out`: the sure set lies in `quadSet b p`, the possible set contains it.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl
open TSPConstantL2.Overlap (quadSet ray_quad_iff ray_quad_empty root_mul)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## `b(ψ)` over a sector -/

theorem cos_ge_min_left {A B Y : ℝ} (hAY : A ≤ Y) (hYB : Y ≤ B) (hw : B - A ≤ 3)
    (hs : Real.sin A ≤ 0) : min (Real.cos A) (Real.cos B) ≤ Real.cos Y := by
  have hπ := Real.pi_gt_three
  set k : ℤ := ⌊(A + Real.pi) / (2 * Real.pi)⌋
  have h1 : (k : ℝ) ≤ (A + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (A + Real.pi) / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have e : ∀ z : ℝ, Real.cos z = Real.cos (z - k * (2 * Real.pi)) := fun z =>
    (Real.cos_sub_int_mul_two_pi z k).symm
  have es : Real.sin A = Real.sin (A - k * (2 * Real.pi)) := (Real.sin_sub_int_mul_two_pi A k).symm
  rw [e A, e B, e Y]
  rw [es] at hs
  set A' := A - k * (2 * Real.pi)
  set B' := B - k * (2 * Real.pi)
  set Y' := Y - k * (2 * Real.pi)
  have hA1 : -Real.pi ≤ A' := by simp only [A']; linarith
  have hA2 : A' ≤ 0 := by
    by_contra hc
    push_neg at hc
    have : A' < Real.pi := by simp only [A']; linarith
    linarith [Real.sin_pos_of_pos_of_lt_pi hc this]
  rcases le_total Y' 0 with hy | hy
  · refine (min_le_left _ _).trans ?_
    rw [← Real.cos_neg A', ← Real.cos_neg Y']
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · refine (min_le_right _ _).trans ?_
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy (by simp only [B', A'] at *; linarith)
      (by simp only [Y', B']; linarith)

theorem cos_ge_min_right {A B Y : ℝ} (hAY : A ≤ Y) (hYB : Y ≤ B) (hw : B - A ≤ 3)
    (hs : 0 ≤ Real.sin B) : min (Real.cos A) (Real.cos B) ≤ Real.cos Y := by
  have := cos_ge_min_left (A := -B) (B := -A) (Y := -Y) (by linarith) (by linarith) (by linarith)
    (by rw [Real.sin_neg]; linarith)
  rwa [Real.cos_neg, Real.cos_neg, Real.cos_neg, min_comm] at this

/-- `b(ψ) = dx cos ψ + dy sin ψ`. -/
def bv (dx dy ψ : ℝ) : ℝ := dx * Real.cos ψ + dy * Real.sin ψ

/-- `b'(ψ) = -dx sin ψ + dy cos ψ`. -/
def bd (dx dy ψ : ℝ) : ℝ := dy * Real.cos ψ - dx * Real.sin ψ

theorem bv_polar (dx dy ψ : ℝ) :
    bv dx dy ψ = ‖(⟨dx, dy⟩ : ℂ)‖ * Real.cos (ψ - Complex.arg ⟨dx, dy⟩) ∧
      bd dx dy ψ = -(‖(⟨dx, dy⟩ : ℂ)‖ * Real.sin (ψ - Complex.arg ⟨dx, dy⟩)) := by
  have hc := Complex.norm_mul_cos_arg (⟨dx, dy⟩ : ℂ)
  have hs := Complex.norm_mul_sin_arg (⟨dx, dy⟩ : ℂ)
  generalize ‖(⟨dx, dy⟩ : ℂ)‖ = n at hc hs ⊢
  generalize Complex.arg ⟨dx, dy⟩ = a at hc hs ⊢
  simp only at hc hs
  unfold bv bd
  rw [Real.cos_sub, Real.sin_sub, ← hc, ← hs]
  constructor <;> ring

theorem sinus_min {dx dy ψa ψb ψ : ℝ} (h1 : ψa ≤ ψ) (h2 : ψ ≤ ψb) (hw : ψb - ψa ≤ 3)
    (hd : 0 ≤ bd dx dy ψa ∨ bd dx dy ψb ≤ 0) :
    min (bv dx dy ψa) (bv dx dy ψb) ≤ bv dx dy ψ := by
  obtain ⟨ea, da⟩ := bv_polar dx dy ψa
  obtain ⟨eb, db⟩ := bv_polar dx dy ψb
  obtain ⟨e, -⟩ := bv_polar dx dy ψ
  rw [ea, eb, e]
  set n := ‖(⟨dx, dy⟩ : ℂ)‖
  set α0 := Complex.arg ⟨dx, dy⟩
  have hn : 0 ≤ n := norm_nonneg _
  rcases hn.lt_or_eq with hn | hn
  · rw [← mul_min_of_nonneg _ _ hn.le]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    rcases hd with hd | hd
    · rw [da] at hd
      have : Real.sin (ψa - α0) ≤ 0 := by
        by_contra hc; push_neg at hc; nlinarith [mul_pos hn hc]
      exact cos_ge_min_left (by linarith) (by linarith) (by linarith) this
    · rw [db] at hd
      have : 0 ≤ Real.sin (ψb - α0) := by
        by_contra hc; push_neg at hc; nlinarith [mul_neg_of_pos_of_neg hn hc]
      exact cos_ge_min_right (by linarith) (by linarith) (by linarith) this
  · rw [← hn]; simp

theorem sinus_max {dx dy ψa ψb ψ : ℝ} (h1 : ψa ≤ ψ) (h2 : ψ ≤ ψb) (hw : ψb - ψa ≤ 3)
    (hd : bd dx dy ψa ≤ 0 ∨ 0 ≤ bd dx dy ψb) :
    bv dx dy ψ ≤ max (bv dx dy ψa) (bv dx dy ψb) := by
  have e1 : ∀ ψ, bv (-dx) (-dy) ψ = -bv dx dy ψ := fun ψ => by unfold bv; ring
  have e2 : ∀ ψ, bd (-dx) (-dy) ψ = -bd dx dy ψ := fun ψ => by unfold bd; ring
  have hd' : 0 ≤ bd (-dx) (-dy) ψa ∨ bd (-dx) (-dy) ψb ≤ 0 := by
    rw [e2, e2]
    rcases hd with h | h
    · left; linarith
    · right; linarith
  have := sinus_min h1 h2 hw hd'
  rw [e1, e1, e1] at this
  rcases le_total (bv dx dy ψa) (bv dx dy ψb) with h | h
  · rw [max_eq_right h]; rw [min_eq_right (by linarith)] at this; linarith
  · rw [max_eq_left h]; rw [min_eq_left (by linarith)] at this; linarith

theorem abs_bv_le (dx dy ψ : ℝ) : |bv dx dy ψ| ≤ Real.sqrt (dx ^ 2 + dy ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold bv
  nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (dx * Real.sin ψ - dy * Real.cos ψ)]

/-! ## `sector_b` -/

/-- The default entry of `sectorB`. -/
abbrev badE : Ival α × Ival α := (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)

/-- The two end entries of `sectorB` enclose `b` and `b'` at `ψ_a`, `ψ_b`. -/
structure EndsOK (BE : Array (Ival α × Ival α)) (k : Nat) (dx dy ψa ψb : ℝ) : Prop where
  b0 : Encl (BE.getD k badE).1 (bv dx dy ψa)
  d0 : Encl (BE.getD k badE).2 (bd dx dy ψa)
  b1 : Encl (BE.getD (k + 1) badE).1 (bv dx dy ψb)
  d1 : Encl (BE.getD (k + 1) badE).2 (bd dx dy ψb)

theorem sectorB_lo {BE : Array (Ival α × Ival α)} {k : Nat} {nh : α × Bool} {dx dy ψa ψb ψ : ℝ}
    (hE : EndsOK BE k dx dy ψa ψb) (hnh : Hi nh (Real.sqrt (dx ^ 2 + dy ^ 2)))
    (h1 : ψa ≤ ψ) (h2 : ψ ≤ ψb) (hw : ψb - ψa ≤ 3) :
    Lo (sectorB BE k nh).1 (bv dx dy ψ) := by
  unfold sectorB
  dsimp only
  split_ifs with hc
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    refine (lo_minLB (lo_ofEncl hE.b0) (lo_ofEncl hE.b1)).mono (sinus_min h1 h2 hw ?_)
    rcases hc with ⟨ho, hn⟩ | ⟨ho, hn⟩
    · left; exact le_trans (DirArithModel.isNonneg_sound hn).2 (hE.d0 ho).2.2.1
    · right; exact le_trans (hE.d1 ho).2.2.2 (DirArithModel.isNonpos_sound hn).2
  · exact (lo_neg hnh).mono (by have := abs_bv_le dx dy ψ; rw [abs_le] at this; linarith)

theorem sectorB_hi {BE : Array (Ival α × Ival α)} {k : Nat} {nh : α × Bool} {dx dy ψa ψb ψ : ℝ}
    (hE : EndsOK BE k dx dy ψa ψb) (hnh : Hi nh (Real.sqrt (dx ^ 2 + dy ^ 2)))
    (h1 : ψa ≤ ψ) (h2 : ψ ≤ ψb) (hw : ψb - ψa ≤ 3) :
    Hi (sectorB BE k nh).2 (bv dx dy ψ) := by
  unfold sectorB
  dsimp only
  split_ifs with hc
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    refine (hi_maxUB (hi_ofEncl hE.b0) (hi_ofEncl hE.b1)).mono (sinus_max h1 h2 hw ?_)
    rcases hc with ⟨ho, hn⟩ | ⟨ho, hn⟩
    · left; exact le_trans (hE.d0 ho).2.2.2 (DirArithModel.isNonpos_sound hn).2
    · right; exact le_trans (DirArithModel.isNonneg_sound hn).2 (hE.d1 ho).2.2.1
  · exact hnh.mono (by have := abs_bv_le dx dy ψ; rw [abs_le] at this; linarith)

/-- `b_ends` encloses `b` and `b'` at a table angle. -/
theorem bEnds_getD {R : DiscRel α} {CS : Array (Ival α × Ival α)} {dx dy : ℝ}
    (hx : Encl R.dx dx) (hy : Encl R.dy dy) {j : Nat} {ψ : ℝ}
    (hcs : j < CS.size → Encl (CS.getD j badE).1 (Real.cos ψ) ∧
      Encl (CS.getD j badE).2 (Real.sin ψ)) :
    Encl ((bEnds R CS).getD j badE).1 (bv dx dy ψ) ∧
      Encl ((bEnds R CS).getD j badE).2 (bd dx dy ψ) := by
  unfold bEnds
  by_cases hj : j < CS.size
  · obtain ⟨hc, hs⟩ := hcs hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some] at hc hs ⊢
    exact ⟨((hx.mul hc).add (hy.mul hs)).congr (by unfold bv; ring),
      ((hy.mul hc).sub (hx.mul hs)).congr (by unfold bd; ring)⟩
  · have : (CS.map fun cs => ((R.dx.mul cs.1).add (R.dy.mul cs.2),
        (R.dy.mul cs.1).sub (R.dx.mul cs.2))).getD j badE = badE := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      rw [Array.getElem?_eq_none (by simpa using hj)]
      rfl
    rw [this]
    exact ⟨Encl.of_not_ok rfl, Encl.of_not_ok rfl⟩

/-! ## Sure and possible radial sets -/

/-- The real interval of `I` lies in `S` (an inner radial interval). -/
def RIv.In (I : RIv α) (S : Set ℝ) : Prop :=
  I.ok = true → fin I.lo = true ∧ fin I.hi = true ∧ Icc (vl I.lo) (vl I.hi) ⊆ S

/-- The real interval of `I` contains `S` (an outer radial interval). -/
def RIv.Out (I : RIv α) (S : Set ℝ) : Prop :=
  I.ok = true → fin I.lo = true ∧ fin I.hi = true ∧ S ⊆ Icc (vl I.lo) (vl I.hi)

theorem emp_in (S : Set ℝ) : RIv.In (RIv.emp : RIv α) S := by
  intro h
  simp only [RIv.emp, Bool.and_eq_true] at h
  obtain ⟨f1, f2⟩ := h
  have a1 := DirArithModel.le_ofDyadicUp (α := α) 1 0 f1
  have a2 := DirArithModel.ofDyadicDn_le (α := α) 0 0 f2
  norm_num at a1 a2
  refine ⟨f1, f2, fun r hr => ?_⟩
  exfalso
  have := hr.1.trans hr.2
  simp only [RIv.emp] at this
  linarith

theorem emp_out {S : Set ℝ} (hS : S = ∅) : RIv.Out (RIv.emp : RIv α) S := by
  intro h
  simp only [RIv.emp, Bool.and_eq_true] at h
  exact ⟨h.1, h.2, by rw [hS]; exact empty_subset _⟩

theorem hi_sqB {b : α × Bool} (fb : b.2 = true → fin b.1 = true) :
    Hi (mulHi b b) (vl b.1 ^ 2) := by
  intro h
  simp only [mulHi, Bool.and_eq_true] at h
  refine ⟨h.2, ?_⟩
  rw [sq]
  exact DirArithModel.le_mulUp _ _ (fb h.1.1) (fb h.1.1) h.2

theorem lo_self {b : α × Bool} (fb : b.2 = true → fin b.1 = true) : Lo b (vl b.1) :=
  fun h => ⟨fb h, le_rfl⟩

theorem hi_self {b : α × Bool} (fb : b.2 = true → fin b.1 = true) : Hi b (vl b.1) :=
  fun h => ⟨fb h, le_rfl⟩

theorem quad_le_root {B P r : ℝ} (hr : r ∈ quadSet B P) :
    P ≤ B ^ 2 ∧ r ≤ B + Real.sqrt (B ^ 2 - P) ∧ B - Real.sqrt (B ^ 2 - P) ≤ r := by
  have hk : P ≤ B ^ 2 := by
    by_contra hc; push_neg at hc; exact ray_quad_empty hc hr.2
  exact ⟨hk, ((ray_quad_iff hk).1 hr.2).2, ((ray_quad_iff hk).1 hr.2).1⟩

/-- **`sure_iv`** lies in `quadSet b p`. -/
theorem sureIv_in (hC : constOK α = true) {b p : α × Bool} (fb : b.2 = true → fin b.1 = true)
    (fp : p.2 = true → fin p.1 = true) : RIv.In (sureIv b p) (quadSet (vl b.1) (vl p.1)) := by
  obtain ⟨fz0, z0, -, -, -, -, -, -⟩ := constOK_spec hC
  unfold sureIv
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals try exact emp_in _
  · -- `p ≤ 0`: `[0, r₊]`
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    simp only [Bool.and_eq_true] at h3
    have hP := (DirArithModel.isNonpos_sound h2).2
    set B := vl b.1
    set P := vl p.1
    have hq : Lo (lo0 (subLo (lo0 (mulLo (chk (absPt b.1)) (chk (absPt b.1)))) p)) (B ^ 2 - P) :=
      lo_lo0 (lo_sub (lo_sqAbs (fb h1.1)) (hi_self fp)) (by nlinarith [sq_nonneg B])
    have hr := lo_add (lo_self fb) (lo_lo0 (lo_sqrt hq) (Real.sqrt_nonneg _))
    obtain ⟨fr, vr⟩ := hr h3.1
    intro _
    refine ⟨fz0, fr, fun r hr' => ⟨by rw [z0] at hr'; exact hr'.1, ?_⟩⟩
    have hk : P ≤ B ^ 2 := by nlinarith [sq_nonneg B]
    refine (ray_quad_iff hk).2 ⟨?_, le_trans hr'.2 vr⟩
    have : B ≤ Real.sqrt (B ^ 2 - P) := by
      refine le_trans (le_abs_self B) ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [z0] at hr'
    linarith [hr'.1]
  · -- `p > 0`, `b > 0`: `[p/r₊, r₊]`
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1 h5 h6
    simp only [Bool.and_eq_true] at h4
    obtain ⟨hp0, hb0⟩ := h4
    have hP := (pos_spec hp0).2
    have hB := (pos_spec hb0).2
    set B := vl b.1
    set P := vl p.1
    have hb2 : Lo (lo0 (mulLo b b)) (B ^ 2) :=
      lo_lo0 ((lo_mul (lo_self fb) (lo_self fb) hB.le hB.le).mono (by rw [sq])) (sq_nonneg _)
    obtain ⟨fb2, vb2⟩ := hb2 h5.1
    have hPB : P ≤ B ^ 2 :=
      le_trans (DirArithModel.le_sound _ _ (fp h1.2) fb2 h5.2) vb2
    have hq : Lo (lo0 (subLo (lo0 (mulLo b b)) p)) (B ^ 2 - P) :=
      lo_lo0 (lo_sub hb2 (hi_self fp)) (by linarith)
    have hr := lo_add (lo_self fb) (lo_lo0 (lo_sqrt hq) (Real.sqrt_nonneg _))
    obtain ⟨fr, vr⟩ := hr h6.1
    have hrp := (pos_spec h6.2).2
    set rp := addLo b (lo0 (sqrtLo (lo0 (subLo (lo0 (mulLo b b)) p))))
    have hm := hi_div (hi_self fp) (lo_self (b := rp) fun _ => fr) hP.le
    obtain ⟨fm, vm⟩ := hm h7
    intro _
    refine ⟨fm, fr, fun r hr' => ?_⟩
    have hs := Real.sqrt_nonneg (B ^ 2 - P)
    have hrm := root_mul hPB
    have hpos : 0 < B + Real.sqrt (B ^ 2 - P) := by linarith
    have hlow : B - Real.sqrt (B ^ 2 - P) ≤ P / vl rp.1 := by
      rw [le_div_iff₀ hrp]
      nlinarith
    have hr0 : 0 < P / vl rp.1 := div_pos hP hrp
    refine ⟨by linarith [hr'.1], (ray_quad_iff hPB).2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩⟩

/-- **`poss_iv`** contains `quadSet b p`. -/
theorem possIv_out (hC : constOK α = true) {b p : α × Bool} (fb : b.2 = true → fin b.1 = true)
    (fp : p.2 = true → fin p.1 = true) : RIv.Out (possIv b p) (quadSet (vl b.1) (vl p.1)) := by
  obtain ⟨fz0, z0, fz1, z1, -, -, -, -⟩ := constOK_spec hC
  have hz : Hi ((zeroUp : α), true) 0 := fun _ => ⟨fz1, by rw [z1]⟩
  unfold possIv
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · intro h; simp at h
  · -- `p > 0`, `b ≤ 0`: empty
    refine emp_out (eq_empty_iff_forall_notMem.2 fun r hr => ?_)
    have hP := (pos_spec h2).2
    have hB := (DirArithModel.isNonpos_sound h3).2
    have := hr.2
    nlinarith [hr.1, mul_nonpos_of_nonpos_of_nonneg hB hr.1]
  · -- `b² < p`: empty
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    simp only [Bool.and_eq_true] at h4
    refine emp_out (eq_empty_iff_forall_notMem.2 fun r hr => ?_)
    obtain ⟨-, vq⟩ := (hi_sub (hi_sqB fb) (lo_self fp)) h4.1
    have := (ltC_spec h4.2).2.2
    rw [z0] at this
    exact ray_quad_empty (by linarith) hr.2
  · -- `[p/r₊, r₊]`
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    simp only [Bool.and_eq_true] at h5
    have hP := (pos_spec h2).2
    set B := vl b.1
    set P := vl p.1
    have hq := hi_sub (hi_sqB fb) (lo_self fp)
    have hrp := hi_add (hi_self fb) (hi_sqrt (hi_maxUB hq hz) (le_max_right _ _))
    obtain ⟨fr, vr⟩ := hrp h5.1
    have hr0 := (pos_spec h5.2).2
    set rp := addHi b (sqrtHi (maxUB (subHi (mulHi b b) p) ((zeroUp : α), true)))
    have hm := lo_lo0 (lo_div (lo_self fp) (hi_self (b := rp) fun _ => fr) hP.le hr0)
      (div_nonneg hP.le hr0.le)
    intro hok
    obtain ⟨fm, vm⟩ := hm hok
    refine ⟨fm, fr, fun r hr => ?_⟩
    obtain ⟨hk, hup, hlow⟩ := quad_le_root hr
    have hs := Real.sqrt_nonneg (B ^ 2 - P)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ B ^ 2 - P)] at vr
    have hr0' : 0 < r := by
      rcases hr.1.lt_or_eq with h | h
      · exact h
      · have := hr.2; rw [← h] at this; nlinarith
    have hpos : 0 < B + Real.sqrt (B ^ 2 - P) := by linarith
    have hrm := root_mul hk
    have : P / vl rp.1 ≤ B - Real.sqrt (B ^ 2 - P) := by
      rw [div_le_iff₀ hr0]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · -- `[0, r₊]`
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    have hq := hi_sub (hi_sqB fb) (lo_self fp)
    have hrp := hi_add (hi_self fb) (hi_sqrt (hi_maxUB hq hz) (le_max_right _ _))
    intro hok
    obtain ⟨fr, vr⟩ := hrp hok
    refine ⟨fz0, fr, fun r hr => ?_⟩
    obtain ⟨hk, hup, -⟩ := quad_le_root hr
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ vl b.1 ^ 2 - vl p.1)] at vr
    exact ⟨by rw [z0]; exact hr.1, by linarith⟩
  · -- `p` not certified positive: `[0, r₊]`
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
    have hq := hi_sub (hi_sqAbs (fb h1.1)) (lo_self fp)
    have hrp := hi_add (hi_self fb) (hi_sqrt (hi_maxUB hq hz) (le_max_right _ _))
    intro hok
    obtain ⟨fr, vr⟩ := hrp hok
    refine ⟨fz0, fr, fun r hr => ?_⟩
    obtain ⟨hk, hup, -⟩ := quad_le_root hr
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ vl b.1 ^ 2 - vl p.1)] at vr
    exact ⟨by rw [z0]; exact hr.1, by linarith⟩

end Gap2.Ovl

end

end TSPConstantL2
