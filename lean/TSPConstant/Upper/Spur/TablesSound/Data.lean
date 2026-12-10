/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.TablesSound.Area
import TSPConstant.Upper.CertSound
import TSPConstant.Upper.Final
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Num.ElemSound.Exp
import TSPCheck.Upper.Spur


/-!
# Soundness of the class data and of the spur rows

Helper module of WP-U6b (BLUEPRINT.md Sections 4.3 and 5.7): Lemma 9.3 for whole gap classes
(`classMom_spec`, through WP-U5's `subMom_spec` with one sub-class per class), the bounds of the
class edges, side distances, `τ̄²_b`, `h²` and `θ_J²/4` in `Fix 64`, the lower bound of the area of
a piece (`pieceLo_le`, from Lemma 9.14 in `Area.lean`), and the lower bounds of `R_J(ρ)` of the
rows (`pieceAreaLo_le`, `rowRlo_le`, proved by WP-U6e).
-/

open MeasureTheory Set Real

namespace TSPConstant

set_option maxRecDepth 100000

namespace WP_U6b

open TSPCheck TSPCheck.Upper TSPCheck.Elem Elem WP_U5

local notation "vl" => DirArithModel.val

variable {P : UInst} {G : StripGrid}

/-! ## Whole gap classes as one sub-class -/

/-- The instance with one sub-class per gap class (`m = 1`, `T = 0`) at the scale `10^19`. -/
def oneP (P : UInst) : UInst := { P with m := 1, T := 0, scaleExp := spurE }

lemma eqGrid_oneP (hG : EqGrid P G) : EqGrid (oneP P) G :=
  ⟨hG.Ng_eq, hG.Ny_eq, hG.h_eq, hG.q_eq, hG.t_eq⟩

/-- The sub-grid with the gap classes themselves as the only sub-classes. -/
noncomputable def oneSub (G : StripGrid) : SubGrid G where
  nSub _ := 1
  nSub_pos _ := Nat.one_pos
  subSet a _ := G.gapSet a
  subSet_measurable a _ := by
    unfold StripGrid.gapSet
    split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Ici
  subSet_disjoint _ := fun i j hij => absurd (Subsingleton.elim i j) hij
  subSet_union a := Set.iUnion_const (ι := Fin 1) _
  m := 1
  m_pos := Nat.one_pos

lemma eqSub_oneSub (hG : EqGrid P G) : EqSub (oneP P) (oneSub G) := by
  refine ⟨rfl, fun a => by simp [oneSub, oneP, nSubOf], fun a i => ?_⟩
  have hi : (i : ℕ) = 0 := by have := i.isLt; simp [oneSub] at this; omega
  have hNg : G.Ng = P.Ng := hG.Ng_eq
  have hN : (0 : ℝ) < G.Ng := by exact_mod_cast G.Ng_pos
  have ha : (a : ℕ) < G.Ng := a.isLt
  have hh := G.h_pos
  have hcast0 : ((survNum (oneP P).Ng (oneP P).m (oneP P).T a (i : ℕ) : ℕ) : ℝ) /
      survDen (oneP P).Ng (oneP P).m (oneP P).T a = 1 - ((a : ℕ) : ℝ) / G.Ng := by
    simp only [oneP, survNum, survDen, hi, or_true, ite_true, one_mul, Nat.sub_zero]
    rw [Nat.cast_sub (by omega), ← hNg]
    field_simp
  have hcast1 : ((survNum (oneP P).Ng (oneP P).m (oneP P).T a ((i : ℕ) + 1) : ℕ) : ℝ) /
      survDen (oneP P).Ng (oneP P).m (oneP P).T a = 1 - (((a : ℕ) : ℝ) + 1) / G.Ng := by
    simp only [oneP, survNum, survDen, hi, or_true, ite_true, one_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← hNg]
    field_simp
    ring
  rw [hcast0, hcast1]
  have hs0 : 0 < 1 - ((a : ℕ) : ℝ) / G.Ng := by
    have : ((a : ℕ) : ℝ) < G.Ng := by exact_mod_cast ha
    rw [sub_pos, div_lt_one hN]; exact this
  have hq : ∀ x, G.q a ≤ x ↔ Real.exp (-(G.h * x)) ≤ 1 - ((a : ℕ) : ℝ) / G.Ng := by
    intro x; rw [hG.q_eq a]; exact WP_U2.div_le_iff_exp hh hs0 x
  have hq0 : 0 ≤ G.q a := by
    rw [hG.q_eq a]
    apply div_nonneg _ hh.le
    rw [neg_nonneg]
    apply Real.log_nonpos hs0.le
    have : 0 ≤ ((a : ℕ) : ℝ) / G.Ng := by positivity
    linarith
  ext x
  simp only [oneSub, Set.mem_ofPred_eq]
  unfold StripGrid.gapSet
  by_cases h1 : (a : ℕ) + 1 < G.Ng
  · simp only [h1, dite_true]
    have hs1 : 0 < 1 - (((a : ℕ) : ℝ) + 1) / G.Ng := by
      have : ((a : ℕ) : ℝ) + 1 < G.Ng := by exact_mod_cast h1
      rw [sub_pos, div_lt_one hN]; exact this
    have hq1 : x < G.q ⟨(a : ℕ) + 1, h1⟩ ↔
        1 - (((a : ℕ) : ℝ) + 1) / G.Ng < Real.exp (-(G.h * x)) := by
      rw [hG.q_eq]
      push_cast
      exact WP_U2.lt_div_iff_exp hh hs1 x
    rw [mem_Ico, hq, hq1]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨hq0.trans ((hq x).mpr h2), h3, h2⟩
    · rintro ⟨_, h3, h2⟩
      exact ⟨h2, h3⟩
  · simp only [h1, dite_false]
    rw [mem_Ici, hq]
    have hlast : (((a : ℕ) : ℝ) + 1) / G.Ng = 1 := by
      have : (a : ℕ) + 1 = G.Ng := by omega
      rw [div_eq_one_iff_eq hN.ne']
      exact_mod_cast this
    rw [hlast, sub_self]
    constructor
    · intro h2
      exact ⟨hq0.trans ((hq x).mpr h2), Real.exp_pos _, h2⟩
    · rintro ⟨_, _, h2⟩
      exact h2

/-- Lemma 9.3 for a whole gap class: `0 ≤ μ̄_a ≤ mu / 10^19` and `σ̄²_a ≤ var / 10^38` for the
bounds of `classMom`. -/
theorem classMom_spec (hG : EqGrid P G) (a : Fin G.Ng) (hok : (classMom P a).ok = true) :
    0 ≤ G.classMean a ∧ G.classMean a ≤ ((classMom P a).mu : ℝ) / 10 ^ spurE ∧
      G.classVar a ≤ ((classMom P a).var : ℝ) / (10 ^ spurE) ^ 2 := by
  have h := subMom_spec (eqGrid_oneP hG) (oneSub G) (eqSub_oneSub hG) a ⟨0, Nat.one_pos⟩ hok
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## Bounds of the class data -/

lemma hi_scaled2 (n : ℕ) {x : ℝ} (hx : x ≤ (n : ℝ) / (10 ^ spurE) ^ 2) :
    Hi (hiOfScaled2 n) x := by
  have h := hi_div (α := Fix 64) (hi_cUp (n : ℤ) 0) (lo_cDn (10 ^ (2 * spurE) : ℤ) 0)
    (by positivity)
  refine h.mono (hx.trans (le_of_eq ?_))
  push_cast
  rw [← pow_mul, mul_comm spurE 2]
  simp

lemma hi_scaled (n : ℕ) {x : ℝ} (hx : x ≤ (n : ℝ) / 10 ^ spurE) : Hi (hiOfScaled n) x := by
  have h := hi_div (α := Fix 64) (hi_cUp (n : ℤ) 0) (lo_cDn (10 ^ spurE : ℤ) 0)
    (by positivity)
  refine h.mono (hx.trans (le_of_eq ?_))
  push_cast
  simp

lemma h_eq_of (hG : EqGrid P G) : G.h = ((P.hNum : ℤ) : ℝ) / 2 ^ P.hExp := by
  rw [hG.h_eq, Int.cast_natCast]

lemma hi_h (hG : EqGrid P G) : Hi (hHiOf P) G.h := by
  rw [h_eq_of hG]; exact hi_cUp _ _

lemma lo_h (hG : EqGrid P G) : Lo (cDn (P.hNum : ℤ) P.hExp : F64 × Bool) G.h := by
  rw [h_eq_of hG]; exact lo_cDn _ _

/-- `qLoOf P a ≤ q_a`. -/
theorem lo_q (hG : EqGrid P G) (a : Fin G.Ng) : Lo (qLoOf P a) (G.q a) := by
  have hN : (0 : ℝ) < G.Ng := by exact_mod_cast G.Ng_pos
  have ha : (a : ℕ) ≤ P.Ng := hG.Ng_eq ▸ a.isLt.le
  have hrat : (((P.Ng - (a : ℕ) : ℕ) : ℝ) / (P.Ng : ℕ)) = 1 - ((a : ℕ) : ℝ) / G.Ng := by
    have e : (G.Ng : ℝ) = P.Ng := by exact_mod_cast hG.Ng_eq
    rw [Nat.cast_sub ha, e]
    have : (P.Ng : ℝ) ≠ 0 := by rw [← e]; exact hN.ne'
    field_simp
  have hs0 : 0 < 1 - ((a : ℕ) : ℝ) / G.Ng := by
    have : ((a : ℕ) : ℝ) < G.Ng := by exact_mod_cast a.isLt
    rw [sub_pos, div_lt_one hN]; exact this
  have hlog : 0 ≤ -Real.log (1 - ((a : ℕ) : ℝ) / G.Ng) := by
    rw [neg_nonneg]
    apply Real.log_nonpos hs0.le
    have : 0 ≤ ((a : ℕ) : ℝ) / G.Ng := by positivity
    linarith
  have h1 := lo_neg (logRatHi_sound (α := Fix 64) (P.Ng - (a : ℕ)) P.Ng)
  rw [hrat] at h1
  have h2 := lo_div h1 (hi_h hG) hlog G.h_pos
  unfold qLoOf
  rw [hG.q_eq a]
  exact h2

/-- `o_b ≤ yoHiOf P b` for a height class with a direction. -/
theorem hi_yo (hG : EqGrid P G) {w : ℕ} (SP : SpurParams G w) (hke : SP.ke = P.ke)
    (b : Fin G.Ny) : Hi (yoHiOf P b) (SP.sideDist b) := by
  have hNy : (0 : ℝ) < G.Ny := by exact_mod_cast G.Ny_pos
  have hNyP : (G.Ny : ℝ) = P.Ny := by exact_mod_cast hG.Ny_eq
  have hb' : (b : ℕ) < P.Ny := hG.Ny_eq ▸ b.isLt
  have hNy0 : (P.Ny : ℝ) ≠ 0 := by rw [← hNyP]; exact hNy.ne'
  have hh := G.h_pos
  have hmid : G.hMid b = (2 * ((b : ℕ) : ℝ) + 1) * G.h / (2 * G.Ny) := by
    unfold StripGrid.hMid
    rw [hG.t_eq, hG.t_eq]
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    field_simp
    ring
  have hval : SP.sideDist b = ((sideNum P b : ℕ) : ℝ) * G.h / (2 * P.Ny) := by
    unfold SpurParams.sideDist sideNum
    by_cases h1 : (b : ℕ) < P.ke
    · have : SP.dir b = -1 := by unfold SpurParams.dir; rw [hke]; simp [h1]
      rw [ite_eq_left this, ite_eq_left h1, hmid, hNyP]; push_cast; ring
    · have : SP.dir b ≠ -1 := by
        unfold SpurParams.dir; rw [hke]; simp only [h1, ite_false]; split_ifs <;> norm_num
      rw [ite_eq_right this, ite_eq_right h1, hmid, hNyP,
        Nat.cast_sub (show 1 ≤ 2 * P.Ny - 2 * (b : ℕ) by omega),
        Nat.cast_sub (show 2 * (b : ℕ) ≤ 2 * P.Ny by omega)]
      push_cast
      field_simp
      ring
  have h1 := hi_mul (α := Fix 64) (hi_cUp ((sideNum P b : ℕ) : ℤ) 0) (hi_h hG)
    (by positivity) hh.le
  have h2 := hi_div h1 (lo_cDn (α := Fix 64) ((2 * P.Ny : ℕ) : ℤ) 0) (by positivity)
  unfold yoHiOf
  refine h2.mono (le_of_eq ?_)
  rw [hval]
  push_cast
  ring

/-- `0 ≤ o_b` for a height class. -/
lemma sideDist_nonneg {w : ℕ} (SP : SpurParams G w) (b : Fin G.Ny) : 0 ≤ SP.sideDist b := by
  have h1 := G.t_strictMono.monotone (Fin.zero_le b.castSucc)
  have h2 := G.t_strictMono.monotone (Fin.le_last b.succ)
  rw [G.t_first] at h1
  rw [G.t_last] at h2
  have h3 : G.t b.castSucc ≤ G.t b.succ :=
    G.t_strictMono.monotone (Fin.castSucc_le_succ b)
  unfold SpurParams.sideDist StripGrid.hMid
  split_ifs <;> linarith

/-- `τ̄²_b ≤ tauHiOf P`. -/
theorem hi_tau (hG : EqGrid P G) (b : Fin G.Ny) : Hi (tauHiOf P) (G.hClassVar b) := by
  have hNy : (0 : ℝ) < G.Ny := by exact_mod_cast G.Ny_pos
  have hNyP : (G.Ny : ℝ) = P.Ny := by exact_mod_cast hG.Ny_eq
  have hh := G.h_pos
  have h1 := hi_mul (α := Fix 64) (hi_h hG) (hi_h hG) hh.le hh.le
  have h2 := hi_div h1 (lo_cDn (α := Fix 64) ((12 * P.Ny ^ 2 : ℕ) : ℤ) 0) (by positivity)
  unfold tauHiOf
  refine h2.mono (le_of_eq ?_)
  unfold StripGrid.hClassVar
  rw [hG.t_eq, hG.t_eq]
  simp only [Fin.val_castSucc, Fin.val_succ]
  push_cast
  rw [← hNyP]
  field_simp
  ring

/-- `h2LoOf P ≤ h²`. -/
theorem lo_h2 (hG : EqGrid P G) : Lo (h2LoOf P) (G.h ^ 2) := by
  have hh := G.h_pos
  have := lo_mul (lo_h hG) (lo_h hG) hh.le hh.le
  unfold h2LoOf
  exact this.mono (by rw [sq])

/-- `thetaSqLo P J ≤ θ²/4` for `θ = theta0 + J thetaStep ≥ 0`. -/
theorem lo_thetaSq (J : ℕ) (hθ : 0 ≤ P.theta0 + J * P.thetaStep) :
    Lo (thetaSqLo P J) (((P.theta0 + J * P.thetaStep : ℚ) : ℝ) ^ 2 / 4) := by
  set θ : ℚ := P.theta0 + J * P.thetaStep with hθdef
  have hnum : 0 ≤ θ.num := Rat.num_nonneg.mpr hθ
  have hθR : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ
  have ht := lo_div (α := Fix 64) (lo_cDn θ.num 0) (hi_cUp (θ.den : ℤ) 0) (by
      have : (0 : ℝ) ≤ θ.num := by exact_mod_cast hnum
      simpa using this) (by
      have : (0 : ℝ) < θ.den := by exact_mod_cast θ.den_pos
      simpa using this)
  have he : ((θ.num : ℝ) / 2 ^ 0) / (((θ.den : ℤ) : ℝ) / 2 ^ 0) = (θ : ℝ) := by
    rw [Rat.cast_def]; simp
  rw [he] at ht
  have h2 := lo_divNat (lo_mul ht ht hθR hθR) (by positivity) (n := 4) (by norm_num)
  unfold thetaSqLo
  rw [← hθdef]
  refine h2.mono (le_of_eq ?_)
  push_cast
  ring

/-! ## The area of a piece -/

lemma fix_val (x : F64) : vl x = (x.m : ℝ) / 2 ^ 64 := fix_val_eq 64 x

lemma fix_le (x y : F64) (h : x.m ≤ y.m) : vl x ≤ vl y := by
  rw [fix_val, fix_val]
  have : (x.m : ℝ) ≤ y.m := by exact_mod_cast h
  exact div_le_div_of_nonneg_right this (by positivity)

lemma fix_nonneg (x : F64) (h : 0 ≤ x.m) : 0 ≤ vl x := by
  rw [fix_val]; have : (0 : ℝ) ≤ x.m := by exact_mod_cast h
  positivity

lemma fix_pos (x : F64) (h : 0 < x.m) : 0 < vl x := by
  rw [fix_val]; have : (0 : ℝ) < x.m := by exact_mod_cast h
  positivity

lemma fix_zero : vl (⟨0⟩ : F64) = 0 := by rw [fix_val]; simp

lemma fix_add (x y : F64) : vl (⟨x.m + y.m⟩ : F64) = vl x + vl y := by
  rw [fix_val, fix_val, fix_val]; push_cast; ring

/-- The lower bound of `F`. -/
theorem lo_bigF (R2 u : F64) (hu0 : 0 ≤ vl u) (hR : 0 < vl R2) :
    Lo (bigFLo R2 u) (spurF (vl R2) (vl u)) := by
  have h1 := lo_mul (lo_chk u) (lo_sqrt (lo_sub (lo_chk R2)
    (hi_mul (hi_chk u) (hi_chk u) hu0 hu0))) hu0 (Real.sqrt_nonneg _)
  have hq : 0 ≤ vl u / √(vl R2) := div_nonneg hu0 (Real.sqrt_nonneg _)
  have h2 := lo_mul (lo_chk R2) (asinLo_sound (lo_div (lo_chk u)
    (hi_sqrt (hi_chk R2) hR.le) hu0 (Real.sqrt_pos.mpr hR))) hR.le
    (Real.arcsin_nonneg.mpr hq)
  have h3 := lo_divNat (lo_add h1 h2) (add_nonneg (mul_nonneg hu0 (Real.sqrt_nonneg _))
    (mul_nonneg hR.le (Real.arcsin_nonneg.mpr hq))) (n := 2) (by norm_num)
  unfold bigFLo spurF
  refine h3.mono (le_of_eq ?_)
  push_cast
  ring_nf

/-- The upper bound of `F` for `u² ≤ R2`. -/
theorem hi_bigF (R2 u : F64) (hu0 : 0 ≤ vl u) (hR : 0 < vl R2) (huR : vl u ^ 2 ≤ vl R2) :
    Hi (bigFHi R2 u) (spurF (vl R2) (vl u)) := by
  have hs : 0 ≤ vl R2 - vl u * vl u := by nlinarith
  have h1 := hi_mul (hi_chk u) (hi_sqrt (hi_sub (hi_chk R2)
    (lo_mul (lo_chk u) (lo_chk u) hu0 hu0)) hs) hu0 (Real.sqrt_nonneg _)
  have hq : 0 ≤ vl u / √(vl R2) := div_nonneg hu0 (Real.sqrt_nonneg _)
  have h2 := hi_mul (hi_chk R2) (asinHi_sound (hi_div (hi_chk u) (lo_sqrt (lo_chk R2)) hu0))
    hR.le (Real.arcsin_nonneg.mpr hq)
  have h3 := hi_divNat (hi_add h1 h2) (add_nonneg (mul_nonneg hu0 (Real.sqrt_nonneg _))
    (mul_nonneg hR.le (Real.arcsin_nonneg.mpr hq))) 2
  unfold bigFHi spurF
  refine h3.mono (le_of_eq ?_)
  push_cast
  ring_nf

/-- The end of the region: `u ≤ x1 + q` and `u ≤ √(R2 - y1²)`. -/
theorem pieceEnd_spec (x1 q y1 R2 : F64) (hy : 0 ≤ vl y1) (h : (pieceEnd x1 q y1 R2).2 = true) :
    vl (pieceEnd x1 q y1 R2).1 ≤ vl x1 + vl q ∧
      vl (pieceEnd x1 q y1 R2).1 ≤ √(vl R2 - vl y1 ^ 2) := by
  have hv := lo_sqrt (lo_sub (lo_chk R2) (hi_mul (hi_chk y1) (hi_chk y1) hy hy))
  unfold pieceEnd at h ⊢
  simp only at h ⊢
  have hv' := (hv h).2
  rw [← sq] at hv'
  split_ifs with hc
  · refine ⟨?_, hv'⟩
    rw [← fix_add]; exact fix_le _ _ hc
  · refine ⟨le_of_eq (fix_add _ _), ?_⟩
    exact le_trans (fix_le _ _ (le_of_lt (not_le.mp hc))) hv'

/-- **The area of a piece from below.** -/
theorem pieceLo_le {x1 q y1 R2 : F64} {qr h θ mp vp o τ : ℝ}
    (hθ : 0 < θ) (hmp0 : 0 ≤ mp) (hmp : mp ≤ vl x1) (hq : vl q ≤ qr)
    (hR : vl R2 + vp + τ ≤ θ ^ 2 / 4) (hRh : vl R2 ≤ h ^ 2) (hh : 0 < h) (ho0 : 0 ≤ o)
    (hoy : o ≤ vl y1) :
    vl (pieceLo x1 q y1 R2) ≤ (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 qr ∧ z.2 ∈ Icc 0 h ∧
        2 * √((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + τ) ≤ θ}).toReal := by
  unfold pieceLo
  simp only
  split_ifs with ht hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨hu, hR0⟩, hx0⟩, hxu⟩, hy0⟩ := ht
    have hy0' := fix_nonneg _ hy0
    have hx0' := fix_nonneg _ hx0
    have hR0' := fix_pos _ hR0
    obtain ⟨hu1, hu2⟩ := pieceEnd_spec x1 q y1 R2 hy0' hu
    set u := (pieceEnd x1 q y1 R2).1
    have hxu' : vl x1 ≤ vl u := fix_le _ _ hxu
    have hu0 : 0 ≤ vl u := hx0'.trans hxu'
    have huR : vl u ^ 2 ≤ vl R2 := by
      rcases le_or_gt 0 (vl R2 - vl y1 ^ 2) with hs | hs
      · have := pow_le_pow_left₀ hu0 hu2 2
        rw [Real.sq_sqrt hs] at this
        nlinarith [sq_nonneg (vl y1)]
      · rw [Real.sqrt_eq_zero'.mpr hs.le] at hu2
        have : vl u = 0 := le_antisymm hu2 hu0
        rw [this]; norm_num; exact hR0'.le
    have hxR : vl x1 ^ 2 ≤ vl R2 := le_trans (pow_le_pow_left₀ hx0' hxu' 2) huR
    have hlo := lo_sub (lo_sub (lo_bigF R2 u hu0 hR0') (hi_bigF R2 x1 hx0' hR0' hxR))
      (hi_mul (hi_chk y1) (hi_sub (hi_chk u) (lo_chk x1)) hy0' (by linarith))
    refine le_trans (hlo hr).2 ?_
    exact area_ge hθ hmp0 hmp hR hR0' hRh hh ho0 hoy hxu' (by linarith) hu2
  · rw [fix_zero]; exact ENNReal.toReal_nonneg
  · rw [fix_zero]; exact ENNReal.toReal_nonneg

/-! ## The class data of an instance -/

lemma all_range (p : ℕ → Bool) (n : ℕ) (h : (Array.range n).all p = true) :
    ∀ i < n, p i = true := by
  intro i hi
  rw [Array.all_eq_true] at h
  have := h i (by simpa using hi)
  simpa using this

/-- The flags of `spurData`. -/
theorem spurData_ok (h : (spurData P).ok = true) :
    (∀ a < P.Ng, (classMom P a).ok = true ∧ (hiOfScaled (classMom P a).mu).2 = true ∧
      (hiOfScaled2 (classMom P a).var).2 = true ∧ (qLoOf P a).2 = true) ∧
    (∀ b < P.Ny, (yoHiOf P b).2 = true) ∧ (tauHiOf P).2 = true ∧ (h2LoOf P).2 = true := by
  have h' : ((Array.range P.Ng).all (classOk P) && (Array.range P.Ny).all
      (fun b => (yoHiOf P b).2) && (tauHiOf P).2 && (h2LoOf P).2) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨h1, h5⟩, h6⟩, h7⟩ := h'
  have h1' := all_range _ _ h1
  have h5' := all_range _ _ h5
  refine ⟨fun a ha => ?_, h5', h6, h7⟩
  have := h1' a ha
  simp only [classOk, Bool.and_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

lemma sd_mu {a : ℕ} (ha : a < P.Ng) :
    (spurData P).mu.getD a ⟨0⟩ = (hiOfScaled (classMom P a).mu).1 :=
  getD_map_range (fun a => (hiOfScaled (classMom P a).mu).1) ha _

lemma sd_var {a : ℕ} (ha : a < P.Ng) :
    (spurData P).var.getD a ⟨0⟩ = (hiOfScaled2 (classMom P a).var).1 :=
  getD_map_range (fun a => (hiOfScaled2 (classMom P a).var).1) ha _

lemma sd_q {a : ℕ} (ha : a < P.Ng) : (spurData P).q.getD a ⟨0⟩ = (qLoOf P a).1 :=
  getD_map_range (fun a => (qLoOf P a).1) ha _

lemma sd_yo {b : ℕ} (hb : b < P.Ny) : (spurData P).yo.getD b ⟨0⟩ = (yoHiOf P b).1 :=
  getD_map_range (fun b => (yoHiOf P b).1) hb _

variable {Q : SpurProblem}

/-- `θ_J = theta0 + J thetaStep > 0` for `1 ≤ J ≤ N_θ`. -/
lemma theta_eq_of (hP : Represents P Q) {J : ℕ} (hJ : J ∈ Finset.Icc 1 P.Ntheta) :
    Q.P.θ J = ((P.theta0 + J * P.thetaStep : ℚ) : ℝ) := by
  rw [hP.theta_eq J hJ]; push_cast; ring

/-- `0 ≤ R_J ≤ 1`. -/
lemma RJ_mem (SP : SpurParams G w) (ρ : Row G) (J : ℕ) : 0 ≤ SP.RJ ρ J ∧ SP.RJ ρ J ≤ 1 := by
  unfold SpurParams.RJ
  split_ifs
  · norm_num
  · have h0 : 0 ≤ ∑ p : Fin (ρ.e + 1), SP.pieceArea ρ p (SP.θ J) :=
      Finset.sum_nonneg fun p _ => ENNReal.toReal_nonneg
    have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
    have h2 := Real.exp_pos (-(∑ p : Fin (ρ.e + 1), SP.pieceArea ρ p (SP.θ J)))
    constructor <;> linarith

end WP_U6b

/-! ## Helpers of WP-U6e

The kernel and `isDefEq` must never compare `(spurData P).tau` with `(tauHiOf P).1` directly:
after unfolding both projections they reduce `tauHiOf P` (a `Fix 64` division) to weak head normal
form, which exceeds the recursion depth. `sd_tau` passes through `mkSD`, which takes the pair as a
parameter, so that both sides meet as the same term. -/

namespace WP_U6e

open TSPCheck TSPCheck.Upper TSPCheck.Elem Elem

local notation "vl" => DirArithModel.val

/-- `spurData P` with the bound of `τ̄²` as a parameter. -/
def mkSD (P : UInst) (T : F64 × Bool) : SpurData :=
  { mu := (Array.range P.Ng).map fun a => (hiOfScaled (classMom P a).mu).1
    var := (Array.range P.Ng).map fun a => (hiOfScaled2 (classMom P a).var).1
    q := (Array.range P.Ng).map fun a => (qLoOf P a).1
    yo := (Array.range P.Ny).map fun b => (yoHiOf P b).1
    tau := T.1, h2 := (h2LoOf P).1
    ok := (Array.range P.Ng).all (classOk P) && (Array.range P.Ny).all
      (fun b => (yoHiOf P b).2) && T.2 && (h2LoOf P).2 }

/-- `spurData P` is `mkSD` at the bound `tauHiOf P`. -/
theorem spurData_eq_mkSD (P : UInst) : spurData P = mkSD P (tauHiOf P) := rfl

/-- The field `tau` of `mkSD P T`. -/
theorem mkSD_tau (P : UInst) (T : F64 × Bool) : (mkSD P T).tau = T.1 := rfl

/-- The field `tau` of the class data is the upper bound of `τ̄²` of `tauHiOf`. -/
theorem sd_tau (P : UInst) : (spurData P).tau = (tauHiOf P).1 := by
  rw [spurData_eq_mkSD]
  exact mkSD_tau P (tauHiOf P)

/-- The field `h2` of the class data is the lower bound of `h²` of `h2LoOf`. -/
theorem sd_h2 (P : UInst) : (spurData P).h2 = (h2LoOf P).1 := rfl

/-- `⌊⌊2^64 - z⌋₊ / 2^34⌋ / 2^30 ≤ r` for `1 - z / 2^64 ≤ r` and `0 ≤ r`. -/
theorem rlo_le_aux (z : ℤ) (r : ℝ) (hr : 0 ≤ r) (hz : 1 - (z : ℝ) / 2 ^ 64 ≤ r) :
    ((((2 : ℤ) ^ 64 - z).toNat / 2 ^ 34 : ℕ) : ℝ) / 2 ^ 30 ≤ r := by
  generalize hk : ((2 : ℤ) ^ 64 - z).toNat = k
  have hk' : (k : ℝ) = max (2 ^ 64 - (z : ℝ)) 0 := by
    have h1 := Int.toNat_eq_max ((2 : ℤ) ^ 64 - z)
    rw [hk] at h1
    have h2 : ((k : ℤ) : ℝ) = ((max ((2 : ℤ) ^ 64 - z) 0 : ℤ) : ℝ) := by rw [h1]
    rw [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      Int.cast_zero] at h2
    exact h2
  have h1 : ((k / 2 ^ 34 : ℕ) : ℝ) ≤ (k : ℝ) / 2 ^ 34 := by
    have h := Nat.cast_div_le (α := ℝ) (m := k) (n := 2 ^ 34)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have h2 : ((k / 2 ^ 34 : ℕ) : ℝ) / 2 ^ 30 ≤ (k : ℝ) / 2 ^ 64 := by
    have h3 : (k : ℝ) / 2 ^ 64 = ((k : ℝ) / 2 ^ 34) / 2 ^ 30 := by ring
    rw [h3]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  refine h2.trans ?_
  rw [hk']
  rcases le_total (2 ^ 64 - (z : ℝ)) 0 with hn | hn
  · rw [max_eq_right hn, zero_div]; exact hr
  · rw [max_eq_left hn]
    have h4 : (2 ^ 64 - (z : ℝ)) / 2 ^ 64 = 1 - (z : ℝ) / 2 ^ 64 := by field_simp
    rw [h4]; exact hz

end WP_U6e

namespace WP_U6b

open TSPCheck TSPCheck.Upper TSPCheck.Elem Elem WP_U5 WP_U6e

local notation "vl" => DirArithModel.val

variable {P : UInst} {Q : SpurProblem}

/-- **Piece areas from below.** For a row with `dir(b) ≠ 0`, piece `p ≤ 1` and `1 ≤ J ≤ N_θ`,
`pieceAreaLo` is at most the area of the piece in (9.5). -/
theorem pieceAreaLo_le (hP : Represents P Q) (hok : (spurData P).ok = true)
    (hθ0 : 0 < P.theta0) (hθs : 0 < P.thetaStep) (ρ : Row Q.G) {J : ℕ}
    (hJ : J ∈ Finset.Icc 1 P.Ntheta) (_hb : Q.P.dir ρ.b ≠ 0) (p : Fin (ρ.e + 1)) (hp : p.val ≤ 1)
    (g1 g2 : ℕ) (hg1 : ∀ h0 : 0 < ρ.e + 1, (ρ.gaps ⟨0, h0⟩ : ℕ) = g1)
    (hg2 : p.val = 1 → (ρ.gaps p : ℕ) = g2) :
    vl (pieceAreaLo (spurData P) P p g1 g2 ρ.b J) ≤ Q.P.pieceArea ρ p (Q.P.θ J) := by
  have hG := eqGrid_of hP
  obtain ⟨hcl, hyo, htau, hh2⟩ := spurData_ok hok
  have hθq : 0 ≤ P.theta0 + J * P.thetaStep := by positivity
  have hθpos : 0 < Q.P.θ J := by
    rw [theta_eq_of hP hJ]
    have : (0 : ℚ) < P.theta0 + J * P.thetaStep := by positivity
    exact_mod_cast this
  have hbN : (ρ.b : ℕ) < P.Ny := hG.Ny_eq ▸ ρ.b.isLt
  have g0lt : (ρ.gaps ⟨0, by omega⟩ : ℕ) < P.Ng := hG.Ng_eq ▸ (ρ.gaps _).isLt
  have hg1' : g1 < P.Ng := by rw [← hg1 (by omega)]; exact g0lt
  obtain ⟨hmo, hmu, hva, hq0⟩ := hcl g1 hg1'
  have hgm := classMom_spec hG (ρ.gaps ⟨0, by omega⟩) (by rw [hg1]; exact hmo)
  rw [hg1] at hgm
  have htauv : Q.G.hClassVar ρ.b ≤ vl (spurData P).tau := by
    rw [sd_tau]; exact ((hi_tau hG ρ.b) htau).2
  have hh2v : vl (spurData P).h2 ≤ Q.G.h ^ 2 := by
    rw [sd_h2]; exact ((lo_h2 hG) hh2).2
  have hyov : Q.P.sideDist ρ.b ≤ vl ((spurData P).yo.getD ρ.b ⟨0⟩) := by
    rw [sd_yo hbN]; exact ((hi_yo hG Q.P hP.ke_eq ρ.b) (hyo _ hbN)).2
  have hlt4 := lo_thetaSq J hθq
  rw [← theta_eq_of hP hJ] at hlt4
  unfold pieceAreaLo SpurParams.pieceArea
  simp only
  set v : F64 := if (p : ℕ) = 0 then ⟨0⟩ else (spurData P).var.getD g1 ⟨0⟩ with hv
  have hRlo := lo_sub (lo_sub hlt4 (hi_chk v)) (hi_chk (spurData P).tau)
  generalize subLo (subLo (thetaSqLo P J) (chk v)) (chk (spurData P).tau) = R2 at hRlo ⊢
  by_cases ht : (R2.2 && decide (R2.1.m ≤ (spurData P).h2.m)) = true
  swap
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    rw [fix_zero]; exact ENNReal.toReal_nonneg
  simp only [ht, ↓reduceIte]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hR2f, hRh⟩ := ht
  have hR2v := (hRlo hR2f).2
  have hRh' : vl R2.1 ≤ Q.G.h ^ 2 := (fix_le _ _ hRh).trans hh2v
  rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
  · -- the first piece
    have hsum : ∀ f : Fin p.val → ℝ, ∑ i, f i = 0 := by
      intro f
      have : IsEmpty (Fin p.val) := by rw [hp0]; infer_instance
      simp
    rw [hsum, hsum]
    simp only [hp0, ↓reduceIte]
    have hv0 : vl v = 0 := by rw [hv, ite_eq_left hp0, fix_zero]
    have hpe : p = ⟨0, by omega⟩ := Fin.ext hp0
    have hq : vl ((spurData P).q.getD g1 ⟨0⟩) ≤ Q.G.q (ρ.gaps p) := by
      rw [sd_q hg1', hpe]
      have := ((lo_q hG (ρ.gaps ⟨0, by omega⟩)) (by rw [hg1]; exact hq0)).2
      rwa [hg1] at this
    refine pieceLo_le hθpos le_rfl (by rw [fix_zero]) hq ?_ hRh' Q.G.h_pos
      (sideDist_nonneg Q.P ρ.b) hyov
    rw [hv0] at hR2v
    linarith
  · -- the second piece
    have hp1' : p.val = 1 := by omega
    have hg2' := hg2 hp1'
    have hg2lt : g2 < P.Ng := by rw [← hg2']; exact hG.Ng_eq ▸ (ρ.gaps p).isLt
    have hsum : ∀ f : Fin (ρ.e + 1) → ℝ,
        ∑ i : Fin p.val, f ⟨i.val, by omega⟩ = f ⟨0, by omega⟩ := by
      intro f
      have : ∀ i : Fin p.val, (⟨i.val, by omega⟩ : Fin (ρ.e + 1)) = ⟨0, by omega⟩ :=
        fun i => Fin.ext (by have := i.isLt; simp only; omega)
      simp only [this]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hp1', one_smul]
    rw [hsum (fun i => Q.G.classMean (ρ.gaps i)), hsum (fun i => Q.G.classVar (ρ.gaps i))]
    have hpne : ¬ (p : ℕ) = 0 := by omega
    simp only [hpne, ↓reduceIte]
    have hvv : Q.G.classVar (ρ.gaps ⟨0, by omega⟩) ≤ vl v := by
      rw [hv, ite_eq_right hpne, sd_var hg1']
      exact le_trans hgm.2.2 (((hi_scaled2 _ le_rfl) hva).2)
    have hmm : Q.G.classMean (ρ.gaps ⟨0, by omega⟩) ≤ vl ((spurData P).mu.getD g1 ⟨0⟩) := by
      rw [sd_mu hg1']
      exact le_trans hgm.2.1 (((hi_scaled _ le_rfl) hmu).2)
    have hq : vl ((spurData P).q.getD g2 ⟨0⟩) ≤ Q.G.q (ρ.gaps p) := by
      obtain ⟨-, -, -, hq2⟩ := hcl g2 hg2lt
      rw [sd_q hg2lt]
      have := ((lo_q hG (ρ.gaps p)) (by rw [hg2']; exact hq2)).2
      rwa [hg2'] at this
    refine pieceLo_le hθpos hgm.1 hmm hq ?_ hRh' Q.G.h_pos
      (sideDist_nonneg Q.P ρ.b) hyov
    linarith

/-- **`Rlo_J ≤ 2^30 R_J(ρ)`** for a row `(e; g1[, g2]; b)` with `e ≤ 1`, `dir(b) ≠ 0` and
`1 ≤ J ≤ N_θ`. -/
theorem rowRlo_le (hP : Represents P Q) (hok : (spurData P).ok = true)
    (hθ0 : 0 < P.theta0) (hθs : 0 < P.thetaStep) (ρ : Row Q.G) {e g1 g2 : ℕ} (he : ρ.e = e)
    (he1 : e ≤ 1) (hb : Q.P.dir ρ.b ≠ 0) (hg1 : ∀ h0 : 0 < ρ.e + 1, (ρ.gaps ⟨0, h0⟩ : ℕ) = g1)
    (hg2 : ∀ h1 : 1 < ρ.e + 1, (ρ.gaps ⟨1, h1⟩ : ℕ) = g2) {J : ℕ}
    (hJ : J ∈ Finset.Icc 1 P.Ntheta) :
    (rowRlo (spurData P) P e g1 g2 ρ.b J : ℝ) / 2 ^ 30 ≤ Q.P.RJ ρ J := by
  have hJ0 : J ≠ 0 := by simp at hJ; omega
  set X : ℝ := ∑ p : Fin (ρ.e + 1), Q.P.pieceArea ρ p (Q.P.θ J) with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun p _ => ENNReal.toReal_nonneg
  have hpa := fun (p : Fin (ρ.e + 1)) (hp : p.val ≤ 1) =>
    pieceAreaLo_le hP hok hθ0 hθs ρ hJ hb p hp g1 g2 hg1
      (fun h => by
        have e1 : p = ⟨1, by omega⟩ := Fin.ext h
        rw [e1]; exact hg2 _)
  have hR : Q.P.RJ ρ J = 1 - Real.exp (-X) := by
    unfold SpurParams.RJ; rw [ite_eq_right hJ0]
  have hR0 := (RJ_mem Q.P ρ J).1
  unfold rowRlo
  simp only
  have hXle : vl (if e = 0 then pieceAreaLo (spurData P) P 0 g1 g2 ρ.b J else
      (⟨(pieceAreaLo (spurData P) P 0 g1 g2 ρ.b J).m +
        (pieceAreaLo (spurData P) P 1 g1 g2 ρ.b J).m⟩ : F64)) ≤ X := by
    have h0 : vl (pieceAreaLo (spurData P) P 0 g1 g2 ρ.b J) ≤
        Q.P.pieceArea ρ ⟨0, by omega⟩ (Q.P.θ J) := hpa ⟨0, by omega⟩ (by simp)
    rw [hX]
    rcases Nat.lt_or_ge e 1 with h0' | h1'
    · have he0 : e = 0 := by omega
      simp only [he0, ↓reduceIte]
      refine h0.trans (le_of_eq ?_)
      rw [Fintype.sum_eq_single ⟨0, by omega⟩]
      intro p hp; exact absurd (Fin.ext (by have := p.isLt; simp only; omega)) hp
    · have he1' : e = 1 := by omega
      have hρ1 : 1 < ρ.e + 1 := by omega
      simp only [he1', one_ne_zero, ↓reduceIte]
      rw [fix_add]
      have h1 : vl (pieceAreaLo (spurData P) P 1 g1 g2 ρ.b J) ≤
          Q.P.pieceArea ρ ⟨1, hρ1⟩ (Q.P.θ J) := hpa ⟨1, hρ1⟩ (by simp)
      refine (add_le_add h0 h1).trans (le_of_eq ?_)
      have hne : (⟨0, by omega⟩ : Fin (ρ.e + 1)) ≠ ⟨1, hρ1⟩ := by simp [Fin.ext_iff]
      rw [Fintype.sum_eq_add _ _ hne]
      intro p hp
      exfalso
      have hlt : p.val < 2 := by have := p.isLt; omega
      rcases Nat.lt_or_ge p.val 1 with hq | hq
      · exact hp.1 (Fin.ext (by simp only; omega))
      · exact hp.2 (Fin.ext (by simp only; omega))
  generalize (if e = 0 then pieceAreaLo (spurData P) P 0 g1 g2 ρ.b J else
      (⟨(pieceAreaLo (spurData P) P 0 g1 g2 ρ.b J).m +
        (pieceAreaLo (spurData P) P 1 g1 g2 ρ.b J).m⟩ : F64)) = Xf at hXle ⊢
  have hE := expNegHi_sound (lo_chk Xf |>.mono hXle) hX0
  generalize expNegHi (chk Xf) = E at hE ⊢
  split_ifs with hEf
  · have hEv := (hE hEf).2
    rw [fix_val] at hEv
    refine rlo_le_aux E.1.m _ hR0 ?_
    rw [hR]
    linarith
  · simp only [Nat.cast_zero, zero_div]; exact hR0

end WP_U6b

end TSPConstant
