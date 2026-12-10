/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2RingSound.Horner
import TSPConstant.Cert.T2Sound.Vertex
import TSPCheck.Lower.T2Ring.Fast

/-!
# Soundness of the faster half-angles, ring bounds and free areas

Helper module of WP-N12a: the functions of `TSPCheck/Lower/T2Ring/Fast.lean` are sound for every
model `DirArithModel`.

* `atanLoU_sound`, `atanHiU_sound`: the table reduction
  `arctan Z = arctan c + arctan ((Z - c)/(1 + Zc))` for `Z, c ≥ 0` (`arctan_add_red`, from
  `Real.arctan_add`), WP-N2a's alternating series bounds (`Elem.atanHorner_sound`,
  `Elem.WP_N2a.arctan_alt_bounds`) for 4 and 5 terms, and the odd symmetry for a negative reduced
  argument;
* `acosLoT_sound`, `acosHiT_sound`: WP-N2a's half-angle form (`arccos_eq_two_mul_arctan`) and
  `Real.arccos_neg`;
* `psiHiD_sound`, `psiLoD_sound`: bounds of `ψ(s; λ, b)` (paper:4244-4248);
* `thetaLoD_sound`, `ringLoD_sound`, `stripRingLoD_sound`: Lemma 6.6 as WP-N3b's
  `Ring.stripRingLo_sound`;
* `ringLoopD_sound`, `freeLoD_sound`, `freeKD_sound'`: Lemma 8.10 as WP-N6's `freeLo_sound` and
  `freeK_sound'`; `ringKD_sound`: Proposition 8.12 (vi) as WP-N6's `ringK_sound`.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12a

/-! ## Real lemmas -/

/-- **The table reduction of the arctangent**: `arctan Z = arctan c + arctan ((Z - c)/(1 + Zc))`
for `Z, c ≥ 0`. -/
theorem arctan_add_red {Z c : ℝ} (hZ : 0 ≤ Z) (hc : 0 ≤ c) :
    Real.arctan Z = Real.arctan c + Real.arctan ((Z - c) / (1 + Z * c)) := by
  have hd : 0 < 1 + Z * c := by positivity
  have hlt : c * ((Z - c) / (1 + Z * c)) < 1 := by
    rw [mul_div_assoc', div_lt_one hd]
    nlinarith [sq_nonneg c]
  rw [Real.arctan_add hlt]
  congr 1
  have hd2 : 1 - c * ((Z - c) / (1 + Z * c)) = (1 + c ^ 2) / (1 + Z * c) := by
    field_simp
    ring
  rw [hd2]
  have hc2 : 0 < 1 + c ^ 2 := by positivity
  field_simp
  ring

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val
local notation "fin" => DirArith.isFin

/-! ## The series -/

theorem atanSer4_sound (q : α) (hq0 : 0 ≤ vl q) (hq1 : vl q ≤ 1 / 2) :
    Elem.Lo (TSPCheck.WP_N12a.atanSer4 q) (Real.arctan (vl q)) := by
  have hw0 : 0 ≤ vl q * vl q := mul_nonneg hq0 hq0
  have hw1 : vl q * vl q ≤ 1 := by nlinarith
  have hH := Elem.atanHorner_sound (Elem.lo_mul (Elem.lo_chk q) (Elem.lo_chk q) hq0 hq0)
    (Elem.hi_mul (Elem.hi_chk q) (Elem.hi_chk q) hq0 hq0) hw0 hw1 4 false Elem.zLo 0 le_rfl
    (by positivity) (by simpa [Elem.Dir] using Elem.lo_zLo (α := α) (le_refl (0 : ℝ)))
  have hH' : Elem.Lo (TSPCheck.Elem.atanHorner (Elem.mulLo (Elem.chk q) (Elem.chk q))
      (Elem.mulHi (Elem.chk q) (Elem.chk q)) 4 false Elem.zLo)
      (Elem.WP_N2a.hornA (vl q * vl q) 4 0) := by simpa [Elem.Dir, Elem.dirAfter] using hH
  have hnn := Elem.WP_N2a.hornA_nonneg hw0 hw1 4 0 le_rfl (by positivity)
  have h := Elem.lo_mul (Elem.lo_chk q) hH' hq0 hnn
  unfold TSPCheck.WP_N12a.atanSer4
  rw [hornerQ_eq]
  refine h.mono ?_
  rw [Elem.WP_N2a.mul_hornA_eq]
  exact (Elem.WP_N2a.arctan_alt_bounds hq0 (by linarith) 2).1

theorem atanSer5_sound (q : α) (hq0 : 0 ≤ vl q) (hq1 : vl q ≤ 1 / 2) :
    Elem.Hi (TSPCheck.WP_N12a.atanSer5 q) (Real.arctan (vl q)) := by
  have hw0 : 0 ≤ vl q * vl q := mul_nonneg hq0 hq0
  have hw1 : vl q * vl q ≤ 1 := by nlinarith
  have hH := Elem.atanHorner_sound (Elem.lo_mul (Elem.lo_chk q) (Elem.lo_chk q) hq0 hq0)
    (Elem.hi_mul (Elem.hi_chk q) (Elem.hi_chk q) hq0 hq0) hw0 hw1 5 false Elem.zLo 0 le_rfl
    (by positivity) (by simpa [Elem.Dir] using Elem.lo_zLo (α := α) (le_refl (0 : ℝ)))
  have hH' : Elem.Hi (TSPCheck.Elem.atanHorner (Elem.mulLo (Elem.chk q) (Elem.chk q))
      (Elem.mulHi (Elem.chk q) (Elem.chk q)) 5 false Elem.zLo)
      (Elem.WP_N2a.hornA (vl q * vl q) 5 0) := by simpa [Elem.Dir, Elem.dirAfter] using hH
  have hnn := Elem.WP_N2a.hornA_nonneg hw0 hw1 5 0 le_rfl (by positivity)
  have h := Elem.hi_mul (Elem.hi_chk q) hH' hq0 hnn
  unfold TSPCheck.WP_N12a.atanSer5
  rw [hornerQ_eq]
  refine h.mono ?_
  rw [Elem.WP_N2a.mul_hornA_eq]
  exact (Elem.WP_N2a.arctan_alt_bounds hq0 (by linarith) 2).2

/-- The value of a confirmed `0 ≤ q ≤ 1/2`. -/
theorem half_spec {q : α} (h : (Elem.nonneg q && Elem.leC q (DirArith.ofDyadicDn 1 1)) = true) :
    fin q = true ∧ 0 ≤ vl q ∧ vl q ≤ 1 / 2 := by
  simp only [Bool.and_eq_true] at h
  have h0 := Elem.nonneg_spec h.1
  obtain ⟨-, hf, hle⟩ := Elem.leC_spec h.2
  have hh := DirArithModel.ofDyadicDn_le (α := α) 1 1 hf
  refine ⟨h0.1, h0.2, ?_⟩
  norm_num at hh
  linarith

/-- **`atanSmallLo` bounds `arctan T` from below** from a lower bound of `T`. -/
theorem atanSmallLo_sound {t : α × Bool} {T : ℝ} (ht : Elem.Lo t T) :
    Elem.Lo (TSPCheck.WP_N12a.atanSmallLo t) (Real.arctan T) := by
  unfold TSPCheck.WP_N12a.atanSmallLo
  dsimp only
  split_ifs with h1 h2
  · obtain ⟨-, hq0, hq1⟩ := half_spec h1
    intro hf
    simp only [Elem.withFlag, Bool.and_eq_true] at hf
    obtain ⟨f, v⟩ := atanSer4_sound t.1 hq0 hq1 hf.2
    exact ⟨f, v.trans (Real.arctan_mono (ht hf.1).2)⟩
  · obtain ⟨-, hu0, hu1⟩ := half_spec h2
    intro hf
    simp only [Elem.withFlag, Bool.and_eq_true] at hf
    obtain ⟨ftt, vt⟩ := ht hf.1
    have hneg := (DirArithModel.val_neg t.1 ftt).2
    obtain ⟨f, v⟩ := (Elem.lo_neg (atanSer5_sound _ hu0 hu1)) hf.2
    refine ⟨f, v.trans ?_⟩
    rw [hneg, Real.arctan_neg, neg_neg]
    exact Real.arctan_mono vt
  · intro hf
    simp at hf

/-- **`atanSmallHi` bounds `arctan T` from above** from an upper bound of `T`. -/
theorem atanSmallHi_sound {t : α × Bool} {T : ℝ} (ht : Elem.Hi t T) :
    Elem.Hi (TSPCheck.WP_N12a.atanSmallHi t) (Real.arctan T) := by
  unfold TSPCheck.WP_N12a.atanSmallHi
  dsimp only
  split_ifs with h1 h2
  · obtain ⟨-, hq0, hq1⟩ := half_spec h1
    intro hf
    simp only [Elem.withFlag, Bool.and_eq_true] at hf
    obtain ⟨f, v⟩ := atanSer5_sound t.1 hq0 hq1 hf.2
    exact ⟨f, (Real.arctan_mono (ht hf.1).2).trans v⟩
  · obtain ⟨-, hu0, hu1⟩ := half_spec h2
    intro hf
    simp only [Elem.withFlag, Bool.and_eq_true] at hf
    obtain ⟨ftt, vt⟩ := ht hf.1
    have hneg := (DirArithModel.val_neg t.1 ftt).2
    obtain ⟨f, v⟩ := (Elem.hi_neg (atanSer4_sound _ hu0 hu1)) hf.2
    refine ⟨f, le_trans ?_ v⟩
    rw [hneg, Real.arctan_neg, neg_neg]
    exact Real.arctan_mono vt
  · intro hf
    simp at hf

/-! ## The table -/

theorem atanTabLo_sound (k : ℕ) :
    Elem.Lo ((TSPCheck.WP_N12a.atanTabLo : Array (α × Bool)).getD k Elem.zLo)
      (Real.arctan ((k : ℝ) / 32)) := by
  unfold TSPCheck.WP_N12a.atanTabLo
  by_cases hk : k < 33
  · rw [getD_map_range' 33 _ k hk]
    have h := Elem.atanLo_sound (Elem.lo_cDn (α := α) (k : Int) 5) (by positivity)
    refine h.mono (le_of_eq ?_)
    norm_num
  · have : ((List.range 33).map fun (j : Nat) => Elem.atanLo
        (Elem.cDn (α := α) (j : Int) 5)).toArray.getD k Elem.zLo = Elem.zLo := by
      simp [Array.getD]
      omega
    rw [this]
    exact Elem.lo_zLo (Real.arctan_nonneg.2 (by positivity))

theorem atanTabHi_sound (k : ℕ) :
    Elem.Hi ((TSPCheck.WP_N12a.atanTabHi : Array (α × Bool)).getD k Elem.piHalfHi)
      (Real.arctan ((k : ℝ) / 32)) := by
  unfold TSPCheck.WP_N12a.atanTabHi
  by_cases hk : k < 33
  · rw [getD_map_range' 33 _ k hk]
    have h := Elem.atanHi_sound (Elem.hi_cUp (α := α) (k : Int) 5)
    refine h.mono (le_of_eq ?_)
    norm_num
  · have : ((List.range 33).map fun (j : Nat) => Elem.atanHi
        (Elem.cUp (α := α) (j : Int) 5)).toArray.getD k Elem.piHalfHi = Elem.piHalfHi := by
      simp [Array.getD]
      omega
    rw [this]
    exact Elem.piHalfHi_sound.mono (Real.arctan_lt_pi_div_two _).le

/-! ## The arctangent on `[0, 1]` -/

/-- **`atanLoU` bounds `arctan Z` from below** at the point `Z = val z ≥ 0`. -/
theorem atanLoU_sound (z : α) (hz : 0 ≤ vl z) :
    Elem.Lo (TSPCheck.WP_N12a.atanLoU z) (Real.arctan (vl z)) := by
  unfold TSPCheck.WP_N12a.atanLoU
  set k := TSPCheck.WP_N12a.tabIdx z
  set c : ℝ := (k : ℝ) / 32 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcl : Elem.Lo (Elem.cDn (α := α) (k : Int) 5) c := (Elem.lo_cDn _ _).mono (by norm_num [hc])
  have hch : Elem.Hi (Elem.cUp (α := α) (k : Int) 5) c := (Elem.hi_cUp _ _).mono (by norm_num [hc])
  have hd : 0 < 1 + vl z * c := by positivity
  have hnum : Elem.Lo (Elem.subLo (Elem.chk z) (Elem.cUp (k : Int) 5)) (vl z - c) :=
    Elem.lo_sub (Elem.lo_chk z) hch
  set num := Elem.subLo (Elem.chk z) (Elem.cUp (α := α) (k : Int) 5) with hnumd
  have ht : Elem.Lo (if Elem.nonneg num.1 then
      Elem.divLo num (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z) (Elem.cUp (k : Int) 5)))
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divHi (Elem.negB num)
        (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z) (Elem.cDn (k : Int) 5))))
    else (num.1, false)) ((vl z - c) / (1 + vl z * c)) := by
    split_ifs with h1 h2
    · intro hf
      have hf' := hf
      simp only [Elem.divLo, Bool.and_eq_true] at hf'
      have hn0 := (Elem.nonneg_spec h1).2
      have hx : 0 ≤ vl z - c := hn0.trans (hnum hf'.1.1).2
      have hden : Elem.Hi (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z)
          (Elem.cUp (α := α) (k : Int) 5))) (1 + vl z * c) :=
        (Elem.hi_add (Elem.hi_cUp (α := α) 1 0) (Elem.hi_mul (Elem.hi_chk z) hch hz hc0)).mono
          (by norm_num)
      exact Elem.lo_div hnum hden hx hd hf
    · have hn0 := (Elem.nonpos_spec h2).2
      have hneg : Elem.Hi (Elem.negB num) (max (c - vl z) 0) := by
        intro hf
        obtain ⟨f, v⟩ := (Elem.hi_neg hnum) hf
        obtain ⟨f1, -⟩ := hnum hf
        have hv : vl (Elem.negB num).1 = -vl num.1 := (DirArithModel.val_neg _ f1).2
        refine ⟨f, max_le (by linarith) ?_⟩
        rw [hv]
        linarith
      have hden : Elem.Lo (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z)
          (Elem.cDn (α := α) (k : Int) 5))) (1 + vl z * c) :=
        (Elem.lo_add (Elem.lo_cDn (α := α) 1 0) (Elem.lo_mul (Elem.lo_chk z) hcl hz hc0)).mono
          (by norm_num)
      have hq := Elem.lo_neg (Elem.hi_div hneg hden (le_max_right _ _))
      refine hq.mono ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [le_max_left (c - vl z) 0]) hd.le
    · intro hf
      simp at hf
  have h := Elem.lo_add (atanTabLo_sound (α := α) k) (atanSmallLo_sound ht)
  refine h.mono (le_of_eq ?_)
  rw [arctan_add_red hz hc0]

/-- **`atanHiU` bounds `arctan Z` from above** at the point `Z = val z ≥ 0`. -/
theorem atanHiU_sound (z : α) (hz : 0 ≤ vl z) :
    Elem.Hi (TSPCheck.WP_N12a.atanHiU z) (Real.arctan (vl z)) := by
  unfold TSPCheck.WP_N12a.atanHiU
  set k := TSPCheck.WP_N12a.tabIdx z
  set c : ℝ := (k : ℝ) / 32 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcl : Elem.Lo (Elem.cDn (α := α) (k : Int) 5) c := (Elem.lo_cDn _ _).mono (by norm_num [hc])
  have hch : Elem.Hi (Elem.cUp (α := α) (k : Int) 5) c := (Elem.hi_cUp _ _).mono (by norm_num [hc])
  have hd : 0 < 1 + vl z * c := by positivity
  have hnum : Elem.Hi (Elem.subHi (Elem.chk z) (Elem.cDn (k : Int) 5)) (vl z - c) :=
    Elem.hi_sub (Elem.hi_chk z) hcl
  set num := Elem.subHi (Elem.chk z) (Elem.cDn (α := α) (k : Int) 5) with hnumd
  have ht : Elem.Hi (if Elem.nonneg num.1 then
      Elem.divHi num (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z) (Elem.cDn (k : Int) 5)))
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divLo (Elem.negB num)
        (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z) (Elem.cUp (k : Int) 5))))
    else (num.1, false)) ((vl z - c) / (1 + vl z * c)) := by
    split_ifs with h1 h2
    · have hn0 := (Elem.nonneg_spec h1).2
      have hpos : Elem.Hi num (max (vl z - c) 0) := by
        intro hf
        obtain ⟨f, v⟩ := hnum hf
        exact ⟨f, max_le v hn0⟩
      have hden : Elem.Lo (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z)
          (Elem.cDn (α := α) (k : Int) 5))) (1 + vl z * c) :=
        (Elem.lo_add (Elem.lo_cDn (α := α) 1 0) (Elem.lo_mul (Elem.lo_chk z) hcl hz hc0)).mono
          (by norm_num)
      refine (Elem.hi_div hpos hden (le_max_right _ _)).mono ?_
      exact div_le_div_of_nonneg_right (le_max_left _ _) hd.le
    · intro hf
      have hf' := hf
      simp only [Elem.negB, Elem.divLo, Bool.and_eq_true] at hf'
      have hn0 := (Elem.nonpos_spec h2).2
      have hx : 0 ≤ -(vl z - c) := by
        have := (hnum hf'.1.1).2
        linarith
      have hneg : Elem.Lo (Elem.negB num) (-(vl z - c)) := Elem.lo_neg hnum
      have hden : Elem.Hi (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z)
          (Elem.cUp (α := α) (k : Int) 5))) (1 + vl z * c) :=
        (Elem.hi_add (Elem.hi_cUp (α := α) 1 0) (Elem.hi_mul (Elem.hi_chk z) hch hz hc0)).mono
          (by norm_num)
      have hq := Elem.hi_neg (Elem.lo_div hneg hden hx hd)
      refine (hq.mono (le_of_eq ?_)) hf
      rw [neg_div, neg_neg]
    · intro hf
      simp at hf
  have h := Elem.hi_add (atanTabHi_sound (α := α) k) (atanSmallHi_sound ht)
  refine h.mono (le_of_eq ?_)
  rw [arctan_add_red hz hc0]

/-! ## The arccosine -/

/-- The value of a confirmed `0 ≤ z ≤ 1`. -/
theorem unit_spec {z : α} (h0 : Elem.nonneg z = true)
    (h1 : Elem.leC z (DirArith.ofDyadicDn 1 0) = true) : 0 ≤ vl z ∧ vl z ≤ 1 := by
  have hz0 := (Elem.nonneg_spec h0).2
  obtain ⟨-, hf, hle⟩ := Elem.leC_spec h1
  have hh := DirArithModel.ofDyadicDn_le (α := α) 1 0 hf
  norm_num at hh
  exact ⟨hz0, by linarith⟩

/-- **`acosLoT` bounds `arccos X` from below** from an upper bound of `X`. -/
theorem acosLoT_sound {x : α × Bool} {X : ℝ} (hx : Elem.Hi x X) :
    Elem.Lo (TSPCheck.WP_N12a.acosLoT x) (Real.arccos X) := by
  unfold TSPCheck.WP_N12a.acosLoT
  dsimp only
  split_ifs with h1 h2 h3
  · intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hp⟩ := hflag
    obtain ⟨_, f2, v⟩ := Elem.leC_spec h1
    have c := DirArithModel.ofDyadicDn_le (α := α) (-1) 0 f2
    have hX : X ≤ -1 := by have := (hx hx2).2; norm_num at c; linarith
    rw [Real.arccos_of_le_neg_one hX]
    exact Elem.piLo_sound hp
  · simp only [Bool.and_eq_true] at h2
    obtain ⟨hP0, hP1⟩ := unit_spec h2.1 h2.2
    set P := vl x.1 with hP
    have hq := Elem.lo_div (Elem.lo_sub (Elem.lo_cDn (α := α) 1 0) (Elem.hi_chk x.1))
      (Elem.hi_add (Elem.hi_cUp (α := α) 1 0) (Elem.hi_chk x.1)) (by norm_num; linarith)
      (by norm_num; linarith)
    have hz := Elem.lo_sqrt hq
    intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨⟨⟨hx2, hz2⟩, hz0⟩, hz1⟩, hs⟩ := hflag
    obtain ⟨hz0', -⟩ := unit_spec hz0 hz1
    have ha := atanLoU_sound _ hz0'
    obtain ⟨hsf, hsv⟩ := Elem.lo_add ha ha hs
    refine ⟨hsf, hsv.trans ?_⟩
    have hzv := (hz hz2).2
    have hid := Elem.WP_N2a.arccos_eq_two_mul_arctan (by linarith : -1 < P) hP1
    have hmono := Real.arccos_le_arccos (hx hx2).2
    have hat := Real.arctan_mono hzv
    linarith
  · simp only [Bool.and_eq_true] at h3
    have hP0 := (Elem.nonpos_spec h3.1).2
    obtain ⟨f1, _, hle⟩ := Elem.leC_spec h3.2
    have hm1 := DirArithModel.le_ofDyadicUp (α := α) (-1) 0 f1
    set P := vl x.1 with hP
    have hPm : -1 ≤ P := by norm_num at hm1; linarith
    have hq := Elem.hi_div (Elem.hi_add (Elem.hi_cUp (α := α) 1 0) (Elem.hi_chk x.1))
      (Elem.lo_sub (Elem.lo_cDn (α := α) 1 0) (Elem.hi_chk x.1)) (by norm_num; linarith)
    have hz := Elem.hi_sqrt hq (by norm_num; apply div_nonneg <;> linarith)
    intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨⟨⟨hx2, hz2⟩, hz0⟩, hz1⟩, hs⟩ := hflag
    obtain ⟨hz0', -⟩ := unit_spec hz0 hz1
    have ha := atanHiU_sound _ hz0'
    obtain ⟨hsf, hsv⟩ := Elem.lo_sub Elem.piLo_sound (Elem.hi_add ha ha) hs
    refine ⟨hsf, hsv.trans ?_⟩
    have hzv := (hz hz2).2
    simp only [Int.cast_one, pow_zero, div_one] at hzv
    have hid : Real.arccos (-P) = 2 * Real.arctan (Real.sqrt ((1 + P) / (1 - P))) := by
      rw [Elem.WP_N2a.arccos_eq_two_mul_arctan (by linarith) (by linarith)]
      congr 3
      ring
    have hneg := Real.arccos_neg P
    have hmono := Real.arccos_le_arccos (hx hx2).2
    have hat := Real.arctan_mono hzv
    linarith
  · exact Elem.lo_zLo (Real.arccos_nonneg X)

/-- **`acosHiT` bounds `arccos X` from above** from a lower bound of `X`. -/
theorem acosHiT_sound {x : α × Bool} {X : ℝ} (hx : Elem.Lo x X) :
    Elem.Hi (TSPCheck.WP_N12a.acosHiT x) (Real.arccos X) := by
  have hpi : Elem.Hi (Elem.piHi : α × Bool) (Real.arccos X) :=
    Elem.piHi_sound.mono (Real.arccos_le_pi X)
  unfold TSPCheck.WP_N12a.acosHiT
  dsimp only
  split_ifs with h1 h2 h3
  · intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hp⟩ := hflag
    obtain ⟨f1, _, v⟩ := Elem.leC_spec h1
    have c := DirArithModel.le_ofDyadicUp (α := α) 1 0 f1
    have hX : 1 ≤ X := by have := (hx hx2).2; norm_num at c; linarith
    rw [Real.arccos_of_one_le hX]
    exact Elem.hi_zHi le_rfl hp
  · apply Elem.hi_min _ hpi
    simp only [Bool.and_eq_true] at h2
    obtain ⟨hP0, hP1⟩ := unit_spec h2.1 h2.2
    set P := vl x.1 with hP
    have hq := Elem.hi_div (Elem.hi_sub (Elem.hi_cUp (α := α) 1 0) (Elem.lo_chk x.1))
      (Elem.lo_add (Elem.lo_cDn (α := α) 1 0) (Elem.lo_chk x.1)) (by norm_num; linarith)
    have hz := Elem.hi_sqrt hq (by norm_num; apply div_nonneg <;> linarith)
    intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨⟨⟨hx2, hz2⟩, hz0⟩, hz1⟩, hs⟩ := hflag
    obtain ⟨hz0', -⟩ := unit_spec hz0 hz1
    have ha := atanHiU_sound _ hz0'
    obtain ⟨hsf, hsv⟩ := Elem.hi_add ha ha hs
    refine ⟨hsf, le_trans ?_ hsv⟩
    have hzv := (hz hz2).2
    have hid := Elem.WP_N2a.arccos_eq_two_mul_arctan (by linarith : -1 < P) hP1
    have hmono := Real.arccos_le_arccos (hx hx2).2
    have hat := Real.arctan_mono hzv
    linarith
  · apply Elem.hi_min _ hpi
    simp only [Bool.and_eq_true] at h3
    have hP0 := (Elem.nonpos_spec h3.1).2
    obtain ⟨f1, _, hle⟩ := Elem.leC_spec h3.2
    have hm1 := DirArithModel.le_ofDyadicUp (α := α) (-1) 0 f1
    set P := vl x.1 with hP
    have hPm : -1 ≤ P := by norm_num at hm1; linarith
    have hq := Elem.lo_div (Elem.lo_add (Elem.lo_cDn (α := α) 1 0) (Elem.lo_chk x.1))
      (Elem.hi_sub (Elem.hi_cUp (α := α) 1 0) (Elem.lo_chk x.1)) (by norm_num; linarith)
      (by norm_num; linarith)
    have hz := Elem.lo_sqrt hq
    intro hflag
    simp only [Elem.withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨⟨⟨hx2, hz2⟩, hz0⟩, hz1⟩, hs⟩ := hflag
    obtain ⟨hz0', -⟩ := unit_spec hz0 hz1
    have ha := atanLoU_sound _ hz0'
    obtain ⟨hsf, hsv⟩ := Elem.hi_sub Elem.piHi_sound (Elem.lo_add ha ha) hs
    refine ⟨hsf, le_trans ?_ hsv⟩
    have hzv := (hz hz2).2
    simp only [Int.cast_one, pow_zero, div_one] at hzv
    have hid : Real.arccos (-P) = 2 * Real.arctan (Real.sqrt ((1 + P) / (1 - P))) := by
      rw [Elem.WP_N2a.arccos_eq_two_mul_arctan (by linarith) (by linarith)]
      congr 3
      ring
    have hneg := Real.arccos_neg P
    have hmono := Real.arccos_le_arccos (hx hx2).2
    have hat := Real.arctan_mono hzv
    linarith
  · exact hpi

/-! ## Half-angles -/

/-- `divLo` of a confirmed nonnegative numerator. -/
theorem lo_div_nn {a b : α × Bool} {x y : ℝ} (ha : Elem.Lo a x) (hb : Elem.Hi b y)
    (hpos : Elem.nonneg a.1 = true) (hy : 0 < y) : Elem.Lo (Elem.divLo a b) (x / y) := by
  intro hf
  have hf' := hf
  simp only [Elem.divLo, Bool.and_eq_true] at hf'
  have hx : 0 ≤ x := (Elem.nonneg_spec hpos).2.trans (ha hf'.1.1).2
  exact Elem.lo_div ha hb hx hy hf

/-- `divHi` of a confirmed nonnegative upper bound. -/
theorem hi_div_nn {a b : α × Bool} {x y : ℝ} (ha : Elem.Hi a x) (hb : Elem.Lo b y)
    (hpos : Elem.nonneg a.1 = true) (hy : 0 < y) :
    Elem.Hi (Elem.divHi a b) (x / y) := by
  have ha' : Elem.Hi a (max x 0) := fun hf =>
    ⟨(ha hf).1, max_le (ha hf).2 (Elem.nonneg_spec hpos).2⟩
  exact (Elem.hi_div ha' hb (le_max_right _ _)).mono
    (div_le_div_of_nonneg_right (le_max_left _ _) hy.le)

/-- The negated quotient of a confirmed nonpositive lower bound is a lower bound. -/
theorem lo_neg_div_np {a b : α × Bool} {x y : ℝ} (ha : Elem.Lo a x) (hb : Elem.Lo b y)
    (hneg : Elem.nonpos a.1 = true) (hy : 0 < y) :
    Elem.Lo (Elem.negB (Elem.divHi (Elem.negB a) b)) (x / y) := by
  have ha' : Elem.Hi (Elem.negB a) (max (-x) 0) := by
    intro hf
    obtain ⟨f1, v1⟩ := ha hf
    obtain ⟨f, v⟩ := (Elem.hi_neg ha) hf
    have hv : vl (Elem.negB a).1 = -vl a.1 := (DirArithModel.val_neg _ f1).2
    refine ⟨f, max_le v ?_⟩
    rw [hv]
    linarith [(Elem.nonpos_spec hneg).2]
  refine (Elem.lo_neg (Elem.hi_div ha' hb (le_max_right _ _))).mono ?_
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [le_max_left (-x) 0]) hy.le

/-- The negated quotient of a confirmed nonpositive upper bound is an upper bound. -/
theorem hi_neg_div_np {a b : α × Bool} {x y : ℝ} (ha : Elem.Hi a x) (hb : Elem.Hi b y)
    (hneg : Elem.nonpos a.1 = true) (hy : 0 < y) :
    Elem.Hi (Elem.negB (Elem.divLo (Elem.negB a) b)) (x / y) := by
  intro hf
  have hf' := hf
  simp only [Elem.negB, Elem.divLo, Bool.and_eq_true] at hf'
  have hx : 0 ≤ -x := by
    have := (ha hf'.1.1).2
    linarith [(Elem.nonpos_spec hneg).2]
  have hq := Elem.hi_neg (Elem.lo_div (Elem.lo_neg ha) hb hx hy)
  refine (hq.mono (le_of_eq ?_)) hf
  rw [neg_div, neg_neg]

/-- **`cosLo` bounds the cosine argument of `ψ(s; λ, b)` from below** for every `λ` of the
enclosure. -/
theorem cosLo_sound (s b : α) {lam : Ival α} {ℓ : ℝ} (hlam : Encl lam ℓ) (hs : 0 < vl s)
    (hl : 0 < ℓ) (hb : 0 ≤ vl b) :
    Elem.Lo (T2Ring.cosLo s b lam)
      (ℓ / (vl s + vl s) + (vl s * vl s - vl b * vl b) / (ℓ * (vl s + vl s))) := by
  have hlo := (Elem.lo_hi_of_encl hlam).1
  have hhi := (Elem.lo_hi_of_encl hlam).2
  have s2l : Elem.Lo (Elem.addLo (Elem.chk s) (Elem.chk s)) (vl s + vl s) :=
    Elem.lo_add (Elem.lo_chk s) (Elem.lo_chk s)
  have s2h : Elem.Hi (Elem.addHi (Elem.chk s) (Elem.chk s)) (vl s + vl s) :=
    Elem.hi_add (Elem.hi_chk s) (Elem.hi_chk s)
  have t1 := Elem.lo_div hlo s2h hl.le (by linarith)
  have hnum : Elem.Lo (Elem.subLo (Elem.mulLo (Elem.chk s) (Elem.chk s))
      (Elem.mulHi (Elem.chk b) (Elem.chk b))) (vl s * vl s - vl b * vl b) :=
    Elem.lo_sub (Elem.lo_mul (Elem.lo_chk s) (Elem.lo_chk s) hs.le hs.le)
      (Elem.hi_mul (Elem.hi_chk b) (Elem.hi_chk b) hb hb)
  have hy : 0 < ℓ * (vl s + vl s) := by positivity
  unfold T2Ring.cosLo
  dsimp only
  refine Elem.lo_add t1 ?_
  split_ifs with h1 h2
  · exact lo_div_nn hnum (Elem.hi_mul hhi s2h hl.le (by linarith)) h1 hy
  · exact lo_neg_div_np hnum (Elem.lo_mul hlo s2l hl.le (by linarith)) h2 hy
  · intro hf
    simp at hf

/-- **`cosHi` bounds the cosine argument of `ψ(s; λ, b)` from above** for every `λ` of the
enclosure. -/
theorem cosHi_sound (s b : α) {lam : Ival α} {ℓ : ℝ} (hlam : Encl lam ℓ) (hs : 0 < vl s)
    (hl : 0 < ℓ) (hb : 0 ≤ vl b) :
    Elem.Hi (T2Ring.cosHi s b lam)
      (ℓ / (vl s + vl s) + (vl s * vl s - vl b * vl b) / (ℓ * (vl s + vl s))) := by
  have hlo := (Elem.lo_hi_of_encl hlam).1
  have hhi := (Elem.lo_hi_of_encl hlam).2
  have s2l : Elem.Lo (Elem.addLo (Elem.chk s) (Elem.chk s)) (vl s + vl s) :=
    Elem.lo_add (Elem.lo_chk s) (Elem.lo_chk s)
  have s2h : Elem.Hi (Elem.addHi (Elem.chk s) (Elem.chk s)) (vl s + vl s) :=
    Elem.hi_add (Elem.hi_chk s) (Elem.hi_chk s)
  have t1 := Elem.hi_div hhi s2l hl.le
  have hnum : Elem.Hi (Elem.subHi (Elem.mulHi (Elem.chk s) (Elem.chk s))
      (Elem.mulLo (Elem.chk b) (Elem.chk b))) (vl s * vl s - vl b * vl b) :=
    Elem.hi_sub (Elem.hi_mul (Elem.hi_chk s) (Elem.hi_chk s) hs.le hs.le)
      (Elem.lo_mul (Elem.lo_chk b) (Elem.lo_chk b) hb hb)
  have hy : 0 < ℓ * (vl s + vl s) := by positivity
  unfold T2Ring.cosHi
  dsimp only
  refine Elem.hi_add t1 ?_
  split_ifs with h1 h2
  · exact hi_div_nn hnum (Elem.lo_mul hlo s2l hl.le (by linarith)) h1 hy
  · exact hi_neg_div_np hnum (Elem.hi_mul hhi s2h hl.le (by linarith)) h2 hy
  · intro hf
    simp at hf

/-- The argument of `ψ(s; λ, b)` in the form of `cosLo`, `cosHi`. -/
theorem ringPsi_eq {s ℓ b : ℝ} (hs : 0 < s) (hl : 0 < ℓ) :
    ringPsi s ℓ b = Real.arccos (ℓ / (s + s) + (s * s - b * b) / (ℓ * (s + s))) := by
  unfold ringPsi
  congr 1
  field_simp
  ring

/-- **`psiHiD` bounds `ψ(s; λ, b)` from above** for every `λ` that `lam` encloses; its flag also
gives `s > 0`, `λ > 0` and `b ≥ 0`. -/
theorem psiHiD_sound (s b : α) {lam : Ival α} {ℓ : ℝ} (hlam : Encl lam ℓ) :
    Elem.Hi (T2Ring.psiHiD s b lam) (ringPsi (vl s) ℓ (vl b)) ∧
      ((T2Ring.psiHiD s b lam).2 = true → 0 < vl s ∧ 0 < ℓ ∧ 0 ≤ vl b) := by
  have hpos : (T2Ring.psiHiD s b lam).2 = true → 0 < vl s ∧ 0 < ℓ ∧ 0 ≤ vl b := by
    intro h
    simp only [T2Ring.psiHiD, Bool.and_eq_true] at h
    exact ⟨(Elem.pos_spec h.1.2).2, hlam.pos_of_certPos h.1.1.2, (Elem.nonneg_spec h.2).2⟩
  refine ⟨fun h => ?_, hpos⟩
  obtain ⟨hs, hl, hb⟩ := hpos h
  have hr := Elem.hi_min (acosHiT_sound (cosLo_sound s b hlam hs hl hb))
    (Elem.piHi_sound.mono (Real.arccos_le_pi _))
  simp only [T2Ring.psiHiD, Bool.and_eq_true] at h
  rw [ringPsi_eq hs hl]
  exact hr h.1.1.1

/-- **`psiLoD` bounds `ψ(s; λ, b)` from below** for every `λ` that `lam` encloses; its flag also
gives `s > 0`, `λ > 0` and `b ≥ 0`. -/
theorem psiLoD_sound (s b : α) {lam : Ival α} {ℓ : ℝ} (hlam : Encl lam ℓ) :
    Elem.Lo (T2Ring.psiLoD s b lam) (ringPsi (vl s) ℓ (vl b)) ∧
      ((T2Ring.psiLoD s b lam).2 = true → 0 < vl s ∧ 0 < ℓ ∧ 0 ≤ vl b) := by
  have hpos : (T2Ring.psiLoD s b lam).2 = true → 0 < vl s ∧ 0 < ℓ ∧ 0 ≤ vl b := by
    intro h
    simp only [T2Ring.psiLoD, Bool.and_eq_true] at h
    exact ⟨(Elem.pos_spec h.1.2).2, hlam.pos_of_certPos h.1.1.2, (Elem.nonneg_spec h.2).2⟩
  refine ⟨fun h => ?_, hpos⟩
  obtain ⟨hs, hl, hb⟩ := hpos h
  have hr := acosLoT_sound (cosHi_sound s b hlam hs hl hb)
  simp only [T2Ring.psiLoD, Bool.and_eq_true] at h
  rw [ringPsi_eq hs hl]
  exact hr h.1.1.1

/-! ## Ring bounds -/

theorem maxHi_sound {a b : α × Bool} {x y : ℝ} (ha : Elem.Hi a x) (hb : Elem.Hi b y) :
    Elem.Hi (T2Ring.maxHi a b) (max x y) := by
  unfold T2Ring.maxHi
  split_ifs
  · intro hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨-, -, hle⟩ := Elem.leC_spec hf.2
    exact ⟨(hb hf.1.2).1, max_le ((ha hf.1.1).2.trans hle) (hb hf.1.2).2⟩
  · intro hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨-, -, hle⟩ := Elem.leC_spec hf.2
    exact ⟨(ha hf.1.1).1, max_le (ha hf.1.1).2 ((hb hf.1.2).2.trans hle)⟩

theorem minHi_sound {a b : α × Bool} {x y : ℝ} (ha : Elem.Hi a x) (hb : Elem.Hi b y) :
    Elem.Hi (T2Ring.minHi a b) (min x y) := by
  unfold T2Ring.minHi
  split_ifs
  · exact ha.mono (min_le_left _ _)
  · exact hb.mono (min_le_right _ _)

/-- The form of `Ω` that `thetaLoD` computes. -/
theorem arcOmega_eq (a b w : ℝ) :
    arcOmega a b w = min (2 * Real.pi) (max (min (a + a + (b + b)) (a + b + w))
      (max (a + a) (b + b))) := by
  unfold arcOmega
  congr 2
  · rcases le_total 0 (a + b - w) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
      ring
  · ring_nf

/-- **`thetaLoD` bounds `2π - Ω` from below** from upper bounds of `ψ'`, `ψ''` and `ω`
(Lemma 6.6: `Ω` is nondecreasing). -/
theorem thetaLoD_sound {pa pb w : α × Bool} {A B W : ℝ} (ha : Elem.Hi pa A)
    (hb : Elem.Hi pb B) (hw : Elem.Hi w W) :
    Elem.Lo (T2Ring.thetaLoD pa pb w) (2 * Real.pi - arcOmega A B W) := by
  set a := vl pa.1
  set b := vl pb.1
  set ω := vl w.1
  have ha2 : Elem.Hi (Elem.addHi (Elem.chk pa.1) (Elem.chk pa.1)) (a + a) :=
    Elem.hi_add (Elem.hi_chk _) (Elem.hi_chk _)
  have hb2 : Elem.Hi (Elem.addHi (Elem.chk pb.1) (Elem.chk pb.1)) (b + b) :=
    Elem.hi_add (Elem.hi_chk _) (Elem.hi_chk _)
  have hs1 := Elem.hi_add ha2 hb2
  have hs2 : Elem.Hi (Elem.addHi (Elem.addHi (Elem.chk pa.1) (Elem.chk pb.1)) (Elem.chk w.1))
      (a + b + ω) :=
    Elem.hi_add (Elem.hi_add (Elem.hi_chk _) (Elem.hi_chk _)) (Elem.hi_chk _)
  have h2pi : Elem.Hi (Elem.addHi Elem.piHi Elem.piHi : α × Bool) (2 * Real.pi) :=
    (Elem.hi_add Elem.piHi_sound Elem.piHi_sound).mono (by linarith)
  have hom := minHi_sound h2pi (maxHi_sound (minHi_sound hs1 hs2) (maxHi_sound ha2 hb2))
  rw [← arcOmega_eq] at hom
  have h2pil : Elem.Lo (Elem.addLo Elem.piLo Elem.piLo : α × Bool) (2 * Real.pi) :=
    (Elem.lo_add Elem.piLo_sound Elem.piLo_sound).mono (by linarith)
  have ht := Elem.lo_sub h2pil hom
  unfold T2Ring.thetaLoD
  intro hf
  simp only [Elem.withFlag, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hpa, hpb⟩, hw2⟩, hst⟩ := hf
  obtain ⟨f, v⟩ := ht hst
  refine ⟨f, v.trans ?_⟩
  have := WP_N3b.arcOmega_mono (ha hpa).2 (hb hpb).2 (hw hw2).2
  linarith

/-- **`ringLoD` bounds `½ (s'² - s²) θ` from below** for `0 ≤ s ≤ s'`; its flag certifies
`0 ≤ Δ̲`. -/
theorem ringLoD_sound (s s' : α) {th : α × Bool} {Θ : ℝ} (hth : Elem.Lo th Θ)
    (hss : vl s ≤ vl s') (h : (T2Ring.ringLoD s s' th).2 = true) :
    0 ≤ vl (T2Ring.ringLoD s s' th).1 ∧
      vl (T2Ring.ringLoD s s' th).1 ≤ (vl s' ^ 2 - vl s ^ 2) / 2 * max 0 Θ := by
  unfold T2Ring.ringLoD at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hth2, hr2⟩, hs⟩, hrn⟩ := h
  have hs0 := (Elem.nonneg_spec hs).2
  have hd : Elem.Lo (Elem.subLo (Elem.mulLo (Elem.chk s') (Elem.chk s'))
      (Elem.mulHi (Elem.chk s) (Elem.chk s))) (vl s' * vl s' - vl s * vl s) :=
    Elem.lo_sub (Elem.lo_mul (Elem.lo_chk s') (Elem.lo_chk s') (hs0.trans hss) (hs0.trans hss))
      (Elem.hi_mul (Elem.hi_chk s) (Elem.hi_chk s) hs0 hs0)
  have hhalf : Elem.Lo (Elem.cDn 1 1 : α × Bool) (1 / 2) := (Elem.lo_cDn 1 1).mono (by norm_num)
  have hds : 0 ≤ vl s' * vl s' - vl s * vl s := by nlinarith
  have hpre := Elem.lo_mul hhalf hd (by norm_num) hds
  have hq : 0 ≤ (vl s' ^ 2 - vl s ^ 2) / 2 := by nlinarith
  refine ⟨(Elem.nonneg_spec hrn).2, ?_⟩
  set X := Elem.mulLo (Elem.cDn 1 1) (Elem.subLo (Elem.mulLo (Elem.chk s') (Elem.chk s'))
    (Elem.mulHi (Elem.chk s) (Elem.chk s))) with hX
  by_cases hm : (Elem.nonneg X.1 && Elem.nonneg th.1) = true
  · have hm' := hm
    simp only [Bool.and_eq_true] at hm'
    have hΘ : 0 ≤ Θ := (Elem.nonneg_spec hm'.2).2.trans (hth hth2).2
    have hl := (Elem.lo_mul hpre hth (mul_nonneg (by norm_num) hds) hΘ) hr2
    rw [max_eq_right hΘ]
    refine hl.2.trans (le_of_eq ?_)
    ring
  · have e : Elem.mulLo X th = Elem.zLo := by
      unfold Elem.mulLo
      simp only [hm]
      rfl
    rw [e]
    have := (Elem.lo_zLo (α := α) (le_refl (0 : ℝ))) (by
      rw [← e]
      exact hr2)
    exact this.2.trans (mul_nonneg hq (le_max_left _ _))

/-- **The ring bound of a strip is sound** (Lemma 6.6): `stripRingLoD` as WP-N3b's
`Ring.stripRingLo_sound`. -/
theorem stripRingLoD_sound {s s' bj bk : α} {lj lk : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hlj : Encl lj (euclidDist v' v)) (hlk : Encl lk (euclidDist v'' v))
    (hom : Elem.Hi om (vAngle v v' v'')) (hbj : euclidDist v' v ≤ vl bj)
    (hbk : euclidDist v'' v ≤ vl bk) (hss : vl s ≤ vl s')
    (h : (T2Ring.stripRingLoD s s' bj bk lj lk om).2 = true) :
    0 ≤ vl (T2Ring.stripRingLoD s s' bj bk lj lk om).1 ∧
      vl (T2Ring.stripRingLoD s s' bj bk lj lk om).1 ≤
        area (annulus v (vl s) (vl s') \ (cdisk v' (vl bj) ∪ cdisk v'' (vl bk))) := by
  obtain ⟨hpj, hpj'⟩ := psiHiD_sound s bj hlj
  obtain ⟨hpk, hpk'⟩ := psiHiD_sound s bk hlk
  have hth := thetaLoD_sound hpj hpk hom
  have hth2 : (T2Ring.thetaLoD (T2Ring.psiHiD s bj lj) (T2Ring.psiHiD s bk lk) om).2 = true := by
    simp only [T2Ring.stripRingLoD, T2Ring.ringLoD, Bool.and_eq_true] at h
    exact h.1.1.1
  have hflags := hth2
  simp only [T2Ring.thetaLoD, Elem.withFlag, Bool.and_eq_true] at hflags
  obtain ⟨hs, hl', -⟩ := hpj' hflags.1.1.1
  obtain ⟨-, hl'', -⟩ := hpk' hflags.1.1.2
  obtain ⟨h0, h1⟩ := ringLoD_sound s s' hth hss h
  refine ⟨h0, h1.trans ?_⟩
  have hR := WP_N3b.ring_area_ge hs hss hl' hl'' hbj hbk
  have hq : 0 ≤ (vl s' ^ 2 - vl s ^ 2) / 2 := by nlinarith
  rcases le_total 0 (2 * Real.pi - arcOmega (ringPsi (vl s) (euclidDist v' v) (vl bj))
      (ringPsi (vl s) (euclidDist v'' v) (vl bk)) (vAngle v v' v'')) with hp | hp
  · rw [max_eq_right hp]
    exact hR
  · rw [max_eq_left hp, mul_zero]
    exact WP_N6.area_nonneg _

/-! ## Free areas -/

/-- **The ring loop** bounds the area of the ring from `prev` to `cap` outside the two disks
(WP-N6's `ringLoop_sound` with `stripRingLoD`). -/
theorem ringLoopD_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Elem.Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) (start step cap : α) :
    ∀ (n m : ℕ) (prev : α) (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
      Elem.Lo (T2Ring.ringLoopD x1 x2 l1 l2 om start step cap n m prev acc)
        (x + area (annulus v (vl prev) (vl cap) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) := by
  intro n
  induction n with
  | zero =>
    intro m prev acc x hx
    exact hx.mono (le_add_of_nonneg_right (WP_N6.area_nonneg _))
  | succ n ih =>
    intro m prev acc x hx
    simp only [T2Ring.ringLoopD]
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      have hpn := (Elem.leC_spec hc.1).2.2
      have hnc := (Elem.leC_spec hc.2).2.2
      rw [WP_N6.area_annulus_split v (b := vl (FreeArea.nextEdge start step cap n m))
        hpn hnc (WP_N6.measurableSet_disks _ _ _ _), ← add_assoc]
      refine ih (m + 1) _ _ _ (WP_N6.addPos_lo hx (fun h => ?_) (WP_N6.area_nonneg _))
      exact (stripRingLoD_sound hl1 hl2 hom hb1 hb2 hpn h).2
    · exact (ih (m + 1) prev acc x hx)

/-- **Lemma 8.10 (free area)** for `freeLoD`: a lower bound of the area of `B(v, cap)` outside
`B(v', x₁) ∪ B(v'', x₂)`. -/
theorem freeLoD_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Elem.Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) (cap : α) (n : ℕ) :
    Elem.Lo (T2Ring.freeLoD x1 x2 l1 l2 om cap n)
      (area (cdisk v (vl cap) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) := by
  unfold T2Ring.freeLoD T2Ring.ringsLoD
  dsimp only
  have hsub : ∀ lo : α, area (annulus v (vl lo) (vl cap) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))
      ≤ area (cdisk v (vl cap) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2))) := by
    intro lo
    refine WP_N3a.area_mono_of_subset_cdisk (p := v) (r := vl cap) ?_ sdiff_subset
    refine sdiff_subset_sdiff_left fun q hq => ?_
    exact hq.2
  split_ifs
  · exact Elem.lo_zLo (WP_N6.area_nonneg _)
  · refine (ringLoopD_sound hl1 hl2 hom hb1 hb2 _ _ cap n 0 _ Elem.zLo 0
      (Elem.lo_zLo le_rfl)).mono ?_
    rw [zero_add]
    exact hsub _

/-- **The free area of an open vertex** (Proposition 8.12 (v), Lemma 8.10) for `freeKD`: WP-N6's
`freeK_sound'`. -/
theorem freeKD_sound' {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (xe xf mlo : α) (n : ℕ) (hxe : side z (nearV k) k ≤ vl xe)
    (hxf : side z (farV k) k ≤ vl xf) {ρ : ℝ} (hmlo : vl mlo ≤ ρ) :
    Elem.Lo (T2Ring.freeKD cd.geo k xe xf mlo n) (Lam3 z k ρ (vl xe) (vl xf)) := by
  have hl1 : Encl (T.sideP cd.geo k) (euclidDist (triV z (k + 1)) (triV z k)) :=
    (WP_N5.sideP_encl hg k).congr (WP_N6.dist_triV z k (k + 1)).symm
  have hl2 : Encl (T.sideQ cd.geo k) (euclidDist (triV z (k + 2)) (triV z k)) :=
    (WP_N5.sideQ_encl hg k).congr (WP_N6.dist_triV z k (k + 2)).symm
  have hom : Elem.Hi (T.omegaAt cd.geo k)
      (vAngle (triV z k) (triV z (k + 1)) (triV z (k + 2))) :=
    WP_N5.omegaAt_hi hg k
  have hsub : ∀ (A B : Set Pt), A ∪ B = cdisk (triV z (nearV k)) (vl xe) ∪
      cdisk (triV z (farV k)) (vl xf) →
      area (cdisk (triV z k) (vl mlo) \ (A ∪ B)) ≤ Lam3 z k ρ (vl xe) (vl xf) := by
    intro A B hAB
    rw [hAB]
    refine WP_N3a.area_mono_of_subset_cdisk (p := triV z k) (r := ρ) ?_ sdiff_subset
    exact sdiff_subset_sdiff_left fun q hq => WP_N6.mem_cdisk_mono hq hmlo
  unfold T2Ring.freeKD
  rcases k with ⟨_ | _ | _ | n', hk⟩
  · refine (freeLoD_sound hl1 hl2 hom hxf hxe mlo n).mono (hsub _ _ ?_)
    exact union_comm _ _
  · exact (freeLoD_sound hl1 hl2 hom hxe hxf mlo n).mono (hsub _ _ rfl)
  · exact (freeLoD_sound hl1 hl2 hom hxe hxf mlo n).mono (hsub _ _ rfl)
  · omega

/-- The angle at the near vertex `v_e` between the directions of `v_f` and `v_k` is the interior
angle of the triangle at `v_e`. -/
theorem vAngle_near (z : Pt) (k : Fin 3) :
    vAngle (triV z (nearV k)) (triV z (farV k)) (triV z k) = triAngle z (nearV k) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp only [vAngle, triAngle]
    exact InnerProductGeometry.angle_comm _ _
  · rfl
  · rfl
  · omega

/-- **The ring bound of a strip** (Proposition 8.12 (vi), Lemma 6.6 at `v_e`) for `ringKD` with
the shared half-angle `psiFD`: WP-N6's `ringK_sound`. -/
theorem ringKD_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (s sp b mk : α) (hb : side z (nearV k) (farV k) ≤ vl b) (hmk : longSide z k ≤ vl mk)
    (hss : vl s ≤ vl sp)
    (h : (T2Ring.ringKD cd.geo k s sp mk (T2Ring.psiFD cd.geo k s b)).2 = true) :
    0 ≤ vl (T2Ring.ringKD cd.geo k s sp mk (T2Ring.psiFD cd.geo k s b)).1 ∧
      vl (T2Ring.ringKD cd.geo k s sp mk (T2Ring.psiFD cd.geo k s b)).1 ≤
        area (annulus (triV z (nearV k)) (vl s) (vl sp) \
          (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) (longSide z k))) := by
  have hEF : Encl (T.sideOpp cd.geo k) (euclidDist (triV z (farV k)) (triV z (nearV k))) :=
    (WP_N5.sideOpp_encl hg k).congr (by rw [WP_N6.dist_triV, WP_N6.side_ef])
  have hEK : Encl (T2.sideEK cd.geo k) (euclidDist (triV z k) (triV z (nearV k))) :=
    (WP_N6.sideEK_encl hg k).congr (by rw [WP_N6.dist_triV])
  obtain ⟨hpf, hpf'⟩ := psiHiD_sound s b hEF
  obtain ⟨hpk, hpk'⟩ := psiHiD_sound s mk hEK
  have hom : Elem.Hi (T.omegaAt cd.geo (T2.nearI k))
      (vAngle (triV z (nearV k)) (triV z (farV k)) (triV z k)) := by
    rw [vAngle_near, ← WP_N6.nearI_eq]
    exact WP_N5.omegaAt_hi hg (T2.nearI k)
  have hth := thetaLoD_sound hpf hpk hom
  have hth2 : (T2Ring.thetaLoD (T2Ring.psiFD cd.geo k s b) (T2Ring.psiHiD s mk (T2.sideEK cd.geo k))
      (T.omegaAt cd.geo (T2.nearI k))).2 = true := by
    simp only [T2Ring.ringKD, T2Ring.ringLoD, Bool.and_eq_true] at h
    exact h.1.1.1
  have hflags := hth2
  simp only [T2Ring.thetaLoD, Elem.withFlag, Bool.and_eq_true] at hflags
  obtain ⟨hs, hl', -⟩ := hpf' hflags.1.1.1
  obtain ⟨-, hl'', -⟩ := hpk' hflags.1.1.2
  obtain ⟨h0, h1⟩ := ringLoD_sound s sp hth hss h
  refine ⟨h0, h1.trans ?_⟩
  have hbf : euclidDist (triV z (farV k)) (triV z (nearV k)) ≤ vl b := by
    rw [WP_N6.dist_triV]
    exact hb
  have hbk : euclidDist (triV z k) (triV z (nearV k)) ≤ vl mk := by
    rw [WP_N6.dist_triV]
    exact (WP_N6.side_ek_le_long_k z k).trans hmk
  have hR := WP_N3b.ring_area_ge hs hss hl' hl'' hbf hbk
  have hmono : area (annulus (triV z (nearV k)) (vl s) (vl sp) \
      (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) (vl mk))) ≤
      area (annulus (triV z (nearV k)) (vl s) (vl sp) \
        (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) (longSide z k))) := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top _ _ _)
      (measure_mono sdiff_subset)) (measure_mono (sdiff_subset_sdiff_right ?_))
    rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr (WP_N6.mem_cdisk_mono hq hmk)
  rcases le_total 0 (2 * Real.pi - arcOmega (ringPsi (vl s) (euclidDist (triV z (farV k))
      (triV z (nearV k))) (vl b)) (ringPsi (vl s) (euclidDist (triV z k) (triV z (nearV k)))
      (vl mk)) (vAngle (triV z (nearV k)) (triV z (farV k)) (triV z k))) with hp | hp
  · rw [max_eq_right hp]
    exact hR.trans hmono
  · rw [max_eq_left hp, mul_zero]
    exact WP_N6.area_nonneg _

end WP_N12a

end TSPConstant
