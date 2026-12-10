/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Exp
import TSPCheck.Elem.Trig

/-!
# Soundness of π, arctangent, arccosine and arcsine

Helper module of WP-N2a (BLUEPRINT.md Section 5.6) for the code of `TSPCheck/Elem/Trig.lean`
(Appendix A of the paper, paragraph "Arctangent and arccosine", paper:4201-4210, and paragraph
"Angle bounds", paper:4241). The real side: Mathlib's bounds of π (`Real.pi_gt_d20`,
`Real.pi_lt_d20`); the alternating bounds of the arctangent series (`arctan_alt_bounds`, from
`Real.hasSum_arctan` and `Antitone.alternating_series_le_tendsto`); the Horner form of the partial
sums (`mul_hornA_eq`); the reduction `arctan z = 2 arctan (z / (1 + √(1 + z²)))`
(`arctan_eq_two_mul_arctan_red`, from `Real.two_mul_arctan`); the half-angle form
`arccos x = 2 arctan √((1 - x)/(1 + x))` for `-1 < x ≤ 1` (`arccos_eq_two_mul_arctan`); and
`arcsin x ≤ 1.05 x` for `0 ≤ x ≤ 1/2` (`arcsin_le_mul`, from `Real.sin_gt_sub_cube`).

Main results, for every model of a `DirArith` instance:
* `piLo_sound`, `piHi_sound`, `piHalfLo_sound`, `piHalfHi_sound`;
* `atanLo_sound : Lo z X → 0 ≤ X → Lo (atanLo z) (Real.arctan X)`,
  `atanHi_sound : Hi z X → Hi (atanHi z) (Real.arctan X)`;
* `acosLo_sound : Hi x X → Lo (acosLo x) (Real.arccos X)`,
  `acosHi_sound : Lo x X → Hi (acosHi x) (Real.arccos X)`;
* `asinLo_sound : Lo x X → Lo (asinLo x) (Real.arcsin X)`,
  `asinHi_sound : Hi x X → Hi (asinHi x) (Real.arcsin X)`,
  `asinHiLin_sound : Hi x X → 0 ≤ X → Hi (asinHiLin x) (Real.arcsin X)`.
-/

namespace TSPConstant

namespace Elem

open TSPCheck TSPCheck.Elem

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Real lemmas -/

namespace WP_N2a

/-- The real Horner recursion of `atanHorner`: `hornA w j h` performs `h ↦ 1/(2i+1) - w h` for
`i = j - 1, …, 0`. -/
noncomputable def hornA (w : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | j + 1, h => hornA w j (1 / (2 * j + 1) - w * h)

theorem hornA_eq (w : ℝ) (j : ℕ) (h : ℝ) :
    hornA w j h = (∑ i ∈ Finset.range j, (-w) ^ i / (2 * i + 1)) + (-w) ^ j * h := by
  induction j generalizing h with
  | zero => simp [hornA]
  | succ j ih =>
    rw [hornA, ih, Finset.sum_range_succ]
    ring

theorem hornA_step_mem {w h : ℝ} (j : ℕ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h0 : 0 ≤ h)
    (h1 : h ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) :
    0 ≤ 1 / (2 * (j : ℝ) + 1) - w * h ∧ 1 / (2 * (j : ℝ) + 1) - w * h ≤ 1 / (2 * (j : ℝ) + 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hc : 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 * (j : ℝ) + 1) := by
    push_cast
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  have hwh : w * h ≤ h := by nlinarith
  constructor
  · linarith
  · nlinarith

theorem hornA_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∀ (j : ℕ) (h : ℝ), 0 ≤ h → h ≤ 1 / (2 * (j : ℝ) + 1) → 0 ≤ hornA w j h := by
  intro j
  induction j with
  | zero => intro h h0 _; simpa [hornA] using h0
  | succ j ih =>
    intro h h0 h1
    obtain ⟨m0, m1⟩ := hornA_step_mem j hw0 hw1 h0 h1
    exact ih _ m0 m1

/-- The partial sums of the arctangent series in Horner form. -/
theorem mul_hornA_eq (Q : ℝ) (K : ℕ) :
    Q * hornA (Q * Q) K 0 = ∑ i ∈ Finset.range K, (-1) ^ i * (Q ^ (2 * i + 1) / (2 * i + 1)) := by
  rw [hornA_eq, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow, pow_succ, pow_mul]
  ring

theorem arctan_alt_bounds {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), (-1) ^ i * (Q ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.arctan Q ∧
    Real.arctan Q ≤ ∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * (Q ^ (2 * i + 1) / (2 * i + 1)) := by
  have hs := Real.hasSum_arctan (x := Q) (by rw [Real.norm_eq_abs, abs_of_nonneg hQ0]; exact hQ1)
  have ht : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n,
      (-1) ^ i * (Q ^ (2 * i + 1) / (2 * i + 1))) Filter.atTop (nhds (Real.arctan Q)) := by
    have := hs.tendsto_sum_nat
    refine this.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hanti : Antitone fun i : ℕ => Q ^ (2 * i + 1) / (2 * i + 1) := by
    apply antitone_nat_of_succ_le
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hp : Q ^ (2 * (i + 1) + 1) ≤ Q ^ (2 * i + 1) :=
      pow_le_pow_of_le_one hQ0 hQ1.le (by omega)
    have hp0 : 0 ≤ Q ^ (2 * (i + 1) + 1) := pow_nonneg hQ0 _
    push_cast
    calc Q ^ (2 * (i + 1) + 1) / (2 * ((i : ℝ) + 1) + 1)
        ≤ Q ^ (2 * (i + 1) + 1) / (2 * (i : ℝ) + 1) :=
          div_le_div_of_nonneg_left hp0 (by linarith) (by linarith)
      _ ≤ Q ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := div_le_div_of_nonneg_right hp (by linarith)
  exact ⟨hanti.alternating_series_le_tendsto ht n, hanti.tendsto_le_alternating_series ht n⟩

/-- The reduction of the paper (paper:4207): `arctan z = 2 arctan (z / (1 + √(1 + z²)))`. -/
theorem arctan_eq_two_mul_arctan_red (Z : ℝ) :
    Real.arctan Z = 2 * Real.arctan (Z / (1 + Real.sqrt (1 + Z * Z))) := by
  set s := Real.sqrt (1 + Z * Z) with hs
  have hs2 : s ^ 2 = 1 + Z * Z := Real.sq_sqrt (add_nonneg zero_le_one (mul_self_nonneg Z))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have habs : |Z| < s := by
    rw [hs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hpos : 0 < 1 + s := by linarith
  have hlt : Z / (1 + s) < 1 := by
    rw [div_lt_one hpos]; linarith [le_abs_self Z]
  have hgt : -1 < Z / (1 + s) := by
    rw [lt_div_iff₀ hpos]; linarith [neg_abs_le Z]
  rw [Real.two_mul_arctan hgt hlt]
  congr 1
  have hden : 1 - (Z / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp
    nlinarith
  rw [hden]
  field_simp

/-- The half-angle form of the arccosine: `arccos P = 2 arctan √((1 - P)/(1 + P))` for
`-1 < P ≤ 1` (paper:4208). -/
theorem arccos_eq_two_mul_arctan {P : ℝ} (h1 : -1 < P) (h2 : P ≤ 1) :
    Real.arccos P = 2 * Real.arctan (Real.sqrt ((1 - P) / (1 + P))) := by
  set θ := Real.arccos P with hθ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg P
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr h1
  have hcos : Real.cos θ = P := Real.cos_arccos h1.le h2
  have hc : Real.cos (θ / 2) = Real.sqrt ((1 + P) / 2) := by
    rw [Real.cos_half (by linarith [Real.pi_pos]) hθπ.le, hcos]
  have hsn : Real.sin (θ / 2) = Real.sqrt ((1 - P) / 2) := by
    rw [Real.sin_half_eq_sqrt hθ0 (by linarith [Real.pi_pos]), hcos]
  have hcpos : 0 < Real.sqrt ((1 + P) / 2) := Real.sqrt_pos.mpr (by linarith)
  have htan : Real.tan (θ / 2) = Real.sqrt ((1 - P) / (1 + P)) := by
    rw [Real.tan_eq_sin_div_cos, hc, hsn, ← Real.sqrt_div' _ (by linarith)]
    congr 1
    field_simp
  have := Real.arctan_tan (x := θ / 2) (by linarith [Real.pi_pos]) (by linarith)
  rw [htan] at this
  rw [this]
  ring

/-- The bound `arcsin x ≤ 1.05 x` for `0 ≤ x ≤ 1/2` (paper:4241). -/
theorem arcsin_le_mul {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1 / 2) : Real.arcsin X ≤ 21 / 20 * X := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  have hy : 21 / 20 * X ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_gt_three]
  rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ hy]
  have hs := Real.sin_gt_sub_cube (x := 21 / 20 * X) (by positivity)
  have hx2 : X ^ 2 ≤ 1 / 4 := by nlinarith
  have he : (21 / 20 * X) ^ 3 / 6 = 9261 / 48000 * X * X ^ 2 := by ring
  have hb : 9261 / 48000 * X * X ^ 2 ≤ 9261 / 48000 * X * (1 / 4) :=
    mul_le_mul_of_nonneg_left hx2 (by positivity)
  linarith

theorem pi_bounds_dyadic :
    ((57952155664616982739 : Int) : ℝ) / 2 ^ 64 ≤ Real.pi ∧
      Real.pi ≤ ((57952155664616982740 : Int) : ℝ) / 2 ^ 64 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

end WP_N2a

open WP_N2a

/-! ## π -/

theorem piLo_sound : Lo (piLo : α × Bool) Real.pi :=
  (lo_cDn _ _).mono pi_bounds_dyadic.1

theorem piHi_sound : Hi (piHi : α × Bool) Real.pi :=
  (hi_cUp _ _).mono pi_bounds_dyadic.2

theorem piHalfLo_sound : Lo (piHalfLo : α × Bool) (Real.pi / 2) :=
  (lo_cDn _ _).mono (by
    have := pi_bounds_dyadic.1
    rw [pow_succ]
    linarith [div_mul_eq_div_div_swap (((57952155664616982739 : Int) : ℝ)) (2 ^ 64) 2,
      show ((57952155664616982739 : Int) : ℝ) / (2 ^ 64 * 2) =
        ((57952155664616982739 : Int) : ℝ) / 2 ^ 64 / 2 by ring])

theorem piHalfHi_sound : Hi (piHalfHi : α × Bool) (Real.pi / 2) :=
  (hi_cUp _ _).mono (by
    have := pi_bounds_dyadic.2
    rw [pow_succ]
    linarith [show ((57952155664616982740 : Int) : ℝ) / (2 ^ 64 * 2) =
        ((57952155664616982740 : Int) : ℝ) / 2 ^ 64 / 2 by ring])

/-! ## Arctangent -/

theorem atanHorner_sound {wl wh : α × Bool} {w : ℝ} (hwl : Lo wl w) (hwh : Hi wh w)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∀ (j : ℕ) (lower : Bool) (b : α × Bool) (h : ℝ), 0 ≤ h → h ≤ 1 / (2 * (j : ℝ) + 1) →
      Dir lower b h → Dir (dirAfter lower j) (atanHorner wl wh j lower b) (hornA w j h) := by
  intro j
  induction j with
  | zero => intro lower b h _ _ hb; simpa [atanHorner, hornA, dirAfter] using hb
  | succ j ih =>
    intro lower b h h0 h1 hb
    obtain ⟨m0, m1⟩ := hornA_step_mem j hw0 hw1 h0 h1
    rw [atanHorner, hornA, ← dirAfter_succ]
    apply ih _ _ _ m0 m1
    have hc : (((2 * j + 1 : ℕ) : ℝ)) = 2 * (j : ℝ) + 1 := by push_cast; ring
    cases lower with
    | true =>
      have hb' : Hi b h := by simpa [Dir] using hb
      have e0 := lo_divNat (lo_cDn (α := α) 1 0) (by norm_num) (Nat.succ_pos (2 * j))
      have e2 := lo_sub e0 (hi_mul hwh hb' hw0 h0)
      simp only [Dir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine e2.mono (le_of_eq ?_)
      rw [hc]
      norm_num
    | false =>
      have hb' : Lo b h := by simpa [Dir] using hb
      have e0 := hi_divNat (hi_cUp (α := α) 1 0) (by norm_num) (2 * j + 1)
      have e2 := hi_sub e0 (lo_mul hwl hb' hw0 h0)
      simp only [Dir, Bool.not_false, ↓reduceIte]
      refine e2.mono (le_of_eq ?_)
      rw [hc]
      norm_num

theorem atanSerLo_sound (q : α) (hq0 : 0 ≤ vl q) (hq1 : vl q ≤ 1 / 2) :
    Lo (atanSerLo q) (Real.arctan (vl q)) := by
  have hw0 : 0 ≤ vl q * vl q := mul_nonneg hq0 hq0
  have hw1 : vl q * vl q ≤ 1 := by nlinarith
  have hH := atanHorner_sound (lo_mul (lo_chk q) (lo_chk q) hq0 hq0)
    (hi_mul (hi_chk q) (hi_chk q) hq0 hq0) hw0 hw1 12 false zLo 0 le_rfl (by positivity)
    (by simpa [Dir] using lo_zLo (α := α) (le_refl (0 : ℝ)))
  have hH' : Lo (atanHorner (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 12 false zLo)
      (hornA (vl q * vl q) 12 0) := by simpa [Dir, dirAfter] using hH
  have hnn := hornA_nonneg hw0 hw1 12 0 le_rfl (by positivity)
  have h := lo_mul (lo_chk q) hH' hq0 hnn
  unfold atanSerLo
  refine h.mono ?_
  rw [mul_hornA_eq]
  exact (arctan_alt_bounds hq0 (by linarith) 6).1

theorem atanSerHi_sound (q : α) (hq0 : 0 ≤ vl q) (hq1 : vl q ≤ 1 / 2) :
    Hi (atanSerHi q) (Real.arctan (vl q)) := by
  have hw0 : 0 ≤ vl q * vl q := mul_nonneg hq0 hq0
  have hw1 : vl q * vl q ≤ 1 := by nlinarith
  have hH := atanHorner_sound (lo_mul (lo_chk q) (lo_chk q) hq0 hq0)
    (hi_mul (hi_chk q) (hi_chk q) hq0 hq0) hw0 hw1 13 false zLo 0 le_rfl (by positivity)
    (by simpa [Dir] using lo_zLo (α := α) (le_refl (0 : ℝ)))
  have hH' : Hi (atanHorner (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 13 false zLo)
      (hornA (vl q * vl q) 13 0) := by simpa [Dir, dirAfter] using hH
  have hnn := hornA_nonneg hw0 hw1 13 0 le_rfl (by positivity)
  have h := hi_mul (hi_chk q) hH' hq0 hnn
  unfold atanSerHi
  refine h.mono ?_
  rw [mul_hornA_eq]
  exact (arctan_alt_bounds hq0 (by linarith) 6).2

theorem atanRedLo_sound (T : ℝ) :
    ∀ (f : ℕ) (z : α × Bool) (k : ℕ),
      (z.2 = true → fin z.1 = true ∧ 2 ^ k * Real.arctan (vl z.1) ≤ T) →
      ((atanRedLo f z k).1.2 = true → fin (atanRedLo f z k).1.1 = true ∧
        2 ^ (atanRedLo f z k).2 * Real.arctan (vl (atanRedLo f z k).1.1) ≤ T) := by
  intro f
  induction f with
  | zero => intro z k hz; simpa [atanRedLo] using hz
  | succ f ih =>
    intro z k hz
    unfold atanRedLo
    split_ifs with hc
    · apply ih
      intro hflag
      simp only [withFlag, Bool.and_eq_true] at hflag
      obtain ⟨hz2, hd⟩ := hflag
      obtain ⟨hf1, hf2, hle⟩ := leC_spec hc
      have h8 := DirArithModel.le_ofDyadicUp (α := α) 1 3 hf1
      have hZ0 : 0 ≤ vl z.1 := by norm_num at h8; linarith
      have hD : Hi (addHi (cUp 1 0) (sqrtHi (addHi (cUp 1 0) (mulHi (chk z.1) (chk z.1)))))
          (1 + Real.sqrt (1 + vl z.1 * vl z.1)) := by
        have e1 := hi_mul (hi_chk z.1) (hi_chk z.1) hZ0 hZ0
        have e2 := hi_add (hi_cUp (α := α) 1 0) e1
        have e3 := hi_sqrt e2 (by norm_num; positivity)
        have e4 := hi_add (hi_cUp (α := α) 1 0) e3
        refine e4.mono (le_of_eq ?_)
        norm_num
      have hq := lo_div (lo_chk z.1) hD hZ0 (by positivity)
      obtain ⟨hqf, hqv⟩ := hq hd
      refine ⟨hqf, ?_⟩
      have hT := (hz hz2).2
      rw [arctan_eq_two_mul_arctan_red (vl z.1)] at hT
      have hm := Real.arctan_strictMono.monotone hqv
      calc (2 : ℝ) ^ (k + 1) * Real.arctan (vl (divLo (chk z.1) _).1)
          ≤ 2 ^ (k + 1) * Real.arctan (vl z.1 / (1 + Real.sqrt (1 + vl z.1 * vl z.1))) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 2 ^ k * (2 * Real.arctan (vl z.1 / (1 + Real.sqrt (1 + vl z.1 * vl z.1)))) := by ring
        _ ≤ T := hT
    · exact hz

theorem atanRedHi_sound (T : ℝ) :
    ∀ (f : ℕ) (z : α × Bool) (k : ℕ),
      (z.2 = true → fin z.1 = true ∧ T ≤ 2 ^ k * Real.arctan (vl z.1)) →
      ((atanRedHi f z k).1.2 = true → fin (atanRedHi f z k).1.1 = true ∧
        T ≤ 2 ^ (atanRedHi f z k).2 * Real.arctan (vl (atanRedHi f z k).1.1)) := by
  intro f
  induction f with
  | zero => intro z k hz; simpa [atanRedHi] using hz
  | succ f ih =>
    intro z k hz
    unfold atanRedHi
    split_ifs with hc
    · apply ih
      intro hflag
      simp only [withFlag, Bool.and_eq_true] at hflag
      obtain ⟨hz2, hd⟩ := hflag
      obtain ⟨hf1, hf2, hle⟩ := leC_spec hc
      have h8 := DirArithModel.le_ofDyadicUp (α := α) 1 3 hf1
      have hZ0 : 0 ≤ vl z.1 := by norm_num at h8; linarith
      have hD : Lo (addLo (cDn 1 0) (sqrtLo (addLo (cDn 1 0) (mulLo (chk z.1) (chk z.1)))))
          (1 + Real.sqrt (1 + vl z.1 * vl z.1)) := by
        have e1 := lo_mul (lo_chk z.1) (lo_chk z.1) hZ0 hZ0
        have e2 := lo_add (lo_cDn (α := α) 1 0) e1
        have e3 := lo_sqrt e2
        have e4 := lo_add (lo_cDn (α := α) 1 0) e3
        refine e4.mono (le_of_eq ?_)
        norm_num
      have hq := hi_div (hi_chk z.1) hD hZ0
      obtain ⟨hqf, hqv⟩ := hq hd
      refine ⟨hqf, ?_⟩
      have hT := (hz hz2).2
      rw [arctan_eq_two_mul_arctan_red (vl z.1)] at hT
      have hm := Real.arctan_strictMono.monotone hqv
      calc T ≤ 2 ^ k * (2 * Real.arctan (vl z.1 / (1 + Real.sqrt (1 + vl z.1 * vl z.1)))) := hT
        _ = 2 ^ (k + 1) * Real.arctan (vl z.1 / (1 + Real.sqrt (1 + vl z.1 * vl z.1))) := by ring
        _ ≤ 2 ^ (k + 1) * Real.arctan (vl (divHi (chk z.1) _).1) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
    · exact hz

/-- **Lower bound of `arctan X`** (paper:4202-4207): `Lo z X → 0 ≤ X → Lo (atanLo z) (arctan X)`. -/
theorem atanLo_sound {z : α × Bool} {X : ℝ} (hz : Lo z X) (hX : 0 ≤ X) :
    Lo (atanLo z) (Real.arctan X) := by
  unfold atanLo
  dsimp only
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true] at h2
    obtain ⟨h2a, h2b⟩ := h2
    have hq0 := (nonneg_spec h2a).2
    obtain ⟨_, _, hq1⟩ := leC_spec h2b
    have h12 := DirArithModel.ofDyadicDn_le (α := α) 1 1 (leC_spec h2b).2.1
    have hq1' : vl (atanRedLo 64 (chk z.1) 0).1.1 ≤ 1 / 2 := by norm_num at h12; linarith
    have hS := lo_dbl (atanRedLo 64 (chk z.1) 0).2 (atanSerLo_sound _ hq0 hq1')
    have hR := atanRedLo_sound (α := α) (Real.arctan (vl z.1)) 64 (chk z.1) 0
      (fun h => ⟨h, by simp [chk]⟩)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hz2, hr2⟩, hs⟩ := hflag
    obtain ⟨hsf, hsv⟩ := hS hs
    refine ⟨hsf, hsv.trans ((hR hr2).2.trans ?_)⟩
    exact Real.arctan_strictMono.monotone (hz hz2).2
  · exact lo_zLo (Real.arctan_nonneg.mpr hX)
  · exact lo_zLo (Real.arctan_nonneg.mpr hX)

/-- **Upper bound of `arctan X`** (paper:4202-4207): `Hi z X → Hi (atanHi z) (arctan X)`. -/
theorem atanHi_sound {z : α × Bool} {X : ℝ} (hz : Hi z X) : Hi (atanHi z) (Real.arctan X) := by
  have hpi : Hi (piHalfHi : α × Bool) (Real.arctan X) :=
    piHalfHi_sound.mono (Real.arctan_lt_pi_div_two X).le
  unfold atanHi
  dsimp only
  split_ifs with h1 h2
  · apply hi_min _ hpi
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h2a, h2b⟩ := h2
    have hq0 := (nonneg_spec h2a).2
    obtain ⟨_, _, hq1⟩ := leC_spec h2b
    have h12 := DirArithModel.ofDyadicDn_le (α := α) 1 1 (leC_spec h2b).2.1
    have hq1' : vl (atanRedHi 64 (chk z.1) 0).1.1 ≤ 1 / 2 := by norm_num at h12; linarith
    have hS := hi_dbl (atanRedHi 64 (chk z.1) 0).2 (atanSerHi_sound _ hq0 hq1')
    have hR := atanRedHi_sound (α := α) (Real.arctan (vl z.1)) 64 (chk z.1) 0
      (fun h => ⟨h, by simp [chk]⟩)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hz2, hr2⟩, hs⟩ := hflag
    obtain ⟨hsf, hsv⟩ := hS hs
    refine ⟨hsf, le_trans ?_ ((hR hr2).2.trans hsv)⟩
    exact Real.arctan_strictMono.monotone (hz hz2).2
  · exact hpi
  · exact hpi

/-! ## Arccosine and arcsine -/

theorem acosArgOk_spec {p : α} (h : acosArgOk p = true) : -1 < vl p ∧ vl p ≤ 1 := by
  simp only [acosArgOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨f1, f2, v1⟩ := leC_spec h1
  obtain ⟨f3, f4, v2⟩ := leC_spec h2
  have c1 := DirArithModel.ofDyadicDn_le (α := α) 1 0 f2
  have c2 := DirArithModel.le_ofDyadicUp (α := α) (-18446744073709551615) 64 f3
  constructor
  · have : (-1 : ℝ) < ((-18446744073709551615 : Int) : ℝ) / 2 ^ 64 := by norm_num
    linarith
  · norm_num at c1; linarith

/-- **Lower bound of `arccos X`** (paper:4208-4209): `Hi x X → Lo (acosLo x) (arccos X)`. -/
theorem acosLo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) : Lo (acosLo x) (Real.arccos X) := by
  unfold acosLo
  dsimp only
  split_ifs with h1 h2
  · intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hp⟩ := hflag
    obtain ⟨_, f2, v⟩ := leC_spec h1
    have c := DirArithModel.ofDyadicDn_le (α := α) (-1) 0 f2
    have hX : X ≤ -1 := by have := (hx hx2).2; norm_num at c; linarith
    rw [Real.arccos_of_le_neg_one hX]
    exact piLo_sound hp
  · obtain ⟨hP1, hP2⟩ := acosArgOk_spec h2
    set P := vl x.1 with hP
    have hq := lo_div (lo_sub (lo_cDn (α := α) 1 0) (hi_chk x.1))
      (hi_add (hi_cUp (α := α) 1 0) (hi_chk x.1)) (by norm_num; linarith) (by norm_num; linarith)
    have ha := atanLo_sound (lo_sqrt hq) (Real.sqrt_nonneg _)
    have h2a := lo_add ha ha
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hs⟩ := hflag
    obtain ⟨hsf, hsv⟩ := h2a hs
    refine ⟨hsf, hsv.trans ?_⟩
    have hid := arccos_eq_two_mul_arctan hP1 hP2
    have hmono := Real.arccos_le_arccos (hx hx2).2
    norm_num at hid hmono ⊢
    linarith
  · exact lo_zLo (Real.arccos_nonneg X)

/-- **Upper bound of `arccos X`** (paper:4208-4209): `Lo x X → Hi (acosHi x) (arccos X)`. -/
theorem acosHi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) : Hi (acosHi x) (Real.arccos X) := by
  have hpi : Hi (piHi : α × Bool) (Real.arccos X) := piHi_sound.mono (Real.arccos_le_pi X)
  unfold acosHi
  dsimp only
  split_ifs with h1 h2
  · intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hp⟩ := hflag
    obtain ⟨f1, _, v⟩ := leC_spec h1
    have c := DirArithModel.le_ofDyadicUp (α := α) 1 0 f1
    have hX : 1 ≤ X := by have := (hx hx2).2; norm_num at c; linarith
    rw [Real.arccos_of_one_le hX]
    exact hi_zHi le_rfl hp
  · apply hi_min _ hpi
    obtain ⟨hP1, hP2⟩ := acosArgOk_spec h2
    set P := vl x.1 with hP
    have hq := hi_div (hi_sub (hi_cUp (α := α) 1 0) (lo_chk x.1))
      (lo_add (lo_cDn (α := α) 1 0) (lo_chk x.1)) (by norm_num; linarith)
    have ha := atanHi_sound (hi_sqrt hq (by norm_num; apply div_nonneg <;> linarith))
    have h2a := hi_add ha ha
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hs⟩ := hflag
    obtain ⟨hsf, hsv⟩ := h2a hs
    refine ⟨hsf, le_trans ?_ hsv⟩
    have hid := arccos_eq_two_mul_arctan hP1 hP2
    have hmono := Real.arccos_le_arccos (hx hx2).2
    norm_num at hid hmono ⊢
    linarith
  · exact hpi

/-- **Lower bound of `arcsin X`**: `Lo x X → Lo (asinLo x) (arcsin X)`. -/
theorem asinLo_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) : Lo (asinLo x) (Real.arcsin X) := by
  have h := lo_sub piHalfLo_sound (acosHi_sound hx)
  refine h.mono (le_of_eq ?_)
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- **Upper bound of `arcsin X`**: `Hi x X → Hi (asinHi x) (arcsin X)`. -/
theorem asinHi_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) : Hi (asinHi x) (Real.arcsin X) := by
  have h := hi_sub piHalfHi_sound (acosLo_sound hx)
  refine h.mono (le_of_eq ?_)
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- **Upper bound `1.05 X` of `arcsin X`** (paper:4241): `Hi x X → 0 ≤ X → Hi (asinHiLin x)
(arcsin X)`. For ratios above `1/2` the value `π/2` of `asinHiLin` bounds only `Real.arcsin X`,
which is `π/2` for every `X ≥ 1`; the angle margins of Proposition 6.7 use `π` there, as
paper:4241 does, so a margin taken from this theorem needs `X ≤ 1/2` (WP-N5). -/
theorem asinHiLin_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Hi (asinHiLin x) (Real.arcsin X) := by
  unfold asinHiLin
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    obtain ⟨_, f2, v⟩ := leC_spec h2
    have c := DirArithModel.ofDyadicDn_le (α := α) 1 1 f2
    have hm := hi_mul hx (hi_cUp (α := α) 19369081277395029197 64) hX (by positivity)
    intro hflag
    obtain ⟨hf, hv⟩ := hm hflag
    have hX2 : X ≤ 1 / 2 := by
      have := (hx (mulHi_flag hflag).1).2
      norm_num at c; linarith
    refine ⟨hf, le_trans ?_ hv⟩
    have h1 := arcsin_le_mul hX hX2
    have h2 : (21 / 20 : ℝ) ≤ ((19369081277395029197 : Int) : ℝ) / 2 ^ 64 := by norm_num
    nlinarith
  · exact piHalfHi_sound.mono (Real.arcsin_le_pi_div_two X)

end Elem

end TSPConstant
