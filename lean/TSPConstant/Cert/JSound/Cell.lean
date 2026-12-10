/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.J
import TSPConstant.Geom.Lens
import TSPConstant.Cert.JSound.Poisson

/-!
# Soundness of the cell code of the J check

Helper module of WP-N4 (BLUEPRINT.md Section 4.2, `Cert/JSound`): the soundness of the cell
functions of `TSPCheck/Lower/J.lean` for every model `DirArithModel`, in the language of WP-N2a's
one-sided bounds (`Elem.Lo`, `Elem.Hi`).

* `polyHi_sound`: `J.polyHi` bounds the polynomial factor `polyR` from above;
* `gHi_sound`: from lower bounds of the three nonnegative areas and limits `n₁ ≤ n̄₁`,
  `n₂ ≤ n̄₂`, `J.gHi` bounds the sum (5.1) from above (Proposition 5.3, paper:695-701: the sum
  decreases in the areas and increases in the limits, `Gfun_le`);
* `cellHi_sound`: for `ρ` in a row `[x, y]` and `s = a(ρ) σ` with `σ` in the column
  `[j/K, (j + 1)/K]`, `J.cellHi` bounds `G(s, a(ρ) - s; ρ)` from above. The corner radii bound
  `s` and `t = a(ρ) - s` (paper:677-680), WP-N3a's `lensLo_sound` and `diffLo_sound` bound the
  areas (paper:681-683, with the monotonicity of paper:699-700), and `lim_le` the limits
  (paper:1052-1054).
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N4

open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- `1` rounded up. -/
theorem hi_one : Elem.Hi (Elem.cUp 1 0 : α × Bool) 1 :=
  (Elem.hi_cUp 1 0).mono (by norm_num)

/-- `1/2` rounded up. -/
theorem hi_half : Elem.Hi (Elem.cUp 1 1 : α × Bool) (1 / 2) :=
  (Elem.hi_cUp 1 1).mono (by norm_num)

/-- A bound is an upper bound of its own value. -/
theorem hi_self_of_hi {p : α × Bool} {x : ℝ} (h : Elem.Hi p x) : Elem.Hi p (vl p.1) :=
  fun hp => ⟨(h hp).1, le_rfl⟩

/-- A bound is a lower bound of its own value. -/
theorem lo_self_of_lo {p : α × Bool} {x : ℝ} (h : Elem.Lo p x) : Elem.Lo p (vl p.1) :=
  fun hp => ⟨(h hp).1, le_rfl⟩

/-- A lower bound is an upper bound of its own value. -/
theorem hi_self_of_lo {p : α × Bool} {x : ℝ} (h : Elem.Lo p x) : Elem.Hi p (vl p.1) :=
  fun hp => ⟨(h hp).1, le_rfl⟩

/-- **Soundness of `polyHi`**: an upper bound of the polynomial factor `polyR` at upper bounds
of nonnegative areas. -/
theorem polyHi_sound {z x y : α × Bool} {Z X Y : ℝ} (hz : Elem.Hi z Z) (hx : Elem.Hi x X)
    (hy : Elem.Hi y Y) (hZ : 0 ≤ Z) (hX : 0 ≤ X) (hY : 0 ≤ Y) (o1 o2 : Bool) :
    Elem.Hi (J.polyHi z x y o1 o2) (polyR Z X Y o1 o2) := by
  have x1 := Elem.hi_add hi_one hx
  have y1 := Elem.hi_add hi_one hy
  have px1 : 0 ≤ 1 + X := by positivity
  have py1 : 0 ≤ 1 + Y := by positivity
  have x2 := Elem.hi_add x1 (Elem.hi_mul (Elem.hi_mul hx hx hX hX) hi_half (by positivity)
    (by norm_num))
  have y2 := Elem.hi_add y1 (Elem.hi_mul (Elem.hi_mul hy hy hY hY) hi_half (by positivity)
    (by norm_num))
  have px2 : 0 ≤ 1 + X + X * X * (1 / 2) := by positivity
  have py2 : 0 ≤ 1 + Y + Y * Y * (1 / 2) := by positivity
  cases o1 <;> cases o2 <;> simp only [J.polyHi, polyR, Bool.false_eq_true, ↓reduceIte]
  · exact Elem.hi_add (Elem.hi_add (Elem.hi_mul x2 y2 px2 py2)
      (Elem.hi_mul hz (Elem.hi_mul x1 y1 px1 py1) hZ (by positivity)))
      (Elem.hi_mul (Elem.hi_mul hz hz hZ hZ) hi_half (by positivity) (by norm_num))
  · exact Elem.hi_add (Elem.hi_mul x2 y1 px2 py1) (Elem.hi_mul hz x1 hZ px1)
  · exact Elem.hi_add (Elem.hi_mul x1 y2 px1 py2) (Elem.hi_mul hz y1 hZ py1)
  · exact Elem.hi_add (Elem.hi_mul x1 y1 px1 py1) hz

/-- **Soundness of `gHi`**: from lower bounds of the three nonnegative areas and limits
`n₁ ≤ n̄₁`, `n₂ ≤ n̄₂` with `n̄ = 1` when the flag is set and `2` otherwise, `gHi` is an upper
bound of the sum (5.1). -/
theorem gHi_sound {z x y : α × Bool} {Z X Y : ℝ} {n1 n2 : ℤ} (hz : Elem.Lo z Z)
    (hx : Elem.Lo x X) (hy : Elem.Lo y Y) (hZ : 0 ≤ Z) (hX : 0 ≤ X) (hY : 0 ≤ Y) (o1 o2 : Bool)
    (hn1 : n1 ≤ if o1 then 1 else 2) (hn2 : n2 ≤ if o2 then 1 else 2) :
    Elem.Hi (J.gHi z x y o1 o2) (Gfun Z X Y n1 n2) := by
  have hn1' : n1 ≤ 2 := hn1.trans (by split_ifs <;> norm_num)
  have hn2' : n2 ≤ 2 := hn2.trans (by split_ifs <;> norm_num)
  unfold J.gHi
  refine Elem.hi_min ?_ (hi_one.mono (Gfun_le_one hZ hX hY hn1' hn2'))
  intro hok
  simp only [TSPCheck.Elem.withFlag, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨fz, fx⟩, fy⟩, nz⟩, nx⟩, ny⟩, hv⟩ := hok
  have nz' := (Elem.nonneg_spec nz).2
  have nx' := (Elem.nonneg_spec nx).2
  have ny' := (Elem.nonneg_spec ny).2
  have lz := (hz fz).2
  have lx := (hx fx).2
  have ly := (hy fy).2
  have hS := Elem.lo_add (Elem.lo_add (lo_self_of_lo hx) (lo_self_of_lo hy)) (lo_self_of_lo hz)
  have he := Elem.expNegScHi_sound hS (by positivity)
  have hp := polyHi_sound (hi_self_of_lo hz) (hi_self_of_lo hx) (hi_self_of_lo hy) nz' nx' ny'
    o1 o2
  have hm := Elem.hi_mul he hp (by positivity) (polyR_nonneg nz' nx' ny' o1 o2)
  have hd := Elem.hi_div hm
    (Elem.lo_cDn (α := α) ((2 ^ (TSPCheck.Elem.expNegScHi
      (TSPCheck.Elem.addLo (TSPCheck.Elem.addLo x y) z)).2 : ℕ) : ℤ) 0)
    (mul_nonneg (by positivity) (polyR_nonneg nz' nx' ny' o1 o2))
  refine (hd.mono ?_) hv
  have e2 : ∀ (k : ℕ) (u v : ℝ), 2 ^ k * u * v / ((((2 ^ k : ℕ) : ℤ) : ℝ) / 2 ^ 0) = u * v := by
    intro k u v
    push_cast
    field_simp
  rw [e2, ← Gfun_eq_polyR]
  exact Gfun_le nz' lz nx' lx ny' ly hn1 hn2 (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)

/-- The fraction `n / K` rounded down. -/
theorem lo_frac (n : ℕ) {K : ℕ} (hK : 0 < K) :
    Elem.Lo (Elem.divNatLo (Elem.cDn ((n : ℕ) : ℤ) 0) K : α × Bool) ((n : ℝ) / K) := by
  have h := Elem.lo_divNat (Elem.lo_cDn (α := α) ((n : ℕ) : ℤ) 0) (by positivity) hK
  simpa using h

/-- The fraction `n / K` rounded up. -/
theorem hi_frac (n K : ℕ) :
    Elem.Hi (Elem.divNatHi (Elem.cUp ((n : ℕ) : ℤ) 0) K : α × Bool) ((n : ℝ) / K) := by
  have h := Elem.hi_divNat (Elem.hi_cUp (α := α) ((n : ℕ) : ℤ) 0) (by positivity) K
  simpa using h

/-- The limit of a cell: the flag `n̄ = 1` is set only when `ρ⁺ ≤ s⁻` is confirmed, and then
`ρ ≤ s`, so the limit `2 - [ρ ≤ s]` of `GJ` is at most `n̄`. -/
theorem lim_le (p q : α × Bool) {ρ s : ℝ} (hq : Elem.Hi q ρ) (hp : Elem.Lo p s) :
    (if ρ ≤ s then (1 : ℤ) else 2) ≤ if (p.2 && q.2 && Elem.leC q.1 p.1) then 1 else 2 := by
  cases h : (p.2 && q.2 && Elem.leC q.1 p.1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e1 := (hp h1).2
    have e2 := (hq h2).2
    have e3 := (Elem.leC_spec h3).2.2
    simp [show ρ ≤ s by linarith]

/-- **Soundness of `cellHi`** (Proposition 5.3, paper:686-701): for `ρ` in the row
`[x, y]` and `s = a(ρ) σ` with `σ` in the column `[jj/K, (jj + 1)/K]`, the bound of the cell is
at least `G(s, a(ρ) - s; ρ)`. The hypotheses are the bounds `r0 ≤ x`, `r1 ≥ y`,
`a0 ≤ a(x)`, `a1 ≥ a(y)` of the row. -/
theorem cellHi_sound {a0 a1 r0 r1 : α × Bool} {κ c x y : ℝ} (hκ : 0 < κ) (hc : c < 0)
    (hx : 0 ≤ x) (hr0 : Elem.Lo r0 x) (hr1 : Elem.Hi r1 y)
    (ha0 : Elem.Lo a0 (aJ κ c x)) (ha1 : Elem.Hi a1 (aJ κ c y))
    {K jj : ℕ} (hjj : jj < K) {ρ s : ℝ} (hρ : ρ ∈ Icc x y)
    (hs : s ∈ Icc (aJ κ c ρ * jj / K) (aJ κ c ρ * (jj + 1) / K)) :
    Elem.Hi (J.cellHi a0 a1 r0 r1 K jj) (GJ s (aJ κ c ρ - s) ρ) := by
  have hK : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hρ0 : 0 ≤ ρ := hx.trans hρ.1
  have ha : 0 ≤ aJ κ c ρ := (WP_T2.aJ_pos hκ hc hρ0).le
  have hax : aJ κ c x ≤ aJ κ c ρ := by
    unfold aJ
    exact div_le_div_of_nonneg_right (by linarith [hρ.1]) hκ.le
  have hay : aJ κ c ρ ≤ aJ κ c y := by
    unfold aJ
    exact div_le_div_of_nonneg_right (by linarith [hρ.2]) hκ.le
  have la0 := ha0.mono hax
  have ua1 := ha1.mono hay
  have hjK : (jj : ℝ) + 1 ≤ K := by exact_mod_cast hjj
  have hc1 : ((K - jj - 1 : ℕ) : ℝ) = K - jj - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  have hc2 : ((K - jj : ℕ) : ℝ) = K - jj := by
    rw [Nat.cast_sub (by omega)]
  have e1 : aJ κ c ρ * ((jj : ℝ) / K) = aJ κ c ρ * jj / K := by ring
  have e2 : aJ κ c ρ * (((jj + 1 : ℕ) : ℝ) / K) = aJ κ c ρ * (jj + 1) / K := by
    push_cast
    ring
  have hs1 := hs.1
  have hs2 := hs.2
  have hs0 : 0 ≤ s := le_trans (by positivity) hs1
  have hsa : s ≤ aJ κ c ρ := by
    refine hs2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right ha ((div_le_one hKr).mpr hjK)
  have ht0 : 0 ≤ aJ κ c ρ - s := by linarith
  have lsl := (Elem.lo_mul la0 (lo_frac (α := α) jj hK) ha (by positivity)).mono
    (show aJ κ c ρ * ((jj : ℝ) / K) ≤ s by rw [e1]; exact hs1)
  have hsh := (Elem.hi_mul ua1 (hi_frac (α := α) (jj + 1) K) ha (by positivity)).mono
    (show s ≤ aJ κ c ρ * (((jj + 1 : ℕ) : ℝ) / K) by rw [e2]; exact hs2)
  have ltl := (Elem.lo_mul la0 (lo_frac (α := α) (K - jj - 1) hK) ha (by positivity)).mono
    (show aJ κ c ρ * (((K - jj - 1 : ℕ) : ℝ) / K) ≤ aJ κ c ρ - s by
      rw [hc1]
      have : aJ κ c ρ * ((K - jj - 1) / K) = aJ κ c ρ - aJ κ c ρ * (jj + 1) / K := by
        field_simp
        ring
      rw [this]
      linarith)
  have hth := (Elem.hi_mul ua1 (hi_frac (α := α) (K - jj) K) ha (by positivity)).mono
    (show aJ κ c ρ - s ≤ aJ κ c ρ * (((K - jj : ℕ) : ℝ) / K) by
      rw [hc2]
      have : aJ κ c ρ * ((K - jj) / K) = aJ κ c ρ - aJ κ c ρ * jj / K := by
        field_simp
      rw [this]
      linarith)
  have hr1' := hr1.mono hρ.2
  have hr0' := hr0.mono hρ.1
  have hz := Lens.lensLo_sound lsl ltl hr1' hρ0
  have hxA := Lens.diffLo_sound lsl hth hr0' hs0
  have hyA := Lens.diffLo_sound ltl hsh hr0' ht0
  rw [lens_comm (aJ κ c ρ - s) s ρ] at hyA
  rw [GJ_eq_Gfun]
  unfold J.cellHi
  exact gHi_sound hz hxA hyA (lens_nonneg _ _ _)
    (sub_nonneg.mpr (lens_le_pi_mul_sq_left hs0 _ _))
    (sub_nonneg.mpr ((lens_comm _ _ _).trans_le (lens_le_pi_mul_sq_left ht0 _ _))) _ _
    (lim_le _ _ hr1' lsl) (lim_le _ _ hr1' ltl)

end WP_N4

end TSPConstant
