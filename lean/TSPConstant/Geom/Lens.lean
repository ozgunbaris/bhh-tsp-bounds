/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound
import TSPConstant.Geom.Lens.Area
import TSPCheck.Geom.Lens

/-!
# Lens areas

Owned by WP-N3 (BLUEPRINT.md Sections 4.2 and 5.6), written by its first part WP-N3a: the
soundness of the enclosures of `TSPCheck/Geom/Lens.lean` for every model
`TSPConstant.DirArithModel` of a `TSPCheck.DirArith` instance. The real facts are in the helper
module `TSPConstant/Geom/Lens/Area.lean`, which this module imports: the arccos form (A.1) of the
lens area `lens s t ρ` from O'Keefe's `volume_disk_inter` (`lens_eq_lensArccos`,
`lens_eq_lensClamp`), the special cases of paper:4002, and the monotonicity in `s`, `t` and `ρ`
(`lens_le_lens`, `lens_sdiff_le`, `lens_union_le`; paper:699-700, :4010-4011).

Main results (namespace `TSPConstant.Lens`, for every model; `Lo`, `Hi` are WP-N2a's one-sided
bounds `TSPConstant.Elem.Lo`, `TSPConstant.Elem.Hi`, and `Encl` is WP-N1's enclosure):

* `lensIv_sound : Encl s S → Encl t T → Encl ρ R → Encl (lensIv s t ρ) (lens S T R)`, and
  `lensSide_sound k` for `lensSide k`, every `k : Side`;
* `lensLo_sound : Lo s S → Lo t T → Hi ρ R → 0 ≤ R → Lo (lensLo s t ρ) (lens S T R)`;
* `lensHi_sound : Hi s S → Hi t T → Lo ρ R → Hi (lensHi s t ρ) (lens S T R)`;
* `diffLo_sound : Lo s S → Hi t T → Lo ρ R → 0 ≤ S →
  Lo (diffLo s t ρ) (π S² - lens S T R)`;
* `diffHi_sound : Hi s S → Lo t T → Hi ρ R → 0 ≤ S → 0 ≤ R →
  Hi (diffHi s t ρ) (π S² - lens S T R)`;
* `unionLo_sound : Lo s S → Lo t T → Lo ρ R → 0 ≤ S → 0 ≤ T →
  Lo (unionLo s t ρ) (π S² + π T² - lens S T R)`;
* `unionHi_sound : Hi s S → Hi t T → Hi ρ R → 0 ≤ S → 0 ≤ T → 0 ≤ R →
  Hi (unionHi s t ρ) (π S² + π T² - lens S T R)`;
* the building blocks `piIv_sound`, `acosIv_sound`, `ptIv_sound`, `capIv_sound` and
  `formIv_sound` (the interval form of (A.1) encloses `lensClamp`).

The proofs use the fields of the model only through WP-N1's lemmas about `Encl` and WP-N2a's
soundness of the arccosine, so they hold for every model, the `Fix p` model of WP-N1 and a later
`Float` model alike.
-/

namespace TSPConstant

namespace WP_N3a

/-- `|max 0 x| ≤ |y|` for `x ≤ y`: a lower bound `x` of `y`, raised to `0`, is at most `|y|` in
absolute value. -/
theorem abs_max_zero_le {x y : ℝ} (h : x ≤ y) : |max 0 x| ≤ |y| := by
  rw [abs_of_nonneg (le_max_left _ _)]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact max_le hy h
  · rw [max_eq_left (h.trans hy)]
    exact abs_nonneg y

end WP_N3a

namespace Lens

open TSPCheck TSPCheck.Lens DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `piIv` encloses `π`. -/
theorem piIv_sound : Encl (piIv : Ival α) Real.pi :=
  Elem.encl_of_lo_hi Elem.piLo_sound Elem.piHi_sound

/-- `acosIv k c` encloses `arccos x` when `c` encloses `x`, for every `k : Side` (paper:4208-4209,
with the trivial bounds `0 ≤ arccos x ≤ π` for an end that `k` does not ask for). -/
theorem acosIv_sound (k : Side) {c : Ival α} {x : ℝ} (hc : Encl c x) :
    Encl (acosIv k c) (Real.arccos x) := by
  obtain ⟨hlo, hhi⟩ := Elem.lo_hi_of_encl hc
  cases k
  · exact Elem.encl_of_lo_hi (Elem.acosLo_sound hhi)
      (Elem.piHi_sound.mono (Real.arccos_le_pi x))
  · exact Elem.encl_of_lo_hi (Elem.lo_zLo (Real.arccos_nonneg x)) (Elem.acosHi_sound hlo)
  · exact Elem.encl_of_lo_hi (Elem.acosLo_sound hhi) (Elem.acosHi_sound hlo)

/-- The point interval of a bound `p` encloses `val p.1`. -/
theorem ptIv_sound (p : α × Bool) : Encl (ptIv p) (val p.1) :=
  Encl.mkChk fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- `capIv s t` encloses `Λ(S, T, R)` for every `R`, because `0 ≤ Λ(S, T, R) ≤ π min(S, T)²`
(paper:4002, :4014). -/
theorem capIv_sound {s t : Ival α} {S T : ℝ} (hs : Encl s S) (ht : Encl t T) (R : ℝ) :
    Encl (capIv s t) (lens S T R) := by
  have hu := piIv_sound.mul (hs.min ht).sqr
  unfold capIv
  refine Encl.mkChk fun hok hlo _ => ⟨?_, ?_⟩
  · exact (val_zeroDn_le hlo).trans (lens_nonneg S T R)
  · exact (lens_le_pi_mul_sq_min S T R).trans (hu.le_hi hok)

/-- **The interval form of (A.1)** (paper:4004-4009, :4013): `formIv k s t r` encloses
`lensClamp S T R` for every `k : Side`. -/
theorem formIv_sound (k : Side) {s t r : Ival α} {S T R : ℝ} (hs : Encl s S) (ht : Encl t T)
    (hr : Encl r R) : Encl (formIv k s t r) (lensClamp S T R) := by
  have hs2 := hs.sqr
  have ht2 := ht.sqr
  have hr2 := hr.sqr
  have hrs := hr.mul hs
  have hrt := hr.mul ht
  have hc1 := ((hr2.add hs2).sub ht2).div (hrs.add hrs)
  have hc2 := ((hr2.add ht2).sub hs2).div (hrt.add hrt)
  have hf1 := (Encl.zero (α := α)).max ((hs.add ht).sub hr)
  have hf2 := (Encl.zero (α := α)).max ((hr.add hs).sub ht)
  have hf3 := (Encl.zero (α := α)).max ((hr.sub hs).add ht)
  have hf4 := (hr.add hs).add ht
  have hq := ((hf1.mul hf2).mul hf3).mul hf4
  have hh : Encl (Ival.ofDyadic 1 1 : Ival α) (1 / 2) := (Encl.ofDyadic 1 1).congr (by norm_num)
  have h := ((hs2.mul (acosIv_sound k hc1)).add (ht2.mul (acosIv_sound k hc2))).sub
    (hh.mul hq.sqrt)
  refine h.congr ?_
  rw [lensClamp, show R * S + R * S = 2 * R * S by ring, show R * T + R * T = 2 * R * T by ring]
  ring

/-- **Soundness of the lens-area enclosure** (Appendix A, paragraph "Intersection of two disks",
paper:4000-4015): `lensSide k s t ρ` encloses `Λ(S, T, R)` whenever `s`, `t`, `ρ` enclose `S`, `T`,
`R`, for every `k : Side`. Each branch of the code is one fact of `Geom/Lens/Area`: radii at most
`0` (`lens_of_nonpos_left`, `lens_of_nonpos_right`), the special cases `lens_of_add_le` and
`lens_of_le_abs_sub`, the restricted form `lens_eq_lensClamp` with `lens_abs`, and the bounds
`0 ≤ Λ ≤ π min(S, T)²` of `capIv_sound`. -/
theorem lensSide_sound (k : Side) {s t ρ : Ival α} {S T R : ℝ} (hs : Encl s S) (ht : Encl t T)
    (hρ : Encl ρ R) : Encl (lensSide k s t ρ) (lens S T R) := by
  have hr := hρ.abs
  have hcap := capIv_sound hs ht R
  unfold lensSide
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · refine Encl.zero.congr ?_
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h | h
    · exact (lens_of_nonpos_left (hs.nonpos_of_certNonpos h) T R).symm
    · exact (lens_of_nonpos_right (ht.nonpos_of_certNonpos h) S R).symm
  · exact Encl.zero.congr (lens_of_add_le (Encl.le_of_certLeIv (hs.add ht) hr h3)).symm
  · simp only [Bool.and_eq_true] at h2
    have hS := hs.nonneg_of_certNonneg h2.1
    have hT := ht.nonneg_of_certNonneg h2.2
    have hle := Encl.le_of_certLeIv hr (hs.sub ht).abs h4
    exact (piIv_sound.mul (hs.min ht).sqr).congr (lens_of_le_abs_sub hS hT hle).symm
  · simp only [Bool.and_eq_true] at h5
    have hS := hs.pos_of_certPos h5.1.1
    have hT := ht.pos_of_certPos h5.1.2
    have hR := hr.pos_of_certPos h5.2
    have hf : Encl (formIv k s t ρ.abs) (lens S T R) := by
      refine (formIv_sound k hs ht hr).congr ?_
      rw [← lens_eq_lensClamp hS hT hR, lens_abs]
    exact hf.meet hcap
  · exact hcap
  · exact hcap
  · exact hcap

/-- **Soundness of `lensIv`**: `lensIv s t ρ` encloses `Λ(S, T, R)` (paper:4000-4015). -/
theorem lensIv_sound {s t ρ : Ival α} {S T R : ℝ} (hs : Encl s S) (ht : Encl t T)
    (hρ : Encl ρ R) : Encl (lensIv s t ρ) (lens S T R) :=
  lensSide_sound .both hs ht hρ

/-- **Lower bound of the lens area** from lower bounds of the radii and an upper bound of the
distance `R ≥ 0`, by the monotonicity of paper:699 (`lens_le_lens`); this gives the mean `A₁₂` of
Proposition 5.3 (paper:681). -/
theorem lensLo_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Lo s S) (ht : Elem.Lo t T)
    (hρ : Elem.Hi ρ R) (hR : 0 ≤ R) : Elem.Lo (lensLo s t ρ) (lens S T R) := by
  intro hok
  simp only [lensLo, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, vs⟩ := hs h1
  obtain ⟨-, vt⟩ := ht h2
  obtain ⟨-, vr⟩ := hρ h3
  have hI := lensSide_sound .lo (ptIv_sound s) (ptIv_sound t) (ptIv_sound ρ)
  refine ⟨hI.fin_lo h4, (hI.lo_le h4).trans (lens_le_lens vs vt ?_)⟩
  rw [abs_of_nonneg hR, abs_of_nonneg (hR.trans vr)]
  exact vr

/-- **Upper bound of the lens area** from upper bounds of the radii and a lower bound of the
distance, by the monotonicity of paper:699 (`lens_le_lens`). -/
theorem lensHi_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Hi s S) (ht : Elem.Hi t T)
    (hρ : Elem.Lo ρ R) : Elem.Hi (lensHi s t ρ) (lens S T R) := by
  intro hok
  simp only [lensHi, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, vs⟩ := hs h1
  obtain ⟨-, vt⟩ := ht h2
  obtain ⟨-, vr⟩ := hρ h3
  have hI := lensSide_sound .hi (ptIv_sound s) (ptIv_sound t)
    ((Encl.zero (α := α)).max (ptIv_sound ρ))
  exact ⟨hI.fin_hi h4, (lens_le_lens vs vt (WP_N3a.abs_max_zero_le vr)).trans (hI.le_hi h4)⟩

/-- **Lower bound of `|B(o, S) \ B(u, T)| = π S² - Λ(S, T, R)`** for `S ≥ 0`, by the
monotonicity of paper:700 (`lens_sdiff_le`); this gives the means `A₁` and `A₂` of
Proposition 5.3 (paper:681). -/
theorem diffLo_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Lo s S) (ht : Elem.Hi t T)
    (hρ : Elem.Lo ρ R) (hS : 0 ≤ S) :
    Elem.Lo (diffLo s t ρ) (Real.pi * S ^ 2 - lens S T R) := by
  unfold diffLo
  dsimp only
  refine Elem.lo_max ?_ (Elem.lo_zLo (sub_nonneg.mpr (lens_le_pi_mul_sq_left hS T R)))
  intro hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, vs⟩ := hs h1
  obtain ⟨-, vt⟩ := ht h2
  obtain ⟨-, vr⟩ := hρ h3
  have hsc := (Encl.zero (α := α)).max (ptIv_sound s)
  have hrc := (Encl.zero (α := α)).max (ptIv_sound ρ)
  have hd := (piIv_sound.mul hsc.sqr).sub (lensSide_sound .hi hsc (ptIv_sound t) hrc)
  refine ⟨hd.fin_lo h4, (hd.lo_le h4).trans ?_⟩
  exact lens_sdiff_le (le_max_left _ _) (max_le hS vs) vt (WP_N3a.abs_max_zero_le vr)

/-- **Upper bound of `π S² - Λ(S, T, R)`** for `S ≥ 0` and `R ≥ 0`, by the monotonicity of
paper:700 (`lens_sdiff_le`). -/
theorem diffHi_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Hi s S) (ht : Elem.Lo t T)
    (hρ : Elem.Hi ρ R) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    Elem.Hi (diffHi s t ρ) (Real.pi * S ^ 2 - lens S T R) := by
  intro hok
  simp only [diffHi, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, vs⟩ := hs h1
  obtain ⟨-, vt⟩ := ht h2
  obtain ⟨-, vr⟩ := hρ h3
  have hd := (piIv_sound.mul (ptIv_sound s).sqr).sub
    (lensSide_sound .lo (ptIv_sound s) (ptIv_sound t) (ptIv_sound ρ))
  refine ⟨hd.fin_hi h4, le_trans ?_ (hd.le_hi h4)⟩
  refine lens_sdiff_le hS vs vt ?_
  rw [abs_of_nonneg hR, abs_of_nonneg (hR.trans vr)]
  exact vr

/-- **Lower bound of `|B(o, S) ∪ B(u, T)| = π S² + π T² - Λ(S, T, R)`** for `S, T ≥ 0`, by the
monotonicity of the union in the radii and the distance (`lens_union_le`). -/
theorem unionLo_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Lo s S) (ht : Elem.Lo t T)
    (hρ : Elem.Lo ρ R) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    Elem.Lo (unionLo s t ρ) (Real.pi * S ^ 2 + Real.pi * T ^ 2 - lens S T R) := by
  unfold unionLo
  dsimp only
  refine Elem.lo_max ?_ (Elem.lo_zLo ?_)
  · intro hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    obtain ⟨-, vs⟩ := hs h1
    obtain ⟨-, vt⟩ := ht h2
    obtain ⟨-, vr⟩ := hρ h3
    have hsc := (Encl.zero (α := α)).max (ptIv_sound s)
    have htc := (Encl.zero (α := α)).max (ptIv_sound t)
    have hrc := (Encl.zero (α := α)).max (ptIv_sound ρ)
    have hu := ((piIv_sound.mul hsc.sqr).add (piIv_sound.mul htc.sqr)).sub
      (lensSide_sound .hi hsc htc hrc)
    refine ⟨hu.fin_lo h4, (hu.lo_le h4).trans ?_⟩
    exact lens_union_le (le_max_left _ _) (le_max_left _ _) (max_le hS vs) (max_le hT vt)
      (WP_N3a.abs_max_zero_le vr)
  · have := lens_le_pi_mul_sq_left hS T R
    have : 0 ≤ Real.pi * T ^ 2 := by positivity
    linarith

/-- **Upper bound of `π S² + π T² - Λ(S, T, R)`** for `S, T, R ≥ 0`, by the monotonicity of the
union (`lens_union_le`); `π S² + π T² - Λ` is the area of the union of two disks of Lemma A.2 (N)
(`lem:union`, paper:4104). -/
theorem unionHi_sound {s t ρ : α × Bool} {S T R : ℝ} (hs : Elem.Hi s S) (ht : Elem.Hi t T)
    (hρ : Elem.Hi ρ R) (hS : 0 ≤ S) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    Elem.Hi (unionHi s t ρ) (Real.pi * S ^ 2 + Real.pi * T ^ 2 - lens S T R) := by
  intro hok
  simp only [unionHi, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨-, vs⟩ := hs h1
  obtain ⟨-, vt⟩ := ht h2
  obtain ⟨-, vr⟩ := hρ h3
  have hu := ((piIv_sound.mul (ptIv_sound s).sqr).add (piIv_sound.mul (ptIv_sound t).sqr)).sub
    (lensSide_sound .lo (ptIv_sound s) (ptIv_sound t) (ptIv_sound ρ))
  refine ⟨hu.fin_hi h4, le_trans ?_ (hu.le_hi h4)⟩
  refine lens_union_le hS hT vs vt ?_
  rw [abs_of_nonneg hR, abs_of_nonneg (hR.trans vr)]
  exact vr

end Lens

end TSPConstant
