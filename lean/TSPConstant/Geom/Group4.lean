/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Group4Rule
import TSPConstant.Limit.Bounds
import TSPConstant.Num.GammaSound
import TSPConstant.Geom.Lens
import TSPConstant.Geom.Union3

/-!
# Cell geometry of groups

Owned by WP-N9 (BLUEPRINT.md Section 4.2): the cell lemmas of Proposition 8.47 (`prop:cells4`)
for the checker `TSPCheck.W.range`.

* Proposition 8.47 (i): integer bounds of the squared distances over boxes (`box_bounds`,
  `dists_ok`) and their conversion (`lamLo_sound`, `lamHi_sound`); the candidates for the
  farthest points (`far_v`, `far_z`); the bounds of the numbers `a_e` of (8.31)
  (`aUnit_sound`, `aVZ_sound`, `aBounds_sound`); `fineRec_sound`: the record of a fine cell
  bounds `χ₄ / r` (Lemma 8.43).
* The shape of a group: `shp`, `spts`, `W6_spts` (the excess of the group of size `r` is
  `r (a_e - ς)₊`), `shp_max` (on `𝒟₄` the pair `o, e₁` has the largest distance).
* The size integral: `IpBin 7 U r₀ r₁ = 2 ∫_{r₀}^{r₁} r⁶ e^{-r²U} dr` replaces `K` of
  Lemma 8.42 (`bin_lower`, `bins_integral`).
* Lemma 8.45 (`lem:cellvol4`): sub-cells inside `𝒟₄` (`ccell_subset_D4`) of volume `(n q s)⁻⁴`
  (`volume_hcell`); `cell_lower`: the cell value of the checker, times `(n q s)⁻⁴ / 2`, is at
  most the integral of `gR` over the cell inside `𝒟₄`.
* Lemma 8.44 (`lem:cellA4`): `areaHi_sound`, with the reflection of the centre
  (`area_union3_refl`).
-/

open Finset

namespace TSPConstant.WP_N9

noncomputable section

open BHHBounds (Pt euclidDist)

local notation "vl" => TSPConstant.DirArithModel.val
local notation "fin" => TSPCheck.DirArith.isFin

open Finset


open TSPCheck.Group4

theorem absMin_sq_le {x0 x1 : ℤ} {u : ℝ} (h0 : (x0 : ℝ) ≤ u) (h1 : u ≤ x1) :
    ((absMin x0 x1 : ℕ) : ℝ) ^ 2 ≤ u ^ 2 := by
  unfold absMin
  split_ifs with ha hb
  · have : ((x0.toNat : ℕ) : ℝ) = (x0 : ℝ) := by
      rw [show ((x0.toNat : ℕ) : ℝ) = ((x0.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg ha.le]
    rw [this]
    have : (0 : ℝ) < x0 := by exact_mod_cast ha
    nlinarith
  · have : (((-x1).toNat : ℕ) : ℝ) = -(x1 : ℝ) := by
      rw [show (((-x1).toNat : ℕ) : ℝ) = (((-x1).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [this]
    have : (x1 : ℝ) < 0 := by exact_mod_cast hb
    nlinarith
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem sq_le_absMax_sq {x0 x1 : ℤ} {u : ℝ} (h0 : (x0 : ℝ) ≤ u) (h1 : u ≤ x1) :
    u ^ 2 ≤ ((absMax x0 x1 : ℕ) : ℝ) ^ 2 := by
  unfold absMax
  have e0 : ((x0.natAbs : ℕ) : ℝ) = |(x0 : ℝ)| := by
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  have e1 : ((x1.natAbs : ℕ) : ℝ) = |(x1 : ℝ)| := by
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  rw [Nat.cast_max, e0, e1, ← sq_abs u]
  apply pow_le_pow_left₀ (abs_nonneg u)
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact le_max_of_le_right (h1.trans (le_abs_self _))
  · rw [abs_of_nonpos hu]
    exact le_max_of_le_left (by
      have := neg_abs_le (x0 : ℝ)
      linarith)

/-- `boxLo` and `boxHi` bound `a² + b²` for `a ∈ [x₀, x₁]`, `b ∈ [y₀, y₁]`. -/
theorem box_bounds {x0 x1 y0 y1 : ℤ} {a b : ℝ} (ha0 : (x0 : ℝ) ≤ a) (ha1 : a ≤ x1)
    (hb0 : (y0 : ℝ) ≤ b) (hb1 : b ≤ y1) :
    ((boxLo x0 x1 y0 y1 : ℕ) : ℝ) ≤ a ^ 2 + b ^ 2 ∧
      a ^ 2 + b ^ 2 ≤ ((boxHi x0 x1 y0 y1 : ℕ) : ℝ) := by
  unfold boxLo boxHi
  push_cast
  constructor
  · have := absMin_sq_le ha0 ha1
    have := absMin_sq_le hb0 hb1
    nlinarith
  · have := sq_le_absMax_sq ha0 ha1
    have := sq_le_absMax_sq hb0 hb1
    nlinarith


/-! ### The bounds of the numbers `a_e` (Lemma 8.43 (ii)) -/

section ABounds

open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem

variable {α : Type} [DirArith α] [DirArithModel α]


theorem lo_one : Lo (cDn 1 0 : α × Bool) 1 := by simpa using lo_cDn (α := α) 1 0

theorem hi_one : Hi (cUp 1 0 : α × Bool) 1 := by simpa using hi_cUp (α := α) 1 0

/-- `aUnit` bounds `κ (1 + μ) - d`, where `μ` is the largest of `d`, `q`, `vz`, from bounds of
these three distances; the upper bound needs that the flag of the largest one is set. -/
theorem aUnit_sound {κα : α} {κ : ℝ} (hκv : vl κα = κ) (hκ : 0 < κ) (hκ1 : κ < 1)
    {dl dh ql qh vzl vzh : α × Bool} {d q vz μ : ℝ} (hdl : Lo dl d) (hdh : Hi dh d)
    (hql : Lo ql q) (hqh : Hi qh q) (hvl : Lo vzl vz) (hvh : Hi vzh vz) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hv : 0 ≤ vz) (h1 : d ≤ μ) (h2 : q ≤ μ) (h3 : vz ≤ μ) {Fo Fq Fv : Bool}
    (hF : (Fo = true ∧ μ = d) ∨ (Fq = true ∧ μ = q) ∨ (Fv = true ∧ μ = vz)) :
    Lo (W.aUnit κα dl dh ql qh vzl vzh Fo Fq Fv).1 (κ * (1 + μ) - d) ∧
      Hi (W.aUnit κα dl dh ql qh vzl vzh Fo Fq Fv).2 (κ * (1 + μ) - d) := by
  unfold W.aUnit
  dsimp only
  have hKl : Lo (chk κα) κ := hκv ▸ lo_chk κα
  have hKh : Hi (chk κα) κ := hκv ▸ hi_chk κα
  have k1l : Lo (subLo (cDn 1 0) (chk κα)) (1 - κ) := lo_sub lo_one hKh
  have k1h : Hi (subHi (cUp 1 0) (chk κα)) (1 - κ) := hi_sub hi_one hKl
  have hk1 : 0 ≤ 1 - κ := by linarith
  constructor
  · refine lo_maxLoL (by simp) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (lo_sub hKl (hi_mul k1h hdh hk1 hd)).mono (by nlinarith)
    · exact (lo_sub (lo_mul hKl (lo_add lo_one hql) hκ.le (by linarith)) hdh).mono
        (by nlinarith)
    · exact (lo_sub (lo_mul hKl (lo_add lo_one hvl) hκ.le (by linarith)) hdh).mono
        (by nlinarith)
  · refine hi_maxHiF _ none (Or.inr ?_)
    rcases hF with ⟨hf, rfl⟩ | ⟨hf, rfl⟩ | ⟨hf, rfl⟩
    · exact ⟨_, List.mem_cons_self .., hf,
        (hi_sub hKh (lo_mul k1l hdl hk1 hd)).mono (le_of_eq (by ring))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hf,
        (hi_sub (hi_mul hKh (hi_add hi_one hqh) hκ.le (by linarith)) hdl).mono le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hf,
        (hi_sub (hi_mul hKh (hi_add hi_one hvh) hκ.le (by linarith)) hdl).mono le_rfl⟩

/-- `aVZ` bounds `κ (μ_v + μ_z) - λ_vz`. -/
theorem aVZ_sound {κα : α} {κ : ℝ} (hκv : vl κα = κ) (hκ : 0 < κ) (hκ1 : κ < 1)
    {v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh : α × Bool} {v0 v1 z0 z1 vz μv μz : ℝ}
    (a1 : Lo v0l v0) (a2 : Hi v0h v0) (a3 : Lo v1l v1) (a4 : Hi v1h v1) (a5 : Lo z0l z0)
    (a6 : Hi z0h z0) (a7 : Lo z1l z1) (a8 : Hi z1h z1) (a9 : Lo vzl vz) (a10 : Hi vzh vz)
    (p1 : 0 ≤ v0) (p2 : 0 ≤ v1) (p3 : 0 ≤ z0) (p4 : 0 ≤ z1) (p5 : 0 ≤ vz)
    (m1 : v0 ≤ μv) (m2 : v1 ≤ μv) (m3 : vz ≤ μv) (m4 : z0 ≤ μz) (m5 : z1 ≤ μz) (m6 : vz ≤ μz)
    (F : W.Far) (hv : (F.v0 = true ∧ μv = v0) ∨ (F.v1 = true ∧ μv = v1) ∨ (F.vz = true ∧ μv = vz))
    (hz : (F.z0 = true ∧ μz = z0) ∨ (F.z1 = true ∧ μz = z1) ∨ (F.zv = true ∧ μz = vz)) :
    Lo (W.aVZ κα v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh F).1 (κ * (μv + μz) - vz) ∧
      Hi (W.aVZ κα v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh F).2 (κ * (μv + μz) - vz) := by
  unfold W.aVZ
  dsimp only
  have hKl : Lo (chk κα) κ := hκv ▸ lo_chk κα
  have hKh : Hi (chk κα) κ := hκv ▸ hi_chk κα
  have k1l : Lo (subLo (cDn 1 0) (chk κα)) (1 - κ) := lo_sub lo_one hKh
  have k1h : Hi (subHi (cUp 1 0) (chk κα)) (1 - κ) := hi_sub hi_one hKl
  have tkl : Lo (subLo (addLo (chk κα) (chk κα)) (cUp 1 0)) (κ + κ - 1) :=
    lo_sub (lo_add hKl hKl) hi_one
  have tkh : Hi (subHi (addHi (chk κα) (chk κα)) (cDn 1 0)) (κ + κ - 1) :=
    hi_sub (hi_add hKh hKh) lo_one
  have hk1 : 0 ≤ 1 - κ := by linarith
  have side : ∀ {xl : α × Bool} {y : ℝ}, Lo xl y → 0 ≤ y →
      Lo (subLo (mulLo (chk κα) xl) (mulHi (subHi (cUp 1 0) (chk κα)) vzh))
        (κ * y - (1 - κ) * vz) := fun hx hy =>
    lo_sub (lo_mul hKl hx hκ.le hy) (hi_mul k1h a10 hk1 p5)
  have sideH : ∀ {xh : α × Bool} {y : ℝ}, Hi xh y → 0 ≤ y →
      Hi (subHi (mulHi (chk κα) xh) (mulLo (subLo (cDn 1 0) (chk κα)) vzl))
        (κ * y - (1 - κ) * vz) := fun hx hy =>
    hi_sub (hi_mul hKh hx hκ.le hy) (lo_mul k1l a9 hk1 p5)
  have both : ∀ {xl yl : α × Bool} {x y : ℝ}, Lo xl x → Lo yl y → 0 ≤ x → 0 ≤ y →
      Lo (subLo (mulLo (chk κα) (addLo xl yl)) vzh) (κ * (x + y) - vz) := fun hx hy h1 h2 =>
    lo_sub (lo_mul hKl (lo_add hx hy) hκ.le (by linarith)) a10
  have bothH : ∀ {xh yh : α × Bool} {x y : ℝ}, Hi xh x → Hi yh y → 0 ≤ x → 0 ≤ y →
      Hi (subHi (mulHi (chk κα) (addHi xh yh)) vzl) (κ * (x + y) - vz) := fun hx hy h1 h2 =>
    hi_sub (hi_mul hKh (hi_add hx hy) hκ.le (by linarith)) a9
  have hmv : 0 ≤ μv := p5.trans m3
  have hmz : 0 ≤ μz := p5.trans m6
  constructor
  · refine lo_maxLoL (by simp) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · split_ifs with hn
      · simp only [Bool.and_eq_true] at hn
        have h2k : 0 ≤ κ + κ - 1 := (nonneg_spec hn.1).2.trans (tkl hn.2).2
        exact (lo_mul tkl a9 h2k p5).mono (by nlinarith)
      · intro h
        simp at h
    · exact (side a5 p3).mono (by nlinarith)
    · exact (side a7 p4).mono (by nlinarith)
    · exact (side a1 p1).mono (by nlinarith)
    · exact (side a3 p2).mono (by nlinarith)
    · exact (both a1 a5 p1 p3).mono (by nlinarith)
    · exact (both a1 a7 p1 p4).mono (by nlinarith)
    · exact (both a3 a5 p2 p3).mono (by nlinarith)
    · exact (both a3 a7 p2 p4).mono (by nlinarith)
  · refine hi_maxHiF _ none (Or.inr ?_)
    have bzv : Hi (mulHi (posHi (subHi (addHi (chk κα) (chk κα)) (cDn 1 0))) vzh)
        (κ * (vz + vz) - vz) :=
      (hi_mul (hi_posHi tkh) a10 (le_max_right _ _) p5).mono
        (by nlinarith [le_max_left (κ + κ - 1) 0])
    rcases hv with ⟨fv, rfl⟩ | ⟨fv, rfl⟩ | ⟨fv, rfl⟩ <;>
      rcases hz with ⟨fz, rfl⟩ | ⟨fz, rfl⟩ | ⟨fz, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), by simp [fv,
        fz], (bothH a2 a6 p1 p3).mono le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self
        ..)))))), by simp [fv, fz], (bothH a2 a8 p1 p4).mono le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), by simp [fv, fz], (sideH a2 p1).mono (le_of_eq (by ring))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))), by simp [fv, fz], (bothH a4 a6 p2
        p3).mono le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))), by simp
        [fv, fz], (bothH a4 a8 p2 p4).mono le_rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), by simp [fv, fz], (sideH a4 p2).mono
        (le_of_eq (by ring))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [fv, fz], (sideH a6
        p3).mono (le_of_eq (by ring))⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by simp
        [fv, fz], (sideH a8 p4).mono (le_of_eq (by ring))⟩
    · exact ⟨_, List.mem_cons_self .., by simp [fv, fz], bzv⟩

end ABounds

/-! ### Shapes and groups of size `r` -/

/-- The four points `o, e₁, v, z` of the shape `p = (v, z)`. -/
def shp (p : Pt × Pt) : Fin 4 → Pt := ![(0, 0), (1, 0), p.1, p.2]

/-- The group of size `r` with the shape `p`, as in `W_def`. -/
def spts (r : ℝ) (p : Pt × Pt) : Fin 4 → Pt := ![(0, 0), (r, 0), r • p.1, r • p.2]

theorem euclidDist_smul {r : ℝ} (hr : 0 ≤ r) (a b : Pt) :
    euclidDist (r • a) (r • b) = r * euclidDist a b := by
  unfold euclidDist BHHBounds.sqDist
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (r * a.1 - r * b.1) ^ 2 + (r * a.2 - r * b.2) ^ 2 =
      r ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) by ring, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr]

theorem spts_eq (r : ℝ) (p : Pt × Pt) : spts r p = fun i => r • shp p i := by
  funext i
  fin_cases i <;> simp [spts, shp]

theorem dm_spts {r : ℝ} (hr : 0 ≤ r) (p : Pt × Pt) :
    dm (spts r p) = fun i j => r * dm (shp p) i j := by
  funext i j
  simp only [dm, spts_eq]
  exact euclidDist_smul hr _ _

theorem third_smul {r : ℝ} (hr : 0 < r) (L : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    third (fun a b => r * L a b) i = r * third L i := by
  obtain ⟨f, hf, h1, h2⟩ := third_eq L i
  obtain ⟨g, hg, h3, h4⟩ := third_eq (fun a b => r * L a b) i
  rw [h1, h3]
  have e1 := h4 f hf
  have e2 := mul_le_mul_of_nonneg_left (h2 g hg) hr.le
  exact le_antisymm e2 e1

/-- `a_e = κ (μ_i + μ_j) - λ_{ij}` of the shape (8.31), `μ` the largest distance. -/
noncomputable def aR (κ : ℝ) (p : Pt × Pt) (e : ℕ) : ℝ :=
  κ * (third (dm (shp p)) (pa e) + third (dm (shp p)) (pb e)) - dm (shp p) (pa e) (pb e)

/-- The excess of a pair of the group of size `r` is `r (a_e - ς)₊` with `ς = -c/r`. -/
theorem W6_spts (κ c : ℝ) {r : ℝ} (hr : 0 < r) (p : Pt × Pt) (e : ℕ) :
    W6 κ c (spts r p) e / r = max (aR κ p e - -c / r) 0 := by
  unfold W6 wPair excess pot aR
  rw [dm_spts hr.le]
  simp only [third_smul hr]
  rw [div_eq_iff hr.ne', max_mul_of_nonneg _ _ hr.le, zero_mul]
  congr 1
  field_simp
  ring

theorem dist_self (a : Pt) : euclidDist a a = 0 := by
  simp [euclidDist, BHHBounds.sqDist]

theorem dist_o_e : euclidDist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
  simp [euclidDist, BHHBounds.sqDist]

theorem dm_shp_01 (p : Pt × Pt) : dm (shp p) 0 1 = 1 := by
  simp [dm, shp, dist_o_e]

/-- On `𝒟₄` the pair `{o, e₁}` has the largest distance `1`. -/
theorem shp_max {p : Pt × Pt} (hp : p ∈ shapeD4) : ∀ i j, dm (shp p) i j ≤ dm (shp p) 0 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [dm_shp_01]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [dm, shp, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] <;>
    first
    | (rw [dist_self]; norm_num)
    | (rw [dist_o_e])
    | (rw [dist_comm, dist_o_e])
    | linarith
    | (rw [dist_comm]; linarith)

theorem third_shp_unit {p : Pt × Pt} (hp : p ∈ shapeD4) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    third (dm (shp p)) i = 1 := by
  obtain ⟨f, hf, h1, h2⟩ := third_eq (dm (shp p)) i
  rw [h1]
  have hm := shp_max hp i f
  rw [dm_shp_01] at hm
  rcases hi with rfl | rfl
  · have := h2 1 (by decide)
    rw [dm_shp_01] at this
    linarith
  · have := h2 0 (by decide)
    rw [dm_symm, dm_shp_01] at this
    linarith

theorem distinct6_spts {r : ℝ} (hr : 0 < r) {p : Pt × Pt} (h : Distinct6 (shp p)) :
    Distinct6 (spts r p) := by
  intro i j k l hij hkl hne heq
  have := congrFun (congrFun (dm_spts hr.le p) i) j
  have h' := congrFun (congrFun (dm_spts hr.le p) k) l
  simp only [dm] at this h'
  rw [this, h'] at heq
  exact h i j k l hij hkl hne (mul_left_cancel₀ hr.ne' heq)

theorem spts_max {r : ℝ} (hr : 0 < r) {p : Pt × Pt} (hp : p ∈ shapeD4) :
    ∀ i j, dm (spts r p) i j ≤ dm (spts r p) 0 1 := by
  intro i j
  rw [dm_spts hr.le]
  exact mul_le_mul_of_nonneg_left (shp_max hp i j) hr.le

/-! ### Distance intervals of a cell (Proposition 8.47 (i)) -/

section Cell

open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


/-- The closed square `Z_N(X, Y)`. -/
def sqN (N : ℕ) (X Y : ℤ) : Set Pt :=
  Set.Icc ((X : ℝ) / N) (((X : ℝ) + 1) / N) ×ˢ Set.Icc ((Y : ℝ) / N) (((Y : ℝ) + 1) / N)

theorem box_dist {N : ℕ} {a b : Pt} {x0 x1 y0 y1 : ℤ} (h1 : (x0 : ℝ) ≤ N * (a.1 - b.1))
    (h2 : N * (a.1 - b.1) ≤ x1) (h3 : (y0 : ℝ) ≤ N * (a.2 - b.2)) (h4 : N * (a.2 - b.2) ≤ y1) :
    ((boxLo x0 x1 y0 y1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * euclidDist a b ^ 2 ∧
      (N : ℝ) ^ 2 * euclidDist a b ^ 2 ≤ ((boxHi x0 x1 y0 y1 : ℕ) : ℝ) := by
  have e : (N : ℝ) ^ 2 * euclidDist a b ^ 2 = (N * (a.1 - b.1)) ^ 2 + (N * (a.2 - b.2)) ^ 2 := by
    unfold euclidDist
    rw [Real.sq_sqrt (by unfold BHHBounds.sqDist; positivity)]
    unfold BHHBounds.sqDist
    ring
  rw [e]
  exact box_bounds h1 h2 h3 h4

theorem sq_coord {N : ℕ} (hN : 0 < N) {X : ℤ} {u : ℝ} (h : u ∈ Set.Icc ((X : ℝ) / N)
    (((X : ℝ) + 1) / N)) : (X : ℝ) ≤ N * u ∧ N * u ≤ (X : ℝ) + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := h
  rw [div_le_iff₀ hN'] at h1
  rw [le_div_iff₀ hN'] at h2
  constructor <;> linarith

/-- The bounds of the five squared distances, in units `1/N²`. -/
structure DIok (N : ℕ) (D : W.DI) (L : Fin 4 → Fin 4 → ℝ) : Prop where
  l02 : (D.l02 : ℝ) ≤ (N : ℝ) ^ 2 * L 0 2 ^ 2
  h02 : (N : ℝ) ^ 2 * L 0 2 ^ 2 ≤ D.h02
  l12 : (D.l12 : ℝ) ≤ (N : ℝ) ^ 2 * L 1 2 ^ 2
  h12 : (N : ℝ) ^ 2 * L 1 2 ^ 2 ≤ D.h12
  l03 : (D.l03 : ℝ) ≤ (N : ℝ) ^ 2 * L 0 3 ^ 2
  h03 : (N : ℝ) ^ 2 * L 0 3 ^ 2 ≤ D.h03
  l13 : (D.l13 : ℝ) ≤ (N : ℝ) ^ 2 * L 1 3 ^ 2
  h13 : (N : ℝ) ^ 2 * L 1 3 ^ 2 ≤ D.h13
  l23 : (D.l23 : ℝ) ≤ (N : ℝ) ^ 2 * L 2 3 ^ 2
  h23 : (N : ℝ) ^ 2 * L 2 3 ^ 2 ≤ D.h23

theorem min_cast_le {N : ℕ} {h : ℕ} {t : ℝ} (h1 : t ≤ h) (h2 : t ≤ (N : ℝ) ^ 2) :
    t ≤ ((min h (N * N) : ℕ) : ℝ) := by
  rw [Nat.cast_min]
  push_cast
  exact le_min h1 (by nlinarith)

theorem sq_le_one {N : ℕ} {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) :
    (N : ℝ) ^ 2 * L ^ 2 ≤ (N : ℝ) ^ 2 := by
  have : L ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (N : ℝ)]

theorem dists_ok {N : ℕ} (hN : 0 < N) {X Y X' Y' : ℤ} {p : Pt × Pt} (hp : p ∈ shapeD4)
    (hv : p.1 ∈ sqN N X Y) (hz : p.2 ∈ sqN N X' Y') :
    DIok N (W.dists N X Y X' Y') (dm (shp p)) := by
  obtain ⟨vx, vy⟩ := hv
  obtain ⟨zx, zy⟩ := hz
  obtain ⟨a1, a2⟩ := sq_coord hN vx
  obtain ⟨b1, b2⟩ := sq_coord hN vy
  obtain ⟨c1, c2⟩ := sq_coord hN zx
  obtain ⟨d1, d2⟩ := sq_coord hN zy
  have hm := shp_max hp
  rw [dm_shp_01] at hm
  have nn : ∀ i j, 0 ≤ dm (shp p) i j := fun i j => Real.sqrt_nonneg _
  have e02 : dm (shp p) 0 2 = euclidDist p.1 (0, 0) := dist_comm _ _
  have e12 : dm (shp p) 1 2 = euclidDist p.1 (1, 0) := dist_comm _ _
  have e03 : dm (shp p) 0 3 = euclidDist p.2 (0, 0) := dist_comm _ _
  have e13 : dm (shp p) 1 3 = euclidDist p.2 (1, 0) := dist_comm _ _
  have e23 : dm (shp p) 2 3 = euclidDist p.1 p.2 := rfl
  have B02 := box_dist (N := N) (a := p.1) (b := (0, 0)) (x0 := X) (x1 := X + 1) (y0 := Y)
    (y1 := Y + 1) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have B12 := box_dist (N := N) (a := p.1) (b := (1, 0)) (x0 := X - N) (x1 := X + 1 - N)
    (y0 := Y) (y1 := Y + 1) (by push_cast; linarith) (by push_cast; linarith)
    (by simp; linarith) (by simp; linarith)
  have B03 := box_dist (N := N) (a := p.2) (b := (0, 0)) (x0 := X') (x1 := X' + 1) (y0 := Y')
    (y1 := Y' + 1) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have B13 := box_dist (N := N) (a := p.2) (b := (1, 0)) (x0 := X' - N) (x1 := X' + 1 - N)
    (y0 := Y') (y1 := Y' + 1) (by push_cast; linarith) (by push_cast; linarith)
    (by simp; linarith) (by simp; linarith)
  have B23 := box_dist (N := N) (a := p.1) (b := p.2) (x0 := X - X' - 1) (x1 := X - X' + 1)
    (y0 := Y - Y' - 1) (y1 := Y - Y' + 1) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [← e02] at B02
  rw [← e12] at B12
  rw [← e03] at B03
  rw [← e13] at B13
  rw [← e23] at B23
  refine ⟨B02.1, min_cast_le B02.2 (sq_le_one (nn 0 2) (hm 0 2)), B12.1,
    min_cast_le B12.2 (sq_le_one (nn 1 2) (hm 1 2)), B03.1,
    min_cast_le B03.2 (sq_le_one (nn 0 3) (hm 0 3)), B13.1,
    min_cast_le B13.2 (sq_le_one (nn 1 3) (hm 1 3)), B23.1,
    min_cast_le B23.2 (sq_le_one (nn 2 3) (hm 2 3))⟩

theorem lamLo_sound {I N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L)
    (h : (I : ℝ) ≤ (N : ℝ) ^ 2 * L ^ 2) :
    Lo (W.lamLo I N : α × Bool) L := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := lo_divNat (lo_sqrt (lo_cDn (α := α) (I : ℤ) 0)) (Real.sqrt_nonneg _) hN
  refine this.mono ?_
  rw [div_le_iff₀ hN']
  have : Real.sqrt (((I : ℤ) : ℝ) / 2 ^ 0) ≤ Real.sqrt (((N : ℝ) * L) ^ 2) :=
    Real.sqrt_le_sqrt (by simp only [Int.cast_natCast, pow_zero, div_one]; nlinarith)
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

theorem lamHi_sound {I N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L) (h : (N : ℝ) ^ 2 * L ^ 2 ≤ I) :
    Hi (W.lamHi I N : α × Bool) L := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := hi_divNat (hi_sqrt (hi_cUp (α := α) (I : ℤ) 0) (by positivity))
    (Real.sqrt_nonneg _) N
  refine this.mono ?_
  rw [le_div_iff₀ hN']
  have : Real.sqrt (((N : ℝ) * L) ^ 2) ≤ Real.sqrt (((I : ℤ) : ℝ) / 2 ^ 0) :=
    Real.sqrt_le_sqrt (by simp only [Int.cast_natCast, pow_zero, div_one]; nlinarith)
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-- A dropped candidate: if `λ̄_k ≤ λ̲_l` held, then `λ_k ≤ λ_l`, against `λ_l ≤ λ_k ≠ λ_l`. -/
theorem excl_false {N hk ll : ℕ} (hN : 0 < N) {Lk Ll : ℝ} (h1 : (N : ℝ) ^ 2 * Lk ^ 2 ≤ hk)
    (h2 : (ll : ℝ) ≤ (N : ℝ) ^ 2 * Ll ^ 2) (_hk0 : 0 ≤ Lk) (hl0 : 0 ≤ Ll) (hle : Ll ≤ Lk)
    (hne : Lk ≠ Ll) : decide (hk ≤ ll) = false := by
  rw [decide_eq_false_iff_not]
  intro h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : (hk : ℝ) ≤ ll := by exact_mod_cast h
  have : (N : ℝ) ^ 2 * Lk ^ 2 ≤ (N : ℝ) ^ 2 * Ll ^ 2 := by linarith
  have : Lk ^ 2 ≤ Ll ^ 2 := le_of_mul_le_mul_left this (by positivity)
  have : Lk ≤ Ll := by nlinarith
  exact hne (le_antisymm this hle)

end Cell

/-! ### Candidates, the bounds `a̲_e`, `ā_e` and the fine records -/

section Rec

open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


theorem dm_nonneg (x : Fin 4 → Pt) (i j : Fin 4) : 0 ≤ dm x i j := Real.sqrt_nonneg _

/-- The farthest point of `v` is a candidate. -/
theorem far_v {N : ℕ} (hN : 0 < N) {D : W.DI} {p : Pt × Pt} (hD : DIok N D (dm (shp p)))
    (hd : Distinct6 (shp p)) {f : Fin 4} (hf : f ≠ 2)
    (hle : ∀ q, q ≠ 2 → dm (shp p) 2 q ≤ dm (shp p) 2 f) : candV (W.far D) f = true := by
  have nn := dm_nonneg (shp p)
  have s := dm_symm (shp p)
  fin_cases f
  · have e1 := excl_false hN hD.h02 hD.l12 (nn 0 2) (nn 1 2)
      (by rw [s 1 2, s 0 2]; exact hle 1 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h02 hD.l23 (nn 0 2) (nn 2 3)
      (by rw [s 0 2]; exact hle 3 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candV, W.far, e1, e2]
  · have e1 := excl_false hN hD.h12 hD.l02 (nn 1 2) (nn 0 2)
      (by rw [s 1 2, s 0 2]; exact hle 0 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h12 hD.l23 (nn 1 2) (nn 2 3)
      (by rw [s 1 2]; exact hle 3 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candV, W.far, e1, e2]
  · exact absurd rfl hf
  · have e1 := excl_false hN hD.h23 hD.l02 (nn 2 3) (nn 0 2)
      (by rw [s 0 2]; exact hle 0 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h23 hD.l12 (nn 2 3) (nn 1 2)
      (by rw [s 1 2]; exact hle 1 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candV, W.far, e1, e2]

/-- The farthest point of `z` is a candidate. -/
theorem far_z {N : ℕ} (hN : 0 < N) {D : W.DI} {p : Pt × Pt} (hD : DIok N D (dm (shp p)))
    (hd : Distinct6 (shp p)) {f : Fin 4} (hf : f ≠ 3)
    (hle : ∀ q, q ≠ 3 → dm (shp p) 3 q ≤ dm (shp p) 3 f) : candZ (W.far D) f = true := by
  have nn := dm_nonneg (shp p)
  have s := dm_symm (shp p)
  fin_cases f
  · have e1 := excl_false hN hD.h03 hD.l13 (nn 0 3) (nn 1 3)
      (by rw [s 1 3, s 0 3]; exact hle 1 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h03 hD.l23 (nn 0 3) (nn 2 3)
      (by rw [s 0 3, s 2 3]; exact hle 2 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candZ, W.far, e1, e2]
  · have e1 := excl_false hN hD.h13 hD.l03 (nn 1 3) (nn 0 3)
      (by rw [s 1 3, s 0 3]; exact hle 0 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h13 hD.l23 (nn 1 3) (nn 2 3)
      (by rw [s 1 3, s 2 3]; exact hle 2 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candZ, W.far, e1, e2]
  · have e1 := excl_false hN hD.h23 hD.l03 (nn 2 3) (nn 0 3)
      (by rw [s 0 3, s 2 3]; exact hle 0 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    have e2 := excl_false hN hD.h23 hD.l13 (nn 2 3) (nn 1 3)
      (by rw [s 1 3, s 2 3]; exact hle 1 (by decide)) (dist_ne hd (by decide) (by decide)
        (by decide))
    simp [candZ, W.far, e1, e2]
  · exact absurd rfl hf

theorem le_third4 (L : Fin 4 → Fin 4 → ℝ) {i j : Fin 4} (h : j ≠ i) : L i j ≤ third L i :=
  le_third (by rw [nearest3_eq]; exact mem_erase.mpr ⟨h, mem_univ _⟩)

/-- **Lemma 8.43 (ii)**: the bounds `a̲_e ≤ a_e ≤ ā_e` of `aBounds` on a cell. -/
theorem aBounds_sound {κα : α} {κ : ℝ} (hκv : vl κα = κ) (hκ : 0 < κ) (hκ1 : κ < 1) {N : ℕ}
    (hN : 0 < N) {D : W.DI} {p : Pt × Pt} (hp : p ∈ shapeD4) (hD : DIok N D (dm (shp p)))
    (hd : Distinct6 (shp p)) :
    ∀ e < 6, Lo ((W.aBounds κα N D (W.far D)).1.get e) (aR κ p e) ∧
      Hi ((W.aBounds κα N D (W.far D)).2.get e) (aR κ p e) := by
  set L := dm (shp p) with hL
  have nn : ∀ i j, 0 ≤ L i j := dm_nonneg (shp p)
  have s : ∀ i j, L i j = L j i := dm_symm (shp p)
  have t0 := third_shp_unit hp 0 (Or.inl rfl)
  have t1 := third_shp_unit hp 1 (Or.inr rfl)
  obtain ⟨f2, hf2, h2e, h2le⟩ := third_eq L 2
  obtain ⟨f3, hf3, h3e, h3le⟩ := third_eq L 3
  have c2 := far_v hN hD hd hf2 h2le
  have c3 := far_z hN hD hd hf3 h3le
  set F := W.far D
  -- the five distances and their bounds
  have v0l := lamLo_sound (α := α) hN (nn 0 2) hD.l02
  have v0h := lamHi_sound (α := α) hN (nn 0 2) hD.h02
  have v1l := lamLo_sound (α := α) hN (nn 1 2) hD.l12
  have v1h := lamHi_sound (α := α) hN (nn 1 2) hD.h12
  have z0l := lamLo_sound (α := α) hN (nn 0 3) hD.l03
  have z0h := lamHi_sound (α := α) hN (nn 0 3) hD.h03
  have z1l := lamLo_sound (α := α) hN (nn 1 3) hD.l13
  have z1h := lamHi_sound (α := α) hN (nn 1 3) hD.h13
  have vzl := lamLo_sound (α := α) hN (nn 2 3) hD.l23
  have vzh := lamHi_sound (α := α) hN (nn 2 3) hD.h23
  -- the largest distances of `v` and `z`
  have m02 : L 0 2 ≤ third L 2 := by rw [s 0 2]; exact le_third4 L (by decide)
  have m12 : L 1 2 ≤ third L 2 := by rw [s 1 2]; exact le_third4 L (by decide)
  have m23 : L 2 3 ≤ third L 2 := le_third4 L (by decide)
  have m03 : L 0 3 ≤ third L 3 := by rw [s 0 3]; exact le_third4 L (by decide)
  have m13 : L 1 3 ≤ third L 3 := by rw [s 1 3]; exact le_third4 L (by decide)
  have m32 : L 2 3 ≤ third L 3 := by rw [s 2 3]; exact le_third4 L (by decide)
  have hv : (F.v0 = true ∧ third L 2 = L 0 2) ∨ (F.v1 = true ∧ third L 2 = L 1 2) ∨
      (F.vz = true ∧ third L 2 = L 2 3) := by
    fin_cases f2
    · exact Or.inl ⟨by simpa [candV] using c2, h2e.trans (s 2 0)⟩
    · exact Or.inr (Or.inl ⟨by simpa [candV] using c2, h2e.trans (s 2 1)⟩)
    · exact absurd rfl hf2
    · exact Or.inr (Or.inr ⟨by simpa [candV] using c2, h2e⟩)
  have hz : (F.z0 = true ∧ third L 3 = L 0 3) ∨ (F.z1 = true ∧ third L 3 = L 1 3) ∨
      (F.zv = true ∧ third L 3 = L 2 3) := by
    fin_cases f3
    · exact Or.inl ⟨by simpa [candZ] using c3, h3e.trans (s 3 0)⟩
    · exact Or.inr (Or.inl ⟨by simpa [candZ] using c3, h3e.trans (s 3 1)⟩)
    · exact Or.inr (Or.inr ⟨by simpa [candZ] using c3, h3e.trans (s 3 2)⟩)
    · exact absurd rfl hf3
  have hv' : (F.v1 = true ∧ third L 2 = L 1 2) ∨ (F.v0 = true ∧ third L 2 = L 0 2) ∨
      (F.vz = true ∧ third L 2 = L 2 3) := by
    rcases hv with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  have hz' : (F.z1 = true ∧ third L 3 = L 1 3) ∨ (F.z0 = true ∧ third L 3 = L 0 3) ∨
      (F.zv = true ∧ third L 3 = L 2 3) := by
    rcases hz with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  have hKl : Lo (chk κα) κ := hκv ▸ lo_chk κα
  have hKh : Hi (chk κα) κ := hκv ▸ hi_chk κα
  have a0 : aR κ p 0 = κ + κ - 1 := by
    change κ * (third L 0 + third L 1) - L 0 1 = _
    rw [t0, t1, show L 0 1 = 1 from dm_shp_01 p]
    ring
  have a1 : aR κ p 1 = κ * (1 + third L 2) - L 0 2 := by
    change κ * (third L 0 + third L 2) - L 0 2 = _
    rw [t0]
  have a2 : aR κ p 2 = κ * (1 + third L 3) - L 0 3 := by
    change κ * (third L 0 + third L 3) - L 0 3 = _
    rw [t0]
  have a3 : aR κ p 3 = κ * (1 + third L 2) - L 1 2 := by
    change κ * (third L 1 + third L 2) - L 1 2 = _
    rw [t1]
  have a4 : aR κ p 4 = κ * (1 + third L 3) - L 1 3 := by
    change κ * (third L 1 + third L 3) - L 1 3 = _
    rw [t1]
  have a5 : aR κ p 5 = κ * (third L 2 + third L 3) - L 2 3 := rfl
  intro e he
  interval_cases e
  · rw [a0]
    exact ⟨lo_sub (lo_add hKl hKl) hi_one, hi_sub (hi_add hKh hKh) lo_one⟩
  · rw [a1]
    exact aUnit_sound hκv hκ hκ1 v0l v0h v1l v1h vzl vzh (nn 0 2) (nn 1 2) (nn 2 3) m02 m12 m23
      hv
  · rw [a2]
    exact aUnit_sound hκv hκ hκ1 z0l z0h z1l z1h vzl vzh (nn 0 3) (nn 1 3) (nn 2 3) m03 m13 m32
      hz
  · rw [a3]
    exact aUnit_sound hκv hκ hκ1 v1l v1h v0l v0h vzl vzh (nn 1 2) (nn 0 2) (nn 2 3) m12 m02 m23
      hv'
  · rw [a4]
    exact aUnit_sound hκv hκ hκ1 z1l z1h z0l z0h vzl vzh (nn 1 3) (nn 0 3) (nn 2 3) m13 m03 m32
      hz'
  · rw [a5]
    exact aVZ_sound hκv hκ hκ1 v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh (nn 0 2) (nn 1 2)
      (nn 0 3) (nn 1 3) (nn 2 3) m02 m12 m23 m03 m13 m32 F hv hz

/-- **Lemma 8.43 on a fine cell**: for a shape of `𝒟₄` with six different distances whose points
`v`, `z` lie in the fine squares, and a size `r` with `sm ≤ -c/r ≤ sp`, the record of the cell
bounds `χ₄ / r` from below. -/
theorem fineRec_sound {κα : α} {κ c r : ℝ} (hκv : vl κα = κ) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hc : c < 0) (hr : 0 < r) {N s : ℕ} (hN : 0 < N) {X Y X' Y' : ℤ} {R : W.FineRec α}
    (hR : W.fineRec κα N s X Y X' Y' = some R) {p : Pt × Pt} (hp : p ∈ shapeD4)
    (hd : Distinct6 (shp p)) (hv : p.1 ∈ sqN N X Y) (hz : p.2 ∈ sqN N X' Y') {sp sm : α × Bool}
    (hsp : Hi sp (-c / r)) (hsm : Lo sm (-c / r)) :
    Lo (W.fineL R sp sm) (chi4 κ c (spts r p) / r) := by
  unfold W.fineRec at hR
  dsimp only at hR
  split_ifs at hR with h1 h2
  obtain rfl := (Option.some.inj hR).symm
  have hD := dists_ok hN hp hv hz
  have hab := aBounds_sound hκv hκ hκ1 hN hp hD hd
  refine fineL_sound hκ hκ1 hc hr (distinct6_spts hr hd) (spts_max hr hp)
    (fun e _ => W6_spts κ c hr p e) _ (fun e he => (hab e he).1) (fun e he => (hab e he).2)
    hsp hsm ?_
  intro f2 f3 hf2 hf3 h2 h3
  have h2' : ∀ q, q ≠ 2 → dm (shp p) 2 q ≤ dm (shp p) 2 f2 := fun q hq => by
    have := h2 q hq
    rw [dm_spts hr.le] at this
    exact le_of_mul_le_mul_left this hr
  have h3' : ∀ q, q ≠ 3 → dm (shp p) 3 q ≤ dm (shp p) 3 f3 := fun q hq => by
    have := h3 q hq
    rw [dm_spts hr.le] at this
    exact le_of_mul_le_mul_left this hr
  exact ⟨far_v hN hD hd hf2 h2', far_z hN hD hd hf3 h3'⟩

end Rec

/-! ### Integrals over disjoint pieces and over the size intervals -/

section Integral

open MeasureTheory Set Function

/-- The integrals over pairwise disjoint measurable subsets of `A` add up to at most the
integral over `A`, for an integrand that is integrable and nonnegative on `A`. -/
theorem sum_setIntegral_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {A : Set X} (s : Finset ι) (t : ι → Set X) (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : Set.Pairwise (↑s) (Disjoint on t)) (hsub : ∀ i ∈ s, t i ⊆ A)
    (hf : IntegrableOn f A μ) (h0 : ∀ᵐ x ∂(μ.restrict A), 0 ≤ f x) :
    ∑ i ∈ s, ∫ x in t i, f x ∂μ ≤ ∫ x in A, f x ∂μ := by
  rw [← integral_biUnion_finset s ht hdisj fun i hi => hf.mono_set (hsub i hi)]
  exact setIntegral_mono_set hf h0 (LE.le.eventuallySubset (iUnion₂_subset hsub))

open TSPCheck TSPCheck.W TSPConstant.Elem

variable {α : Type} [DirArith α] [DirArithModel α]


/-- The size intervals of `mkBins` from the edge `e` on lie in `(e, ∞)` with disjoint interiors,
so the integrals over them add up to at most the integral over `(e, ∞)`. -/
theorem bins_integral {c ratio rEnd : α} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (h0 : ∀ r, 0 < r → 0 ≤ f r) :
    ∀ (fuel : ℕ) (e : α), 0 < vl e → binsOk (mkBins c ratio rEnd fuel e) = true →
      ((mkBins c ratio rEnd fuel e).map fun b => ∫ r in Ioc (vl b.lo) (vl b.hi), f r).sum ≤
        ∫ r in Ioi (vl e), f r := by
  have nn : ∀ e : ℝ, 0 < e → 0 ≤ ∫ r in Ioi e, f r := fun e he =>
    setIntegral_nonneg measurableSet_Ioi fun r hr => h0 r (he.trans hr)
  intro fuel
  induction fuel with
  | zero => intro e he _; simpa [mkBins] using nn _ he
  | succ k ih =>
    intro e he hok
    simp only [mkBins] at hok ⊢
    split_ifs at hok ⊢ with hE
    · simpa using nn _ he
    · simp only [binsOk, Bool.and_eq_true] at hok
      obtain ⟨h1, h2⟩ := hok
      obtain ⟨-, -, hle⟩ := Elem.leC_spec h1
      simp only [List.map_cons, List.sum_cons]
      have he' : 0 < vl (DirArith.mulDn e ratio) := he.trans_le hle
      have := ih _ he' h2
      rw [← Ioc_union_Ioi_eq_Ioi hle, setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 =>
        absurd (Set.mem_Ioc.mp h1).2 (not_le.mpr (Set.mem_Ioi.mp h2))) measurableSet_Ioi
        (hf.mono_set fun x hx => he.trans (Set.mem_Ioc.mp hx).1)
        (hf.mono_set fun x hx => he'.trans (Set.mem_Ioi.mp hx))]
      linarith

/-- One size interval: if `χ₄ ≥ r ℓ` on it, the integral of the size integrand is at least
`ℓ · IpBin 7 U lo hi / 2`. -/
theorem bin_lower {κ c U lo hi ℓ : ℝ} {p : Pt × Pt} (hU : 0 < U) (hlo : 0 < lo) (hle : lo ≤ hi)
    (_hℓ : 0 ≤ ℓ) (hχ : ∀ r ∈ Ioc lo hi, r * ℓ ≤ chi4 κ c (spts r p))
    (hint : IntegrableOn (fun r : ℝ => r ^ 5 * chi4 κ c (spts r p) * Real.exp (-(r ^ 2 * U)))
      (Ioc lo hi)) :
    ℓ * (IpBin 7 U lo (some hi) / 2) ≤
      ∫ r in Ioc lo hi, r ^ 5 * chi4 κ c (spts r p) * Real.exp (-(r ^ 2 * U)) := by
  rw [Gamma.IpBin_eq_integral 7 hU hle, intervalIntegral.integral_of_le hle]
  have hc : IntegrableOn (fun r : ℝ => r ^ 6 * Real.exp (-(r ^ 2 * U))) (Ioc lo hi) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  calc ℓ * (2 * (∫ t in Ioc lo hi, t ^ (7 - 1) * Real.exp (-(t ^ 2 * U))) / 2)
      = ∫ r in Ioc lo hi, ℓ * (r ^ 6 * Real.exp (-(r ^ 2 * U))) := by
        rw [integral_const_mul, show (7 : ℕ) - 1 = 6 from rfl]
        ring
    _ ≤ _ := by
        refine setIntegral_mono_on (hc.const_mul ℓ) hint measurableSet_Ioc fun r hr => ?_
        have hr0 : 0 < r := hlo.trans hr.1
        have h1 := hχ r hr
        have h2 : 0 ≤ Real.exp (-(r ^ 2 * U)) := (Real.exp_pos _).le
        have h3 : 0 ≤ r ^ 5 := by positivity
        calc ℓ * (r ^ 6 * Real.exp (-(r ^ 2 * U)))
            = r ^ 5 * (r * ℓ) * Real.exp (-(r ^ 2 * U)) := by ring
          _ ≤ _ := by gcongr

end Integral

/-! ### Cells, sub-cells and the volume count (Lemma 8.45) -/

section Cells

open MeasureTheory Set TSPCheck.Group4

/-- The closed cell `Z_N(X, Y) × Z_N(X', Y')`. -/
def ccell (N : ℕ) (X Y X' Y' : ℤ) : Set (Pt × Pt) := sqN N X Y ×ˢ sqN N X' Y'

/-- The half-open square `[X/N, (X+1)/N) × [Y/N, (Y+1)/N)`. -/
def hsq (N : ℕ) (X Y : ℤ) : Set Pt :=
  Ico ((X : ℝ) / N) (((X : ℝ) + 1) / N) ×ˢ Ico ((Y : ℝ) / N) (((Y : ℝ) + 1) / N)

/-- The half-open cell. -/
def hcell (N : ℕ) (X Y X' Y' : ℤ) : Set (Pt × Pt) := hsq N X Y ×ˢ hsq N X' Y'

theorem hsq_subset_sq (N : ℕ) (X Y : ℤ) : hsq N X Y ⊆ sqN N X Y :=
  prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

theorem hcell_subset_ccell (N : ℕ) (X Y X' Y' : ℤ) : hcell N X Y X' Y' ⊆ ccell N X Y X' Y' :=
  prod_mono (hsq_subset_sq _ _ _) (hsq_subset_sq _ _ _)

theorem measurableSet_hcell (N : ℕ) (X Y X' Y' : ℤ) : MeasurableSet (hcell N X Y X' Y') :=
  (measurableSet_Ico.prod measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)

theorem measurableSet_ccell (N : ℕ) (X Y X' Y' : ℤ) : MeasurableSet (ccell N X Y X' Y') :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

theorem Ico_disjoint_of_ne {N : ℕ} (hN : 0 < N) {X X' : ℤ} (h : X ≠ X') :
    Disjoint (Ico ((X : ℝ) / N) (((X : ℝ) + 1) / N)) (Ico ((X' : ℝ) / N) (((X' : ℝ) + 1) / N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rw [div_le_iff₀ hN'] at h1 h3
  rw [lt_div_iff₀ hN'] at h2 h4
  rcases lt_or_gt_of_ne h with h5 | h5
  · have : (X : ℝ) + 1 ≤ X' := by exact_mod_cast h5
    linarith
  · have : (X' : ℝ) + 1 ≤ X := by exact_mod_cast h5
    linarith

theorem hcell_disjoint {N : ℕ} (hN : 0 < N) {X Y X' Y' X2 Y2 X2' Y2' : ℤ}
    (h : (X, Y, X', Y') ≠ (X2, Y2, X2', Y2')) :
    Disjoint (hcell N X Y X' Y') (hcell N X2 Y2 X2' Y2') := by
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  by_cases h1 : X = X2
  · by_cases h2 : Y = Y2
    · by_cases h3 : X' = X2'
      · have h4 := h h1 h2 h3
        exact disjoint_prod.mpr (Or.inr (disjoint_prod.mpr (Or.inr (Ico_disjoint_of_ne hN h4))))
      · exact disjoint_prod.mpr (Or.inr (disjoint_prod.mpr (Or.inl (Ico_disjoint_of_ne hN h3))))
    · exact disjoint_prod.mpr (Or.inl (disjoint_prod.mpr (Or.inr (Ico_disjoint_of_ne hN h2))))
  · exact disjoint_prod.mpr (Or.inl (disjoint_prod.mpr (Or.inl (Ico_disjoint_of_ne hN h1))))

theorem volume_hcell {N : ℕ} (hN : 0 < N) (X Y X' Y' : ℤ) :
    (volume (hcell N X Y X' Y')).toReal = (1 / (N : ℝ)) ^ 4 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : ∀ Z : ℤ, volume (Ico ((Z : ℝ) / N) (((Z : ℝ) + 1) / N)) =
      ENNReal.ofReal (1 / N) := fun Z => by
    rw [Real.volume_Ico]
    congr 1
    field_simp
    ring
  simp only [hcell, hsq, Measure.volume_eq_prod, Measure.prod_prod, hl]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / N by positivity)]
  ring

/-- A sub-square of `Z_N(X, Y)` (side `1/(N s)`) lies in `Z_N(X, Y)`. -/
theorem sq_sub {N s : ℕ} (hN : 0 < N) (hs : 0 < s) {X Y : ℤ} {a b : ℕ} (ha : a < s) (hb : b < s) :
    sqN (N * s) (X * s + a) (Y * s + b) ⊆ sqN N X Y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ha' : (a : ℝ) + 1 ≤ s := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ s := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rintro u ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  push_cast at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc (X : ℝ) / N = X * s / (N * s) := by field_simp
      _ ≤ (X * s + a) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ u.1 := h1
  · calc u.1 ≤ (X * s + a + 1) / (N * s) := h2
      _ ≤ (X * s + s) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((X : ℝ) + 1) / N := by field_simp
  · calc (Y : ℝ) / N = Y * s / (N * s) := by field_simp
      _ ≤ (Y * s + b) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ u.2 := h3
  · calc u.2 ≤ (Y * s + b + 1) / (N * s) := h4
      _ ≤ (Y * s + s) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((Y : ℝ) + 1) / N := by field_simp

/-- A cell whose two squares lie in `B(o,1) ∩ B(e₁,1)` and are within distance `1` of each other
lies in `𝒟₄` (Lemma 8.45). -/
theorem ccell_subset_D4 {M : ℕ} (hM : 0 < M) {X Y X' Y' : ℤ} (h1 : inLens M X Y = true)
    (h2 : inLens M X' Y' = true) (h3 : pairOk M X Y X' Y' = true) :
    ccell M X Y X' Y' ⊆ shapeD4 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [inLens, pairOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
  have key : ∀ {a b : Pt} {x0 x1 y0 y1 : ℤ}, (x0 : ℝ) ≤ M * (a.1 - b.1) →
      M * (a.1 - b.1) ≤ x1 → (y0 : ℝ) ≤ M * (a.2 - b.2) → M * (a.2 - b.2) ≤ y1 →
      boxHi x0 x1 y0 y1 ≤ M * M → euclidDist a b ≤ 1 := by
    intro a b x0 x1 y0 y1 e1 e2 e3 e4 e5
    have := (box_dist e1 e2 e3 e4).2
    have e6 : ((boxHi x0 x1 y0 y1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : ((boxHi x0 x1 y0 y1 : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) := by exact_mod_cast e5
      push_cast at this
      nlinarith
    have : euclidDist a b ^ 2 ≤ 1 := by
      have := this.trans e6
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith [Real.sqrt_nonneg (BHHBounds.sqDist a b), show euclidDist a b ≥ 0 from
      Real.sqrt_nonneg _]
  rintro ⟨v, z⟩ ⟨⟨hvx, hvy⟩, ⟨hzx, hzy⟩⟩
  obtain ⟨a1, a2⟩ := sq_coord hM hvx
  obtain ⟨b1, b2⟩ := sq_coord hM hvy
  obtain ⟨c1, c2⟩ := sq_coord hM hzx
  obtain ⟨d1, d2⟩ := sq_coord hM hzy
  refine ⟨key (a := v) (b := (0, 0)) (x0 := X) (x1 := X + 1) (y0 := Y) (y1 := Y + 1)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) h1.1,
    key (a := v) (b := (1, 0)) (x0 := X - M) (x1 := X + 1 - M) (y0 := Y) (y1 := Y + 1)
      (by push_cast; linarith) (by push_cast; linarith) (by simp; linarith) (by simp; linarith)
      h1.2,
    key (a := z) (b := (0, 0)) (x0 := X') (x1 := X' + 1) (y0 := Y') (y1 := Y' + 1)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) h2.1,
    key (a := z) (b := (1, 0)) (x0 := X' - M) (x1 := X' + 1 - M) (y0 := Y') (y1 := Y' + 1)
      (by push_cast; linarith) (by push_cast; linarith) (by simp; linarith) (by simp; linarith)
      h2.2,
    key (a := v) (b := z) (x0 := X - X' - 1) (x1 := X - X' + 1) (y0 := Y - Y' - 1)
      (y1 := Y - Y' + 1) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) h3⟩

end Cells

section Cells2

open MeasureTheory Set

theorem measurable_dist_fst (b : Pt) : Measurable fun p : Pt × Pt => euclidDist p.1 b := by
  unfold euclidDist BHHBounds.sqDist
  exact (by fun_prop : Continuous fun p : Pt × Pt =>
    Real.sqrt ((p.1.1 - b.1) ^ 2 + (p.1.2 - b.2) ^ 2)).measurable

theorem measurable_dist_snd (b : Pt) : Measurable fun p : Pt × Pt => euclidDist p.2 b := by
  unfold euclidDist BHHBounds.sqDist
  exact (by fun_prop : Continuous fun p : Pt × Pt =>
    Real.sqrt ((p.2.1 - b.1) ^ 2 + (p.2.2 - b.2) ^ 2)).measurable

theorem measurable_dist_12 : Measurable fun p : Pt × Pt => euclidDist p.1 p.2 := by
  unfold euclidDist BHHBounds.sqDist
  exact (by fun_prop : Continuous fun p : Pt × Pt =>
    Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2)).measurable

theorem measurableSet_shapeD4 : MeasurableSet shapeD4 := by
  have e : shapeD4 = {p : Pt × Pt | euclidDist p.1 (0, 0) ≤ 1} ∩
      {p | euclidDist p.1 (1, 0) ≤ 1} ∩ {p | euclidDist p.2 (0, 0) ≤ 1} ∩
      {p | euclidDist p.2 (1, 0) ≤ 1} ∩ {p | euclidDist p.1 p.2 ≤ 1} := by
    ext p
    simp only [shapeD4, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [e]
  exact ((((measurableSet_le (measurable_dist_fst _) measurable_const).inter
    (measurableSet_le (measurable_dist_fst _) measurable_const)).inter
    (measurableSet_le (measurable_dist_snd _) measurable_const)).inter
    (measurableSet_le (measurable_dist_snd _) measurable_const)).inter
    (measurableSet_le measurable_dist_12 measurable_const)

/-- `sum_setIntegral_le` for a family indexed by pairs `(a, b)`, `a, b < m`. -/
theorem sum2_setIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {A : Set X} (m : ℕ) (t : ℕ → ℕ → Set X) (ht : ∀ a < m, ∀ b < m, MeasurableSet (t a b))
    (hdisj : ∀ a < m, ∀ b < m, ∀ a' < m, ∀ b' < m, (a, b) ≠ (a', b') →
      Disjoint (t a b) (t a' b'))
    (hsub : ∀ a < m, ∀ b < m, t a b ⊆ A) (hf : IntegrableOn f A μ)
    (h0 : ∀ᵐ x ∂(μ.restrict A), 0 ≤ f x) :
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∫ x in t a b, f x ∂μ ≤ ∫ x in A, f x ∂μ := by
  have key := sum_setIntegral_le (μ := μ) (f := f) (A := A) (Finset.range m ×ˢ Finset.range m)
    (fun ab : ℕ × ℕ => t ab.1 ab.2) (fun ab hab => ?_) (fun ab hab ab' hab' hne => ?_)
    (fun ab hab => ?_) hf h0
  · rw [Finset.sum_product] at key
    exact key
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
    exact ht _ (Finset.mem_range.mp h1) _ (Finset.mem_range.mp h2)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab')
    exact hdisj _ (Finset.mem_range.mp h1) _ (Finset.mem_range.mp h2) _
      (Finset.mem_range.mp h3) _ (Finset.mem_range.mp h4) hne
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
    exact hsub _ (Finset.mem_range.mp h1) _ (Finset.mem_range.mp h2)

theorem natSum_eq (k : ℕ) (f : ℕ → ℕ) : TSPCheck.Group4.natSum k f = ∑ a ∈ Finset.range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TSPCheck.Group4.natSum, ih, Finset.sum_range_succ]

theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ a ∈ Finset.range n, f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem list_flatMap_sum {β γ : Type*} (l : List β) (g : β → List γ) (φ : γ → ℝ) :
    ((l.flatMap g).map φ).sum = (l.map fun x => ((g x).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem list_filterMap_sum {β γ : Type*} (l : List β) (g : β → Option γ) (φ : γ → ℝ) :
    ((l.filterMap g).map φ).sum = (l.map fun x => (g x).elim 0 φ).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases h : g x with _ | y
    · simp [h, ih]
    · simp [h, ih]

theorem list_sum_comm {β γ : Type*} (l1 : List β) (l2 : List γ) (F : β → γ → ℝ) :
    (l1.map fun x => (l2.map (F x)).sum).sum =
      (l2.map fun y => (l1.map fun x => F x y).sum).sum := by
  induction l1 with
  | nil => simp
  | cons x l1 ih => simp [ih, List.sum_map_add]

end Cells2

/-! ### The value of a coarse cell (Proposition 8.47 for one cell) -/

section CellInt

open MeasureTheory Set TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


/-- The shape integrand of `W_def`. -/
noncomputable def gR (κ c : ℝ) (p : Pt × Pt) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 5 * chi4 κ c (spts r p) * Real.exp (-(r ^ 2 * U4 (shp p)))

theorem W_def_eq (κ c : ℝ) : W_def κ c = Real.pi / 2 * ∫ p in shapeD4, gR κ c p := rfl

/-- The real number that a bound with the finiteness flag bounds (`0` without the flag). -/
noncomputable def valF (p : α × Bool) : ℝ := if (W.finF p).2 then max (vl p.1) 0 else 0

theorem valF_nonneg (p : α × Bool) : 0 ≤ valF p := by
  unfold valF
  split_ifs <;> simp

theorem lo_valF (p : α × Bool) : Lo (W.finF p) (valF p) := by
  intro h
  have h' := h
  simp only [W.finF, Bool.and_eq_true] at h'
  refine ⟨h'.2, ?_⟩
  unfold valF
  simp only [h, ↓reduceIte]
  exact le_max_left _ _

theorem valF_le {p : α × Bool} {x : ℝ} (h : Lo p x) (hx : 0 ≤ x) : valF p ≤ x := by
  unfold valF
  split_ifs with hf
  · simp only [W.finF, Bool.and_eq_true] at hf
    exact max_le (h hf.1).2 hx
  · exact hx

/-- The real number of the cell sum (`cellSum` bounds it from below). -/
noncomputable def cellTarget (κα : α) (g : WGrid) (bs : List (W.Bin α)) (C : Idx) : ℝ :=
  (bs.map fun b => ((W.fineRecs κα g C).map fun R =>
    (R.nu : ℝ) * valF (W.fineL R b.sp b.sm)).sum *
    valF (Gamma.ipBinLo 7 (W.areaHi g.n C) (chk b.lo) (chk b.hi))).sum

theorem list_sum_nonneg {β : Type} {l : List β} {f : β → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx

theorem cellTarget_nonneg (κα : α) (g : WGrid) (bs : List (W.Bin α)) (C : Idx) :
    0 ≤ cellTarget κα g bs C :=
  list_sum_nonneg fun _ _ => mul_nonneg (list_sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (valF_nonneg _)) (valF_nonneg _)

theorem lo_nat (m : ℕ) : Lo (cDn (m : ℤ) 0 : α × Bool) (m : ℝ) := by
  simpa using lo_cDn (α := α) (m : ℤ) 0

/-- `cellSum` bounds `cellTarget` from below. -/
theorem cellSum_lo (κα : α) (g : WGrid) (bs : List (W.Bin α)) (C : Idx) :
    Lo (W.cellSum κα g bs C) (cellTarget κα g bs C) := by
  unfold W.cellSum
  dsimp only
  split_ifs with he
  · exact lo_zLo (cellTarget_nonneg κα g bs C)
  · refine lo_sumLoL _ _ bs fun b _ => ?_
    split_ifs
    · exact lo_zLo (mul_nonneg (list_sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (valF_nonneg _)) (valF_nonneg _))
    · exact lo_mul (lo_sumLoL _ _ _ fun R _ => lo_mul (lo_nat R.nu) (lo_valF _)
        (Nat.cast_nonneg _) (valF_nonneg _)) (lo_valF _)
        (list_sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (valF_nonneg _))
        (valF_nonneg _)

/-! #### The size intervals of `W.bins` -/

theorem mkBins_mem {c ratio rEnd : α} :
    ∀ (fuel : ℕ) (e : α), 0 < vl e → binsOk (mkBins c ratio rEnd fuel e) = true →
      ∀ b ∈ mkBins c ratio rEnd fuel e, 0 < vl b.lo ∧ vl b.lo ≤ vl b.hi ∧
        b.sp = divHi (chk (DirArith.neg c)) (chk b.lo) ∧
          b.sm = divLo (chk (DirArith.neg c)) (chk b.hi)
  | 0, _, _, _, b, hb => by simp [mkBins] at hb
  | k + 1, e, he, hok, b, hb => by
    simp only [mkBins] at hok hb
    split_ifs at hok hb with hE
    · simp at hb
    · simp only [binsOk, Bool.and_eq_true] at hok
      obtain ⟨-, -, hle⟩ := Elem.leC_spec hok.1
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨he, hle, rfl, rfl⟩
      · exact mkBins_mem k _ (he.trans_le hle) hok.2 b hb'

theorem U4_pos (x : Fin 4 → Pt) (h01 : euclidDist (x 0) (x 1) = 1) : 0 < U4 x := by
  unfold U4 area
  have hsub : cdisk (x 0) 1 ⊆ ⋃ i, cdisk (x i)
      (Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j)) := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simp only [cdisk, Set.mem_ofPred_eq] at hq ⊢
    exact hq.trans (h01 ▸ Finset.le_sup' (fun j => euclidDist (x 0) (x j)) (Finset.mem_univ 1))
  have hfin : volume (⋃ i, cdisk (x i)
      (Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => WP_N3a.volume_cdisk_ne_top _ _)
      (measure_iUnion_fintype_le _ _)
  have h1 := ENNReal.toReal_mono hfin (measure_mono hsub)
  have h2 : (volume (cdisk (x 0) 1)).toReal = Real.pi := by
    have := WP_N3a.area_cdisk_eq (x 0) (r := 1) zero_le_one
    simpa [area] using this
  rw [h2] at h1
  linarith [Real.pi_pos]


theorem U4_shp_pos (p : Pt × Pt) : 0 < U4 (shp p) := U4_pos _ (by simp [shp, dist_o_e])

/-- **The size integral at one shape**: for a shape of `𝒟₄` with six different distances in
the fine cell of the record `R`, and an upper bound `U` of `U₄`, the sum over the size intervals
of `ν`-free terms is at most `2 gR`. -/
theorem gR_lower {κα cα : α} {κ c : ℝ} (hκv : vl κα = κ) (hcv : vl cα = c)
    (hcf : DirArith.isFin cα = true) (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (hN : 0 < g.n * g.q) (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : binsOk (W.bins cα g) = true) {X Y X' Y' : ℤ} {R : W.FineRec α}
    (hR : W.fineRec κα (g.n * g.q) g.s X Y X' Y' = some R) {p : Pt × Pt} (hp : p ∈ shapeD4)
    (hd : Distinct6 (shp p)) (hv : p.1 ∈ sqN (g.n * g.q) X Y) (hz : p.2 ∈ sqN (g.n * g.q) X' Y')
    {U : α × Bool} (hU : Hi U (U4 (shp p))) :
    ((W.bins cα g).map fun b => valF (W.fineL R b.sp b.sm) *
      valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi))).sum / 2 ≤ gR κ c p := by
  set f := fun r : ℝ => r ^ 5 * chi4 κ c (spts r p) * Real.exp (-(r ^ 2 * U4 (shp p)))
  have hint : IntegrableOn f (Ioi 0) := integrableOn_W_size hκ hκ1 hc hp
  have h0 : ∀ r, 0 < r → 0 ≤ f r := fun r hr =>
    mul_nonneg (mul_nonneg (by positivity) (chi4_nonneg hκ hκ1 hc _)) (Real.exp_pos _).le
  have hUp := U4_shp_pos p
  have hneg : Hi (chk (DirArith.neg cα)) (-c) := by
    have := hi_chk (DirArith.neg cα)
    rwa [(DirArithModel.val_neg cα hcf).2, hcv] at this
  have hneg' : Lo (chk (DirArith.neg cα)) (-c) := by
    have := lo_chk (DirArith.neg cα)
    rwa [(DirArithModel.val_neg cα hcf).2, hcv] at this
  have hmem := mkBins_mem (c := cα) (ratio := (Ival.ofRat g.ratio : Ival α).lo)
    (rEnd := (Ival.ofRat g.rEnd : Ival α).hi) 100000 _ he0 hbok
  have key : ∀ b ∈ W.bins cα g, valF (W.fineL R b.sp b.sm) *
      valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi)) / 2 ≤
        ∫ r in Ioc (vl b.lo) (vl b.hi), f r := by
    intro b hb
    obtain ⟨hlo, hle, hsp, hsm⟩ := hmem b hb
    have hB : valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi)) ≤ IpBin 7 (U4 (shp p)) (vl b.lo)
        (some (vl b.hi)) :=
      valF_le (Gamma.ipBinLo_sound 7 hU (hi_chk b.lo) (lo_chk b.hi) hUp hlo.le hle)
        (Gamma.IpBin_nonneg 7 hUp hlo.le (by simpa using hle))
    have hχ : ∀ r ∈ Ioc (vl b.lo) (vl b.hi), r * valF (W.fineL R b.sp b.sm) ≤
        chi4 κ c (spts r p) := by
      intro r hr
      have hr0 : 0 < r := hlo.trans hr.1
      have hsp' : Hi b.sp (-c / r) := by
        rw [hsp]
        exact (hi_div hneg (lo_chk b.lo) (by linarith)).mono
          (div_le_div_of_nonneg_left (by linarith) hlo hr.1.le)
      have hsm' : Lo b.sm (-c / r) := by
        rw [hsm]
        exact (lo_div hneg' (hi_chk b.hi) (by linarith) (hlo.trans_le hle)).mono
          (div_le_div_of_nonneg_left (by linarith) hr0 hr.2)
      have hL := fineRec_sound hκv hκ hκ1 hc hr0 hN hR hp hd hv hz hsp' hsm'
      have := valF_le hL (div_nonneg (chi4_nonneg hκ hκ1 hc _) hr0.le)
      rw [le_div_iff₀ hr0] at this
      linarith
    have hb2 := bin_lower hUp hlo hle (valF_nonneg _) hχ
      (hint.mono_set fun r hr => hlo.trans hr.1)
    have : valF (W.fineL R b.sp b.sm) * valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi)) / 2 ≤
        valF (W.fineL R b.sp b.sm) * (IpBin 7 (U4 (shp p)) (vl b.lo) (some (vl b.hi)) / 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (valF_nonneg _)
    exact this.trans hb2
  have hsum := bins_integral (c := cα) (ratio := (Ival.ofRat g.ratio : Ival α).lo)
    (rEnd := (Ival.ofRat g.rEnd : Ival α).hi) hint h0 100000 _ he0 hbok
  have hmono : ∫ r in Ioi (vl (Ival.ofRat g.r0 : Ival α).lo), f r ≤ ∫ r in Ioi (0 : ℝ), f r :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun r hr => h0 r hr))
      (LE.le.eventuallySubset (Ioi_subset_Ioi he0.le))
  calc ((W.bins cα g).map fun b => valF (W.fineL R b.sp b.sm) *
        valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi))).sum / 2
      = ((W.bins cα g).map fun b => valF (W.fineL R b.sp b.sm) *
        valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi)) / 2).sum := by
        simp only [div_eq_mul_inv]
        rw [List.sum_map_mul_right]
    _ ≤ ((W.bins cα g).map fun b => ∫ r in Ioc (vl b.lo) (vl b.hi), f r).sum :=
        List.sum_le_sum key
    _ ≤ _ := hsum
    _ ≤ _ := hmono

end CellInt

section CellLower

open MeasureTheory Set TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


theorem hsq_sub {N s : ℕ} (hN : 0 < N) (hs : 0 < s) {X Y : ℤ} {a b : ℕ} (ha : a < s)
    (hb : b < s) : hsq (N * s) (X * s + a) (Y * s + b) ⊆ hsq N X Y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ha' : (a : ℝ) + 1 ≤ s := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ s := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rintro u ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  push_cast at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc (X : ℝ) / N = X * s / (N * s) := by field_simp
      _ ≤ (X * s + a) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ u.1 := h1
  · calc u.1 < (X * s + a + 1) / (N * s) := h2
      _ ≤ (X * s + s) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((X : ℝ) + 1) / N := by field_simp
  · calc (Y : ℝ) / N = Y * s / (N * s) := by field_simp
      _ ≤ (Y * s + b) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ u.2 := h3
  · calc u.2 < (Y * s + b + 1) / (N * s) := h4
      _ ≤ (Y * s + s) / (N * s) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((Y : ℝ) + 1) / N := by field_simp

theorem hsq_disjoint {N : ℕ} (hN : 0 < N) {X Y X2 Y2 : ℤ} (h : (X, Y) ≠ (X2, Y2)) :
    Disjoint (hsq N X Y) (hsq N X2 Y2) := by
  by_cases h1 : X = X2
  · have h2 : Y ≠ Y2 := fun h2 => h (by rw [h1, h2])
    exact disjoint_prod.mpr (Or.inr (Ico_disjoint_of_ne hN h2))
  · exact disjoint_prod.mpr (Or.inl (Ico_disjoint_of_ne hN h1))

theorem gR_nonneg {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (p : Pt × Pt) :
    0 ≤ gR κ c p :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr =>
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) 5) (chi4_nonneg hκ hκ1 hc _))
      (Real.exp_pos _).le

theorem gR_integrable {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    IntegrableOn (gR κ c) shapeD4 := integrableOn_W_shape hκ hκ1 hc

theorem ae_distinct6 : ∀ᵐ p : Pt × Pt, Distinct6 (shp p) :=
  ae_iff.mpr volume_not_distinct6

omit [DirArithModel α] in
theorem fineRec_nu {κα : α} {N s : ℕ} {X Y X' Y' : ℤ} {R : W.FineRec α}
    (hR : W.fineRec κα N s X Y X' Y' = some R) : R.nu = nu N s X Y X' Y' := by
  unfold W.fineRec at hR
  dsimp only at hR
  split_ifs at hR
  rw [← Option.some.inj hR]

/-- One sub-cell: on a sub-cell of `𝒟₄` the integral of `gR` is at least `vol · K` when `gR ≥ K`
at its points with six different distances. -/
theorem subcell_lower {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {M : ℕ} (hM : 0 < M)
    {X Y X' Y' : ℤ} (hD : hcell M X Y X' Y' ⊆ shapeD4) {K : ℝ}
    (hK : ∀ p ∈ hcell M X Y X' Y', Distinct6 (shp p) → K ≤ gR κ c p) :
    K * (1 / (M : ℝ)) ^ 4 ≤ ∫ p in hcell M X Y X' Y' ∩ shapeD4, gR κ c p := by
  rw [inter_eq_left.mpr hD]
  have hfin : volume (hcell M X Y X' Y') ≠ ⊤ := by
    intro htop
    have h := volume_hcell hM X Y X' Y'
    rw [htop, ENNReal.toReal_top] at h
    have : (0 : ℝ) < (1 / (M : ℝ)) ^ 4 := by positivity
    linarith
  calc K * (1 / (M : ℝ)) ^ 4 = ∫ _ in hcell M X Y X' Y', K := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_hcell hM]
        ring
    _ ≤ _ := setIntegral_mono_on_ae (integrableOn_const hfin)
        ((gR_integrable hκ hκ1 hc).mono_set hD) (measurableSet_hcell _ _ _ _ _)
        (ae_distinct6.mono fun p hp hmem => hK p hmem hp)


/-- The sum over the size intervals for the record `R` and the area bound `U`. -/
noncomputable def binSum (cα : α) (g : WGrid) (R : W.FineRec α) (U : α × Bool) : ℝ :=
  ((W.bins cα g).map fun b => valF (W.fineL R b.sp b.sm) *
    valF (Gamma.ipBinLo 7 U (chk b.lo) (chk b.hi))).sum

/-- **Lemma 8.45 and the bound of a fine cell**: `ν_F · (binSum / 2) · (n q s)⁻⁴` is at most the
integral of `gR` over the fine cell inside `𝒟₄`. -/
theorem fine_lower {κα cα : α} {κ c : ℝ} (hκv : vl κα = κ) (hcv : vl cα = c)
    (hcf : DirArith.isFin cα = true) (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s) (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : binsOk (W.bins cα g) = true) {X Y X' Y' : ℤ} {R : W.FineRec α}
    (hR : W.fineRec κα (g.n * g.q) g.s X Y X' Y' = some R) {U : α × Bool}
    (hU : ∀ p ∈ ccell (g.n * g.q) X Y X' Y' ∩ shapeD4, Hi U (U4 (shp p))) :
    (R.nu : ℝ) * (binSum cα g R U / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4) ≤
      ∫ p in hcell (g.n * g.q) X Y X' Y' ∩ shapeD4, gR κ c p := by
  set N := g.n * g.q with hNdef
  set s := g.s
  have hN : 0 < N := Nat.mul_pos hn hq
  have hM : 0 < N * s := Nat.mul_pos hN hs
  set K := binSum cα g R U / 2 * (1 / ((N * s : ℕ) : ℝ)) ^ 4 with hKdef
  have hint := gR_integrable hκ hκ1 hc
  have hnn : ∀ A : Set (Pt × Pt), ∀ᵐ x ∂(volume.restrict A), 0 ≤ gR κ c x := fun A =>
    Filter.Eventually.of_forall fun x => gR_nonneg hκ hκ1 hc x
  have hsubD : ∀ A : Set (Pt × Pt), IntegrableOn (gR κ c) (A ∩ shapeD4) :=
    fun A => hint.mono_set inter_subset_right
  have hmD : ∀ A : Set (Pt × Pt), MeasurableSet A → MeasurableSet (A ∩ shapeD4) :=
    fun A hA => hA.inter measurableSet_shapeD4
  rw [fineRec_nu hR]
  simp only [nu, natSum_eq]
  push_cast
  simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul]
  -- the slabs: a sub-square of `v` times the fine square of `z`
  refine le_trans (Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
    (?_ : _ ≤ ∫ p in (hsq (N * s) (X * s + a') (Y * s + b') ×ˢ hsq N X' Y') ∩ shapeD4,
      gR κ c p)) ?_
  · have ha := Finset.mem_range.mp ha'
    have hb := Finset.mem_range.mp hb'
    split_ifs with c1
    · refine le_trans (Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun b2 hb2 =>
        (?_ : _ ≤ ∫ p in hcell (N * s) (X * s + a') (Y * s + b') (X' * s + a2) (Y' * s + b2) ∩
          shapeD4, gR κ c p)) ?_
      · have ha2' := Finset.mem_range.mp ha2
        have hb2' := Finset.mem_range.mp hb2
        split_ifs with c2
        · simp only [Bool.and_eq_true] at c2
          have hD : hcell (N * s) (X * s + a') (Y * s + b') (X' * s + a2) (Y' * s + b2) ⊆
              shapeD4 :=
            (hcell_subset_ccell _ _ _ _ _).trans (ccell_subset_D4 hM c1 c2.1 c2.2)
          refine subcell_lower hκ hκ1 hc hM hD fun p hp hd => ?_
          have hpc := hcell_subset_ccell _ _ _ _ _ hp
          have hv : p.1 ∈ sqN N X Y := sq_sub hN hs ha hb hpc.1
          have hz : p.2 ∈ sqN N X' Y' := sq_sub hN hs ha2' hb2' hpc.2
          exact gR_lower hκv hcv hcf hκ hκ1 hc hN he0 hbok hR (hD hp) hd hv hz
            (hU p ⟨⟨hv, hz⟩, hD hp⟩)
        · exact setIntegral_nonneg (hmD _ (measurableSet_hcell _ _ _ _ _)) fun p _ =>
            gR_nonneg hκ hκ1 hc p
      · refine sum2_setIntegral_le s _ (fun a2 _ b2 _ => hmD _ (measurableSet_hcell _ _ _ _ _))
          (fun a2 _ b2 _ a3 _ b3 _ hne => ?_) (fun a2 ha2 b2 hb2 => ?_) (hsubD _) (hnn _)
        · refine Disjoint.mono inter_subset_left inter_subset_left
            (disjoint_prod.mpr (Or.inr (hsq_disjoint hM ?_)))
          intro h
          apply hne
          simp only [Prod.mk.injEq] at h ⊢
          omega
        · exact inter_subset_inter_left _ (prod_mono le_rfl (hsq_sub hN hs ha2 hb2))
    · exact setIntegral_nonneg ((measurableSet_Ico.prod measurableSet_Ico).prod
        (measurableSet_Ico.prod measurableSet_Ico) |>.inter measurableSet_shapeD4) fun p _ =>
          gR_nonneg hκ hκ1 hc p
  · refine sum2_setIntegral_le s _ (fun a _ b _ => hmD _ ((measurableSet_Ico.prod
      measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)))
      (fun a _ b _ a3 _ b3 _ hne => ?_) (fun a ha b hb => ?_) (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inl (hsq_disjoint hM ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · exact inter_subset_inter_left _ (prod_mono (hsq_sub hN hs ha hb) le_rfl)


/-- **Proposition 8.47 for one coarse cell**: `cellTarget · (n q s)⁻⁴ / 2` is at most the integral
of `gR` over the cell inside `𝒟₄`, when `areaHi` bounds `U₄` on the cell. -/
theorem cell_lower {κα cα : α} {κ c : ℝ} (hκv : vl κα = κ) (hcv : vl cα = c)
    (hcf : DirArith.isFin cα = true) (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s) (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : binsOk (W.bins cα g) = true) (C : Idx)
    (hU : ∀ p ∈ ccell g.n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4,
      Hi (W.areaHi g.n C : α × Bool) (U4 (shp p))) :
    cellTarget κα g (W.bins cα g) C * (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4) ≤
      ∫ p in ccell g.n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4, gR κ c p := by
  obtain ⟨i, j, k, l⟩ := C
  set q := g.q
  set N := g.n * q with hNdef
  have hN : 0 < N := Nat.mul_pos hn hq
  set U := (W.areaHi g.n (i, j, k, l) : α × Bool)
  have hint := gR_integrable hκ hκ1 hc
  have hnn : ∀ A : Set (Pt × Pt), ∀ᵐ x ∂(volume.restrict A), 0 ≤ gR κ c x := fun A =>
    Filter.Eventually.of_forall fun x => gR_nonneg hκ hκ1 hc x
  have hsubD : ∀ A : Set (Pt × Pt), IntegrableOn (gR κ c) (A ∩ shapeD4) :=
    fun A => hint.mono_set inter_subset_right
  -- rewrite the target as a sum over the fine cells
  have hT : cellTarget κα g (W.bins cα g) (i, j, k, l) =
      ((W.fineRecs κα g (i, j, k, l)).map fun R => (R.nu : ℝ) * binSum cα g R U).sum := by
    unfold cellTarget binSum
    simp only [← List.sum_map_mul_right]
    rw [list_sum_comm]
    congr 1
    apply List.map_congr_left
    intro R _
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro b _
    ring
  rw [hT]
  unfold W.fineRecs
  simp only [list_flatMap_sum, list_filterMap_sum, list_range_sum, Finset.sum_mul]
  -- each fine cell
  have hfine : ∀ a < q, ∀ b < q, ∀ a2 < q, ∀ b2 < q,
      (W.fineRec κα N g.s (q * i + a) (q * j + b) (q * k + a2) (q * l + b2)).elim 0
        (fun R => (R.nu : ℝ) * binSum cα g R U) *
          (1 / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4) ≤
        ∫ p in hcell N (q * i + a) (q * j + b) (q * k + a2) (q * l + b2) ∩ shapeD4, gR κ c p := by
    intro a ha b hb a2 ha2 b2 hb2
    rcases hR : W.fineRec κα N g.s (q * i + a) (q * j + b) (q * k + a2) (q * l + b2) with _ | R
    · simp only [Option.elim_none, zero_mul]
      exact setIntegral_nonneg ((measurableSet_hcell _ _ _ _ _).inter measurableSet_shapeD4)
        fun p _ => gR_nonneg hκ hκ1 hc p
    · simp only [Option.elim_some]
      have := fine_lower hκv hcv hcf hκ hκ1 hc hn hq hs he0 hbok hR (U := U) fun p hp => by
        refine hU p ⟨⟨?_, ?_⟩, hp.2⟩
        · have := hp.1.1
          rw [show (q : ℤ) * i + a = i * q + a by ring, show (q : ℤ) * j + b = j * q + b by ring]
            at this
          exact sq_sub hn hq ha hb this
        · have := hp.1.2
          rw [show (q : ℤ) * k + a2 = k * q + a2 by ring,
            show (q : ℤ) * l + b2 = l * q + b2 by ring] at this
          exact sq_sub hn hq ha2 hb2 this
      calc (R.nu : ℝ) * binSum cα g R U * (1 / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4)
          = (R.nu : ℝ) * (binSum cα g R U / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4) := by
            ring
        _ ≤ _ := this
  -- the two levels of fine squares
  refine le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    (?_ : _ ≤ ∫ p in (hsq N (q * i + a) (q * j + b) ×ˢ sqN g.n k l) ∩ shapeD4, gR κ c p)) ?_
  · have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    refine le_trans (Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun b2 hb2 =>
      hfine a ha' b hb' a2 (Finset.mem_range.mp ha2) b2 (Finset.mem_range.mp hb2)) ?_
    refine sum2_setIntegral_le q _ (fun a2 _ b2 _ => (measurableSet_hcell _ _ _ _ _).inter
      measurableSet_shapeD4) (fun a2 _ b2 _ a3 _ b3 _ hne => ?_) (fun a2 ha2 b2 hb2 => ?_)
      (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inr (hsq_disjoint hN ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine inter_subset_inter_left _ (prod_mono le_rfl ?_)
      intro z hz
      have := hsq_subset_sq _ _ _ hz
      rw [show (q : ℤ) * k + a2 = k * q + a2 by ring,
        show (q : ℤ) * l + b2 = l * q + b2 by ring] at this
      exact sq_sub hn hq ha2 hb2 this
  · refine sum2_setIntegral_le q _ (fun a _ b _ => ((measurableSet_Ico.prod
      measurableSet_Ico).prod (measurableSet_Icc.prod measurableSet_Icc)).inter
      measurableSet_shapeD4) (fun a _ b _ a3 _ b3 _ hne => ?_) (fun a ha b hb => ?_)
      (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inl (hsq_disjoint hN ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine inter_subset_inter_left _ (prod_mono ?_ le_rfl)
      intro v hv
      have := hsq_subset_sq _ _ _ hv
      rw [show (q : ℤ) * i + a = i * q + a by ring, show (q : ℤ) * j + b = j * q + b by ring]
        at this
      exact sq_sub hn hq ha hb this

end CellLower

/-! ### The area bound of a coarse cell (Lemma 8.44) -/

section Area

open MeasureTheory Set TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


/-- The reflection in the first axis. -/
def refl1 (q : Pt) : Pt := (q.1, -q.2)

theorem refl1_mp : MeasurePreserving refl1 volume volume := by
  rw [show refl1 = Prod.map id Neg.neg from rfl, Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem dist_refl1 (a b : Pt) : euclidDist (refl1 a) (refl1 b) = euclidDist a b := by
  simp only [euclidDist, BHHBounds.sqDist, refl1]
  ring_nf

theorem preimage_refl1_cdisk (p : Pt) (r : ℝ) : refl1 ⁻¹' cdisk p r = cdisk (refl1 p) r := by
  ext q
  simp only [Set.mem_preimage, cdisk, Set.mem_ofPred_eq]
  rw [← dist_refl1 q (refl1 p)]
  simp [refl1]

theorem area_union3_refl (r1 r2 R x y : ℝ) :
    area (cdisk ((0 : ℝ), (0 : ℝ)) r1 ∪ cdisk ((1 : ℝ), (0 : ℝ)) r2 ∪ cdisk (x, -y) R) =
      area (cdisk ((0 : ℝ), (0 : ℝ)) r1 ∪ cdisk ((1 : ℝ), (0 : ℝ)) r2 ∪ cdisk (x, y) R) := by
  unfold area
  rw [← refl1_mp.measure_preimage (((WP_N3a.measurableSet_cdisk _ _).union
    (WP_N3a.measurableSet_cdisk _ _)).union (WP_N3a.measurableSet_cdisk _ _)).nullMeasurableSet]
  simp only [preimage_union, preimage_refl1_cdisk, refl1, neg_zero, neg_neg]

theorem area_mono {A B : Set Pt} (h : A ⊆ B) (hB : volume B ≠ ⊤) : area A ≤ area B :=
  ENNReal.toReal_mono hB (measure_mono h)

theorem vol_union2_ne_top (p q : Pt) (r s : ℝ) : volume (cdisk p r ∪ cdisk q s) ≠ ⊤ :=
  measure_union_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (WP_N3a.volume_cdisk_ne_top _ _)

theorem vol_union3_ne_top (p q z : Pt) (r s t : ℝ) :
    volume (cdisk p r ∪ cdisk q s ∪ cdisk z t) ≠ ⊤ :=
  measure_union_ne_top (vol_union2_ne_top _ _ _ _) (WP_N3a.volume_cdisk_ne_top _ _)

/-- `u3Hi` bounds the union of the unit disks at `o`, `e₁` and the disk at `(cx, cy)`. -/
theorem u3Hi_sound (cx cy R : α) :
    Hi (W.u3Hi cx cy R) (area (cdisk ((0 : ℝ), (0 : ℝ)) 1 ∪ cdisk ((1 : ℝ), (0 : ℝ)) 1 ∪
      cdisk (vl cx, vl cy) (vl R))) := by
  unfold W.u3Hi
  dsimp only
  intro h
  simp only [withFlag, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hone : 1 ≤ vl (DirArith.ofDyadicUp (α := α) 1 0) := by
    simpa using DirArithModel.le_ofDyadicUp (α := α) 1 0 h1
  have hU := Union3.union3Hi_sound cx (if nonneg cy then cy else DirArith.neg cy)
    (DirArith.ofDyadicUp 1 0) (DirArith.ofDyadicUp 1 0) R h3
  refine ⟨hU.1, le_trans ?_ hU.2⟩
  have heq : area (cdisk ((0 : ℝ), (0 : ℝ)) (vl (DirArith.ofDyadicUp (α := α) 1 0)) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (vl (DirArith.ofDyadicUp (α := α) 1 0)) ∪
      cdisk (vl cx, vl (if nonneg cy then cy else DirArith.neg cy)) (vl R)) =
      area (cdisk ((0 : ℝ), (0 : ℝ)) (vl (DirArith.ofDyadicUp (α := α) 1 0)) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (vl (DirArith.ofDyadicUp (α := α) 1 0)) ∪
      cdisk (vl cx, vl cy) (vl R)) := by
    split_ifs
    · rfl
    · rw [(DirArithModel.val_neg cy h2).2, area_union3_refl]
  rw [heq]
  refine area_mono (union_subset_union (union_subset_union (fun q hq => ?_) fun q hq => ?_)
    le_rfl) (vol_union3_ne_top _ _ _ _ _ _)
  · simp only [cdisk, Set.mem_ofPred_eq] at hq ⊢
    linarith
  · simp only [cdisk, Set.mem_ofPred_eq] at hq ⊢
    linarith


theorem area_union_add_inter {A B : Set Pt} (hB : MeasurableSet B) (hA' : volume A ≠ ⊤)
    (hB' : volume B ≠ ⊤) : area (A ∪ B) + area (A ∩ B) = area A + area B := by
  unfold area
  rw [← ENNReal.toReal_add (measure_union_ne_top hA' hB')
    (ne_top_of_le_ne_top hA' (measure_mono inter_subset_left)), measure_union_add_inter A hB,
    ENNReal.toReal_add hA' hB']

/-- `|A ∪ B| ≤ |A| + |B| - |B ∩ S|` for `S ⊆ A`. -/
theorem area_union_le {A B S : Set Pt} (hB : MeasurableSet B) (hA' : volume A ≠ ⊤)
    (hB' : volume B ≠ ⊤) (hS : S ⊆ A) : area (A ∪ B) ≤ area A + area B - area (B ∩ S) := by
  have h1 := area_union_add_inter hB hA' hB'
  have h2 : area (B ∩ S) ≤ area (A ∩ B) :=
    area_mono (fun q hq => ⟨hS hq.2, hq.1⟩) (ne_top_of_le_ne_top hA' (measure_mono
      inter_subset_left))
  linarith

theorem centre_sound (t : ℤ) {N : ℕ} {u : ℝ} (hu : u ∈ Icc ((t : ℝ) / N) (((t : ℝ) + 1) / N)) :
    Hi (W.centre t N : α × (α × Bool)).2 |u - vl (W.centre t N : α × (α × Bool)).1| := by
  unfold W.centre
  dsimp only
  set cc : α := (Ival.div (Ival.ofInt (2 * t + 1)) (Ival.ofNat (2 * N))).lo
  have h1 : Encl (W.coordIv t N : Ival α) ((t : ℝ) / N) := (Encl.ofInt t).div (Encl.ofNat N)
  have h2 : Encl (W.coordIv (t + 1) N : Ival α) (((t + 1 : ℤ) : ℝ) / N) :=
    (Encl.ofInt (t + 1)).div (Encl.ofNat N)
  have h3 := ((h1.sub (Encl.point cc)).abs.max (h2.sub (Encl.point cc)).abs)
  refine (Elem.lo_hi_of_encl h3).2.mono ?_
  push_cast
  obtain ⟨hu1, hu2⟩ := hu
  rcases le_total u (vl cc) with h | h
  · rw [abs_of_nonpos (by linarith)]
    exact le_max_of_le_left (by rw [abs_sub_comm]; exact (by linarith : -(u - vl cc) ≤
      vl cc - (t : ℝ) / N).trans (le_abs_self _))
  · rw [abs_of_nonneg (by linarith)]
    exact le_max_of_le_right ((by linarith : u - vl cc ≤ ((t : ℝ) + 1) / N - vl cc).trans
      (le_abs_self _))

theorem dist_centre {v : Pt} {i j : ℤ} {N : ℕ} (hv : v ∈ sqN N i j) :
    Hi (sqrtHi (addHi (mulHi (W.centre i N : α × (α × Bool)).2 (W.centre i N).2)
      (mulHi (W.centre j N : α × (α × Bool)).2 (W.centre j N).2)))
      (euclidDist v (vl (W.centre i N : α × (α × Bool)).1,
        vl (W.centre j N : α × (α × Bool)).1)) := by
  have hx := centre_sound (α := α) i hv.1
  have hy := centre_sound (α := α) j hv.2
  have := hi_sqrt (hi_add (hi_mul hx hx (abs_nonneg _) (abs_nonneg _))
    (hi_mul hy hy (abs_nonneg _) (abs_nonneg _))) (by positivity)
  refine this.mono (le_of_eq ?_)
  unfold euclidDist BHHBounds.sqDist
  congr 1
  rw [abs_mul_abs_self, abs_mul_abs_self]
  ring


theorem distHi {a b c d : α} :
    Hi ((Union3.distIv (Ival.point a) (Ival.point b) (Ival.point c) (Ival.point d)).hi,
      (Union3.distIv (Ival.point a) (Ival.point b) (Ival.point c) (Ival.point d)).ok)
      (euclidDist (vl a, vl b) (vl c, vl d)) :=
  (Elem.lo_hi_of_encl (Union3.distIv_sound (Encl.point a) (Encl.point b) (Encl.point c)
    (Encl.point d))).2

theorem distHi0 {a b : α} :
    Hi ((Union3.distIv (Ival.point a) (Ival.point b) Ival.zero Ival.zero).hi,
      (Union3.distIv (Ival.point a) (Ival.point b) Ival.zero Ival.zero).ok)
      (euclidDist (vl a, vl b) ((0 : ℝ), (0 : ℝ))) :=
  (Elem.lo_hi_of_encl (Union3.distIv_sound (p := (vl a, vl b)) (q := ((0 : ℝ), (0 : ℝ)))
    (Encl.point a) (Encl.point b) Encl.zero Encl.zero)).2

theorem distHi1 {a b : α} :
    Hi ((Union3.distIv (Ival.point a) (Ival.point b) Ival.one Ival.zero).hi,
      (Union3.distIv (Ival.point a) (Ival.point b) Ival.one Ival.zero).ok)
      (euclidDist (vl a, vl b) ((1 : ℝ), (0 : ℝ))) :=
  (Elem.lo_hi_of_encl (Union3.distIv_sound (p := (vl a, vl b)) (q := ((1 : ℝ), (0 : ℝ)))
    (Encl.point a) (Encl.point b) Encl.one Encl.zero)).2

/-- Lower bound of `max_B |B̂ ∩ B|` for the disk `B̂ = B(ĉ, R)` and the three disks
`B(o,1)`, `B(e₁,1)`, `B(ĉ', R')` (the terms `lv`, `lz` of `areaHi`). -/
theorem lensMax_lo (cx cy dx dy R R' : α) {ρ : α × Bool}
    (hρ : Hi ρ (euclidDist (vl cx, vl cy) (vl dx, vl dy))) :
    Lo (maxLoL [Lens.lensLo (chk R) (cDn 1 0)
        ((Union3.distIv (Ival.point cx) (Ival.point cy) Ival.zero Ival.zero).hi,
          (Union3.distIv (Ival.point cx) (Ival.point cy) Ival.zero Ival.zero).ok),
      Lens.lensLo (chk R) (cDn 1 0)
        ((Union3.distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero).hi,
          (Union3.distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero).ok),
      Lens.lensLo (chk R) (chk R') ρ])
      (max (area (cdisk (vl cx, vl cy) (vl R) ∩ cdisk ((0 : ℝ), (0 : ℝ)) 1))
        (max (area (cdisk (vl cx, vl cy) (vl R) ∩ cdisk ((1 : ℝ), (0 : ℝ)) 1))
          (area (cdisk (vl cx, vl cy) (vl R) ∩ cdisk (vl dx, vl dy) (vl R'))))) := by
  refine lo_maxLoL (by simp) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · refine (Lens.lensLo_sound (lo_chk R) lo_one distHi0 (BHHBounds.euclidDist_nonneg _ _)).mono ?_
    rw [← area_cdisk_inter]
    exact le_max_left _ _
  · refine (Lens.lensLo_sound (lo_chk R) lo_one distHi1 (BHHBounds.euclidDist_nonneg _ _)).mono ?_
    rw [← area_cdisk_inter]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (Lens.lensLo_sound (lo_chk R) (lo_chk R') hρ
      (BHHBounds.euclidDist_nonneg _ _)).mono ?_
    rw [← area_cdisk_inter]
    exact (le_max_right _ _).trans (le_max_right _ _)


/-- The four disks of `U₄` lie in `B(o,1) ∪ B(e₁,1) ∪ B(ĉ_v, R_v) ∪ B(ĉ_z, R_z)` when
`μ_v + |v - ĉ_v| ≤ R_v` and `μ_z + |z - ĉ_z| ≤ R_z`. -/
theorem U4_subset {p : Pt × Pt} (hp : p ∈ shapeD4) {cv cz : Pt} {Rv Rz : ℝ}
    (hv : ∀ j, dm (shp p) 2 j + euclidDist p.1 cv ≤ Rv)
    (hz : ∀ j, dm (shp p) 3 j + euclidDist p.2 cz ≤ Rz) :
    (⋃ i, cdisk (shp p i) (Finset.univ.sup' Finset.univ_nonempty fun j =>
      euclidDist (shp p i) (shp p j))) ⊆
      cdisk ((0 : ℝ), (0 : ℝ)) 1 ∪ cdisk ((1 : ℝ), (0 : ℝ)) 1 ∪ cdisk cv Rv ∪ cdisk cz Rz := by
  have hm := shp_max hp
  rw [dm_shp_01] at hm
  intro q hq
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  simp only [cdisk, Set.mem_ofPred_eq] at hi
  have hsup : ∀ b : ℝ, (∀ j, euclidDist (shp p i) (shp p j) ≤ b) →
      euclidDist q (shp p i) ≤ b := fun b hb =>
    hi.trans (Finset.sup'_le _ _ fun j _ => hb j)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsup hi ⊢
  · exact Or.inl (Or.inl (Or.inl (hsup 1 fun j => hm 0 j)))
  · exact Or.inl (Or.inl (Or.inr (hsup 1 fun j => by
      have := hm j 1
      rw [dm_symm] at this
      exact this)))
  · refine Or.inl (Or.inr ?_)
    simp only [cdisk, Set.mem_ofPred_eq]
    have h1 := hsup (Rv - euclidDist p.1 cv) fun j => by
      have := hv j
      unfold dm at this
      linarith
    have := BHHBounds.euclidDist_triangle q p.1 cv
    rw [show shp p 2 = p.1 from rfl] at h1
    linarith
  · refine Or.inr ?_
    simp only [cdisk, Set.mem_ofPred_eq]
    have h1 := hsup (Rz - euclidDist p.2 cz) fun j => by
      have := hz j
      unfold dm at this
      linarith
    have := BHHBounds.euclidDist_triangle q p.2 cz
    rw [show shp p 3 = p.2 from rfl] at h1
    linarith


/-- **Lemma 8.44 on a coarse cell**: `areaHi` bounds `U₄` on the cell inside `𝒟₄`. -/
theorem areaHi_sound {n : ℕ} (hn : 0 < n) (C : Idx) :
    ∀ p ∈ ccell n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4,
      Hi (W.areaHi n C : α × Bool) (U4 (shp p)) := by
  obtain ⟨i, j, k, l⟩ := C
  rintro p ⟨⟨hv, hz⟩, hD⟩
  have hDI := dists_ok hn hD hv hz
  have nn := dm_nonneg (shp p)
  have s := dm_symm (shp p)
  unfold W.areaHi
  dsimp only
  set D := W.dists n i j k l
  set vx := (W.centre i n : α × (α × Bool))
  set vy := (W.centre j n : α × (α × Bool))
  set zx := (W.centre k n : α × (α × Bool))
  set zy := (W.centre l n : α × (α × Bool))
  set dv := sqrtHi (addHi (mulHi vx.2 vx.2) (mulHi vy.2 vy.2))
  set dz := sqrtHi (addHi (mulHi zx.2 zx.2) (mulHi zy.2 zy.2))
  set mv := W.maxHi2 (W.lamHi D.h02 n : α × Bool) (W.maxHi2 (W.lamHi D.h12 n) (W.lamHi D.h23 n))
  set mz := W.maxHi2 (W.lamHi D.h03 n : α × Bool) (W.maxHi2 (W.lamHi D.h13 n) (W.lamHi D.h23 n))
  set Rv := addHi mv dv
  set Rz := addHi mz dz
  set cv : Pt := (vl vx.1, vl vy.1)
  set cz : Pt := (vl zx.1, vl zy.1)
  have hdv : Hi dv (euclidDist p.1 cv) := dist_centre hv
  have hdz : Hi dz (euclidDist p.2 cz) := dist_centre hz
  have l02 := lamHi_sound (α := α) hn (nn 0 2) hDI.h02
  have l12 := lamHi_sound (α := α) hn (nn 1 2) hDI.h12
  have l23 := lamHi_sound (α := α) hn (nn 2 3) hDI.h23
  have l03 := lamHi_sound (α := α) hn (nn 0 3) hDI.h03
  have l13 := lamHi_sound (α := α) hn (nn 1 3) hDI.h13
  have mv0 : Hi mv (dm (shp p) 0 2) := hi_maxHi2_left l02
  have mv1 : Hi mv (dm (shp p) 1 2) := hi_maxHi2_right (hi_maxHi2_left l12)
  have mv3 : Hi mv (dm (shp p) 2 3) := hi_maxHi2_right (hi_maxHi2_right l23)
  have mz0 : Hi mz (dm (shp p) 0 3) := hi_maxHi2_left l03
  have mz1 : Hi mz (dm (shp p) 1 3) := hi_maxHi2_right (hi_maxHi2_left l13)
  have mz2 : Hi mz (dm (shp p) 2 3) := hi_maxHi2_right (hi_maxHi2_right l23)
  intro hflag
  simp only [withFlag, Bool.and_eq_true] at hflag
  obtain ⟨⟨⟨⟨hRv, hRz⟩, -⟩, -⟩, hmin⟩ := hflag
  have hmv : mv.2 = true := by
    simp only [Rv, addHi, Bool.and_eq_true] at hRv
    exact hRv.1.1
  have hmz : mz.2 = true := by
    simp only [Rz, addHi, Bool.and_eq_true] at hRz
    exact hRz.1.1
  have hRv' : ∀ j, dm (shp p) 2 j + euclidDist p.1 cv ≤ vl Rv.1 := by
    have h := (hi_add (hi_self mv0) hdv) hRv
    have e0 := (mv0 hmv).2
    have e1 := (mv1 hmv).2
    have e3 := (mv3 hmv).2
    have hm : ∀ j, dm (shp p) 2 j ≤ vl mv.1 := fun j => by
      fin_cases j
      · rw [s]; exact e0
      · rw [s]; exact e1
      · exact le_trans (le_of_eq (dist_self _)) ((nn 0 2).trans e0)
      · exact e3
    intro j
    linarith [hm j, h.2]
  have hRz' : ∀ j, dm (shp p) 3 j + euclidDist p.2 cz ≤ vl Rz.1 := by
    have h := (hi_add (hi_self mz0) hdz) hRz
    have e0 := (mz0 hmz).2
    have e1 := (mz1 hmz).2
    have e2 := (mz2 hmz).2
    have hm : ∀ j, dm (shp p) 3 j ≤ vl mz.1 := fun j => by
      fin_cases j
      · rw [s]; exact e0
      · rw [s]; exact e1
      · rw [s]; exact e2
      · exact le_trans (le_of_eq (dist_self _)) ((nn 0 3).trans e0)
    intro j
    linarith [hm j, h.2]
  have hsub := U4_subset hD hRv' hRz'
  set B0 := cdisk ((0 : ℝ), (0 : ℝ)) 1
  set B1 := cdisk ((1 : ℝ), (0 : ℝ)) 1
  set Bv := cdisk cv (vl Rv.1)
  set Bz := cdisk cz (vl Rz.1)
  have mB : ∀ (c : Pt) (r : ℝ), MeasurableSet (cdisk c r) := WP_N3a.measurableSet_cdisk
  have fB : ∀ (c : Pt) (r : ℝ), volume (cdisk c r) ≠ ⊤ := WP_N3a.volume_cdisk_ne_top
  have f3 : ∀ (c : Pt) (r : ℝ), volume (B0 ∪ B1 ∪ cdisk c r) ≠ ⊤ := fun c r =>
    vol_union3_ne_top _ _ _ _ _ _
  have hU4 : U4 (shp p) ≤ area (B0 ∪ B1 ∪ Bv ∪ Bz) :=
    area_mono hsub (measure_union_ne_top (f3 cv (vl Rv.1)) (fB cz (vl Rz.1)))
  have hA1 : U4 (shp p) ≤ area (B0 ∪ B1 ∪ Bv) + area Bz - max (area (Bz ∩ B0))
      (max (area (Bz ∩ B1)) (area (Bz ∩ Bv))) := by
    refine hU4.trans ?_
    have h0 := area_union_le (S := B0) (mB cz (vl Rz.1)) (f3 cv (vl Rv.1)) (fB cz (vl Rz.1))
      (fun q hq => Or.inl (Or.inl hq))
    have h1 := area_union_le (S := B1) (mB cz (vl Rz.1)) (f3 cv (vl Rv.1)) (fB cz (vl Rz.1))
      (fun q hq => Or.inl (Or.inr hq))
    have h2 := area_union_le (S := Bv) (mB cz (vl Rz.1)) (f3 cv (vl Rv.1)) (fB cz (vl Rz.1))
      (fun q hq => Or.inr hq)
    have hm : max (area (Bz ∩ B0)) (max (area (Bz ∩ B1)) (area (Bz ∩ Bv))) ≤
        area (B0 ∪ B1 ∪ Bv) + area Bz - area (B0 ∪ B1 ∪ Bv ∪ Bz) :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hA2 : U4 (shp p) ≤ area (B0 ∪ B1 ∪ Bz) + area Bv - max (area (Bv ∩ B0))
      (max (area (Bv ∩ B1)) (area (Bv ∩ Bz))) := by
    have e : B0 ∪ B1 ∪ Bv ∪ Bz = B0 ∪ B1 ∪ Bz ∪ Bv := by
      ext q
      simp only [Set.mem_union]
      tauto
    rw [e] at hU4
    refine hU4.trans ?_
    have h0 := area_union_le (S := B0) (mB cv (vl Rv.1)) (f3 cz (vl Rz.1)) (fB cv (vl Rv.1))
      (fun q hq => Or.inl (Or.inl hq))
    have h1 := area_union_le (S := B1) (mB cv (vl Rv.1)) (f3 cz (vl Rz.1)) (fB cv (vl Rv.1))
      (fun q hq => Or.inl (Or.inr hq))
    have h2 := area_union_le (S := Bz) (mB cv (vl Rv.1)) (f3 cz (vl Rz.1)) (fB cv (vl Rv.1))
      (fun q hq => Or.inr hq)
    have hm : max (area (Bv ∩ B0)) (max (area (Bv ∩ B1)) (area (Bv ∩ Bz))) ≤
        area (B0 ∪ B1 ∪ Bz) + area Bv - area (B0 ∪ B1 ∪ Bz ∪ Bv) :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have hA3 : U4 (shp p) ≤ area (B0 ∪ B1 ∪ Bv) + area (B0 ∪ B1 ∪ Bz) - area (B0 ∪ B1) := by
    have e : B0 ∪ B1 ∪ Bv ∪ Bz ⊆ (B0 ∪ B1 ∪ Bv) ∪ (B0 ∪ B1 ∪ Bz) := by
      intro q hq
      simp only [Set.mem_union] at hq ⊢
      tauto
    refine (hU4.trans (area_mono e (measure_union_ne_top (f3 cv (vl Rv.1))
      (f3 cz (vl Rz.1))))).trans ?_
    have h := area_union_add_inter (((mB (0, 0) 1).union (mB (1, 0) 1)).union
      (mB cz (vl Rz.1))) (f3 cv (vl Rv.1)) (f3 cz (vl Rz.1))
    have h' : area (B0 ∪ B1) ≤ area ((B0 ∪ B1 ∪ Bv) ∩ (B0 ∪ B1 ∪ Bz)) :=
      area_mono (fun q hq => ⟨Or.inl hq, Or.inl hq⟩)
        (ne_top_of_le_ne_top (f3 cv _) (measure_mono Set.inter_subset_left))
    linarith
  have hUv := u3Hi_sound (α := α) vx.1 vy.1 Rv.1
  have hUz := u3Hi_sound (α := α) zx.1 zy.1 Rz.1
  have hlz := lensMax_lo (α := α) zx.1 zy.1 vx.1 vy.1 Rz.1 Rv.1 (by
    have := distHi (a := vx.1) (b := vy.1) (c := zx.1) (d := zy.1)
    exact this.mono (le_of_eq (dist_comm _ _)))
  have hlv := lensMax_lo (α := α) vx.1 vy.1 zx.1 zy.1 Rv.1 Rz.1 distHi
  have hU2 : Lo (subLo (addLo piLo piLo) (Lens.lensHi (cUp 1 0) (cUp 1 0) (cDn 1 0)) : α × Bool)
      (area (B0 ∪ B1)) := by
    refine (lo_sub (lo_add piLo_sound piLo_sound) (Lens.lensHi_sound hi_one hi_one lo_one)).mono
      (le_of_eq ?_)
    rw [WP_N3b.area_union2_cdisk _ _ zero_le_one zero_le_one, dist_o_e]
    ring
  have hB1 := hi_sub (hi_add hUv (Union3.diskHi_sound Rz.1 cz)) hlz
  have hB2 := hi_sub (hi_add hUz (Union3.diskHi_sound Rv.1 cv)) hlv
  have hB3 := hi_sub (hi_add hUv hUz) hU2
  exact hi_min (hB1.mono hA1) (hi_min (hB2.mono hA2) (hB3.mono hA3)) hmin

end Area

end

end TSPConstant.WP_N9
