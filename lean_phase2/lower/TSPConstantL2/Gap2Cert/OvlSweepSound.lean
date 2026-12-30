/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlRaySound

/-!
# Soundness of the overlap checker: the sets of one disc in one sector

For `discRel`, `relOf` and `spOf` of `TSPCheckL2/Gap2/OvlGeom.lean`, in every model
`DirArithModel` that passes `constOK`, for a sector `[ψ_q, ψ_{q+1}]` of a valid table:

* `spOf_sure`: every ray point `x_c + r e(ψ)` with `r` in the sure interval lies in the disc;
* `spOf_poss`: every ray point in the disc has `r` in the possible interval;
* `sectorOK_spec`: what `sectorOK` certifies about the table angles.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl
open TSPConstantL2.Overlap (ed disc smulPt ePt rayPt bDot quadSet ed_sq ed_nonneg
  ray_mem_disc_of_quad quad_of_ray_mem_disc)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-- The real centre of a checker disc. -/
def cen (d : Disc α) : ℝ × ℝ := (vl d.cx, vl d.cy)

/-- Every ray point with `r` in the interval `I` and direction in `[ψ_a, ψ_b]` lies in `C`. -/
def SureRay (C : Set (ℝ × ℝ)) (xc : ℝ × ℝ) (ψa ψb : ℝ) (I : RIv α) : Prop :=
  I.ok = true → ∀ r ∈ Icc (vl I.lo) (vl I.hi), ∀ ψ ∈ Icc ψa ψb, rayPt xc (ePt ψ) r ∈ C

/-- Every ray point in `C` with direction in `[ψ_a, ψ_b]` has `r` in the interval `I`. -/
def PossRay (C : Set (ℝ × ℝ)) (xc : ℝ × ℝ) (ψa ψb : ℝ) (I : RIv α) : Prop :=
  I.ok = true → ∀ ψ ∈ Icc ψa ψb, ∀ r, 0 ≤ r → rayPt xc (ePt ψ) r ∈ C →
    r ∈ Icc (vl I.lo) (vl I.hi)

/-- The table `CS` encloses `cos` and `sin` of the angles `ang`. -/
def TableOK (ang : Array α) (CS : Array (Ival α × Ival α)) : Prop :=
  ∀ j < CS.size, Encl (CS.getD j badE).1 (Real.cos (vl (ang.getD j zeroDn))) ∧
    Encl (CS.getD j badE).2 (Real.sin (vl (ang.getD j zeroDn)))

/-- **The sector table encloses `cos` and `sin` of its angles.** -/
theorem tableOK_of_map (ang : Array α) : TableOK ang (ang.map fun a => (cosPt a, sinPt a)) := by
  intro j hj
  rw [Array.size_map] at hj
  have e : (ang.map fun a => (cosPt a, sinPt a)).getD j badE =
      (cosPt (ang.getD j zeroDn), sinPt (ang.getD j zeroDn)) := by
    simp [Array.getD, hj]
  rw [e]
  exact ⟨cosPt_encl _, sinPt_encl _⟩

theorem sectorTable_ok (m : ℕ) : TableOK (sectorTable (α := α) m).1 (sectorTable m).2 :=
  tableOK_of_map _

/-! ## `disc_rel` -/

section Rel

variable {d : Disc α} {x0 y0 : α}

theorem lo_sqB {b : α × Bool} (fb : b.2 = true → fin b.1 = true) :
    Lo (mulLo b b) (vl b.1 ^ 2) := by
  by_cases h : nonneg b.1 = true
  · exact (lo_mul (lo_self fb) (lo_self fb) (nonneg_spec h).2 (nonneg_spec h).2).mono
      (le_of_eq (sq _).symm)
  · unfold mulLo
    rw [if_neg (by simp [h])]
    exact lo_zLo (sq_nonneg _)

theorem discRel_n2 :
    Encl ((((Ival.point d.cx).sub (Ival.point x0)).sqr).add
      (((Ival.point d.cy).sub (Ival.point y0)).sqr)) (ed (cen d) (vl x0, vl y0) ^ 2) :=
  ((((Encl.point d.cx).sub (Encl.point x0)).sqr).add
    (((Encl.point d.cy).sub (Encl.point y0)).sqr)).congr (by rw [ed_sq]; rfl)

theorem discRel_plo (hfR : d.R.2 = true → fin d.R.1 = true) :
    Lo (discRel d x0 y0).plo (ed (cen d) (vl x0, vl y0) ^ 2 - vl d.R.1 ^ 2) := by
  simp only [discRel]
  exact lo_sub (lo_of_encl discRel_n2) (hi_sqB hfR)

theorem discRel_phi (hfR : d.R.2 = true → fin d.R.1 = true) :
    Hi (discRel d x0 y0).phi (ed (cen d) (vl x0, vl y0) ^ 2 - vl d.R.1 ^ 2) := by
  simp only [discRel]
  exact hi_sub (hi_of_encl discRel_n2) (lo_lo0 (lo_sqB hfR) (sq_nonneg _))

theorem discRel_nh :
    Hi (discRel d x0 y0).nh
      (Real.sqrt ((vl d.cx - vl x0) ^ 2 + (vl d.cy - vl y0) ^ 2)) := by
  simp only [discRel]
  exact hi_sqrt (hi_of_encl ((((Encl.point d.cx).sub (Encl.point x0)).sqr).add
    (((Encl.point d.cy).sub (Encl.point y0)).sqr))) (by positivity)

theorem bDot_cen (ψ : ℝ) :
    bDot (cen d) (vl x0, vl y0) ψ = bv (vl d.cx - vl x0) (vl d.cy - vl y0) ψ := rfl

theorem endsOK_of {ang : Array α} {CS : Array (Ival α × Ival α)} (hT : TableOK ang CS) (q : ℕ) :
    EndsOK (bEnds (discRel d x0 y0) CS) q (vl d.cx - vl x0) (vl d.cy - vl y0)
      (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn)) := by
  have hx : Encl (discRel d x0 y0).dx (vl d.cx - vl x0) := (Encl.point _).sub (Encl.point _)
  have hy : Encl (discRel d x0 y0).dy (vl d.cy - vl y0) := (Encl.point _).sub (Encl.point _)
  obtain ⟨a1, a2⟩ := bEnds_getD (j := q) hx hy (hT q)
  obtain ⟨a3, a4⟩ := bEnds_getD (j := q + 1) hx hy (hT (q + 1))
  exact ⟨a1, a2, a3, a4⟩

end Rel

/-! ## The sets of one disc in one sector -/

theorem sureIv_noflag {b p : α × Bool} (h : ¬ (b.2 = true ∧ p.2 = true)) :
    sureIv b p = RIv.emp := by
  unfold sureIv
  rw [if_pos (by cases hb : b.2 <;> cases hp : p.2 <;> simp_all)]

theorem possIv_flags {b p : α × Bool} (h : (possIv b p).ok = true) :
    b.2 = true ∧ p.2 = true := by
  by_contra hc
  unfold possIv at h
  rw [if_pos (by cases hb : b.2 <;> cases hp : p.2 <;> simp_all)] at h
  simp at h

theorem emp_icc_empty {r : ℝ} (hok : (RIv.emp : RIv α).ok = true)
    (hr : r ∈ Icc (vl (RIv.emp : RIv α).lo) (vl (RIv.emp : RIv α).hi)) : False := by
  obtain ⟨-, -, h⟩ := emp_in (α := α) ∅ hok
  exact h hr

/-- **The sure set of a disc in a sector.** -/
theorem spOf_sure (hC : constOK α = true) {ang : Array α} {CS : Array (Ival α × Ival α)}
    (hT : TableOK ang CS) {x0 y0 : α} {d : Disc α} (hfR : d.R.2 = true → fin d.R.1 = true)
    (hR0 : d.empty = false → 0 ≤ vl d.R.1) {q : ℕ}
    (hab : vl (ang.getD q zeroDn) ≤ vl (ang.getD (q + 1) zeroDn))
    (hw : vl (ang.getD (q + 1) zeroDn) - vl (ang.getD q zeroDn) ≤ 3) :
    SureRay (dsk d) (vl x0, vl y0) (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn))
      (spOf (relOf x0 y0 CS d) q).sure := by
  unfold relOf
  split_ifs with he
  · intro hok r hr
    exact (emp_icc_empty hok hr).elim
  · simp only [Bool.not_eq_true] at he
    simp only [spOf]
    intro hok r hr ψ hψ
    have hE := endsOK_of (d := d) (x0 := x0) (y0 := y0) hT q
    have hbl : ∀ ψ ∈ Icc (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn)),
        Lo (sectorB (bEnds (discRel d x0 y0) CS) q (discRel d x0 y0).nh).1
          (bv (vl d.cx - vl x0) (vl d.cy - vl y0) ψ) :=
      fun ψ hψ => sectorB_lo hE discRel_nh hψ.1 hψ.2 hw
    by_cases hf : (sectorB (bEnds (discRel d x0 y0) CS) q (discRel d x0 y0).nh).1.2 = true ∧
      (discRel d x0 y0).phi.2 = true
    · have fb := ((hbl _ ⟨le_rfl, hab⟩) hf.1).1
      have fp := ((discRel_phi (x0 := x0) (y0 := y0) hfR) hf.2).1
      obtain ⟨-, -, hsub⟩ := sureIv_in hC (fun _ => fb) (fun _ => fp) hok
      have hq := hsub hr
      have hb := ((hbl ψ hψ) hf.1).2
      have hk := ((discRel_phi (x0 := x0) (y0 := y0) hfR) hf.2).2
      rw [← bDot_cen] at hb
      unfold cen at hk hb
      exact ray_mem_disc_of_quad (hR0 he) hb ⟨hq.1, by linarith [hq.2]⟩
    · rw [sureIv_noflag hf] at hok hr
      exact (emp_icc_empty hok hr).elim

/-- **The possible set of a disc in a sector.** -/
theorem spOf_poss (hC : constOK α = true) {ang : Array α} {CS : Array (Ival α × Ival α)}
    (hT : TableOK ang CS) {x0 y0 : α} {d : Disc α} (hfR : d.R.2 = true → fin d.R.1 = true)
    (he : d.empty = false) {q : ℕ}
    (hw : vl (ang.getD (q + 1) zeroDn) - vl (ang.getD q zeroDn) ≤ 3) :
    PossRay (dsk d) (vl x0, vl y0) (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn))
      (spOf (relOf x0 y0 CS d) q).poss := by
  unfold relOf
  rw [if_neg (by simp [he])]
  simp only [spOf]
  intro hok ψ hψ r hr0 hray
  have hE := endsOK_of (d := d) (x0 := x0) (y0 := y0) hT q
  obtain ⟨hbf, hpf⟩ := possIv_flags hok
  have hbu := (sectorB_hi hE discRel_nh hψ.1 hψ.2 hw) hbf
  have hk := ((discRel_plo (x0 := x0) (y0 := y0) hfR) hpf)
  obtain ⟨-, -, hsub⟩ := possIv_out hC (fun _ => hbu.1) (fun _ => hk.1) hok
  have hb := hbu.2
  rw [← bDot_cen] at hb
  have hk2 := hk.2
  unfold cen at hk2 hb
  by_cases hR : 0 ≤ vl d.R.1
  · have hq := quad_of_ray_mem_disc hR hb hr0 hray
    exact hsub ⟨hq.1, by linarith [hq.2, hk2]⟩
  · exfalso
    have := ed_nonneg (rayPt (vl x0, vl y0) (ePt ψ) r) (cen d)
    have h2 : ed (rayPt (vl x0, vl y0) (ePt ψ) r) (cen d) ≤ vl d.R.1 := hray
    linarith

/-! ## The sector table -/

/-- What `sectorOK` certifies. -/
theorem sectorOK_spec (hC : constOK α = true) {ang : Array α} (h : sectorOK ang = true) :
    2 ≤ ang.size ∧
      (∀ k < ang.size - 1, vl (ang.getD k zeroDn) < vl (ang.getD (k + 1) zeroDn) ∧
        vl (ang.getD (k + 1) zeroDn) - vl (ang.getD k zeroDn) ≤ 3 ∧
        fin (ang.getD k zeroDn) = true ∧ fin (ang.getD (k + 1) zeroDn) = true) ∧
      -Real.pi ≤ vl (ang.getD 1 zeroDn) ∧ vl (ang.getD (ang.size - 2) zeroDn) ≤ Real.pi ∧
      vl (ang.getD 0 zeroDn) = -vl (piH : α) ∧ vl (ang.getD (ang.size - 1) zeroDn) = vl (piH : α) := by
  obtain ⟨-, -, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  have nL := (DirArithModel.val_neg (piL : α) fpL).2
  have nH := (DirArithModel.val_neg (piH : α) fpH).2
  simp only [sectorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hall⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨hs, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 hall k (List.mem_range.2 hk)
    simp only [Bool.and_eq_true] at this
    obtain ⟨a1, a2⟩ := this
    obtain ⟨f1, f2, v1⟩ := ltC_spec a1
    obtain ⟨f3, f4, v2⟩ := leC_spec a2
    have := DirArithModel.le_subUp _ _ f2 f1 f3
    have := DirArithModel.ofDyadicDn_le (α := α) 3 0 f4
    norm_num at this
    exact ⟨v1, by linarith, f1, f2⟩
  · have := (leC_spec h1).2.2; rw [nL] at this; linarith
  · have := (leC_spec h2).2.2; linarith
  · have a := (leC_spec h3).2.2; have b := (leC_spec h4).2.2; rw [nH] at a b; linarith
  · have a := (leC_spec h5).2.2; have b := (leC_spec h6).2.2; linarith

/-! ## Sectors, folds and one accumulator of the sweep -/

section Fields

open TSPConstantL2.Overlap (sectorSet argPt ed_triangle measurableSet_sectorSet sector_area_ge
  sector_area_le volume_ne_top_of_ed_le)

theorem sectorSet_union {xc : ℝ × ℝ} {a b c : ℝ} {J : Set ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    sectorSet xc a b J ∪ sectorSet xc b c J = sectorSet xc a c J := by
  ext y
  simp only [sectorSet, mem_union, mem_setOf_eq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3.trans hbc⟩
    · exact ⟨h1, lt_of_le_of_lt hab h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases h : argPt (y - xc) ≤ b
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, lt_of_not_ge h, h3⟩

theorem sectorSet_disj {xc : ℝ × ℝ} {a b c : ℝ} {J : Set ℝ} :
    Disjoint (sectorSet xc a b J) (sectorSet xc b c J) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, -, h1⟩ ⟨-, h2, -⟩
  exact absurd h1 (not_le.2 h2)

theorem sectorSet_full (xc : ℝ × ℝ) (g : ℝ) :
    sectorSet xc (-Real.pi) Real.pi (Icc 0 g) = disc xc g := by
  ext y
  simp only [sectorSet, mem_setOf_eq, disc, mem_Icc, argPt]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨ed_nonneg _ _, h⟩, Complex.neg_pi_lt_arg _,
    Complex.arg_le_pi _⟩⟩

theorem vol_ne_top_near {xc : ℝ × ℝ} {g : ℝ} {T : Set (ℝ × ℝ)} (hT : ∀ y ∈ T, ed y xc ≤ g) :
    volume T ≠ ⊤ :=
  volume_ne_top_of_ed_le (ρ1 := g + ed xc (0, 0)) fun y hy =>
    (ed_triangle y xc (0, 0)).trans (by linarith [hT y hy])

theorem mono_of_succ (f : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, f k ≤ f (k + 1)) :
    ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

theorem sum_sectors {xc : ℝ × ℝ} {g : ℝ} {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) (ψ : ℕ → ℝ)
    (N : ℕ) (hψ : ∀ i j, i ≤ j → j ≤ N → ψ i ≤ ψ j) :
    ∀ n ≤ N, ∑ q ∈ Finset.range n, volume.real (sectorSet xc (ψ q) (ψ (q + 1)) (Icc 0 g) ∩ W) =
      volume.real (sectorSet xc (ψ 0) (ψ n) (Icc 0 g) ∩ W) := by
  have fin' : ∀ a b, volume (sectorSet xc a b (Icc 0 g) ∩ W) ≠ ⊤ := fun a b =>
    vol_ne_top_near (g := g) fun y hy => hy.1.1.2
  intro n hn
  induction n with
  | zero =>
    have e : sectorSet xc (ψ 0) (ψ 0) (Icc 0 g) = ∅ := by
      ext y
      simp only [sectorSet, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    rw [Finset.sum_range_zero, e, empty_inter, measureReal_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega), ← sectorSet_union (hψ 0 n (Nat.zero_le n) (by omega))
      (hψ n (n + 1) (Nat.le_succ n) hn), union_inter_distrib_right,
      measureReal_union (sectorSet_disj.mono inter_subset_left inter_subset_left)
        ((measurableSet_sectorSet xc _ _ measurableSet_Icc).inter hW) (fin' _ _) (fin' _ _)]

/-- The table angles clamped to `[-π, π]`: the real sector ends. -/
def clampPi (x : ℝ) : ℝ := max (-Real.pi) (min Real.pi x)

theorem clampPi_mono {a b : ℝ} (h : a ≤ b) : clampPi a ≤ clampPi b :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clampPi_sub {a b : ℝ} (h : a ≤ b) : clampPi b - clampPi a ≤ b - a := by
  have := Real.pi_pos
  unfold clampPi
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clampPi_ge (a : ℝ) : -Real.pi ≤ clampPi a := le_max_left _ _

theorem clampPi_le (a : ℝ) : clampPi a ≤ Real.pi :=
  max_le (by linarith [Real.pi_pos]) (min_le_left _ _)

theorem clampPi_of_le {a : ℝ} (h : a ≤ -Real.pi) : clampPi a = -Real.pi := by
  unfold clampPi
  exact max_eq_left ((min_le_right _ _).trans h)

theorem clampPi_of_ge {a : ℝ} (h : Real.pi ≤ a) : clampPi a = Real.pi := by
  unfold clampPi
  rw [min_eq_left h]
  exact max_eq_right (by linarith [Real.pi_pos])

theorem Ioc_clampPi {a b : ℝ} : Ioc (clampPi a) (clampPi b) ⊆ Icc a b := by
  intro ψ ⟨h1, h2⟩
  have := Real.pi_pos
  unfold clampPi at h1 h2
  simp only [max_def, min_def] at h1 h2
  constructor <;> split_ifs at h1 h2 <;> linarith

theorem fold_lo {β : Type} (F : β → ℕ → β) (get : β → α × Bool) (init : β) (T : ℕ → ℝ)
    (N : ℕ) (hT : ∀ q < N, 0 ≤ T q) (h0 : Lo (get init) 0)
    (hs : ∀ A q V, q < N → Lo (get A) V → 0 ≤ V → Lo (get (F A q)) (V + T q)) :
    Lo (get ((List.range N).foldl F init)) (∑ q ∈ Finset.range N, T q) := by
  suffices h : ∀ n ≤ N, Lo (get ((List.range n).foldl F init)) (∑ q ∈ Finset.range n, T q) ∧
      0 ≤ ∑ q ∈ Finset.range n, T q from (h N le_rfl).1
  intro n hn
  induction n with
  | zero => exact ⟨by simpa using h0, by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact ⟨hs _ n _ (by omega) h1 h2, add_nonneg h2 (hT n (by omega))⟩

theorem fold_hi {β : Type} (F : β → ℕ → β) (get : β → α × Bool) (init : β) (T : ℕ → ℝ)
    (N : ℕ) (h0 : Hi (get init) 0)
    (hs : ∀ A q V, q < N → Hi (get A) V → Hi (get (F A q)) (V + T q)) :
    Hi (get ((List.range N).foldl F init)) (∑ q ∈ Finset.range N, T q) := by
  suffices h : ∀ n ≤ N, Hi (get ((List.range n).foldl F init)) (∑ q ∈ Finset.range n, T q) from
    h N le_rfl
  intro n hn
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact hs _ n _ (by omega) (ih (by omega))

/-! ### `meas` on lists of at most two intervals -/

/-- The radii of the flagged intervals of `J`. -/
def excl (J : List (RIv α)) : Set ℝ := {r | ∃ I ∈ J, I.ok = true ∧ r ∈ rIcc I}

/-- The radial set measured by `meas lo hi J`. -/
def realS (lo hi : α × Bool) (J : List (RIv α)) : Set ℝ := Icc (vl lo.1) (vl hi.1) \ excl J

/-- All flags that `meas lo hi J false` needs. -/
def FlagsOK (lo hi : α × Bool) (J : List (RIv α)) : Prop :=
  lo.2 = true ∧ hi.2 = true ∧ ∀ I ∈ J, I.ok = true

theorem excl_cons (I : RIv α) (J : List (RIv α)) :
    excl (I :: J) = {r | I.ok = true ∧ r ∈ rIcc I} ∪ excl J := by
  ext r
  simp only [excl, List.mem_cons, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨I', h1 | h1, h2, h3⟩
    · subst h1; exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨I', h1, h2, h3⟩
  · rintro (⟨h2, h3⟩ | ⟨I', h1, h2, h3⟩)
    · exact ⟨I, Or.inl rfl, h2, h3⟩
    · exact ⟨I', Or.inr h1, h2, h3⟩

theorem excl_nil : excl ([] : List (RIv α)) = ∅ := by
  ext r; simp [excl]

theorem measurableSet_excl (J : List (RIv α)) : MeasurableSet (excl J) := by
  induction J with
  | nil => rw [excl_nil]; exact MeasurableSet.empty
  | cons I J ih =>
    rw [excl_cons]
    refine MeasurableSet.union ?_ ih
    by_cases h : I.ok = true
    · simp only [h, true_and, setOf_mem_eq]
      exact measurableSet_Icc
    · simp [h]

theorem measurableSet_realS (lo hi : α × Bool) (J : List (RIv α)) :
    MeasurableSet (realS lo hi J) :=
  measurableSet_Icc.diff (measurableSet_excl J)

theorem excl_one {I : RIv α} (h : I.ok = true) : excl [I] = rIcc I := by
  rw [excl_cons, excl_nil, union_empty]; ext r; simp [h]

theorem excl_one' (I : RIv α) : excl [I] = sIcc I := by
  rw [excl_cons, excl_nil, union_empty]; ext r; simp [sIcc, rIcc]

theorem excl_two {I1 I2 : RIv α} (h1 : I1.ok = true) (h2 : I2.ok = true) :
    excl [I1, I2] = rIcc I1 ∪ rIcc I2 := by
  rw [excl_cons, excl_one h2]; ext r; simp [h1]

open Classical in
/-- The value that `meas lo hi J false` bounds from below. -/
def measY (lo hi : α × Bool) (J : List (RIv α)) : ℝ :=
  if FlagsOK lo hi J then IR (realS lo hi J) else 0

theorem measY_nonneg (lo hi : α × Bool) (J : List (RIv α)) : 0 ≤ measY lo hi J := by
  unfold measY
  split_ifs
  · exact IR_nonneg _ (measurableSet_realS lo hi J)
  · exact le_rfl

theorem measY_eq {lo hi : α × Bool} {J : List (RIv α)} (h : FlagsOK lo hi J) :
    measY lo hi J = IR (realS lo hi J) := by
  unfold measY; rw [if_pos h]

theorem meas_lo_gen (hC : constOK α = true) (lo hi : α × Bool) (J : List (RIv α))
    (hJ : J.length ≤ 2) : Lo (meas lo hi J false) (measY lo hi J) := by
  match J, hJ with
  | [], _ =>
    refine meas_lo0' hC lo hi (measY_nonneg _ _ _) fun h1 h2 => ?_
    rw [measY_eq ⟨h1, h2, by simp⟩, realS, excl_nil, diff_empty]
  | [I], _ =>
    refine meas_lo1' hC lo hi I (measY_nonneg _ _ _) fun h1 h2 h3 => ?_
    rw [measY_eq ⟨h1, h2, by simp [h3]⟩, realS, excl_one h3]
  | [I1, I2], _ =>
    refine meas_lo2' hC lo hi I1 I2 (measY_nonneg _ _ _) fun h1 h2 h3 h4 => ?_
    rw [measY_eq ⟨h1, h2, by simp [h3, h4]⟩, realS, excl_two h3 h4]

theorem meas_hi_gen (hC : constOK α = true) (lo hi : α × Bool) (J : List (RIv α))
    (hJ : J.length ≤ 2) : Hi (meas lo hi J true) (IR (realS lo hi J)) := by
  match J, hJ with
  | [], _ =>
    refine meas_hi0' hC lo hi fun _ _ => ?_
    rw [realS, excl_nil, diff_empty]
  | [I], _ =>
    refine meas_hi1' hC lo hi I fun _ _ => ?_
    rw [realS, excl_one']
  | [I1, I2], _ =>
    refine meas_hi2' hC lo hi I1 I2 fun _ _ h3 h4 => ?_
    rw [realS, excl_two h3 h4]

theorem meas_flag_hi (lo hi : α × Bool) (J : List (RIv α)) (hJ : J.length ≤ 2)
    (h : (meas lo hi J true).2 = true) : lo.2 = true ∧ hi.2 = true := by
  match J, hJ with
  | [], _ =>
    simp only [meas, ↓reduceIte] at h
    exact ringU_flag h
  | [I], _ =>
    simp only [meas, ↓reduceIte, subHi, addHi, negB, Bool.and_eq_true] at h
    exact ringU_flag h.1.1
  | [I1, I2], _ =>
    simp only [meas, ↓reduceIte, subHi, addHi, negB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hA, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ringU_flag hA

theorem IR_le_half {S : Set ℝ} {g : ℝ} (hg : 0 ≤ g) (hS : S ⊆ Icc 0 g) : IR S ≤ g ^ 2 / 2 := by
  have h := IR_mono hS (subset_refl _) measurableSet_Icc
  rw [IR_Icc, max_eq_left hg, max_self, max_eq_left hg] at h
  simpa using h

/-! ### One accumulator -/

theorem low_step' (b : Bool) {v wl m : α × Bool} {V w Y : ℝ} (hv : Lo v V) (hV : 0 ≤ V)
    (hwl : Lo wl w) (hw : 0 ≤ w) (hm : Lo m Y) (hY : 0 ≤ Y) :
    Lo (if b then addL v (mulL wl m) else v) (V + if b then w * Y else 0) := by
  cases b
  · simpa using hv
  · simp only [↓reduceIte]
    exact lo_addL hv (lo_mulL hwl hm hw hY) hV (mul_nonneg hw hY)

variable {ang : Array α}

/-- **One lower accumulator of `sweep_v`.** If every ray point with `r` in the measured radial
set lies in `W`, the accumulator with the sliver correction is a lower bound of
`|B(x_c, g_s) ∩ W|`. -/
theorem lowField (hC : constOK α = true) (hA : sectorOK ang = true) {β : Type}
    (F : β → ℕ → β) (get : β → α × Bool) (init : β) (h0 : get init = zLo) (gsPos : Bool)
    (gs : α × Bool) (lowOK : ℕ → Bool) (lo hi : ℕ → α × Bool) (J : ℕ → List (RIv α))
    (hJ : ∀ q, (J q).length ≤ 2)
    (hF : ∀ A q, get (F A q) = if lowOK q then addL (get A)
      (mulL (lo0 (chk (subDn (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))))
        (meas (lo q) (hi q) (J q) false)) else get A)
    (hok : ∀ q, lowOK q = true → gsPos = true)
    (hgs : gsPos = true → gs.2 = true ∧ fin gs.1 = true ∧ 0 ≤ vl gs.1)
    (hlo : ∀ q, (lo q).2 = true → 0 ≤ vl (lo q).1)
    (hhi : ∀ q, (hi q).2 = true → vl (hi q).1 ≤ vl gs.1)
    {xc : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hray : ∀ q < ang.size - 1, lowOK q = true → FlagsOK (lo q) (hi q) (J q) →
      ∀ ψ ∈ Icc (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn)),
      ∀ r ∈ realS (lo q) (hi q) (J q), 0 < r → rayPt xc (ePt ψ) r ∈ W) :
    Lo (if gsPos then lo0 (subLo (get ((List.range (ang.size - 1)).foldl F init))
        (mulHi (chk (subUp piH piL)) (mulHi gs gs)))
      else get ((List.range (ang.size - 1)).foldl F init))
      (volume.real (disc xc (vl gs.1) ∩ W)) := by
  obtain ⟨-, z0, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  obtain ⟨hs2, hinc, -, -, h0a, hma⟩ := sectorOK_spec hC hA
  set m := ang.size - 1 with hm
  set ψ : ℕ → ℝ := fun q => vl (ang.getD q zeroDn) with hψdef
  set ψ' : ℕ → ℝ := fun q => clampPi (ψ q) with hψ'def
  set g := vl gs.1 with hgdef
  have hmono : ∀ i j, i ≤ j → j ≤ m → ψ i ≤ ψ j :=
    mono_of_succ ψ m fun k hk => (hinc k hk).1.le
  have hm' : ang.size - 2 + 1 = m := by omega
  have hψ0 : ψ' 0 = -Real.pi := clampPi_of_le (by simp only [hψdef, h0a]; linarith)
  have hψm : ψ' m = Real.pi := clampPi_of_ge (by simp only [hψdef, hma]; linarith)
  set T : ℕ → ℝ := fun q => if lowOK q then (ψ (q + 1) - ψ q) * measY (lo q) (hi q) (J q) else 0
    with hTdef
  have hT0 : ∀ q < m, 0 ≤ T q := fun q hq => by
    simp only [hTdef]
    split_ifs
    · exact mul_nonneg (by linarith [(hinc q hq).1]) (measY_nonneg _ _ _)
    · exact le_rfl
  -- the fold is a lower bound of `∑ T`
  have hfold : Lo (get ((List.range m).foldl F init)) (∑ q ∈ Finset.range m, T q) := by
    refine fold_lo F get init T m hT0 (by rw [h0]; exact lo_zLo le_rfl) fun A q V hq hv hV => ?_
    rw [hF]
    obtain ⟨hlt, -, fa, fb⟩ := hinc q hq
    have hw : 0 ≤ ψ (q + 1) - ψ q := by linarith
    have hwl : Lo (lo0 (chk (subDn (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))))
        (ψ (q + 1) - ψ q) :=
      lo_lo0 (lo_chk_of fun hf => DirArithModel.subDn_le _ _ fb fa hf) hw
    have hstep := low_step' (lowOK q) hv hV hwl hw (meas_lo_gen hC (lo q) (hi q) (J q) (hJ q))
      (measY_nonneg _ _ _)
    simpa only [hTdef] using hstep
  -- each term is at most the sector area plus the overlap of the end sectors
  have hTle : ∀ q < m, lowOK q = true → T q ≤ volume.real (sectorSet xc (ψ' q) (ψ' (q + 1))
      (Icc 0 g) ∩ W) + ((ψ (q + 1) - ψ q) - (ψ' (q + 1) - ψ' q)) * (g ^ 2 / 2) := by
    intro q hq hl
    obtain ⟨hlt, -, -, -⟩ := hinc q hq
    have hg0 : 0 ≤ g := ((hgs (hok q hl)).2.2)
    have he : 0 ≤ (ψ (q + 1) - ψ q) - (ψ' (q + 1) - ψ' q) := by
      have := clampPi_sub hlt.le; simp only [hψ'def]; linarith
    have hψ'q : ψ' q ≤ ψ' (q + 1) := clampPi_mono hlt.le
    simp only [hTdef, hl, ↓reduceIte]
    by_cases hf : FlagsOK (lo q) (hi q) (J q)
    · rw [measY_eq hf]
      have hsub : realS (lo q) (hi q) (J q) ⊆ Icc 0 g := fun r hr =>
        ⟨(hlo q hf.1).trans hr.1.1, hr.1.2.trans (hhi q hf.2.1)⟩
      have hY := IR_le_half hg0 hsub
      have hY0 := IR_nonneg _ (measurableSet_realS (lo q) (hi q) (J q))
      have harea := sector_area_ge (xc := xc) (clampPi_ge _) hψ'q (clampPi_le _)
        (measurableSet_realS (lo q) (hi q) (J q)) hsub (fun r hr => hr.2) (W := W)
        fun ψ0 hψ0 r hr hr0 => hray q hq hl hf ψ0 (Ioc_clampPi hψ0) r hr hr0
      have e : (ψ (q + 1) - ψ q) * IR (realS (lo q) (hi q) (J q)) =
          (ψ' (q + 1) - ψ' q) * IR (realS (lo q) (hi q) (J q)) +
          ((ψ (q + 1) - ψ q) - (ψ' (q + 1) - ψ' q)) * IR (realS (lo q) (hi q) (J q)) := by ring
      rw [e]
      exact add_le_add harea (mul_le_mul_of_nonneg_left hY he)
    · unfold measY
      rw [if_neg hf, mul_zero]
      exact add_nonneg measureReal_nonneg (mul_nonneg he (by positivity))
  -- the sum of the sector areas
  have hsum := sum_sectors (xc := xc) (g := g) hW ψ' m
    (fun i j hij hj => clampPi_mono (hmono i j hij hj)) m le_rfl
  rw [hψ0, hψm, sectorSet_full] at hsum
  have htel1 := Finset.sum_range_sub ψ m
  have htel2 := Finset.sum_range_sub ψ' m
  by_cases hg : gsPos = true
  · obtain ⟨hgs2, fgs, hg0⟩ := hgs hg
    have hTs : ∑ q ∈ Finset.range m, T q ≤ volume.real (disc xc g ∩ W) +
        (vl (piH : α) - Real.pi) * g ^ 2 := by
      have h1 : ∑ q ∈ Finset.range m, T q ≤ ∑ q ∈ Finset.range m,
          (volume.real (sectorSet xc (ψ' q) (ψ' (q + 1)) (Icc 0 g) ∩ W) +
            ((ψ (q + 1) - ψ q) - (ψ' (q + 1) - ψ' q)) * (g ^ 2 / 2)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq' := Finset.mem_range.1 hq
        by_cases hl : lowOK q = true
        · exact hTle q hq' hl
        · have e : T q = 0 := by simp only [hTdef]; simp [hl]
          rw [e]
          have hlt := (hinc q hq').1
          have := clampPi_sub hlt.le
          exact add_nonneg measureReal_nonneg (mul_nonneg (by simp only [hψ'def]; linarith)
            (by positivity))
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, htel1, htel2, hsum,
        hψ0, hψm] at h1
      simp only [hψdef, h0a, hma] at h1
      nlinarith [sq_nonneg g]
    have hsl : Hi (mulHi (chk (subUp piH piL)) (mulHi gs gs))
        ((vl (piH : α) - vl (piL : α)) * (g * g)) :=
      hi_mul (hi_chk_of fun hf => DirArithModel.le_subUp _ _ fpH fpL hf)
        (hi_mul (hi_self fun _ => fgs) (hi_self fun _ => fgs) hg0 hg0)
        (by linarith) (mul_nonneg hg0 hg0)
    rw [if_pos hg]
    refine lo_lo0 ((lo_sub hfold hsl).mono ?_) measureReal_nonneg
    nlinarith [sq_nonneg g]
  · have hT : ∑ q ∈ Finset.range m, T q = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hl : lowOK q = false := by
        cases h : lowOK q
        · rfl
        · exact absurd (hok q h) hg
      simp only [hTdef]; simp [hl]
    rw [if_neg hg]
    rw [hT] at hfold
    exact hfold.mono measureReal_nonneg

/-- **One upper accumulator of `sweep_v`.** If every ray point in `W` with `0 < r ≤ g_e` has `r`
in the measured radial set, the accumulator is an upper bound of `|B(x_c, g_e) ∩ W|`. -/
theorem upField (hC : constOK α = true) (hA : sectorOK ang = true) {β : Type}
    (F : β → ℕ → β) (get : β → α × Bool) (init : β) (h0 : get init = zHi)
    (ge : α × Bool) (upOK : ℕ → Bool) (lo hi : ℕ → α × Bool) (J : ℕ → List (RIv α))
    (hJ : ∀ q, (J q).length ≤ 2)
    (hF : ∀ A q, get (F A q) =
      if upOK q then addHi (get A) (mulHi (chk (subUp (ang.getD (q + 1) zeroDn)
        (ang.getD q zeroDn))) (meas (lo q) (hi q) (J q) true))
      else ((addHi (get A) (mulHi (chk (subUp (ang.getD (q + 1) zeroDn)
        (ang.getD q zeroDn))) (meas (lo q) (hi q) (J q) true))).1, false))
    {xc : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hray : ∀ q < ang.size - 1, upOK q = true → (lo q).2 = true → (hi q).2 = true →
      ∀ ψ ∈ Icc (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn)),
      ∀ r, 0 < r → r ≤ vl ge.1 → rayPt xc (ePt ψ) r ∈ W → r ∈ realS (lo q) (hi q) (J q)) :
    Hi (get ((List.range (ang.size - 1)).foldl F init)) (volume.real (disc xc (vl ge.1) ∩ W)) := by
  obtain ⟨-, z0, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  obtain ⟨hs2, hinc, -, -, h0a, hma⟩ := sectorOK_spec hC hA
  set m := ang.size - 1 with hm
  set ψ : ℕ → ℝ := fun q => vl (ang.getD q zeroDn) with hψdef
  set ψ' : ℕ → ℝ := fun q => clampPi (ψ q) with hψ'def
  set g := vl ge.1 with hgdef
  have hmono : ∀ i j, i ≤ j → j ≤ m → ψ i ≤ ψ j :=
    mono_of_succ ψ m fun k hk => (hinc k hk).1.le
  have hψ0 : ψ' 0 = -Real.pi := clampPi_of_le (by simp only [hψdef, h0a]; linarith)
  have hψm : ψ' m = Real.pi := clampPi_of_ge (by simp only [hψdef, hma]; linarith)
  set U : ℕ → ℝ := fun q => volume.real (sectorSet xc (ψ' q) (ψ' (q + 1)) (Icc 0 g) ∩ W)
    with hUdef
  have hfold : Hi (get ((List.range m).foldl F init)) (∑ q ∈ Finset.range m, U q) := by
    refine fold_hi F get init U m (by rw [h0]; exact hi_zHi le_rfl) fun A q V hq hv => ?_
    rw [hF]
    obtain ⟨hlt, -, fa, fb⟩ := hinc q hq
    have hw : 0 ≤ ψ (q + 1) - ψ q := by linarith
    cases hu : upOK q
    · intro h; simp at h
    · simp only [↓reduceIte]
      intro hf
      have hf' := hf
      simp only [addHi, mulHi, Bool.and_eq_true] at hf'
      obtain ⟨hl, hh⟩ := meas_flag_hi (lo q) (hi q) (J q) (hJ q) hf'.1.2.1.2
      have hwu : Hi (chk (subUp (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))) (ψ (q + 1) - ψ q) :=
        hi_chk_of fun hf => DirArithModel.le_subUp _ _ fb fa hf
      have hY0 := IR_nonneg _ (measurableSet_realS (lo q) (hi q) (J q))
      have hr := hi_add hv (hi_mul hwu (meas_hi_gen hC (lo q) (hi q) (J q) (hJ q)) hw hY0)
      refine (hr.mono (add_le_add le_rfl ?_)) hf
      have hψ'q : ψ' q ≤ ψ' (q + 1) := clampPi_mono hlt.le
      have harea := sector_area_le (xc := xc) (clampPi_ge _) hψ'q (clampPi_le _)
        (measurableSet_realS (lo q) (hi q) (J q)) (measurableSet_Icc (a := (0 : ℝ)) (b := g))
        (fun r hr => hr.2) (W := W)
        fun ψ0 hψ0 r (hr : r ∈ Icc 0 g) hr0 hW' => hray q hq hu hl hh ψ0 (Ioc_clampPi hψ0) r hr0 hr.2 hW'
      have hIR : IR (realS (lo q) (hi q) (J q) ∩ Icc 0 g) ≤ IR (realS (lo q) (hi q) (J q)) :=
        IR_mono inter_subset_left (fun r hr => hr.1) (measurableSet_realS _ _ _)
      have := clampPi_sub hlt.le
      have hd : 0 ≤ ψ' (q + 1) - ψ' q := by linarith
      calc U q ≤ (ψ' (q + 1) - ψ' q) * IR (realS (lo q) (hi q) (J q) ∩ Icc 0 g) := harea
        _ ≤ (ψ' (q + 1) - ψ' q) * IR (realS (lo q) (hi q) (J q)) :=
          mul_le_mul_of_nonneg_left hIR hd
        _ ≤ (ψ (q + 1) - ψ q) * IR (realS (lo q) (hi q) (J q)) :=
          mul_le_mul_of_nonneg_right (by simp only [hψ'def] at this ⊢; linarith) hY0
  have hsum := sum_sectors (xc := xc) (g := g) hW ψ' m
    (fun i j hij hj => clampPi_mono (hmono i j hij hj)) m le_rfl
  rw [hψ0, hψm, sectorSet_full] at hsum
  simp only [hUdef] at hfold
  rw [hsum] at hfold
  exact hfold

end Fields

/-! ## `sweep_v` against the real sets -/

section Sweep

/-- An inner disc for the set `C`: finite radius, and when it is not empty a radius `≥ 0` and the
disc inside `C`. -/
def InnerOK (d : Disc α) (C : Set (ℝ × ℝ)) : Prop :=
  (d.R.2 = true → fin d.R.1 = true) ∧ (d.empty = false → 0 ≤ vl d.R.1 ∧ dsk d ⊆ C)

/-- An outer disc for the set `C`: finite radius, never empty, and containing `C` when its radius
is flagged. -/
def OuterOK (d : Disc α) (C : Set (ℝ × ℝ)) : Prop :=
  (d.R.2 = true → fin d.R.1 = true) ∧ d.empty = false ∧ (d.R.2 = true → C ⊆ dsk d)

theorem SureRay.mono {C C' : Set (ℝ × ℝ)} {xc : ℝ × ℝ} {ψa ψb : ℝ} {I : RIv α} (h : C ⊆ C')
    (hs : SureRay C xc ψa ψb I) : SureRay C' xc ψa ψb I :=
  fun hok r hr ψ hψ => h (hs hok r hr ψ hψ)

theorem PossRay.mono {C C' : Set (ℝ × ℝ)} {xc : ℝ × ℝ} {ψa ψb : ℝ} {I : RIv α} (h : C' ⊆ C)
    (hs : PossRay C xc ψa ψb I) : PossRay C' xc ψa ψb I :=
  fun hok ψ hψ r hr0 hr => hs hok ψ hψ r hr0 (h hr)

variable {ang : Array α} {CS : Array (Ival α × Ival α)} {x0 y0 : α}

theorem sure_real (hC : constOK α = true) (hT : TableOK ang CS) {d : Disc α}
    {C : Set (ℝ × ℝ)} (hd : InnerOK d C) {q : ℕ}
    (hab : vl (ang.getD q zeroDn) ≤ vl (ang.getD (q + 1) zeroDn))
    (hw : vl (ang.getD (q + 1) zeroDn) - vl (ang.getD q zeroDn) ≤ 3) :
    SureRay C (vl x0, vl y0) (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn))
      (spOf (relOf x0 y0 CS d) q).sure := by
  cases he : d.empty
  · exact SureRay.mono (hd.2 he).2
      (spOf_sure hC hT hd.1 (fun he' => (hd.2 he').1) hab hw)
  · intro hok r hr
    simp only [relOf, he, if_true] at hok hr
    exact (emp_icc_empty hok hr).elim

theorem relOf_poss_R {d : Disc α} (he : d.empty = false) {q : ℕ}
    (h : (spOf (relOf x0 y0 CS d) q).poss.ok = true) : d.R.2 = true := by
  simp only [relOf, he, Bool.false_eq_true, if_false, spOf] at h
  obtain ⟨-, hp⟩ := possIv_flags h
  simp only [discRel, subLo, addLo, negB, mulHi, Bool.and_eq_true] at hp
  tauto

theorem poss_real (hC : constOK α = true) (hT : TableOK ang CS) {d : Disc α}
    {C : Set (ℝ × ℝ)} (hd : OuterOK d C) {q : ℕ}
    (hw : vl (ang.getD (q + 1) zeroDn) - vl (ang.getD q zeroDn) ≤ 3) :
    PossRay C (vl x0, vl y0) (vl (ang.getD q zeroDn)) (vl (ang.getD (q + 1) zeroDn))
      (spOf (relOf x0 y0 CS d) q).poss := by
  intro hok ψ hψ r hr0 hr
  exact spOf_poss hC hT hd.1 hd.2.1 hw hok ψ hψ r hr0
    (hd.2.2 (relOf_poss_R hd.2.1 hok) hr)

theorem lowerL {a b : α × Bool} {r : ℝ} (h : (maxUB a b).2 = true) (hr : vl (maxUB a b).1 ≤ r) :
    (a.2 = true ∧ vl a.1 ≤ r) ∧ (b.2 = true ∧ vl b.1 ≤ r) := by
  obtain ⟨h1, h2, -, h3, h4⟩ := maxUB_spec h
  exact ⟨⟨h1, h3.trans hr⟩, ⟨h2, h4.trans hr⟩⟩

theorem upperH {a b : α × Bool} {r : ℝ} (h : (minLB a b).2 = true) (hr : r ≤ vl (minLB a b).1) :
    (a.2 = true ∧ r ≤ vl a.1) ∧ (b.2 = true ∧ r ≤ vl b.1) := by
  obtain ⟨h1, h2, -, h3, h4⟩ := minLB_spec h
  exact ⟨⟨h1, hr.trans h3⟩, ⟨h2, hr.trans h4⟩⟩

theorem maxUB_le_of {a b : α × Bool} {r : ℝ} (h : (maxUB a b).2 = true) (ha : vl a.1 ≤ r)
    (hb : vl b.1 ≤ r) : vl (maxUB a b).1 ≤ r := by
  rw [maxUB_val h]; exact max_le ha hb

theorem le_minLB_of {a b : α × Bool} {r : ℝ} (h : (minLB a b).2 = true) (ha : r ≤ vl a.1)
    (hb : r ≤ vl b.1) : r ≤ vl (minLB a b).1 := by
  rw [minLB_val h]; exact le_min ha hb

theorem not_excl {J : List (RIv α)} {I : RIv α} {r : ℝ} (hr : r ∉ excl J) (hI : I ∈ J)
    (hok : I.ok = true) : r ∉ rIcc I := fun h => hr ⟨I, hI, hok, h⟩

/-- The real facts of one sector `q`: sure sets inside, possible sets around the real sets. -/
structure SecReal (S : SecSets α) (xc : ℝ × ℝ) (ψa ψb : ℝ) (B2 B3 O Dc : Set (ℝ × ℝ)) : Prop where
  b2i : SureRay B2 xc ψa ψb S.B2I
  b2o : PossRay B2 xc ψa ψb S.B2O
  b3i : SureRay B3 xc ψa ψb S.B3I
  b3o : PossRay B3 xc ψa ψb S.B3O
  oo : PossRay O xc ψa ψb S.OO
  p1i : SureRay Dc xc ψa ψb S.P1I
  p1o : PossRay Dc xc ψa ψb S.P1O

/-- The sector sets that `sweepStep` builds. -/
def secOf (r0 r1 r2 r3 r4 r5 r6 : RelD α) (q : ℕ) : SecSets α :=
  ⟨(spOf r0 q).sure, (spOf r1 q).poss, (spOf r2 q).sure, (spOf r3 q).poss, (spOf r4 q).poss,
    (spOf r5 q).sure, (spOf r6 q).poss⟩

theorem maxUB_nonneg {a b : α × Bool} (h : (maxUB a b).2 = true) (ha : a.2 = true → 0 ≤ vl a.1) :
    0 ≤ vl (maxUB a b).1 := by
  obtain ⟨h1, -, -, h4, -⟩ := maxUB_spec h; exact (ha h1).trans h4

theorem minLB_le {a b : α × Bool} {g : ℝ} (h : (minLB a b).2 = true) (ha : a.2 = true → vl a.1 ≤ g) :
    vl (minLB a b).1 ≤ g := by
  obtain ⟨h1, -, -, h4, -⟩ := minLB_spec h; exact h4.trans (ha h1)

/-- What `sweep_v` bounds: with `X_s = B(x_c, g_s)` and `X_e = B(x_c, g_e)`, lower bounds of the
three shared atoms in `X_s` and of the four patterns of `P₁ = D_c` in `X_s`, upper bounds of the
four patterns in `X_e`. -/
structure SweepSpec (sw : SweepRes α) (Xs Xe B2 B3 O Dc : Set (ℝ × ℝ)) : Prop where
  s23 : Lo sw.s23 (volume.real (Xs ∩ ((B2 ∩ B3) \ O)))
  s2 : Lo sw.s2 (volume.real (Xs ∩ (B2 \ (B3 ∪ O))))
  s3 : Lo sw.s3 (volume.real (Xs ∩ (B3 \ (B2 ∪ O))))
  l00 : Lo sw.fl.v00 (volume.real (Xs ∩ (Dc \ (B2 ∪ B3))))
  l10 : Lo sw.fl.v10 (volume.real (Xs ∩ ((Dc ∩ B2) \ B3)))
  l01 : Lo sw.fl.v01 (volume.real (Xs ∩ ((Dc ∩ B3) \ B2)))
  l11 : Lo sw.fl.v11 (volume.real (Xs ∩ (Dc ∩ B2 ∩ B3)))
  u00 : Hi sw.fu.v00 (volume.real (Xe ∩ (Dc \ (B2 ∪ B3))))
  u10 : Hi sw.fu.v10 (volume.real (Xe ∩ ((Dc ∩ B2) \ B3)))
  u01 : Hi sw.fu.v01 (volume.real (Xe ∩ ((Dc ∩ B3) \ B2)))
  u11 : Hi sw.fu.v11 (volume.real (Xe ∩ (Dc ∩ B2 ∩ B3)))

/-- **Soundness of `sweep_v`** (Lemma O5 summed over the sectors). -/
theorem sweep_sound (hC : constOK α = true) (hA : sectorOK ang = true) (hT : TableOK ang CS)
    {D : BoxDiscs α} {gs ge : α × Bool} {B2 B3 O Dc : Set (ℝ × ℝ)}
    (mB2 : MeasurableSet B2) (mB3 : MeasurableSet B3) (mO : MeasurableSet O)
    (mDc : MeasurableSet Dc) (i2 : InnerOK D.b2in B2) (o2 : OuterOK D.b2out B2)
    (i3 : InnerOK D.b3in B3) (o3 : OuterOK D.b3out B3) (oO : OuterOK D.oout O)
    (iP : InnerOK D.p1in Dc) (oP : OuterOK D.p1out Dc) :
    SweepSpec (sweep x0 y0 gs ge D ang CS) (disc (vl x0, vl y0) (vl gs.1))
      (disc (vl x0, vl y0) (vl ge.1)) B2 B3 O Dc := by
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec hC
  obtain ⟨-, hinc, -, -, -, -⟩ := sectorOK_spec hC hA
  set r0 := relOf x0 y0 CS D.b2in with hr0
  set r1 := relOf x0 y0 CS D.b2out with hr1
  set r2 := relOf x0 y0 CS D.b3in with hr2
  set r3 := relOf x0 y0 CS D.b3out with hr3
  set r4 := relOf x0 y0 CS D.oout with hr4
  set r5 := relOf x0 y0 CS D.p1in with hr5
  set r6 := relOf x0 y0 CS D.p1out with hr6
  set gsPos := gs.2 && pos gs.1 with hgsPos
  set Sq := secOf r0 r1 r2 r3 r4 r5 r6 with hSq
  set xc : ℝ × ℝ := (vl x0, vl y0) with hxc
  have HS : ∀ q < ang.size - 1, SecReal (Sq q) xc (vl (ang.getD q zeroDn))
      (vl (ang.getD (q + 1) zeroDn)) B2 B3 O Dc := fun q hq => by
    obtain ⟨hlt, hw, -, -⟩ := hinc q hq
    exact ⟨sure_real hC hT i2 hlt.le hw, poss_real hC hT o2 hw, sure_real hC hT i3 hlt.le hw,
      poss_real hC hT o3 hw, poss_real hC hT oO hw, sure_real hC hT iP hlt.le hw,
      poss_real hC hT oP hw⟩
  have hgs : gsPos = true → gs.2 = true ∧ fin gs.1 = true ∧ 0 ≤ vl gs.1 := fun h => by
    simp only [hgsPos, Bool.and_eq_true] at h
    obtain ⟨f, p⟩ := pos_spec h.2
    exact ⟨h.1, f, p.le⟩
  have hz : ((zeroDn : α), true).2 = true → 0 ≤ vl ((zeroDn : α), true).1 := fun _ => z0.ge
  have hg0 : (gs.1, true).2 = true → vl (gs.1, true).1 ≤ vl gs.1 := fun _ => le_rfl
  have hok : ∀ q, (gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok) = true →
      gsPos = true := fun q h => by
    simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have m1 : ∀ x : RIv α, [x].length ≤ 2 := fun _ => by simp
  have m2 : ∀ x y : RIv α, [x, y].length ≤ 2 := fun _ _ => by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `s₂₃`
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.s23 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (zeroDn, true) (maxUB ((Sq q).B2I.lo, (Sq q).B2I.ok) ((Sq q).B3I.lo, (Sq q).B3I.ok)))
      (fun q => minLB (gs.1, true) (minLB ((Sq q).B2I.hi, (Sq q).B2I.ok) ((Sq q).B3I.hi, (Sq q).B3I.ok)))
      (fun q => [(Sq q).OO]) (fun q => m1 _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h hz) (fun q h => minLB_le h hg0)
      ((mB2.inter mB3).diff mO) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨-, hb⟩ := lowerL hf.1 hr.1.1
    obtain ⟨⟨o2', l2⟩, ⟨o3', l3⟩⟩ := lowerL hb.1 hb.2
    obtain ⟨-, hc⟩ := upperH hf.2.1 hr.1.2
    obtain ⟨⟨-, u2⟩, ⟨-, u3⟩⟩ := upperH hc.1 hc.2
    have hOO := hf.2.2 _ (List.mem_singleton_self _)
    exact ⟨⟨H.b2i o2' r ⟨l2, u2⟩ ψ hψ, H.b3i o3' r ⟨l3, u3⟩ ψ hψ⟩,
      fun hO => not_excl hr.2 (List.mem_singleton_self _) hOO (H.oo hOO ψ hψ r hr0.le hO)⟩
  -- `s₂`
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.s2 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (zeroDn, true) ((Sq q).B2I.lo, (Sq q).B2I.ok))
      (fun q => minLB (gs.1, true) ((Sq q).B2I.hi, (Sq q).B2I.ok))
      (fun q => [(Sq q).B3O, (Sq q).OO]) (fun q => m2 _ _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h hz) (fun q h => minLB_le h hg0)
      (mB2.diff (mB3.union mO)) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨-, ⟨o2', l2⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨-, u2⟩⟩ := upperH hf.2.1 hr.1.2
    have h3 := hf.2.2 _ (by simp : (Sq q).B3O ∈ [(Sq q).B3O, (Sq q).OO])
    have hO := hf.2.2 _ (by simp : (Sq q).OO ∈ [(Sq q).B3O, (Sq q).OO])
    exact ⟨H.b2i o2' r ⟨l2, u2⟩ ψ hψ, fun h => h.elim
      (fun h' => not_excl hr.2 (by simp) h3 (H.b3o h3 ψ hψ r hr0.le h'))
      (fun h' => not_excl hr.2 (by simp) hO (H.oo hO ψ hψ r hr0.le h'))⟩
  -- `s₃`
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.s3 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (zeroDn, true) ((Sq q).B3I.lo, (Sq q).B3I.ok))
      (fun q => minLB (gs.1, true) ((Sq q).B3I.hi, (Sq q).B3I.ok))
      (fun q => [(Sq q).B2O, (Sq q).OO]) (fun q => m2 _ _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h hz) (fun q h => minLB_le h hg0)
      (mB3.diff (mB2.union mO)) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨-, ⟨o3', l3⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨-, u3⟩⟩ := upperH hf.2.1 hr.1.2
    have h2 := hf.2.2 _ (by simp : (Sq q).B2O ∈ [(Sq q).B2O, (Sq q).OO])
    have hO := hf.2.2 _ (by simp : (Sq q).OO ∈ [(Sq q).B2O, (Sq q).OO])
    exact ⟨H.b3i o3' r ⟨l3, u3⟩ ψ hψ, fun h => h.elim
      (fun h' => not_excl hr.2 (by simp) h2 (H.b2o h2 ψ hψ r hr0.le h'))
      (fun h' => not_excl hr.2 (by simp) hO (H.oo hO ψ hψ r hr0.le h'))⟩
  -- `f₀₀` lower
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.l00 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (zeroDn, true) ((Sq q).P1I.lo, (Sq q).P1I.ok))
      (fun q => minLB (gs.1, true) ((Sq q).P1I.hi, (Sq q).P1I.ok))
      (fun q => [(Sq q).B2O, (Sq q).B3O]) (fun q => m2 _ _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h hz) (fun q h => minLB_le h hg0)
      (mDc.diff (mB2.union mB3)) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨-, ⟨oP', lP⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨-, uP⟩⟩ := upperH hf.2.1 hr.1.2
    have h2 := hf.2.2 _ (by simp : (Sq q).B2O ∈ [(Sq q).B2O, (Sq q).B3O])
    have h3 := hf.2.2 _ (by simp : (Sq q).B3O ∈ [(Sq q).B2O, (Sq q).B3O])
    exact ⟨H.p1i oP' r ⟨lP, uP⟩ ψ hψ, fun h => h.elim
      (fun h' => not_excl hr.2 (by simp) h2 (H.b2o h2 ψ hψ r hr0.le h'))
      (fun h' => not_excl hr.2 (by simp) h3 (H.b3o h3 ψ hψ r hr0.le h'))⟩
  -- `f₁₀` lower
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.l10 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1I.lo, (Sq q).P1I.ok))
        ((Sq q).B2I.lo, (Sq q).B2I.ok))
      (fun q => minLB (minLB (gs.1, true) ((Sq q).P1I.hi, (Sq q).P1I.ok))
        ((Sq q).B2I.hi, (Sq q).B2I.ok))
      (fun q => [(Sq q).B3O]) (fun q => m1 _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h fun h' => maxUB_nonneg h' hz)
      (fun q h => minLB_le h fun h' => minLB_le h' hg0)
      ((mDc.inter mB2).diff mB3) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨⟨f5, l5⟩, ⟨o2', l2⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨oP', lP⟩⟩ := lowerL f5 l5
    obtain ⟨⟨g5, u5⟩, ⟨-, u2⟩⟩ := upperH hf.2.1 hr.1.2
    obtain ⟨-, ⟨-, uP⟩⟩ := upperH g5 u5
    have h3 := hf.2.2 _ (List.mem_singleton_self _)
    exact ⟨⟨H.p1i oP' r ⟨lP, uP⟩ ψ hψ, H.b2i o2' r ⟨l2, u2⟩ ψ hψ⟩,
      fun h' => not_excl hr.2 (List.mem_singleton_self _) h3 (H.b3o h3 ψ hψ r hr0.le h')⟩
  -- `f₀₁` lower
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.l01 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1I.lo, (Sq q).P1I.ok))
        ((Sq q).B3I.lo, (Sq q).B3I.ok))
      (fun q => minLB (minLB (gs.1, true) ((Sq q).P1I.hi, (Sq q).P1I.ok))
        ((Sq q).B3I.hi, (Sq q).B3I.ok))
      (fun q => [(Sq q).B2O]) (fun q => m1 _) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h fun h' => maxUB_nonneg h' hz)
      (fun q h => minLB_le h fun h' => minLB_le h' hg0)
      ((mDc.inter mB3).diff mB2) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨⟨f5, l5⟩, ⟨o3', l3⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨oP', lP⟩⟩ := lowerL f5 l5
    obtain ⟨⟨g5, u5⟩, ⟨-, u3⟩⟩ := upperH hf.2.1 hr.1.2
    obtain ⟨-, ⟨-, uP⟩⟩ := upperH g5 u5
    have h2 := hf.2.2 _ (List.mem_singleton_self _)
    exact ⟨⟨H.p1i oP' r ⟨lP, uP⟩ ψ hψ, H.b3i o3' r ⟨l3, u3⟩ ψ hψ⟩,
      fun h' => not_excl hr.2 (List.mem_singleton_self _) h2 (H.b2o h2 ψ hψ r hr0.le h')⟩
  -- `f₁₁` lower
  · refine lowField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.l11 accInit rfl
      gsPos gs (fun q => gsPos && (Sq q).OO.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1I.lo, (Sq q).P1I.ok))
        (maxUB ((Sq q).B2I.lo, (Sq q).B2I.ok) ((Sq q).B3I.lo, (Sq q).B3I.ok)))
      (fun q => minLB (minLB (gs.1, true) ((Sq q).P1I.hi, (Sq q).P1I.ok))
        (minLB ((Sq q).B2I.hi, (Sq q).B2I.ok) ((Sq q).B3I.hi, (Sq q).B3I.ok)))
      (fun q => []) (fun q => by simp) (fun A q => rfl) hok hgs
      (fun q h => maxUB_nonneg h fun h' => maxUB_nonneg h' hz)
      (fun q h => minLB_le h fun h' => minLB_le h' hg0)
      ((mDc.inter mB2).inter mB3) fun q hq _ hf ψ hψ r hr hr0 => ?_
    have H := HS q hq
    obtain ⟨⟨f5, l5⟩, ⟨f23, l23⟩⟩ := lowerL hf.1 hr.1.1
    obtain ⟨-, ⟨oP', lP⟩⟩ := lowerL f5 l5
    obtain ⟨⟨o2', l2⟩, ⟨o3', l3⟩⟩ := lowerL f23 l23
    obtain ⟨⟨g5, u5⟩, ⟨g23, u23⟩⟩ := upperH hf.2.1 hr.1.2
    obtain ⟨-, ⟨-, uP⟩⟩ := upperH g5 u5
    obtain ⟨⟨-, u2⟩, ⟨-, u3⟩⟩ := upperH g23 u23
    exact ⟨⟨H.p1i oP' r ⟨lP, uP⟩ ψ hψ, H.b2i o2' r ⟨l2, u2⟩ ψ hψ⟩, H.b3i o3' r ⟨l3, u3⟩ ψ hψ⟩
  -- `f₀₀` upper
  · refine upField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.u00 accInit rfl ge
      (fun q => ge.2 && (Sq q).P1O.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (zeroDn, true) ((Sq q).P1O.lo, (Sq q).P1O.ok))
      (fun q => minLB (ge.1, true) ((Sq q).P1O.hi, (Sq q).P1O.ok))
      (fun q => [(Sq q).B2I, (Sq q).B3I]) (fun q => m2 _ _) (fun A q => rfl)
      (mDc.diff (mB2.union mB3)) fun q hq hu hl hh ψ hψ r hr0 hrg hW => ?_
    have H := HS q hq
    simp only [Bool.and_eq_true] at hu
    have hP := H.p1o hu.1.1.2 ψ hψ r hr0.le hW.1
    refine ⟨⟨maxUB_le_of hl (by rw [z0]; exact hr0.le) hP.1, le_minLB_of hh hrg hP.2⟩, ?_⟩
    rintro ⟨I, hI, hok', hrI⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · exact hW.2 (Or.inl (H.b2i hok' r hrI ψ hψ))
    · exact hW.2 (Or.inr (H.b3i hok' r hrI ψ hψ))
  -- `f₁₀` upper
  · refine upField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.u10 accInit rfl ge
      (fun q => ge.2 && (Sq q).P1O.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1O.lo, (Sq q).P1O.ok))
        ((Sq q).B2O.lo, (Sq q).B2O.ok))
      (fun q => minLB (minLB (ge.1, true) ((Sq q).P1O.hi, (Sq q).P1O.ok))
        ((Sq q).B2O.hi, (Sq q).B2O.ok))
      (fun q => [(Sq q).B3I]) (fun q => m1 _) (fun A q => rfl)
      ((mDc.inter mB2).diff mB3) fun q hq hu hl hh ψ hψ r hr0 hrg hW => ?_
    have H := HS q hq
    simp only [Bool.and_eq_true] at hu
    have hP := H.p1o hu.1.1.2 ψ hψ r hr0.le hW.1.1
    have h2 := H.b2o hu.1.2 ψ hψ r hr0.le hW.1.2
    refine ⟨⟨maxUB_le_of hl (maxUB_le_of (maxUB_spec hl).1 (by rw [z0]; exact hr0.le) hP.1) h2.1,
      le_minLB_of hh (le_minLB_of (minLB_spec hh).1 hrg hP.2) h2.2⟩, ?_⟩
    rintro ⟨I, hI, hok', hrI⟩
    simp only [List.mem_singleton] at hI
    subst hI
    exact hW.2 (H.b3i hok' r hrI ψ hψ)
  -- `f₀₁` upper
  · refine upField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.u01 accInit rfl ge
      (fun q => ge.2 && (Sq q).P1O.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1O.lo, (Sq q).P1O.ok))
        ((Sq q).B3O.lo, (Sq q).B3O.ok))
      (fun q => minLB (minLB (ge.1, true) ((Sq q).P1O.hi, (Sq q).P1O.ok))
        ((Sq q).B3O.hi, (Sq q).B3O.ok))
      (fun q => [(Sq q).B2I]) (fun q => m1 _) (fun A q => rfl)
      ((mDc.inter mB3).diff mB2) fun q hq hu hl hh ψ hψ r hr0 hrg hW => ?_
    have H := HS q hq
    simp only [Bool.and_eq_true] at hu
    have hP := H.p1o hu.1.1.2 ψ hψ r hr0.le hW.1.1
    have h3 := H.b3o hu.2 ψ hψ r hr0.le hW.1.2
    refine ⟨⟨maxUB_le_of hl (maxUB_le_of (maxUB_spec hl).1 (by rw [z0]; exact hr0.le) hP.1) h3.1,
      le_minLB_of hh (le_minLB_of (minLB_spec hh).1 hrg hP.2) h3.2⟩, ?_⟩
    rintro ⟨I, hI, hok', hrI⟩
    simp only [List.mem_singleton] at hI
    subst hI
    exact hW.2 (H.b2i hok' r hrI ψ hψ)
  -- `f₁₁` upper
  · refine upField hC hA (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) Acc.u11 accInit rfl ge
      (fun q => ge.2 && (Sq q).P1O.ok && (Sq q).B2O.ok && (Sq q).B3O.ok)
      (fun q => maxUB (maxUB (zeroDn, true) ((Sq q).P1O.lo, (Sq q).P1O.ok))
        (maxUB ((Sq q).B2O.lo, (Sq q).B2O.ok) ((Sq q).B3O.lo, (Sq q).B3O.ok)))
      (fun q => minLB (minLB (ge.1, true) ((Sq q).P1O.hi, (Sq q).P1O.ok))
        (minLB ((Sq q).B2O.hi, (Sq q).B2O.ok) ((Sq q).B3O.hi, (Sq q).B3O.ok)))
      (fun q => []) (fun q => by simp) (fun A q => rfl)
      ((mDc.inter mB2).inter mB3) fun q hq hu hl hh ψ hψ r hr0 hrg hW => ?_
    have H := HS q hq
    simp only [Bool.and_eq_true] at hu
    have hP := H.p1o hu.1.1.2 ψ hψ r hr0.le hW.1.1
    have h2 := H.b2o hu.1.2 ψ hψ r hr0.le hW.1.2
    have h3 := H.b3o hu.2 ψ hψ r hr0.le hW.2
    have hl' := (maxUB_spec hl).2.1
    have hh' := (minLB_spec hh).2.1
    refine ⟨⟨maxUB_le_of hl (maxUB_le_of (maxUB_spec hl).1 (by rw [z0]; exact hr0.le) hP.1)
      (maxUB_le_of hl' h2.1 h3.1),
      le_minLB_of hh (le_minLB_of (minLB_spec hh).1 hrg hP.2) (le_minLB_of hh' h2.2 h3.2)⟩, ?_⟩
    rintro ⟨I, hI, -, -⟩
    simp at hI

end Sweep

end Gap2.Ovl

end

end TSPConstantL2
