/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open2.Bridge

/-!
# The pieces of Proposition 8.15 at the marked triangle

Helper module of `Terms/Open2` (package WP-T45). For the triangle `r R_θ (triV z)` and data
admissible in the sense of `T3Data.Admissible` for the open vertex `k`:

* the quadrant events of the high bins (Lemma 8.13(e)), the events `F₀` of their strips
  (Lemma 8.14) and the events of the low bins (Lemma 8.13(f)) are count events in disks and rings,
  pairwise disjoint and contained in the joint event of `Q_k` at the level `2κrζ + c` for large
  `m` (proof of Proposition 8.15, paper:1723-1747);
* their probabilities tend to the values of WP-P5b, and `ofReal_h3val_le` bounds the lower limit of
  the conditional probabilities by the Poisson value `h3val D r` of the data.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

/-! ### The Poisson values -/

/-- The Poisson value of the quadrant of a high bin at size `r` (Lemma 8.13(e)). -/
def g3Quad (r : ℝ) (B : T3High) : ℝ :=
  Real.exp (-(r ^ 2 * B.U0)) * ups (r ^ 2 * B.L0) (r ^ 2 * B.R0)

/-- The Poisson value of a strip of a high bin at size `r` (Lemma 8.14). -/
def g3Strip (r : ℝ) (s : T3Strip) : ℝ :=
  Real.exp (-(r ^ 2 * s.Ubar)) * (1 - Real.exp (-(r ^ 2 * s.Dlow))) *
    ups (r ^ 2 * s.L) (r ^ 2 * s.R)

/-- The Poisson value of a low bin at size `r` (Lemma 8.13(f)). -/
def g3Low (r : ℝ) (B : T3Low) : ℝ :=
  Real.exp (-(r ^ 2 * B.Ubar)) * ups3 (r ^ 2 * B.L) (r ^ 2 * B.R)

/-- The lower bound of the probability of `{γ > 2κrζ + c} ∩ Q_k` at size `r` (proof of
Proposition 8.15, paper:1748-1760). -/
def h3val (D : T3Data) (r : ℝ) : ℝ :=
  (D.high.map fun B => g3Quad r B + (B.strips.map (g3Strip r)).sum).sum +
    (D.low.map (g3Low r)).sum

/-! ### The events -/

section Events

variable (v : Fin 2 → Pt) (k : Fin 3) (m : ℕ)

/-- The core of a high bin: `N_k(r ϑ_i) = 2` and `N_k(r ϑ_{i-1}) ≤ 1` (Lemma 8.13(e)). -/
def coreHigh (lo hi : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) hi)) = 2 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) lo)) ≤ 1}

/-- The core of a low bin: `N_k(r η_{i-1}) ≤ 2` and `N_k(r η_i) = 3` (Lemma 8.13(f)). -/
def coreLow (lo hi : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) lo)) ≤ 2 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) hi)) = 3}

/-- No free point within `x_e` of `v_e` and within `x_f` of `v_f`. -/
def voidEF (xe xf : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) xe)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) xf)) = 0}

/-- The event `F₀` of the proof of Lemma 8.14 for the radii `s < s'` at `v_e`, `b` at `v_f` and
the bin `(lo, hi]`. -/
def pieces3Ev (s s' b lo hi : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) s)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) b)) = 0 ∧
    1 ≤ countIn w (torImage (2 + m + 1) (annulus (WP_T3.vert v (nearV k)) s s' \
      (cdisk (WP_T3.vert v (farV k)) b ∪ cdisk (WP_T3.vert v k) hi))) ∧
    countIn w (torImage (2 + m + 1) ((annulus (WP_T3.vert v (nearV k)) s s' ∩
      cdisk (WP_T3.vert v k) hi) \ cdisk (WP_T3.vert v (farV k)) b)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) hi \
      (cdisk (WP_T3.vert v (nearV k)) s' ∪ cdisk (WP_T3.vert v (farV k)) b))) = 2 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) lo \
      (cdisk (WP_T3.vert v (nearV k)) s' ∪ cdisk (WP_T3.vert v (farV k)) b))) ≤ 1}

end Events

theorem disjoint_coreHigh {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {lo hi lo' hi' : ℝ}
    (h : hi ≤ lo') : Disjoint (coreHigh v k m lo hi) (coreHigh v k m lo' hi') := by
  refine Set.disjoint_left.mpr fun w h1 h2 => ?_
  have := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono (WP_T3.vert v k) h)
  have a := h1.1
  have b := h2.2
  omega

theorem disjoint_coreHigh_coreLow {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {lo hi lo' hi' : ℝ}
    (h : hi' ≤ hi) : Disjoint (coreHigh v k m lo hi) (coreLow v k m lo' hi') := by
  refine Set.disjoint_left.mpr fun w h1 h2 => ?_
  have := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono (WP_T3.vert v k) h)
  have a := h1.1
  have b := h2.2
  omega

theorem disjoint_coreLow {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {lo hi lo' hi' : ℝ}
    (h : hi ≤ lo') : Disjoint (coreLow v k m lo hi) (coreLow v k m lo' hi') := by
  refine Set.disjoint_left.mpr fun w h1 h2 => ?_
  have := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono (WP_T3.vert v k) h)
  have a := h1.2
  have b := h2.1
  omega

theorem one_le_of_pieces3 {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {s s' b lo hi R : ℝ}
    (hR : s' ≤ R) {w : Fin m → Tor} (hw : w ∈ pieces3Ev v k m s s' b lo hi) :
    1 ≤ countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) R)) := by
  refine hw.2.2.1.trans (WP_P5b.countIn_torImage_mono _ w ?_)
  intro q hq
  have hq' := (sdiff_subset hq : q ∈ annulus _ s s')
  rw [WP_P5b.annulus_eq_sdiff] at hq'
  exact WP_P5b.cdisk_mono _ hR hq'.1

theorem disjoint_quad3_pieces3 {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {s0 xf s s' b lo hi : ℝ}
    (h : s' ≤ s0) : Disjoint (voidEF v k m s0 xf) (pieces3Ev v k m s s' b lo hi) := by
  refine Set.disjoint_left.mpr fun w hq hs => ?_
  have h1 := one_le_of_pieces3 h hs
  rw [hq.1] at h1
  omega

theorem disjoint_pieces3 {v : Fin 2 → Pt} {k : Fin 3} {m : ℕ} {s s' b t t' b' lo hi : ℝ}
    (h : s' ≤ t) : Disjoint (pieces3Ev v k m s s' b lo hi) (pieces3Ev v k m t t' b' lo hi) := by
  refine Set.disjoint_left.mpr fun w hs ht => ?_
  have h1 := one_le_of_pieces3 h hs
  rw [ht.1] at h1
  omega

theorem voidEF_inter_coreHigh (v : Fin 2 → Pt) (k : Fin 3) (m : ℕ) (xe xf lo hi : ℝ) :
    voidEF v k m xe xf ∩ coreHigh v k m lo hi =
      {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) xe)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) xf)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) hi)) = 2 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) lo)) ≤ 1} :=
  Set.ext fun _ => ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem voidEF_inter_coreLow (v : Fin 2 → Pt) (k : Fin 3) (m : ℕ) (xe xf lo hi : ℝ) :
    voidEF v k m xe xf ∩ coreLow v k m lo hi =
      {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) xe)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) xf)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) lo)) ≤ 2 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) hi)) = 3} :=
  Set.ext fun _ => ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem eventually_measurableSet_coreHigh (v : Fin 2 → Pt) (k : Fin 3) (lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet (coreHigh v k m lo hi) := by
  filter_upwards [WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v k) hi) (WP_P5b.isBounded_cdisk _ hi) {2},
    WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v k) lo) (WP_P5b.isBounded_cdisk _ lo) (Iic 1)]
    with m h1 h2
  exact h1.inter h2

theorem eventually_measurableSet_coreLow (v : Fin 2 → Pt) (k : Fin 3) (lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet (coreLow v k m lo hi) := by
  filter_upwards [WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v k) lo) (WP_P5b.isBounded_cdisk _ lo) (Iic 2),
    WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v k) hi) (WP_P5b.isBounded_cdisk _ hi) {3}]
    with m h1 h2
  exact h1.inter h2

theorem eventually_measurableSet_voidEF (v : Fin 2 → Pt) (k : Fin 3) (xe xf : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet (voidEF v k m xe xf) := by
  filter_upwards [WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v (nearV k)) xe) (WP_P5b.isBounded_cdisk _ xe) {0},
    WP_P5b.eventually_measurableSet_count 2
      (WP_P5b.measurableSet_cdisk (WP_T3.vert v (farV k)) xf) (WP_P5b.isBounded_cdisk _ xf) {0}]
    with m h1 h2
  exact h1.inter h2

theorem measurableSet_evSet (E : EvFam) (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (m : ℕ)
    (v : Fin 2 → Pt) (y : ℝ) :
    MeasurableSet {w : Fin m → Tor |
      (marked (2 + m + 1) v w, y) ∈ evEv E κ c (2 + m + 1) (stdTuple 2 m)} :=
  ((((WP_P3.measurable_marked (2 + m + 1)).comp (measurable_const.prodMk measurable_id)).prodMk
    measurable_const) (measurableSet_evEv hE κ c _ _))

variable {κ c : ℝ}

/-- The cores of the high bins at the marked triangle (Lemma 8.13(e)): `N_k(r μ_k) ≥ 2` and
`t_k ≥ r max(ϑ_{i-1}, ν_k)`, for large `m`. -/
theorem eventually_high_core {r θ : ℝ} (hr : 0 < r) {z : Pt} (hz : z ∈ shapeS) (k : Fin 3)
    {lo hi : ℝ} (h1 : lo < hi) (h2 : side (z.1, |z.2|) (nearV k) k ≤ hi)
    (h3 : hi ≤ longSide (z.1, |z.2|) k) :
    ∀ᶠ m : ℕ in atTop, ∀ w ∈ coreHigh (WP_T3.V r θ z) k m (r * lo) (r * hi),
      2 ≤ countIn w (torImage (2 + m + 1)
        (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k))) ∧
        r * max lo (side (z.1, |z.2|) (nearV k) k) ≤
          third (Dn (marked (2 + m + 1) (WP_T3.V r θ z) w)) (stdTuple 2 m k) := by
  have hr0 := hr.le
  have hzD : ((z.1, |z.2|) : Pt) ∈ shapeD := shapeD_abs hz
  have hM : euclidDist (WP_T3.vert (WP_T3.V r θ z) k) (WP_T3.vert (WP_T3.V r θ z) (farV k)) =
      r * longSide (z.1, |z.2|) k := by rw [dist_V hr, side_far_eq hzD k]
  have hke : euclidDist (WP_T3.vert (WP_T3.V r θ z) k) (WP_T3.vert (WP_T3.V r θ z) (nearV k)) =
      r * side (z.1, |z.2|) (nearV k) k := by rw [dist_V hr, WP_T3.side_symm]
  have hZ := eventually_high_bin (WP_T3.V r θ z) k (ρ := r * lo) (ρ' := r * hi) hM
    (by rw [hke]; exact mul_le_mul_of_nonneg_left h2 hr0)
    (mul_le_mul_of_nonneg_left h3 hr0) (mul_lt_mul_of_pos_left (h1.trans_le h3) hr)
  filter_upwards [hZ] with m hm w hw
  obtain ⟨hw1, hw2⟩ := hm w hw
  refine ⟨hw1, le_of_eq_of_le ?_ hw2⟩
  rw [hke, mul_max_of_nonneg _ _ hr0, max_comm]

/-- The cores of the low bins at the marked triangle (Lemma 8.13(f)): `N_k(r μ_k) ≥ 2` and
`t_k ≥ r η_{i-1}`, for large `m`. -/
theorem eventually_low_core {r θ : ℝ} (hr : 0 < r) {z : Pt} (hz : z ∈ shapeS) (k : Fin 3)
    {lo hi : ℝ} (h1 : lo < hi) (h2 : hi ≤ side (z.1, |z.2|) (nearV k) k) :
    ∀ᶠ m : ℕ in atTop, ∀ w ∈ coreLow (WP_T3.V r θ z) k m (r * lo) (r * hi),
      2 ≤ countIn w (torImage (2 + m + 1)
        (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k))) ∧
        r * lo ≤ third (Dn (marked (2 + m + 1) (WP_T3.V r θ z) w)) (stdTuple 2 m k) := by
  have hr0 := hr.le
  have hzD : ((z.1, |z.2|) : Pt) ∈ shapeD := shapeD_abs hz
  have hfar := side_far_eq hzD k
  have hM : euclidDist (WP_T3.vert (WP_T3.V r θ z) k) (WP_T3.vert (WP_T3.V r θ z) (farV k)) =
      r * longSide (z.1, |z.2|) k := by rw [dist_V hr, hfar]
  have hke : euclidDist (WP_T3.vert (WP_T3.V r θ z) k) (WP_T3.vert (WP_T3.V r θ z) (nearV k)) =
      r * side (z.1, |z.2|) (nearV k) k := by rw [dist_V hr, WP_T3.side_symm]
  have hνμ : side (z.1, |z.2|) (nearV k) k ≤ longSide (z.1, |z.2|) k := by
    rw [WP_T3.side_symm, ← hfar]; exact side_near_le hzD k
  exact eventually_low_bin (WP_T3.V r θ z) k (ρ := r * lo) (ρ' := r * hi) hM
    (by rw [hke]; exact mul_le_mul_of_nonneg_left hνμ hr0)
    (mul_le_mul_of_nonneg_left (h2.trans hνμ) hr0)
    (by rw [hke]; exact mul_lt_mul_of_pos_left (h1.trans_le h2) hr)

/-- **The measure of the bins** (proof of Proposition 8.15, paper:1739-1747): the quadrants and
the strips of the high bins and the low bins, contained in the event `E` through the cores of their
bins, have total measure at most `μ E`. -/
theorem measure_bins_le {m : ℕ} (μ : Measure (Fin m → Tor)) (v : Fin 2 → Pt) {k : Fin 3}
    {r ζ : ℝ} (hr : 0 < r) {z : Pt} {D : T3Data} (hD : D.Admissible κ c k z ζ)
    {E : Set (Fin m → Tor)} (hE : MeasurableSet E)
    (hQ : ∀ B ∈ D.high, voidEF v k m (r * B.s0) (r * B.Af) ∩
      coreHigh v k m (r * B.lo) (r * B.hi) ⊆ E)
    (hS : ∀ B ∈ D.high, ∀ s ∈ B.strips,
      pieces3Ev v k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi) ⊆
        coreHigh v k m (r * B.lo) (r * B.hi) ∩ E)
    (hL : ∀ B ∈ D.low, voidEF v k m (r * B.s) (r * B.Af) ∩
      coreLow v k m (r * B.lo) (r * B.hi) ⊆ E)
    (mQ : ∀ B ∈ D.high, MeasurableSet (voidEF v k m (r * B.s0) (r * B.Af)) ∧
      MeasurableSet (coreHigh v k m (r * B.lo) (r * B.hi)))
    (mS : ∀ B ∈ D.high, ∀ s ∈ B.strips,
      MeasurableSet (pieces3Ev v k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi)))
    (mL : ∀ B ∈ D.low, MeasurableSet (voidEF v k m (r * B.s) (r * B.Af)) ∧
      MeasurableSet (coreLow v k m (r * B.lo) (r * B.hi))) :
    (D.high.map fun B => μ (voidEF v k m (r * B.s0) (r * B.Af) ∩
        coreHigh v k m (r * B.lo) (r * B.hi)) +
      (B.strips.map fun s =>
        μ (pieces3Ev v k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi))).sum).sum +
      (D.low.map fun B => μ (voidEF v k m (r * B.s) (r * B.Af) ∩
        coreLow v k m (r * B.lo) (r * B.hi))).sum ≤ μ E := by
  have hr0 := hr.le
  -- each high bin inside its core
  have h1 : ∀ B ∈ D.high, μ (voidEF v k m (r * B.s0) (r * B.Af) ∩
        coreHigh v k m (r * B.lo) (r * B.hi)) +
      (B.strips.map fun s =>
        μ (pieces3Ev v k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi))).sum ≤
      μ (coreHigh v k m (r * B.lo) (r * B.hi) ∩ E) := by
    intro B hB
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hst, hsd⟩ := hD.high_ok B hB
    have h := WP_T3.list_sum_measure_le μ
      (voidEF v k m (r * B.s0) (r * B.Af) ∩ coreHigh v k m (r * B.lo) (r * B.hi) ::
        B.strips.map fun s =>
          pieces3Ev v k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi))
      (coreHigh v k m (r * B.lo) (r * B.hi) ∩ E)
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (mQ B hB).1.inter (mQ B hB).2
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact mS B hB s hs)
      (List.pairwise_cons.mpr ⟨fun t ht => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          obtain ⟨-, -, h3, -⟩ := hst s hs
          exact (disjoint_quad3_pieces3 (mul_le_mul_of_nonneg_left h3 hr0)).mono_left
            inter_subset_left,
        List.pairwise_map.mpr (hsd.imp_of_mem fun {s s'} hs hs' hss' => by
          obtain ⟨-, h2, -⟩ := hst s hs
          obtain ⟨-, h2', -⟩ := hst s' hs'
          rcases WP_T3.Ioc_disjoint_cases h2 h2' hss' with h | h
          · exact disjoint_pieces3 (mul_le_mul_of_nonneg_left h hr0)
          · exact (disjoint_pieces3 (mul_le_mul_of_nonneg_left h hr0)).symm)⟩)
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact fun w hw => ⟨hw.2, hQ B hB hw⟩
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact hS B hB s hs)
    simpa only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] using h
  -- the cores are disjoint
  have h2 := WP_T3.list_sum_measure_le μ
    ((D.high.map fun B => coreHigh v k m (r * B.lo) (r * B.hi) ∩ E) ++
      D.low.map fun B => coreLow v k m (r * B.lo) (r * B.hi) ∩ E) E
    (fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ht
        exact (mQ B hB).2.inter hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ht
        exact (mL B hB).2.inter hE)
    (List.pairwise_append.mpr ⟨
      List.pairwise_map.mpr (hD.high_disj.imp_of_mem fun {B B'} hB hB' hBB' => by
        obtain ⟨-, h2, -⟩ := hD.high_ok B hB
        obtain ⟨-, h2', -⟩ := hD.high_ok B' hB'
        rcases WP_T3.Ioc_disjoint_cases h2 h2' hBB' with h | h
        · exact (disjoint_coreHigh (mul_le_mul_of_nonneg_left h hr0)).mono
            inter_subset_left inter_subset_left
        · exact (disjoint_coreHigh (mul_le_mul_of_nonneg_left h hr0)).symm.mono
            inter_subset_left inter_subset_left),
      List.pairwise_map.mpr (hD.low_disj.imp_of_mem fun {B B'} hB hB' hBB' => by
        obtain ⟨-, h2, -⟩ := hD.low_ok B hB
        obtain ⟨-, h2', -⟩ := hD.low_ok B' hB'
        rcases WP_T3.Ioc_disjoint_cases h2 h2' hBB' with h | h
        · exact (disjoint_coreLow (mul_le_mul_of_nonneg_left h hr0)).mono
            inter_subset_left inter_subset_left
        · exact (disjoint_coreLow (mul_le_mul_of_nonneg_left h hr0)).symm.mono
            inter_subset_left inter_subset_left),
      fun t ht t' ht' => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ht
        obtain ⟨B', hB', rfl⟩ := List.mem_map.mp ht'
        obtain ⟨-, -, h2, -⟩ := hD.high_ok B hB
        obtain ⟨-, -, h2', -⟩ := hD.low_ok B' hB'
        exact (disjoint_coreHigh_coreLow (mul_le_mul_of_nonneg_left (h2'.trans h2) hr0)).mono
          inter_subset_left inter_subset_left⟩)
    (fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨B, -, rfl⟩ := List.mem_map.mp ht
        exact inter_subset_right
      · obtain ⟨B, -, rfl⟩ := List.mem_map.mp ht
        exact inter_subset_right)
  rw [List.map_append, List.sum_append, List.map_map, List.map_map] at h2
  simp only [Function.comp_def] at h2
  refine le_trans (add_le_add (List.sum_le_sum fun B hB => ?_) (List.sum_le_sum fun B hB => ?_))
    h2
  · exact h1 B hB
  · exact measure_mono fun w hw => ⟨hw.2, hL B hB hw⟩

/-! ### The pointwise bound of the lower limit -/

/-- **The pieces of Proposition 8.15 at the marked triangle** (paper:1723-1760): for data
admissible at the shape `(z.1, |z.2|)` and the level `ζ` for the open vertex `k`, the lower limit
of the conditional probabilities of the joint event of `Q_k` at the level `2κrζ + c` is at least
the Poisson value `h3val D r` of the bins and their strips scaled by `r`. -/
theorem ofReal_h3val_le (hκ : 0 < κ) {r θ ζ : ℝ} (hr : 0 < r) {z : Pt} (hz : z ∈ shapeS)
    {k : Fin 3} {D : T3Data} (hD : D.Admissible κ c k (z.1, |z.2|) ζ) :
    ENNReal.ofReal (h3val D r) ≤
      evLam (openSet3 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
  have hr0 := hr.le
  -- the inclusions, for large `m`
  have hQ : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.high,
      voidEF (WP_T3.V r θ z) k m (r * B.s0) (r * B.Af) ∩
        coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi) ⊆
      {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
        evEv (openSet3 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
    refine (eventually_all_finite D.high.finite_toSet).mpr fun B hB => ?_
    obtain ⟨-, h1, h2, h3, h4, h5, h6, -⟩ := hD.high_ok B hB
    exact eventually_core3_subset (θ := θ) hκ hr hz hD.abar_ge h4 h5
      ((le_max_left _ _).trans h6) le_rfl
      (by have := (le_max_right B.Ae (D.abar - B.Af)).trans h6; linarith)
      (fun m => coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi))
      (eventually_high_core hr hz k h1 h2 h3)
  have hS : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.high, ∀ s ∈ B.strips,
      pieces3Ev (WP_T3.V r θ z) k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi) ⊆
        coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi) ∩
          {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
            evEv (openSet3 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
    refine (eventually_all_finite D.high.finite_toSet).mpr fun B hB => ?_
    obtain ⟨-, h1, h2, h3, h4, h5, -, -, -, -, -, -, hst, -⟩ := hD.high_ok B hB
    refine (eventually_all_finite B.strips.finite_toSet).mpr fun s hs => ?_
    obtain ⟨g1, g2, -, g4, -⟩ := hst s hs
    have hsub := eventually_core3_subset (c := c) (θ := θ) hκ hr hz hD.abar_ge h4 h5 g1
      ((le_max_right _ _).trans g4)
      (by have := (le_max_left (D.abar - s.sLo) B.Af).trans g4; linarith)
      (fun m => coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi))
      (eventually_high_core hr hz k h1 h2 h3)
    filter_upwards [hsub, eventually_pieces3_disk_subset 2
      (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
      (WP_T3.vert (WP_T3.V r θ z) k) (mul_le_mul_of_nonneg_left g2.le hr0) (r * s.b)
      (mul_le_mul_of_nonneg_left h1.le hr0)] with m hm hm' w hw
    obtain ⟨a1, -, a3, a4, a5⟩ := hm' hw
    exact ⟨⟨a4, a5⟩, hm ⟨⟨a1, a3⟩, a4, a5⟩⟩
  have hL : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.low,
      voidEF (WP_T3.V r θ z) k m (r * B.s) (r * B.Af) ∩
        coreLow (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi) ⊆
      {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
        evEv (openSet3 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
    refine (eventually_all_finite D.low.finite_toSet).mpr fun B hB => ?_
    obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hD.low_ok B hB
    exact eventually_core3_subset (θ := θ) hκ hr hz hD.abar_ge h3 h4
      ((le_max_left _ _).trans h5) le_rfl
      (by have := (le_max_right B.Ae (D.abar - B.Af)).trans h5; linarith)
      (fun m => coreLow (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi))
      (eventually_low_core hr hz k h1 h2)
  -- measurability, for large `m`
  have mQ : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.high,
      MeasurableSet (voidEF (WP_T3.V r θ z) k m (r * B.s0) (r * B.Af)) ∧
        MeasurableSet (coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi)) :=
    (eventually_all_finite D.high.finite_toSet).mpr fun B _ =>
      (eventually_measurableSet_voidEF _ k _ _).and (eventually_measurableSet_coreHigh _ k _ _)
  have mS : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.high, ∀ s ∈ B.strips, MeasurableSet
      (pieces3Ev (WP_T3.V r θ z) k m (r * s.sLo) (r * s.sHi) (r * s.b) (r * B.lo) (r * B.hi)) :=
    (eventually_all_finite D.high.finite_toSet).mpr fun B _ =>
      (eventually_all_finite B.strips.finite_toSet).mpr fun s _ =>
        eventually_measurableSet_pieces3_disk 2 _ _ _ _ _ _ _ _
  have mL : ∀ᶠ m : ℕ in atTop, ∀ B ∈ D.low,
      MeasurableSet (voidEF (WP_T3.V r θ z) k m (r * B.s) (r * B.Af)) ∧
        MeasurableSet (coreLow (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi)) :=
    (eventually_all_finite D.low.finite_toSet).mpr fun B _ =>
      (eventually_measurableSet_voidEF _ k _ _).and (eventually_measurableSet_coreLow _ k _ _)
  have hbound : ∀ᶠ m : ℕ in atTop,
      (D.high.map fun B => torPi m (voidEF (WP_T3.V r θ z) k m (r * B.s0) (r * B.Af) ∩
          coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi)) +
        (B.strips.map fun s => torPi m (pieces3Ev (WP_T3.V r θ z) k m (r * s.sLo) (r * s.sHi)
          (r * s.b) (r * B.lo) (r * B.hi))).sum).sum +
        (D.low.map fun B => torPi m (voidEF (WP_T3.V r θ z) k m (r * B.s) (r * B.Af) ∩
          coreLow (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi))).sum ≤
        evP (openSet3 k) κ c m (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
    filter_upwards [hQ, hS, hL, mQ, mS, mL] with m h1 h2 h3 h4 h5 h6
    exact measure_bins_le (torPi m) _ hr hD
      (measurableSet_evSet _ (measurableSet_openSet3 k) κ c m _ _) h1 h2 h3 h4 h5 h6
  -- the limit of the sum over the pieces
  have hlim := (tendsto_list_sum D.high fun B hB =>
      ((tendsto_torPi_law3_high_disk 2
        (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
        (WP_T3.vert (WP_T3.V r θ z) k) (r * B.s0) (r * B.Af)
        (mul_le_mul_of_nonneg_left (hD.high_ok B hB).2.1.le hr0)).congr
          (f₂ := fun m : ℕ => torPi m (voidEF (WP_T3.V r θ z) k m (r * B.s0) (r * B.Af) ∩
            coreHigh (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi)))
          fun m => by simp only [voidEF_inter_coreHigh]).add
      (tendsto_list_sum B.strips fun s hs => tendsto_torPi_pieces3_disk 2
        (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
        (WP_T3.vert (WP_T3.V r θ z) k)
        (mul_le_mul_of_nonneg_left ((hD.high_ok B hB).2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).2.1.le hr0)
        (r * s.b) (mul_le_mul_of_nonneg_left (hD.high_ok B hB).2.1.le hr0))).add
    (tendsto_list_sum D.low fun B hB => (tendsto_torPi_law3_low_disk 2
        (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
        (WP_T3.vert (WP_T3.V r θ z) k) (r * B.s) (r * B.Af)
        (mul_le_mul_of_nonneg_left (hD.low_ok B hB).2.1.le hr0)).congr
          (f₂ := fun m : ℕ => torPi m (voidEF (WP_T3.V r θ z) k m (r * B.s) (r * B.Af) ∩
            coreLow (WP_T3.V r θ z) k m (r * B.lo) (r * B.hi)))
          fun m => by simp only [voidEF_inter_coreLow])
  refine le_trans ?_ ((hlim.liminf_eq.symm.le).trans (liminf_le_liminf hbound))
  -- the limit is at least the Poisson value of the data
  unfold h3val
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · refine (WP_T3.ofReal_list_sum_le _ _).trans (List.sum_le_sum fun B hB => ?_)
    obtain ⟨-, h1, -, -, -, -, -, h7, h8, h9, h10, h11, hst, -⟩ := hD.high_ok B hB
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      simp only [area_free_V hr, area_union_V hr]
      rw [← mul_sub]
      exact law3High_value_le (mul_le_mul_of_nonneg_left h11 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) h7) (mul_le_mul_of_nonneg_left h8 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) h9) (mul_le_mul_of_nonneg_left h10 (sq_nonneg r))
    · refine (WP_T3.ofReal_list_sum_le _ _).trans (List.sum_le_sum fun s hs => ?_)
      obtain ⟨-, -, -, -, g5, g6, g7, g8, g9, g10, g11⟩ := hst s hs
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [area_free_V hr, area_union_V hr, area_ring_V hr]
      rw [← mul_sub]
      exact pieces3_value_le (mul_le_mul_of_nonneg_left g9 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) g10) (mul_le_mul_of_nonneg_left g11 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) g5) (mul_le_mul_of_nonneg_left g6 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) g7) (mul_le_mul_of_nonneg_left g8 (sq_nonneg r))
  · refine (WP_T3.ofReal_list_sum_le _ _).trans (List.sum_le_sum fun B hB => ?_)
    obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10, h11⟩ := hD.low_ok B hB
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [area_free_V hr, area_union_V hr]
    rw [← mul_sub]
    exact law3Low_value_le (mul_le_mul_of_nonneg_left h9 (sq_nonneg r))
      (mul_nonneg (sq_nonneg r) h7) (mul_le_mul_of_nonneg_left h8 (sq_nonneg r))
      (mul_nonneg (sq_nonneg r) h10) (mul_le_mul_of_nonneg_left h11 (sq_nonneg r))

end WP_T45

end

end TSPConstant
