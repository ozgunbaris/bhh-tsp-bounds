/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.AtomLimit
import TSPConstantL2.Gap2Prob.PalmMain

/-!
# G3: the lower limit of the main and bonus parts

`G3Stmt κ c t C` (`Assembly.lean`): for `κ > 0` and a measurable cell `C`,
`(1/2)(∫_C mainPart + ∫_C bonusPart) ≤ liminf_n Pn2 κ c t C n`.

Proof (Lemma 3.3 of the proof note; DESIGN Lemma 3). `palm_main` writes the left side as the
Palm integral `∫ palmF C Hmain`, and `le_liminf_tuples` (P1 `Prob/Marked.lean`) with `k = 3`
reduces the statement to a pointwise lower limit at each plane position `v = (p₁, p₂, p₃)` of the
three nearest points (`palmF_le_liminf`). Let `|p₁| < |p₂| < |p₃| = r₃` and `coordP p₂ p₃ ∈ C`. For
all large samples `marked (3 + m + 1) v z`:

* the distances among `o, p₁, p₂, p₃` are plane distances (`eventually_Dn_marked`), so
  `sCoord = coordP p₂ p₃` (`eventually_sCoord`);
* if no free point lies in `O = B(o, r₃)`, then `(p₁, p₂, p₃)` is the nearest triple of `o`
  (`eventually_sTrip`);
* `d₃(o) ≤ r₃`, and `p_i` is good when at least three points other than `p_i` lie in
  `B_i = B(p_i, w_i)`: the known points `known L_i B_i` and the free points in `B_i \ O`
  (`eventually_sGood`, from phase-1 `eventually_lt_kth_marked_iff`).

So the truncated count events `cntEv` of the atoms of `(B₂, B₃)` and of `(B₁, B₂, B₃)` outside `O`
lie in `{sSel}` and in `{sSel, p₁ good}`, and `∫ PF ≥ (1/2) P(cntEv₂₃) + (1/2) P(cntEv₁₂₃)`.
Their limits are `e^{-π r₃²}` times the truncated `atomLaw` probabilities (`tendsto_torPi_cntEv`),
which tend to `e^{-π r₃²} P(E₂E₃ | F)` and `e^{-π r₃²} P(E₁E₂E₃ | F)` as the truncation is removed
(`tendsto_atomLaw_truncSet`). Their mean is `palmF C Hmain v`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## The marked sample -/

/-- The plane positions of the marked points of `marked`: the origin and `v`. -/
abbrev markedPos {k : ℕ} (v : Fin k → Pt) : Fin (k + 1) → Pt := Fin.cons ((0 : ℝ), (0 : ℝ)) v

/-- The indices outside the standard tuple are the free indices. -/
theorem exists_freeIdx {k m : ℕ} (p : Fin (k + m + 1)) (hp : ∀ i, stdTuple k m i ≠ p) :
    ∃ j, WP_P6.freeIdx k m j = p := by
  have hpl := p.isLt
  have hk : k + 1 ≤ (p : ℕ) := by
    by_contra h
    exact hp ⟨p, by omega⟩ (Fin.ext rfl)
  refine ⟨⟨p - (k + 1), by omega⟩, Fin.ext ?_⟩
  simp only [WP_P6.freeIdx, Fin.val_succ, Fin.val_natAdd]
  omega

/-- **The marked distances are plane distances** for all large samples. -/
theorem eventually_Dn_marked (k : ℕ) (v : Fin k → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ (z : Fin m → Tor) (i p : Fin (k + 1)),
      Dn (marked (k + m + 1) v z) (stdTuple k m i) (stdTuple k m p) =
        euclidDist (markedPos v i) (markedPos v p) := by
  set C : ℝ := ∑ p, (|(markedPos v p).1| + |(markedPos v p).2|) with hC
  have hyC : ∀ p, |(markedPos v p).1| ≤ C ∧ |(markedPos v p).2| ≤ C := by
    intro p
    have h := Finset.single_le_sum (f := fun p => |(markedPos v p).1| + |(markedPos v p).2|)
      (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)
    have h1 := abs_nonneg (markedPos v p).1
    have h2 := abs_nonneg (markedPos v p).2
    constructor <;> linarith
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((k + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (WP_P5c.tendsto_size k))
  filter_upwards [hlim.eventually_gt_atTop (4 * C)] with m hm z i p
  rw [Dn_apply, WP_P6.marked_stdTuple, WP_P6.marked_stdTuple]
  have e : ∀ q : Fin (k + 1),
      (Fin.cons (0 : Tor) (fun l => iota (k + m + 1) (v l)) : Fin (k + 1) → Tor) q =
        iota (k + m + 1) (markedPos v q) := fun q => WP_P5c.markedPts_eq (k + m + 1) v q
  rw [e, e]
  obtain ⟨hi1, hi2⟩ := hyC i
  obtain ⟨hp1, hp2⟩ := hyC p
  refine torDist_iota_eq ?_ ?_
  · calc |(markedPos v i).1 - (markedPos v p).1| ≤ |(markedPos v i).1| + |(markedPos v p).1| := abs_sub _ _
      _ ≤ Real.sqrt ((k + m + 1 : ℕ) : ℝ) / 2 := by linarith
  · calc |(markedPos v i).2 - (markedPos v p).2| ≤ |(markedPos v i).2| + |(markedPos v p).2| := abs_sub _ _
      _ ≤ Real.sqrt ((k + m + 1 : ℕ) : ℝ) / 2 := by linarith

/-- The distance from the origin to a free point is the plane norm of its representative. -/
theorem Dn_marked_free {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) (j : Fin m) :
    Dn (marked (k + m + 1) v z) (stdTuple k m 0) (WP_P6.freeIdx k m j) =
      euclidDist (torLift (k + m + 1) (z j)) (0, 0) := by
  rw [Dn_apply, WP_P6.marked_freeIdx, WP_P3.marked_stdTuple_zero]
  exact sqrt_mul_torDist_zero (by omega) (z j)

/-- The distance from the origin to a marked point is its plane norm. -/
theorem euclidDist_markedPos_zero {k : ℕ} (v : Fin k → Pt) (l : Fin k) :
    euclidDist (markedPos v 0) (markedPos v l.succ) = nrm (v l) := by
  show euclidDist (0, 0) (v l) = nrm (v l)
  rw [BHHBounds.euclidDist_symm]
  rfl

/-! ## Third nearest distances as counts -/

/-- The number of marked points other than `i` within `w` of the marked point `i`. -/
def markedCount {k : ℕ} (v : Fin k → Pt) (i : Fin (k + 1)) (w : ℝ) : ℕ :=
  ((Finset.univ.erase i).filter fun p => euclidDist (markedPos v i) (markedPos v p) ≤ w).card

/-- `d₃ ≤ w` at a marked point when at least three other points lie within `w` of it. -/
theorem eventually_kth_le {k : ℕ} (v : Fin k → Pt) (i : Fin (k + 1)) (w : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      3 ≤ markedCount v i w + countIn z (torLift (k + m + 1) ⁻¹' cdisk (markedPos v i) w) →
      kth (Dn (marked (k + m + 1) v z)) 3 (stdTuple k m i) ≤ w := by
  filter_upwards [eventually_lt_kth_marked_iff k 3 (by norm_num) v i w] with m hm z h3
  by_contra h
  have h' : markedCount v i w + countIn z (torLift (k + m + 1) ⁻¹' cdisk (markedPos v i) w) < 3 :=
    (hm z).mp (not_le.mp h)
  omega

/-- `d₃(o) ≤ r` when at least three marked points lie within `r` of the origin. -/
theorem eventually_kth_origin_le {k : ℕ} (v : Fin k → Pt) {r : ℝ} (h3 : 3 ≤ markedCount v 0 r) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      kth (Dn (marked (k + m + 1) v z)) 3 (stdTuple k m 0) ≤ r :=
  (eventually_kth_le v 0 r).mono fun _ hm z => hm z (by omega)

/-- The three marked points lie within `r` of the origin when their norms are at most `r`. -/
theorem markedCount_origin (v : Fin 3 → Pt) {r : ℝ} (hv : ∀ l, nrm (v l) ≤ r) : markedCount v 0 r = 3 := by
  have hall : ∀ p ∈ Finset.univ.erase (0 : Fin 4), euclidDist (markedPos v 0) (markedPos v p) ≤ r := by
    intro p hp
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hp).1
    rw [euclidDist_markedPos_zero]
    exact hv l
  unfold markedCount
  calc _ = (Finset.univ.erase (0 : Fin 4)).card := by rw [Finset.filter_true_of_mem hall]
    _ = 3 := by decide

/-- `p` is good as seen from `u` when `d(u, p) = a`, `d₃(u) ≤ r₃` and `d₃(p) ≤ wR κ c t a r₃`. -/
theorem sGood_of_kth {n : ℕ} {κ c t : ℝ} (hκ : 0 < κ) {d : Fin n → Fin n → ℝ} {u p : Fin n}
    {a r3 : ℝ} (hd : d u p = a) (hu : kth d 3 u ≤ r3) (hp : kth d 3 p ≤ wR κ c t a r3) :
    sGood κ c t d u p := by
  rw [kth_three] at hu hp
  unfold sGood gap pot
  have h1 : κ * third d u ≤ κ * r3 := mul_le_mul_of_nonneg_left hu hκ.le
  have h2 : κ * third d p ≤ κ * wR κ c t a r3 := mul_le_mul_of_nonneg_left hp hκ.le
  have h3 : κ * wR κ c t a r3 = a - c - t - κ * r3 := by
    unfold wR
    field_simp
  refine le_max_of_le_left ?_
  rw [hd]
  linarith

/-! ## Known points as counts -/

theorem card_filter_three {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Fin 4 → Prop) [DecidablePred P] :
    (({a, b, c} : Finset (Fin 4)).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  ring

open Classical in
theorem known_three_ite (a b c : Pt) (A : Set Pt) :
    known [a, b, c] A =
      (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) + (if c ∈ A then 1 else 0) := by
  rw [known_cons a, known_cons b, known_singleton, known_singleton, known_singleton]
  ring

/-- The marked count of the point `i` is the count of the known points of the other indices. -/
theorem markedCount_eq_known (v : Fin 3 → Pt) {i a b c : Fin 4} (he : Finset.univ.erase i = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : ℝ) :
    markedCount v i w = known [markedPos v a, markedPos v b, markedPos v c] (cdisk (markedPos v i) w) := by
  classical
  have hP : ∀ q, (euclidDist (markedPos v i) (markedPos v q) ≤ w) ↔ (markedPos v q ∈ cdisk (markedPos v i) w) := by
    intro q
    rw [BHHBounds.euclidDist_symm]
    rfl
  unfold markedCount
  rw [he, card_filter_three hab hac hbc, known_three_ite, if_congr (hP a) rfl rfl,
    if_congr (hP b) rfl rfl, if_congr (hP c) rfl rfl]

theorem markedCount_one (v : Fin 3 → Pt) (w : ℝ) :
    markedCount v 1 w = known [(0, 0), v 1, v 2] (cdisk (v 0) w) := by
  have he : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known v (i := 1) (a := 0) (b := 2) (c := 3) he (by decide) (by decide)
    (by decide) w

theorem markedCount_two (v : Fin 3 → Pt) (w : ℝ) :
    markedCount v 2 w = known [(0, 0), v 0, v 2] (cdisk (v 1) w) := by
  have he : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known v (i := 2) (a := 0) (b := 1) (c := 3) he (by decide) (by decide)
    (by decide) w

theorem markedCount_three (v : Fin 3 → Pt) (w : ℝ) :
    markedCount v 3 w = known [(0, 0), v 0, v 1] (cdisk (v 2) w) := by
  have he : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by
    ext x
    fin_cases x <;> simp
  exact markedCount_eq_known v (i := 3) (a := 0) (b := 1) (c := 2) he (by decide) (by decide)
    (by decide) w

/-! ## The events of the selection for all large samples -/

/-- **`p_i` is good** when the free points in `B_i \ O` and the known points in `B_i` are at least
three, for all large samples. -/
theorem eventually_sGood {κ c t : ℝ} (hκ : 0 < κ) (v : Fin 3 → Pt)
    (hv : ∀ l, nrm (v l) ≤ nrm (v 2)) (i : Fin 4) {p : Pt} (hp : markedPos v i = p) (L : List Pt)
    (O : Set Pt)
    (hL : markedCount v i (wR κ c t (nrm p) (nrm (v 2))) =
      known L (cdisk p (wR κ c t (nrm p) (nrm (v 2))))) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      3 ≤ countIn z (torLift (3 + m + 1) ⁻¹' (cdisk p (wR κ c t (nrm p) (nrm (v 2))) \ O)) +
        known L (cdisk p (wR κ c t (nrm p) (nrm (v 2)))) →
      sGood κ c t (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m 0) (stdTuple 3 m i) := by
  set w := wR κ c t (nrm p) (nrm (v 2)) with hw
  filter_upwards [eventually_Dn_marked 3 v, eventually_kth_le v i w,
    eventually_kth_origin_le v (markedCount_origin v hv).ge] with m hD hk h0 z hz
  refine sGood_of_kth hκ (a := nrm p) (r3 := nrm (v 2)) ?_ (h0 z) (hk z ?_)
  · rw [hD z 0 i, hp]
    show euclidDist (0, 0) p = nrm p
    rw [BHHBounds.euclidDist_symm]
    rfl
  · have hsub : countIn z (torLift (3 + m + 1) ⁻¹' (cdisk p w \ O)) ≤
        countIn z (torLift (3 + m + 1) ⁻¹' cdisk (markedPos v i) w) := by
      rw [hp]
      exact WP_P5c.countIn_le_of_subset z (preimage_mono sdiff_subset)
    rw [hL]
    omega

/-- **`(p₁, p₂, p₃)` is the nearest triple of `o`** when no free point lies in `O = B(o, r₃)`, for
all large samples. -/
theorem eventually_sTrip (v : Fin 3 → Pt) (h01 : nrm (v 0) < nrm (v 1))
    (h12 : nrm (v 1) < nrm (v 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      countIn z (torLift (3 + m + 1) ⁻¹' cdisk (0, 0) (nrm (v 2))) = 0 →
      sTrip (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m) := by
  filter_upwards [eventually_Dn_marked 3 v] with m hD z hz
  have e : ∀ l : Fin 3,
      Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m l.succ) = nrm (v l) := by
    intro l
    rw [hD z 0 l.succ, euclidDist_markedPos_zero]
  have e1 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m 1) = nrm (v 0) := e 0
  have e2 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m 2) = nrm (v 1) := e 1
  have e3 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m 3) = nrm (v 2) := e 2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    exact h01
  · rw [e2, e3]
    exact h12
  · intro p hp
    obtain ⟨j, rfl⟩ := exists_freeIdx p hp
    rw [e3, Dn_marked_free]
    have hj : z j ∉ torLift (3 + m + 1) ⁻¹' cdisk (0, 0) (nrm (v 2)) :=
      (countIn_eq_zero_iff z _).mp hz j
    exact not_le.mp hj

/-- **The cell coordinates of the sample are `coordP p₂ p₃`** for all large samples. -/
theorem eventually_sCoord (v : Fin 3 → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      sCoord (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m) = coordP (v 1) (v 2) := by
  filter_upwards [eventually_Dn_marked 3 v] with m hD z
  have e2 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m 2) = nrm (v 1) := by
    rw [hD z 0 2]
    exact euclidDist_markedPos_zero v 1
  have e3 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 0) (stdTuple 3 m 3) = nrm (v 2) := by
    rw [hD z 0 3]
    exact euclidDist_markedPos_zero v 2
  have e23 : Dn (marked (3 + m + 1) v z) (stdTuple 3 m 2) (stdTuple 3 m 3) =
      euclidDist (v 1) (v 2) := hD z 2 3
  unfold sCoord coordP
  rw [e2, e3, e23]

/-! ## The pointwise lower limit -/

theorem ofReal_mul_half_add {ε : ℝ} (hε : 0 ≤ ε) {μ ν : ℝ≥0∞} (hμ : μ ≠ ∞) (hν : ν ≠ ∞) :
    ENNReal.ofReal (ε * ((μ.toReal + ν.toReal) / 2)) =
      2⁻¹ * (ENNReal.ofReal ε * μ) + 2⁻¹ * (ENNReal.ofReal ε * ν) := by
  have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hx : 0 ≤ ε * μ.toReal := mul_nonneg hε ENNReal.toReal_nonneg
  have hy : 0 ≤ ε * ν.toReal := mul_nonneg hε ENNReal.toReal_nonneg
  rw [show ε * ((μ.toReal + ν.toReal) / 2) = 2⁻¹ * (ε * μ.toReal) + 2⁻¹ * (ε * ν.toReal) by ring,
    ENNReal.ofReal_add (mul_nonneg (by norm_num) hx) (mul_nonneg (by norm_num) hy),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hε, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal hμ, ENNReal.ofReal_toReal hν, h2]

theorem ofReal_half_le {x : ℝ} (hx : 0 ≤ x) : (2⁻¹ : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + x) / 2) := by
  calc (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((1 + x) / 2) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The pointwise lower limit of G3**: at each plane position `v` of the three nearest points,
`palmF C Hmain v` is at most the lower limit of the conditional expectations of the functional
`PF` of the marked samples. -/
theorem palmF_le_liminf {κ c t : ℝ} (hκ : 0 < κ) (C : Set (ℝ × ℝ × ℝ)) (v : Fin 3 → Pt) :
    palmF C (Hmain κ c t) v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, PF κ c t C (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m) atTop := by
  classical
  unfold palmF
  split_ifs with hv
  swap
  · rw [ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨h01, h12, hCv⟩ := hv
  have hv2 : ∀ l, nrm (v l) ≤ nrm (v 2) := by
    intro l
    fin_cases l
    · exact (h01.trans h12).le
    · exact h12.le
    · exact le_rfl
  -- the discs `B_j` of the three nearest points and the set `O`
  set O : Set Pt := cdisk (0, 0) (nrm (v 2)) with hO
  set B : Fin 3 → Set Pt := fun j => cdisk (v j) (wR κ c t (nrm (v j)) (nrm (v 2))) with hB
  set S2 : Fin 2 → Set Pt := ![B 1, B 2] with hS2
  set S3 : Fin 3 → Set Pt := ![B 0, B 1, B 2] with hS3
  set E2 : (Fin 2 → ℕ) → Prop := fun N =>
    3 ≤ N 0 + known [(0, 0), v 0, v 2] (B 1) ∧ 3 ≤ N 1 + known [(0, 0), v 0, v 1] (B 2) with hE2
  set E3 : (Fin 3 → ℕ) → Prop := fun N =>
    3 ≤ N 0 + known [(0, 0), v 1, v 2] (B 0) ∧ 3 ≤ N 1 + known [(0, 0), v 0, v 2] (B 1) ∧
      3 ≤ N 2 + known [(0, 0), v 0, v 1] (B 2) with hE3
  have hOm : MeasurableSet O := measurableSet_cdisk' _ _
  have hOb : Bornology.IsBounded O := WP_P5c.isBounded_cdisk _ _
  have hS2m : ∀ j, MeasurableSet (S2 j) := by
    intro j
    fin_cases j <;> exact measurableSet_cdisk' _ _
  have hS2b : ∀ j, Bornology.IsBounded (S2 j) := by
    intro j
    fin_cases j <;> exact WP_P5c.isBounded_cdisk _ _
  have hS3m : ∀ j, MeasurableSet (S3 j) := by
    intro j
    fin_cases j <;> exact measurableSet_cdisk' _ _
  have hS3b : ∀ j, Bornology.IsBounded (S3 j) := by
    intro j
    fin_cases j <;> exact WP_P5c.isBounded_cdisk _ _
  -- the selection events for all large samples
  have hg1 := eventually_sGood (c := c) (t := t) hκ v hv2 1 (p := v 0) rfl
    [(0, 0), v 1, v 2] O (markedCount_one v _)
  have hg2 := eventually_sGood (c := c) (t := t) hκ v hv2 2 (p := v 1) rfl
    [(0, 0), v 0, v 2] O (markedCount_two v _)
  have hg3 := eventually_sGood (c := c) (t := t) hκ v hv2 3 (p := v 2) rfl
    [(0, 0), v 0, v 1] O (markedCount_three v _)
  have hsel2 : ∀ N, ∀ᶠ m : ℕ in atTop, ∀ z, z ∈ cntEv 3 S2 O E2 N m →
      sSel κ c t C (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m) := by
    intro N
    filter_upwards [eventually_sTrip v h01 h12, eventually_sCoord v, hg2, hg3]
      with m ht hc h2 h3 z hz
    obtain ⟨h0, hE⟩ := cntEv_spec hz
    obtain ⟨hE1, hE2⟩ := hE
    exact ⟨ht z h0, by rw [hc z]; exact hCv, h2 z hE1, h3 z hE2⟩
  have hsel3 : ∀ N, ∀ᶠ m : ℕ in atTop, ∀ z, z ∈ cntEv 3 S3 O E3 N m →
      sSel κ c t C (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m) ∧
        sGood κ c t (Dn (marked (3 + m + 1) v z)) (stdTuple 3 m 0) (stdTuple 3 m 1) := by
    intro N
    filter_upwards [eventually_sTrip v h01 h12, eventually_sCoord v, hg1, hg2, hg3]
      with m ht hc h1 h2 h3 z hz
    obtain ⟨h0, hE⟩ := cntEv_spec hz
    obtain ⟨hE1, hE2, hE3⟩ := hE
    exact ⟨⟨ht z h0, by rw [hc z]; exact hCv, h2 z hE2, h3 z hE3⟩, h1 z hE1⟩
  -- the value
  have hexp : Real.exp (-area O) = Real.exp (-(Real.pi * nrm (v 2) ^ 2)) := by
    rw [hO, area_cdisk _ (nrm_nonneg _)]
  have hH : Hmain κ c t (v 0, v 1, v 2) =
      ((atomLaw S2 O {k | E2 (setCount k)}).toReal +
        (atomLaw S3 O {k | E3 (setCount k)}).toReal) / 2 := rfl
  rw [hH, ← hexp, ofReal_mul_half_add (Real.exp_pos _).le (measure_ne_top _ _)
    (measure_ne_top _ _)]
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr two_ne_zero
  refine le_liminf_of_trunc
    (a := fun N m => 2⁻¹ * torPi m (cntEv 3 S2 O E2 N m) + 2⁻¹ * torPi m (cntEv 3 S3 O E3 N m))
    (L := fun N => 2⁻¹ * (ENNReal.ofReal (Real.exp (-area O)) * atomLaw S2 O (truncSet E2 N)) +
      2⁻¹ * (ENNReal.ofReal (Real.exp (-area O)) * atomLaw S3 O (truncSet E3 N))) ?_ ?_ ?_
  · intro N
    filter_upwards [hsel2 N, hsel3 N] with m h2 h3
    have hZ2 := measurableSet_cntEv 3 N m hS2m hOm E2
    have hZ3 := measurableSet_cntEv 3 N m hS3m hOm E3
    calc 2⁻¹ * torPi m (cntEv 3 S2 O E2 N m) + 2⁻¹ * torPi m (cntEv 3 S3 O E3 N m)
        = ∫⁻ z, ((cntEv 3 S2 O E2 N m).indicator (fun _ => (2⁻¹ : ℝ≥0∞)) z +
            (cntEv 3 S3 O E3 N m).indicator (fun _ => (2⁻¹ : ℝ≥0∞)) z) ∂torPi m := by
          rw [lintegral_add_left (measurable_const.indicator hZ2), lintegral_indicator_const hZ2,
            lintegral_indicator_const hZ3]
      _ ≤ ∫⁻ z, PF κ c t C (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m := by
          refine lintegral_mono fun z => ?_
          unfold PF Pval
          by_cases hz3 : z ∈ cntEv 3 S3 O E3 N m
          · obtain ⟨hs, hg⟩ := h3 z hz3
            rw [if_pos hs, if_pos hg, indicator_of_mem hz3]
            have hi : (cntEv 3 S2 O E2 N m).indicator (fun _ => (2⁻¹ : ℝ≥0∞)) z ≤ 2⁻¹ := by
              by_cases h : z ∈ cntEv 3 S2 O E2 N m
              · rw [indicator_of_mem h]
              · rw [indicator_of_notMem h]
                exact zero_le
            calc _ ≤ (2⁻¹ : ℝ≥0∞) + 2⁻¹ := add_le_add hi le_rfl
              _ = ENNReal.ofReal ((1 + 1) / 2) := by
                  rw [ENNReal.inv_two_add_inv_two]
                  norm_num
          · rw [indicator_of_notMem hz3, add_zero]
            by_cases hz2 : z ∈ cntEv 3 S2 O E2 N m
            · rw [indicator_of_mem hz2, if_pos (h2 z hz2)]
              exact ofReal_half_le (by split_ifs <;> norm_num)
            · rw [indicator_of_notMem hz2]
              exact zero_le
  · intro N
    exact (ENNReal.Tendsto.const_mul (tendsto_torPi_cntEv 3 N hS2m hS2b hOm hOb E2)
      (Or.inr hhalf)).add (ENNReal.Tendsto.const_mul
        (tendsto_torPi_cntEv 3 N hS3m hS3b hOm hOb E3) (Or.inr hhalf))
  · exact (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (tendsto_atomLaw_truncSet S2 O E2)
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hhalf)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (tendsto_atomLaw_truncSet S3 O E3)
        (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hhalf))

/-! ## G3 -/

/-- **G3**: for `κ > 0` and a measurable cell `C`, the lower limit of the main and bonus parts of
the sample is at least `(1/2)(∫_C mainPart + ∫_C bonusPart)`. -/
theorem g3Stmt_holds {κ c t : ℝ} (hκ : 0 < κ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    G3Stmt κ c t C := by
  unfold G3Stmt
  rw [← palm_main hC]
  simp only [Pn2_eq]
  exact le_liminf_tuples 3 (PF κ c t C) (PF_perm κ c t C) (PF_trans κ c t C) (PF_meas κ c t hC)
    (palmF C (Hmain κ c t)) fun v => palmF_le_liminf hκ C v

end Gap2

end

end TSPConstantL2
