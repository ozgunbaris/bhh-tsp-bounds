/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 9: the law of the next decision configuration
given the cells read so far (the box law, part of item B2 of RECORD.md Section 5.2).

`cellMeasure_κsOf_eq`: under the law of a finite strip given its cells after `N` steps, the decision
configuration of the step `N` is `κ` with probability `π(κ | c_N)`, where `c_N` is the cell
configuration before the step `N` (Lemma Y1.8 in measure form). The event is a box in the
coordinates `w + N + Ly - i` (heights) and `w + N + Lg - i - 1` (gaps); its probability is the
product of the child laws of `ChildLaw.lean`.
-/
import TSPConstant3.Upper.Y1.ChildLaw

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open WP_U6c (Samp ofTrunc)

noncomputable section

namespace Y1

theorem heightClassLaw_eq_of_heightSet_eq {G G' : StripGrid} (hh : G.h = G'.h) {c : Fin G.Ny}
    {c' : Fin G'.Ny} (hs : G.heightSet c = G'.heightSet c') :
    G.heightClassLaw c = G'.heightClassLaw c' := by
  unfold StripGrid.heightClassLaw
  rw [hs, heightLaw_congr hh]

theorem gapClassLaw_eq_of_gapSet_eq {G G' : StripGrid} (hh : G.h = G'.h) {c : Fin G.Ng}
    {c' : Fin G'.Ng} (hs : G.gapSet c = G'.gapSet c') : G.gapClassLaw c = G'.gapClassLaw c' := by
  unfold StripGrid.gapClassLaw
  rw [hs, gapLaw_congr hh]

theorem trivGrid_refY' {G : StripGrid} {h : ℝ} (hh : 0 < h) (hG : G.h = h) (b' : Fin G.Ny) :
    ∃ c : Fin (trivGrid h hh).Ny, G.heightSet b' ⊆ (trivGrid h hh).heightSet c :=
  ⟨⟨0, Nat.one_pos⟩, by rw [trivGrid_heightSet, ← hG]; exact heightSet_subset_Ico G b'⟩

theorem trivGrid_refG' {G : StripGrid} {h : ℝ} (hh : 0 < h) (a' : Fin G.Ng) :
    ∃ c : Fin (trivGrid h hh).Ng, G.gapSet a' ⊆ (trivGrid h hh).gapSet c :=
  ⟨⟨0, Nat.one_pos⟩, by rw [trivGrid_gapSet]; exact gapSet_subset_Ici' G a'⟩

open Classical in
/-- The weight `π(κ | c)` as the product of its height part and its gap part. -/
theorem revW_eq_mul (R : RevGrids) (c : R.Config) (κ : R.DConf) :
    R.revW c κ =
      ((R.Gy 0).pHeight (κ.1 0) * ∏ i : Fin (R.w + R.Ly),
        (if (R.Gy i.succ).heightSet (κ.1 i.succ) ⊆ (R.Gy i.castSucc).heightSet (c.1 i) then
          (R.Gy i.succ).pHeight (κ.1 i.succ) / (R.Gy i.castSucc).pHeight (c.1 i) else 0)) *
      ((R.Gg R.g0).pGap (κ.2 R.g0) * ∏ i : Fin (R.w - 1 + R.Lg),
        (if (R.Gg (R.gNext i)).gapSet (κ.2 (R.gNext i)) ⊆ (R.Gg (Fin.castLE R.le_gap i)).gapSet (c.2 i)
          then (R.Gg (R.gNext i)).pGap (κ.2 (R.gNext i)) / (R.Gg (Fin.castLE R.le_gap i)).pGap (c.2 i)
          else 0)) := by
  have hprod : ∀ {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (r : Fin n → ℝ),
      ∏ i, (if P i then r i else 0) = if ∀ i, P i then ∏ i, r i else 0 := by
    intro n P _ r
    split_ifs with hP
    · exact Finset.prod_congr rfl fun i _ => if_pos (hP i)
    · push_neg at hP
      obtain ⟨i, hi⟩ := hP
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [hprod, hprod]
  unfold RevGrids.revW RevGrids.compat
  split_ifs <;> simp_all

variable (Q : RevProblem)

/-- The height index of the step `N` as a coordinate of a finite strip. -/
def ιy (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) (i : Fin (Q.R.w + Q.R.Ly + 1)) :
    Fin (K + 1) := ⟨Q.R.w + N + Q.R.Ly - i.val, by omega⟩

/-- The gap index of the step `N` as a coordinate of a finite strip. -/
def ιg (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) (i : Fin (Q.R.w + Q.R.Lg)) : Fin K :=
  ⟨Q.R.w + N + Q.R.Lg - i.val - 1, by omega⟩

theorem ιy_injective (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) :
    Function.Injective (ιy Q N K hK) := by
  intro i j hij
  simp only [ιy, Fin.mk.injEq] at hij
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

theorem ιg_injective (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) :
    Function.Injective (ιg Q N K hK) := by
  intro i j hij
  simp only [ιg, Fin.mk.injEq] at hij
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

/-- The event `κ_N = κ` as a box. -/
theorem setOf_κsOf_eq (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) (κ : Q.R.DConf) :
    {p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) | κsOf Q (ofTrunc p) N = κ} =
      {x : Fin K → ℝ | ∀ i, x (ιg Q N K hK i) ∈ {z | gCell (Q.R.Gg i) z = κ.2 i}} ×ˢ
        {y : Fin (K + 1) → ℝ | ∀ i, y (ιy Q N K hK i) ∈ {z | hCell (Q.R.Gy i) z = κ.1 i}} := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_prod]
  unfold κsOf Ycfg ofTrunc
  rw [Prod.ext_iff, funext_iff, funext_iff]
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h2 i
      rwa [WP_U3.extR_of_lt _ (by have := i.isLt; omega)] at this
    · have := h1 i
      rwa [WP_U3.extR_of_lt _ (by have := i.isLt; omega)] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [WP_U3.extR_of_lt _ (by have := i.isLt; omega)]
      exact h2 i
    · rw [WP_U3.extR_of_lt _ (by have := i.isLt; omega)]
      exact h1 i

/-- The cell configuration before the step `N`, height part: the cell of the vertex
`w - 1 + N + Ly - j` in the grid of age index `j`. -/
theorem cfgAt_fst (p : Samp) (N : ℕ) (j : Fin (Q.R.w + Q.R.Ly)) :
    (cfgAt Q (c0Of Q p) (κsOf Q p) N).1 j =
      hCell (Q.R.Gy j.castSucc) (p.2 (Q.R.w - 1 + N + Q.R.Ly - j.val)) := by
  have hw := Q.R.w_pos
  cases N with
  | zero => rfl
  | succ N =>
    change hCell (Q.R.Gy j.castSucc) (p.2 (Q.R.w + N + Q.R.Ly - j.val)) = _
    rw [show Q.R.w + N + Q.R.Ly - j.val = Q.R.w - 1 + (N + 1) + Q.R.Ly - j.val by omega]

/-- The cell configuration before the step `N`, gap part. -/
theorem cfgAt_snd (p : Samp) (N : ℕ) (j : Fin (Q.R.w - 1 + Q.R.Lg)) :
    (cfgAt Q (c0Of Q p) (κsOf Q p) N).2 j =
      gCell (Q.R.Gg (Fin.castLE Q.R.le_gap j)) (p.1 (Q.R.w - 1 + N + Q.R.Lg - j.val - 1)) := by
  have hw := Q.R.w_pos
  cases N with
  | zero => rfl
  | succ N =>
    change gCell (Q.R.Gg (Fin.castLE Q.R.le_gap j)) (p.1 (Q.R.w + N + Q.R.Lg - j.val - 1)) = _
    rw [show Q.R.w + N + Q.R.Lg - j.val - 1 = Q.R.w - 1 + (N + 1) + Q.R.Lg - j.val - 1 by omega]

/-! ## The factors of the box -/

open Classical in
theorem heightLaw_child_of_eq {G G0 G' : StripGrid} (hG : G = G0) (c : Fin G.Ny) (hh : G'.h = G0.h)
    (href : ∀ b' : Fin G'.Ny, ∃ c0 : Fin G0.Ny, G'.heightSet b' ⊆ G0.heightSet c0) (b' : Fin G'.Ny)
    {y : ℝ} (hy : y ∈ G.heightSet c) :
    G.heightClassLaw c {z | hCell G' z = b'} = ENNReal.ofReal
      (if G'.heightSet b' ⊆ G0.heightSet (hCell G0 y) then G'.pHeight b' / G0.pHeight (hCell G0 y)
        else 0) := by
  subst hG
  rw [hCell_eq_of_subset subset_rfl hy]
  exact heightClassLaw_hCell hh href c b'

open Classical in
theorem gapLaw_child_of_eq {G G0 G' : StripGrid} (hG : G = G0) (c : Fin G.Ng) (hh : G'.h = G0.h)
    (href : ∀ a' : Fin G'.Ng, ∃ c0 : Fin G0.Ng, G'.gapSet a' ⊆ G0.gapSet c0) (a' : Fin G'.Ng)
    {x : ℝ} (hx : x ∈ G.gapSet c) :
    G.gapClassLaw c {z | gCell G' z = a'} = ENNReal.ofReal
      (if G'.gapSet a' ⊆ G0.gapSet (gCell G0 x) then G'.pGap a' / G0.pGap (gCell G0 x) else 0) := by
  subst hG
  rw [gCell_eq_of_subset subset_rfl hx]
  exact gapClassLaw_gCell hh href c a'

theorem heightLaw_child_triv {G G' : StripGrid} {h : ℝ} {hh : 0 < h} (hG : G = trivGrid h hh)
    (c : Fin G.Ny) (hG' : G'.h = h) (b' : Fin G'.Ny) :
    G.heightClassLaw c {z | hCell G' z = b'} = ENNReal.ofReal (G'.pHeight b') := by
  subst hG
  rw [heightClassLaw_hCell hG' (trivGrid_refY' hh hG') c b', if_pos, trivGrid_pHeight, div_one]
  rw [trivGrid_heightSet, ← hG']
  exact heightSet_subset_Ico G' b'

theorem gapLaw_child_triv {G G' : StripGrid} {h : ℝ} {hh : 0 < h} (hG : G = trivGrid h hh)
    (c : Fin G.Ng) (hG' : G'.h = h) (a' : Fin G'.Ng) :
    G.gapClassLaw c {z | gCell G' z = a'} = ENNReal.ofReal (G'.pGap a') := by
  subst hG
  rw [gapClassLaw_gCell hG' (trivGrid_refG' hh) c a', if_pos, trivGrid_pGap, div_one]
  rw [trivGrid_gapSet]
  exact gapSet_subset_Ici' G' a'

theorem prod_g0_gNext (R : RevGrids) {M : Type*} [CommMonoid M] (f : Fin (R.w + R.Lg) → M) :
    ∏ i, f i = f R.g0 * ∏ j : Fin (R.w - 1 + R.Lg), f (R.gNext j) := by
  have hn : R.w + R.Lg = (R.w - 1 + R.Lg) + 1 := by have := R.w_pos; omega
  rw [← (finCongr hn.symm).prod_comp, Fin.prod_univ_succ]
  rfl

open Classical in
/-- **The box law** (Lemma Y1.8 in measure form): given its cells after `N` steps, a finite strip
has the decision configuration `κ` at the step `N` with probability `π(κ | c_N)`. -/
theorem cellMeasure_κsOf_eq (N K : ℕ) (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K)
    (gc : (l : Fin K) → Fin (GgS Q N l).Ng) (hc : (k : Fin (K + 1)) → Fin (GyS Q N k).Ny)
    {p₀ : (Fin K → ℝ) × (Fin (K + 1) → ℝ)} (hp₀ : InBox Q N gc hc p₀) (κ : Q.R.DConf) :
    cellMeasure (fun l : Fin K => GgS Q N l) (fun k : Fin (K + 1) => GyS Q N k) gc hc
        {p | κsOf Q (ofTrunc p) N = κ} =
      ENNReal.ofReal (Q.R.revW (cfgAt Q (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) N) κ) := by
  have hw := Q.R.w_pos
  have : ∀ l : Fin K, IsProbabilityMeasure ((GgS Q N l).gapClassLaw (gc l)) := fun l =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k : Fin (K + 1), IsProbabilityMeasure ((GyS Q N k).heightClassLaw (hc k)) := fun k =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  set c := cfgAt Q (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) N with hcdef
  rw [setOf_κsOf_eq Q N K hK κ]
  unfold cellMeasure
  rw [Measure.prod_prod, pi_setOf_forall _ (ιg Q N K hK) (ιg_injective Q N K hK),
    pi_setOf_forall _ (ιy Q N K hK) (ιy_injective Q N K hK), revW_eq_mul, mul_comm]
  -- heights
  have hH : ∏ i : Fin (Q.R.w + Q.R.Ly + 1), (GyS Q N (ιy Q N K hK i)).heightClassLaw
      (hc (ιy Q N K hK i)) {z | hCell (Q.R.Gy i) z = κ.1 i} =
      ENNReal.ofReal ((Q.R.Gy 0).pHeight (κ.1 0) * ∏ i : Fin (Q.R.w + Q.R.Ly),
        (if (Q.R.Gy i.succ).heightSet (κ.1 i.succ) ⊆ (Q.R.Gy i.castSucc).heightSet (c.1 i) then
          (Q.R.Gy i.succ).pHeight (κ.1 i.succ) / (Q.R.Gy i.castSucc).pHeight (c.1 i) else 0)) := by
    rw [Fin.prod_univ_succ]
    have h0 : GyS Q N (ιy Q N K hK 0) = trivGrid Q.R.h Q.R.h_pos := by
      unfold GyS
      rw [if_neg (by simp [ιy]; omega)]
    rw [heightLaw_child_triv h0 _ (Q.R.hy 0)]
    have hs : ∀ j : Fin (Q.R.w + Q.R.Ly), (GyS Q N (ιy Q N K hK j.succ)).heightClassLaw
        (hc (ιy Q N K hK j.succ)) {z | hCell (Q.R.Gy j.succ) z = κ.1 j.succ} = ENNReal.ofReal
        (if (Q.R.Gy j.succ).heightSet (κ.1 j.succ) ⊆ (Q.R.Gy j.castSucc).heightSet (c.1 j) then
          (Q.R.Gy j.succ).pHeight (κ.1 j.succ) / (Q.R.Gy j.castSucc).pHeight (c.1 j) else 0) := by
      intro j
      have hj := j.isLt
      have hG : GyS Q N (ιy Q N K hK j.succ) = Q.R.Gy j.castSucc := by
        unfold GyS
        rw [if_pos (by simp [ιy]; omega)]
        congr 1
        exact Fin.ext (by simp [yAgeS, ιy]; omega)
      have hcj : c.1 j = hCell (Q.R.Gy j.castSucc) (p₀.2 (ιy Q N K hK j.succ)) := by
        have hx : p₀.2 (ιy Q N K hK j.succ) = WP_U3.extR p₀.2 (Q.R.w - 1 + N + Q.R.Ly - j.val) := by
          rw [WP_U3.extR_of_lt _ (by omega)]
          exact congrArg p₀.2 (Fin.ext
            (show Q.R.w + N + Q.R.Ly - (j.val + 1) = Q.R.w - 1 + N + Q.R.Ly - j.val by omega))
        rw [hx, hcdef, cfgAt_fst]
        rfl
      rw [hcj]
      exact heightLaw_child_of_eq hG _ ((Q.R.hy _).trans (Q.R.hy _).symm) (Q.R.refY j) _
        (hp₀.2 (ιy Q N K hK j.succ))
    simp_rw [hs]
    rw [← ENNReal.ofReal_prod_of_nonneg, ← ENNReal.ofReal_mul (WP_U3.pHeight_nonneg _ _)]
    intro j _
    split_ifs
    · exact div_nonneg (WP_U3.pHeight_nonneg _ _) (WP_U3.pHeight_nonneg _ _)
    · exact le_rfl
  -- gaps
  have hn : Q.R.w + Q.R.Lg = (Q.R.w - 1 + Q.R.Lg) + 1 := by omega
  have hGp : ∏ i : Fin (Q.R.w + Q.R.Lg), (GgS Q N (ιg Q N K hK i)).gapClassLaw
      (gc (ιg Q N K hK i)) {z | gCell (Q.R.Gg i) z = κ.2 i} =
      ENNReal.ofReal ((Q.R.Gg Q.R.g0).pGap (κ.2 Q.R.g0) * ∏ i : Fin (Q.R.w - 1 + Q.R.Lg),
        (if (Q.R.Gg (Q.R.gNext i)).gapSet (κ.2 (Q.R.gNext i)) ⊆
            (Q.R.Gg (Fin.castLE Q.R.le_gap i)).gapSet (c.2 i) then
          (Q.R.Gg (Q.R.gNext i)).pGap (κ.2 (Q.R.gNext i)) /
            (Q.R.Gg (Fin.castLE Q.R.le_gap i)).pGap (c.2 i) else 0)) := by
    rw [prod_g0_gNext Q.R]
    have h0 : GgS Q N (ιg Q N K hK Q.R.g0) = trivGrid Q.R.h Q.R.h_pos := by
      unfold GgS
      rw [if_neg (by simp [ιg, RevGrids.g0]; omega)]
    rw [gapLaw_child_triv h0 _ (Q.R.hg _)]
    have hs : ∀ j : Fin (Q.R.w - 1 + Q.R.Lg), (GgS Q N (ιg Q N K hK (Q.R.gNext j))).gapClassLaw
        (gc (ιg Q N K hK (Q.R.gNext j))) {z | gCell (Q.R.Gg (Q.R.gNext j)) z = κ.2 (Q.R.gNext j)} =
        ENNReal.ofReal (if (Q.R.Gg (Q.R.gNext j)).gapSet (κ.2 (Q.R.gNext j)) ⊆
            (Q.R.Gg (Fin.castLE Q.R.le_gap j)).gapSet (c.2 j) then
          (Q.R.Gg (Q.R.gNext j)).pGap (κ.2 (Q.R.gNext j)) /
            (Q.R.Gg (Fin.castLE Q.R.le_gap j)).pGap (c.2 j) else 0) := by
      intro j
      have hj := j.isLt
      have hG : GgS Q N (ιg Q N K hK (Q.R.gNext j)) = Q.R.Gg (Fin.castLE Q.R.le_gap j) := by
        unfold GgS
        rw [if_pos (by simp [ιg, RevGrids.gNext]; omega)]
        congr 1
        exact Fin.ext (by simp [gAgeS, ιg, RevGrids.gNext]; omega)
      have hcj : c.2 j = gCell (Q.R.Gg (Fin.castLE Q.R.le_gap j)) (p₀.1 (ιg Q N K hK (Q.R.gNext j))) := by
        have hx : p₀.1 (ιg Q N K hK (Q.R.gNext j)) =
            WP_U3.extR p₀.1 (Q.R.w - 1 + N + Q.R.Lg - j.val - 1) := by
          rw [WP_U3.extR_of_lt _ (by omega)]
          exact congrArg p₀.1 (Fin.ext
            (show Q.R.w + N + Q.R.Lg - (j.val + 1) - 1 = Q.R.w - 1 + N + Q.R.Lg - j.val - 1 by omega))
        rw [hx, hcdef, cfgAt_snd]
        rfl
      rw [hcj]
      exact gapLaw_child_of_eq hG _ ((Q.R.hg _).trans (Q.R.hg _).symm)
        (Q.R.refG j.val (by simp [RevGrids.gNext] at *; omega)) _
        (hp₀.1 (ιg Q N K hK (Q.R.gNext j)))
    simp_rw [hs]
    rw [← ENNReal.ofReal_prod_of_nonneg, ← ENNReal.ofReal_mul (WP_U3.pGap_nonneg _ _)]
    intro j _
    split_ifs
    · exact div_nonneg (WP_U3.pGap_nonneg _ _) (WP_U3.pGap_nonneg _ _)
    · exact le_rfl
  rw [hH, hGp, ← ENNReal.ofReal_mul]
  exact mul_nonneg (WP_U3.pHeight_nonneg _ _) (Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact div_nonneg (WP_U3.pHeight_nonneg _ _) (WP_U3.pHeight_nonneg _ _)
    · exact le_rfl)

end Y1

end

end TSPConstant3
