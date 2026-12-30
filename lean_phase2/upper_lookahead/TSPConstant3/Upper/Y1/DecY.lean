/-
Theorem Y1 in Lean (task B3, 16 December 2026), file 12: the sides read in decoupled families of
points of the windows (item B3 (c) of RECORD.md Section 5.2; copy of phase 1
`StripSpur/Dec.lean` for revelation rows).

* `csetY` (qualifying points in window coordinates), `relQualY`, `decJY`, `decPY`, `decSideY`.
* `decSideY_agree`: for a middle strip with nonnegative gaps and heights in `[0, h)`, the side of the
  points of the families (moved to the start of their gaps) agrees with `decSideY` at every step of
  the direction of the windows.
* Measurability of `decJY` and of the target of `decSideY` in the families.
-/
import TSPConstant3.Upper.Y1.SideY

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)
open WP_U6c (Samp natFindD natFindD_spec natFindD_of_not natFindD_le natFindD_congr
  measurable_natFindD measurable_of_data measurableSet_of_data lamOf lexMin absW trX winPts famPts
  winPts_finite lexMin_eq_of_lexLeast lexLeast_lexMin measurable_lexMin_image)

noncomputable section

namespace Y1

variable (Q : RevProblem)

variable {K : ℕ}

/-- The points, in the coordinates of the window of the piece `p`, that qualify with `κ` at the
level `j`. -/
def csetY (κ : Q.R.DConf) (j p : ℕ) : Set Pt :=
  match Q.P.rowY κ with
  | some (δ, e) => {z | p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
      (z.1, lamOf Q.toP1.G (upY δ) z.2) ∈ pieceSetY Q κ δ p hp (Q.P.θ j)}
  | none => ∅

/-- The points of the family of the piece `p` of the vertex `u` that qualify at the level `j`. -/
def relQualY (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (u j p : ℕ) :
    Set Pt :=
  winPts k y (u + p) ∩ csetY Q κ j p

/-- The spur class read in the families. -/
def decJY (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty) (Q.P.Nθ + 1)

/-- The first piece with a point that qualifies at the spur class. -/
def decPY (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : ℕ :=
  natFindD (fun p => (relQualY Q κ k y u (decJY Q κ k y u) p).Nonempty) 0

/-- The side read in the families. -/
def decSideY (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) : SideY :=
  ⟨fun n => decJY Q (κs n) k y (uOf Q n), fun n => trX (pt (uOf Q n + decPY Q (κs n) k y (uOf Q n))).1
    (lexMin (relQualY Q (κs n) k y (uOf Q n) (decJY Q (κs n) k y (uOf Q n))
      (decPY Q (κs n) k y (uOf Q n))))⟩

theorem relQualY_of_none {κ : Q.R.DConf} (hr : Q.P.rowY κ = none) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u j p : ℕ) : relQualY Q κ k y u j p = ∅ := by
  ext z
  simp only [relQualY, csetY, hr, Set.mem_inter_iff, Set.mem_empty_iff_false, and_false]

theorem decJY_of_none {κ : Q.R.DConf} (hr : Q.P.rowY κ = none) (k : Fin K → ℕ)
    (y : (v : Fin K) → Fin (k v) → Pt) (u : ℕ) : decJY Q κ k y u = Q.P.Nθ + 1 := by
  unfold decJY
  refine natFindD_of_not ?_
  rintro ⟨j, -, p, hp⟩
  rw [relQualY_of_none Q hr] at hp
  exact Set.not_nonempty_empty hp

/-- A window is at most the gap it lies in. -/
theorem winClY_le_gap {q : Samp} (hq0 : ∀ l, 0 ≤ q.1 l) (up : Bool) (m v : ℕ) :
    winClY Q (κsOf Q q) up m v ≤ q.1 v := by
  unfold winClY
  split_ifs with h
  · obtain ⟨-, δ, e, -, -, hv⟩ := h.choose_spec
    have hEd := Q.P.E_lt
    have hmin : min e Q.P.E ≤ Q.P.E := min_le_right _ _
    have hp : v - uOf Q h.choose < Q.P.d := by omega
    have h1 : uOf Q h.choose + (v - uOf Q h.choose) = v := by omega
    have := gLo_le_gap Q hq0 h.choose (v - uOf Q h.choose) hp
    change _ ≤ q.1 (uOf Q h.choose + (v - uOf Q h.choose)) at this
    rwa [h1] at this
  · exact hq0 v

/-- **The side of the decoupled windows** agrees with the side of the points of the families. -/
theorem decSideY_agree {q : Samp} (hq0 : ∀ l, 0 ≤ q.1 l) (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h)
    {up : Bool} {m : ℕ} {k : Fin (Q.R.w - 1 + m) → ℕ}
    {y : (v : Fin (Q.R.w - 1 + m)) → Fin (k v) → Pt}
    (hyw : ∀ v l, (y v l).1 ∈ Ioc 0 (winClY Q (κsOf Q q) up m v.val))
    {n : ℕ} (hn : n < m) (hup : upAtY Q (κsOf Q q n) = up) :
    SideAgreeY Q (setSideY Q (κsOf Q q) (iPoint q) (famPts (iPoint q) k y))
      (decSideY Q (κsOf Q q) (iPoint q) k y) n := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  have hw := Q.R.w_pos
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = κsOf Q q n := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = uOf Q n := ⟨_, rfl⟩
  change setJY Q (κsOf Q q n) (iPoint q) (famPts (iPoint q) k y) (uOf Q n) =
      decJY Q (κsOf Q q n) k y (uOf Q n) ∧
    (setJY Q (κsOf Q q n) (iPoint q) (famPts (iPoint q) k y) (uOf Q n) ≤ Q.P.Nθ →
      lexMin (qualSetY Q (κsOf Q q n) (iPoint q) (famPts (iPoint q) k y) (uOf Q n)
        (setJY Q (κsOf Q q n) (iPoint q) (famPts (iPoint q) k y) (uOf Q n))) =
      trX (iPoint q (uOf Q n + decPY Q (κsOf Q q n) k y (uOf Q n))).1
        (lexMin (relQualY Q (κsOf Q q n) k y (uOf Q n) (decJY Q (κsOf Q q n) k y (uOf Q n))
          (decPY Q (κsOf Q q n) k y (uOf Q n)))))
  have hrow := hκ
  rw [← hκ, ← hu]
  set pt := iPoint q with hpt
  have hX : Monotone fun i => (pt i).1 := WP_U6c.iPoint_fst_mono hq0
  have hsucc : ∀ v, (pt (v + 1)).1 = (pt v).1 + q.1 v := fun v => by
    rw [hpt, WP_U6c.iPoint_fst_succ]
  rcases hr : Q.P.rowY κ with _ | ⟨δ, e⟩
  · have h1 : ¬∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧
        (qualSetY Q κ pt (famPts pt k y) u j).Nonempty := by
      rintro ⟨j, -, z, -, hz⟩
      unfold qualAtY at hz
      rw [hr] at hz
      exact hz
    have hJ1 : setJY Q κ pt (famPts pt k y) u = Q.P.Nθ + 1 := natFindD_of_not h1
    have hJ2 : decJY Q κ k y u = Q.P.Nθ + 1 := decJY_of_none Q hr k y u
    refine ⟨hJ1.trans hJ2.symm, fun hle => ?_⟩
    omega
  have hupδ : upY δ = up := by
    rw [← hup, ← hκ]
    unfold upAtY
    rw [hr]
  have hrn : Q.P.rowY (κsOf Q q n) = some (δ, e) := hκ ▸ hr
  have hEe : min e Q.P.E ≤ Q.P.E := min_le_right _ _
  have huK : u + min e Q.P.E < Q.R.w - 1 + m := by
    rw [hu]
    unfold uOf
    omega
  -- a point of the window `v` lies in the gap `v`
  have hwin : ∀ (v v' : ℕ) (x : ℝ), (pt v).1 < x → x ≤ (pt (v + 1)).1 → (pt v').1 < x →
      x ≤ (pt (v' + 1)).1 → v = v' := by
    intro v v' x h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hX (show v + 1 ≤ v' by omega)
      linarith
    · have := hX (show v' + 1 ≤ v by omega)
      linarith
  have hcl : ∀ v (l : Fin (k v)), (y v l).1 ≤ q.1 v.val := fun v l =>
    (hyw v l).2.trans (winClY_le_gap Q hq0 up m v.val)
  have hwcl : ∀ p, p ≤ min e Q.P.E → winClY Q (κsOf Q q) up m (u + p) =
      Q.R.gLo κ (Q.P.d - 1 - p) (gLo_idx_lt Q _) := by
    intro p hp
    rw [hu, hκ, ← hupδ]
    exact winClY_eq Q hy hn hrn hp
  have hchar : ∀ j z, z ∈ qualSetY Q κ pt (famPts pt k y) u j ↔
      ∃ p, ∃ z' ∈ relQualY Q κ k y u j p, z = trX (pt (u + p)).1 z' := by
    intro j z
    constructor
    · rintro ⟨⟨⟨⟨v, hvK⟩, l⟩, rfl⟩, hq⟩
      unfold qualAtY at hq
      rw [hr] at hq
      obtain ⟨p, hpe, hp, hmem⟩ := hq
      have hp' := hmem.1
      dsimp only at hp'
      have hv : v = u + p := by
        refine hwin v (u + p) ((pt v).1 + (y ⟨v, hvK⟩ l).1) ?_ ?_ ?_ ?_
        · linarith [(hyw ⟨v, hvK⟩ l).1]
        · rw [hsucc]
          linarith [hcl ⟨v, hvK⟩ l]
        · linarith [hp'.1]
        · rw [hsucc]
          have := gLo_le_gap Q hq0 n p hp
          change _ ≤ q.1 (uOf Q n + p) at this
          rw [← hκ, ← hu] at this
          linarith [hp'.2]
      subst hv
      refine ⟨p, y ⟨u + p, hvK⟩ l, ⟨⟨hvK, l, rfl⟩, ?_⟩, ?_⟩
      · unfold csetY
        rw [hr]
        refine ⟨hpe, hp, ?_⟩
        have hz : ((pt (u + p)).1 + (y ⟨u + p, hvK⟩ l).1 - (pt (u + p)).1,
            lamOf Q.toP1.G (upY δ) (y ⟨u + p, hvK⟩ l).2) =
            ((y ⟨u + p, hvK⟩ l).1, lamOf Q.toP1.G (upY δ) (y ⟨u + p, hvK⟩ l).2) := by
          congr 1
          ring
        rw [← hz]
        exact hmem
      · rfl
    · rintro ⟨p, z', ⟨⟨hvK, l, rfl⟩, hc⟩, rfl⟩
      unfold csetY at hc
      rw [hr] at hc
      obtain ⟨hpe, hp, hc⟩ := hc
      refine ⟨⟨⟨⟨u + p, hvK⟩, l⟩, rfl⟩, ?_⟩
      unfold qualAtY
      rw [hr]
      refine ⟨p, hpe, hp, ?_⟩
      have hz : ((trX (pt (u + p)).1 (y ⟨u + p, hvK⟩ l)).1 - (pt (u + p)).1,
          lamOf Q.toP1.G (upY δ) (trX (pt (u + p)).1 (y ⟨u + p, hvK⟩ l)).2) =
          ((y ⟨u + p, hvK⟩ l).1, lamOf Q.toP1.G (upY δ) (y ⟨u + p, hvK⟩ l).2) := by
        simp only [trX]
        congr 1
        ring
      rw [hz]
      exact hc
  have hne : ∀ j, (qualSetY Q κ pt (famPts pt k y) u j).Nonempty ↔
      ∃ p, (relQualY Q κ k y u j p).Nonempty := by
    intro j
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨p, z', hz', -⟩ := (hchar j z).mp hz
      exact ⟨p, z', hz'⟩
    · rintro ⟨p, z', hz'⟩
      exact ⟨_, (hchar j _).mpr ⟨p, z', hz', rfl⟩⟩
  have hJ : setJY Q κ pt (famPts pt k y) u = decJY Q κ k y u := by
    unfold setJY decJY
    exact natFindD_congr (fun j => and_congr Iff.rfl (hne j)) _
  refine ⟨hJ, fun hle => ?_⟩
  rw [hJ]
  rw [hJ] at hle
  obtain ⟨J, hJdef⟩ : ∃ J, J = decJY Q κ k y u := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀, p₀ = decPY Q κ k y u := ⟨_, rfl⟩
  rw [← hJdef, ← hp₀def]
  rw [← hJdef] at hle
  have hexJ : ∃ p, (relQualY Q κ k y u J p).Nonempty := by
    have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty := by
      by_contra hno
      have : decJY Q κ k y u = Q.P.Nθ + 1 := natFindD_of_not hno
      omega
    rw [hJdef]
    exact (natFindD_spec hex).2
  have hp₀ : (relQualY Q κ k y u J p₀).Nonempty := by
    rw [hp₀def, hJdef]
    unfold decPY
    rw [← hJdef]
    exact natFindD_spec hexJ
  have hp₀min : ∀ p, (relQualY Q κ k y u J p).Nonempty → p₀ ≤ p := by
    intro p hp
    rw [hp₀def]
    unfold decPY
    rw [← hJdef]
    exact natFindD_le hp
  have hfin : (relQualY Q κ k y u J p₀).Finite :=
    (winPts_finite k y (u + p₀)).subset Set.inter_subset_left
  have hL := lexLeast_lexMin hfin hp₀
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = lexMin (relQualY Q κ k y u J p₀) := ⟨_, rfl⟩
  rw [← hz₀] at hL ⊢
  refine lexMin_eq_of_lexLeast ⟨(hchar J _).mpr ⟨p₀, z₀, hL.1, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨p, z', hz', rfl⟩ := (hchar J z).mp hz
  have hpp : p₀ ≤ p := hp₀min p ⟨z', hz'⟩
  rcases lt_or_eq_of_le hpp with hlt | heq
  · left
    obtain ⟨⟨hvK, l, hl⟩, -⟩ := hz'
    obtain ⟨⟨hvK₀, l₀, hl₀⟩, -⟩ := hL.1
    have h1 : 0 < z'.1 := by
      rw [← hl]
      exact (hyw _ l).1
    have h2 : z₀.1 ≤ q.1 (u + p₀) := by
      rw [← hl₀]
      exact hcl _ l₀
    have h3 := hsucc (u + p₀)
    have h4 := hX (show u + p₀ + 1 ≤ u + p by omega)
    simp only [trX]
    linarith
  · subst heq
    simp only [trX]
    rcases hL.2 z' hz' with h | h
    · left
      linarith
    · right
      exact ⟨by rw [h.1], h.2⟩

/-! ## Measurability -/

theorem measurableSet_csetY (κ : Q.R.DConf) (j p : ℕ) : MeasurableSet (csetY Q κ j p) := by
  unfold csetY
  rcases Q.P.rowY κ with _ | ⟨δ, e⟩
  · exact MeasurableSet.empty
  · dsimp only
    by_cases hp : p ≤ min e Q.P.E ∧ p < Q.P.d
    · have : {z : Pt | p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
          (z.1, lamOf Q.toP1.G (upY δ) z.2) ∈ pieceSetY Q κ δ p hp (Q.P.θ j)} =
          (fun z : Pt => (z.1, lamOf Q.toP1.G (upY δ) z.2)) ⁻¹'
            pieceSetY Q κ δ p hp.2 (Q.P.θ j) := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_preimage]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hp.1, hp.2, h⟩⟩
      rw [this]
      refine measurableSet_preimage ?_ (measurableSet_pieceSetY Q κ δ p hp.2 _)
      refine Continuous.measurable (continuous_fst.prodMk ?_)
      unfold lamOf
      split_ifs
      · exact continuous_snd
      · exact continuous_const.sub continuous_snd
    · have : {z : Pt | p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
          (z.1, lamOf Q.toP1.G (upY δ) z.2) ∈ pieceSetY Q κ δ p hp (Q.P.θ j)} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩
        exact hp ⟨h1, h2⟩
      rw [this]
      exact MeasurableSet.empty

theorem relQualY_eq_image (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt)
    (u j p : ℕ) (h : u + p < K) :
    relQualY Q κ k y u j p = y ⟨u + p, h⟩ '' {l | y ⟨u + p, h⟩ l ∈ csetY Q κ j p} := by
  ext z
  constructor
  · rintro ⟨⟨h', l, rfl⟩, hc⟩
    exact ⟨l, hc, rfl⟩
  · rintro ⟨l, hc, rfl⟩
    exact ⟨⟨h, l, rfl⟩, hc⟩

theorem relQualY_of_ge (κ : Q.R.DConf) (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt)
    (u j p : ℕ) (h : ¬u + p < K) : relQualY Q κ k y u j p = ∅ := by
  ext z
  simp only [relQualY, winPts, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨h', -⟩, -⟩
  exact h h'

theorem measurableSet_relQualY_nonempty (κ : Q.R.DConf) (k : Fin K → ℕ) (u j p : ℕ) :
    MeasurableSet {y : (v : Fin K) → Fin (k v) → Pt | (relQualY Q κ k y u j p).Nonempty} := by
  by_cases h : u + p < K
  · have : {y : (v : Fin K) → Fin (k v) → Pt | (relQualY Q κ k y u j p).Nonempty} =
        ⋃ l : Fin (k ⟨u + p, h⟩), (fun y : (v : Fin K) → Fin (k v) → Pt => y ⟨u + p, h⟩ l) ⁻¹'
          csetY Q κ j p := by
      ext y
      simp only [relQualY_eq_image Q κ k y u j p h, Set.image_nonempty, Set.mem_setOf_eq,
        Set.mem_iUnion, Set.mem_preimage]
      rfl
    rw [this]
    refine MeasurableSet.iUnion fun l => measurableSet_preimage ?_ (measurableSet_csetY Q κ j p)
    exact (measurable_pi_apply l).comp (measurable_pi_apply _)
  · have : {y : (v : Fin K) → Fin (k v) → Pt | (relQualY Q κ k y u j p).Nonempty} = ∅ := by
      ext y
      simp [relQualY_of_ge Q κ k y u j p h]
    rw [this]
    exact MeasurableSet.empty

theorem measurable_decJY (κ : Q.R.DConf) (k : Fin K → ℕ) (u : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => decJY Q κ k y u := by
  unfold decJY
  refine measurable_natFindD _ (fun j => ?_) _
  have : {y : (v : Fin K) → Fin (k v) → Pt |
      (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty} =
      {_y | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ p, {y | (relQualY Q κ k y u j p).Nonempty} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [this]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun p => measurableSet_relQualY_nonempty Q κ k u j p)

theorem measurable_decPY (κ : Q.R.DConf) (k : Fin K → ℕ) (u : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => decPY Q κ k y u := by
  unfold decPY
  refine measurable_natFindD _ (fun p => ?_) _
  exact measurableSet_of_data (measurable_decJY Q κ k u)
    (P := fun j y => (relQualY Q κ k y u j p).Nonempty)
    fun j => measurableSet_relQualY_nonempty Q κ k u j p

theorem measurable_lexMin_relQualY (κ : Q.R.DConf) (k : Fin K → ℕ) (u j p : ℕ) :
    Measurable fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQualY Q κ k y u j p) := by
  by_cases h : u + p < K
  · have hfun : (fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQualY Q κ k y u j p)) =
        (fun P : Fin (k ⟨u + p, h⟩) → Pt => lexMin (P '' {i | P i ∈ csetY Q κ j p})) ∘
          fun y => y ⟨u + p, h⟩ := by
      funext y
      simp only [Function.comp, relQualY_eq_image Q κ k y u j p h]
    rw [hfun]
    exact (measurable_lexMin_image (measurableSet_csetY Q κ j p)).comp (measurable_pi_apply _)
  · have hfun : (fun y : (v : Fin K) → Fin (k v) → Pt => lexMin (relQualY Q κ k y u j p)) =
        fun _ => lexMin ∅ := by
      funext y
      rw [relQualY_of_ge Q κ k y u j p h]
    rw [hfun]
    exact measurable_const

/-- The target of `decSideY` is measurable in the points of the strip and the families. -/
theorem measurable_decZY (κs : ℕ → Q.R.DConf) (k : Fin K → ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {pt : Ω → ℕ → Pt} (hpt : Measurable pt) {y : Ω → (v : Fin K) → Fin (k v) → Pt}
    (hy : Measurable y) (n : ℕ) :
    Measurable fun ω => (decSideY Q κs (pt ω) k (y ω)).z n := by
  have hD : Measurable fun ω => (decJY Q (κs n) k (y ω) (uOf Q n),
      decPY Q (κs n) k (y ω) (uOf Q n)) :=
    ((measurable_decJY Q (κs n) k (uOf Q n)).comp hy).prodMk
      ((measurable_decPY Q (κs n) k (uOf Q n)).comp hy)
  refine measurable_of_data hD
    (F := fun (b : ℕ × ℕ) ω => trX (pt ω (uOf Q n + b.2)).1
      (lexMin (relQualY Q (κs n) k (y ω) (uOf Q n) b.1 b.2))) fun b => ?_
  have h1 : Measurable fun ω => (pt ω (uOf Q n + b.2)).1 :=
    measurable_fst.comp ((measurable_pi_apply _).comp hpt)
  have h2 : Measurable fun ω => lexMin (relQualY Q (κs n) k (y ω) (uOf Q n) b.1 b.2) :=
    (measurable_lexMin_relQualY Q (κs n) k (uOf Q n) b.1 b.2).comp hy
  exact (h1.add h2.fst).prodMk h2.snd

end Y1

end

end TSPConstant3
