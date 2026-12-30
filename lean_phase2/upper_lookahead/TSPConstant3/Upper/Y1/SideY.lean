/-
Theorem Y1 in Lean (task B3, 16 December 2026), file 11: what the revelation rule reads from the
neighbours, and the windows of the pieces (item B3 (a) of RECORD.md Section 5.2; copy of phase 1
`StripSpur/Summary.lean` for sides indexed by steps).

* `SideY`, `lenGenY`, `realSideY`, `lenRY_eq_lenGenY`: the cost of a step for two given sides.
* `setSideY` (least qualifying level and least qualifying point of a set), `realSideY_agree`,
  `setSideY_inter`.
* `sameDir_lt` (window disjointness): two steps `k < k'` whose rows have the same direction satisfy
  `k + e_k < k'`, because the extension cells of `κ_k` avoid the band that contains the designated
  cell of `κ_{k'}`.
* `OwnsY`, `winClY`, `ownsY_unique`, `qual_mem_absWY`: the windows of the pieces of one direction.
-/
import TSPConstant3.Upper.Y1.HistInd

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)
open WP_U6c (Samp Samp3 natFindD natFindD_spec natFindD_of_not natFindD_le natFindD_congr pick tgtPt
  lamOf lexMin absW)

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-- The designated vertex of the step `n`. -/
def uOf (n : ℕ) : ℕ := Q.R.w + n - Q.P.d

/-- What the rule reads from one neighbour, indexed by steps: the spur class and the target. -/
structure SideY where
  /-- The spur class of a step. -/
  J : ℕ → ℕ
  /-- The target of a step, in the coordinates of the neighbour. -/
  z : ℕ → Pt

/-- The spur class of a step, read in the neighbour of its direction. -/
def combJY (κs : ℕ → Q.R.DConf) (sm sp : SideY) (n : ℕ) : ℕ :=
  if upAtY Q (κs n) then sp.J n else sm.J n

/-- The target of a step in the coordinates of the middle strip. -/
def combZY (up : Bool) (sm sp : SideY) (n : ℕ) : Pt :=
  if up then ((sp.z n).1, Q.toP1.G.h + (sp.z n).2) else ((sm.z n).1, (sm.z n).2 - Q.toP1.G.h)

/-- The cost of the step `n` with the sides `sm` (below) and `sp` (above). -/
def lenGenY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (sm sp : SideY) (n : ℕ) : ℝ :=
  lenStepY Q V c0 κs (combJY Q κs sm sp) pt (combZY Q (upAtY Q (κs n)) sm sp n) n

/-- The side of a neighbour strip `r`. -/
def realSideY (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (r : Samp) : SideY :=
  ⟨fun n => spurClassY Q (κs n) pt r (uOf Q n),
    fun n => iPoint r (tgtIdxY Q (κs n) pt r (uOf Q n))⟩

theorem lenRY_eq_lenGenY (q rm rp : Samp) (n : ℕ) :
    lenRY Q V q rm rp n = lenGenY Q V (c0Of Q q) (κsOf Q q) (iPoint q)
      (realSideY Q (κsOf Q q) (iPoint q) rm) (realSideY Q (κsOf Q q) (iPoint q) rp) n := by
  have hJ : realJY Q q rm rp = combJY Q (κsOf Q q) (realSideY Q (κsOf Q q) (iPoint q) rm)
      (realSideY Q (κsOf Q q) (iPoint q) rp) := by
    funext k
    unfold realJY combJY realSideY pick uOf
    cases upAtY Q (κsOf Q q k) <;> rfl
  have hz : tgtY Q q rm rp n = combZY Q (upAtY Q (κsOf Q q n))
      (realSideY Q (κsOf Q q) (iPoint q) rm) (realSideY Q (κsOf Q q) (iPoint q) rp) n := by
    unfold tgtY combZY tgtPt realTgtY realSideY pick uOf
    cases upAtY Q (κsOf Q q n) <;> rfl
  unfold lenRY lenGenY
  rw [hJ, hz]

/-- Two sides agree at the step `n`. -/
def SideAgreeY (s s' : SideY) (n : ℕ) : Prop :=
  s.J n = s'.J n ∧ (s.J n ≤ Q.P.Nθ → s.z n = s'.z n)

theorem SideAgreeY.symm {s s' : SideY} {n : ℕ} (h : SideAgreeY Q s s' n) : SideAgreeY Q s' s n :=
  ⟨h.1.symm, fun h' => (h.2 (h.1 ▸ h')).symm⟩

theorem SideAgreeY.trans {s s' s'' : SideY} {n : ℕ} (h : SideAgreeY Q s s' n)
    (h' : SideAgreeY Q s' s'' n) : SideAgreeY Q s s'' n :=
  ⟨h.1.trans h'.1, fun h1 => (h.2 h1).trans (h'.2 (h.1 ▸ h1))⟩

theorem lenStepY_z_congr {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {Js : ℕ → ℕ} (pt : ℕ → Pt)
    {z z' : Pt} {n : ℕ} (h : Js n ≤ Q.P.Nθ → z = z') :
    lenStepY Q V c0 κs Js pt z n = lenStepY Q V c0 κs Js pt z' n := by
  unfold lenStepY
  split_ifs with hs
  · obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
    unfold runSpurY at hf'
    rw [h (spurNowY_some Q V hf').2.2.2.1]
  · rfl

/-- The cost of a step only depends on the sides at the steps `m ≤ n`, read in the side of their
direction. -/
theorem lenGenY_congr {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} (pt : ℕ → Pt)
    {sm sp sm' sp' : SideY} {n : ℕ}
    (h : ∀ m ≤ n, if upAtY Q (κs m) then SideAgreeY Q sp sp' m else SideAgreeY Q sm sm' m) :
    lenGenY Q V c0 κs pt sm sp n = lenGenY Q V c0 κs pt sm' sp' n := by
  have hJ : ∀ m ≤ n, combJY Q κs sm sp m = combJY Q κs sm' sp' m := by
    intro m hm
    have h1 := h m hm
    unfold combJY
    split_ifs at h1 ⊢
    · exact h1.1
    · exact h1.1
  unfold lenGenY
  rw [lenStepY_z_congr Q V (Js := combJY Q κs sm sp) pt
    (z' := combZY Q (upAtY Q (κs n)) sm' sp' n) ?_]
  · exact lenStepY_congr Q V (fun _ _ => rfl) hJ pt _
  · intro hle
    have h1 := h n le_rfl
    unfold combJY at hle
    unfold combZY
    split_ifs at h1 hle ⊢
    · rw [h1.2 hle]
    · rw [h1.2 hle]

/-! ## The side of a set of points -/

/-- The points of `A` that qualify for the vertex `u` with `κ` at the level `j`. -/
def qualSetY (κ : Q.R.DConf) (pt : ℕ → Pt) (A : Set Pt) (u j : ℕ) : Set Pt :=
  {z | z ∈ A ∧ qualAtY Q κ pt u j z}

/-- The spur class read in the set `A`. -/
def setJY (κ : Q.R.DConf) (pt : ℕ → Pt) (A : Set Pt) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ (qualSetY Q κ pt A u j).Nonempty) (Q.P.Nθ + 1)

/-- The side of a set of points: the spur classes and the least qualifying points. -/
def setSideY (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (A : Set Pt) : SideY :=
  ⟨fun n => setJY Q (κs n) pt A (uOf Q n),
    fun n => lexMin (qualSetY Q (κs n) pt A (uOf Q n) (setJY Q (κs n) pt A (uOf Q n)))⟩

theorem iPoint_fst_strictMono {r : Samp} (hr : ∀ l, 0 < r.1 l) :
    StrictMono fun i => (iPoint r i).1 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [WP_U6c.iPoint_fst_succ]
  linarith [hr i]

/-- **The real side is the side of the set of vertices** of a neighbour with positive gaps. -/
theorem realSideY_agree (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) {r : Samp} (hr : ∀ l, 0 < r.1 l)
    (n : ℕ) : SideAgreeY Q (realSideY Q κs pt r) (setSideY Q κs pt (range (iPoint r))) n := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = κs n := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = uOf Q n := ⟨_, rfl⟩
  have hne : ∀ j, (qualSetY Q κ pt (range (iPoint r)) u j).Nonempty ↔
      ∃ i, qualAtY Q κ pt u j (iPoint r i) := fun j =>
    ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  have hJ : spurClassY Q κ pt r u = setJY Q κ pt (range (iPoint r)) u := by
    unfold spurClassY setJY
    exact natFindD_congr (fun j => and_congr Iff.rfl (hne j).symm) _
  change spurClassY Q (κs n) pt r (uOf Q n) = setJY Q (κs n) pt (range (iPoint r)) (uOf Q n) ∧
    (spurClassY Q (κs n) pt r (uOf Q n) ≤ Q.P.Nθ → iPoint r (tgtIdxY Q (κs n) pt r (uOf Q n)) =
      lexMin (qualSetY Q (κs n) pt (range (iPoint r)) (uOf Q n)
        (setJY Q (κs n) pt (range (iPoint r)) (uOf Q n))))
  rw [← hκ, ← hu]
  refine ⟨hJ, fun hle => ?_⟩
  rw [← hJ]
  have hex : ∃ i, qualAtY Q κ pt u (spurClassY Q κ pt r u) (iPoint r i) := by
    have hex' : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAtY Q κ pt u j (iPoint r i) := by
      by_contra hno
      have h1 : spurClassY Q κ pt r u = Q.P.Nθ + 1 := by
        unfold spurClassY
        exact natFindD_of_not hno
      omega
    exact (natFindD_spec hex').2
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = tgtIdxY Q κ pt r u := ⟨_, rfl⟩
  have hq₀ : qualAtY Q κ pt u (spurClassY Q κ pt r u) (iPoint r i₀) := by
    rw [hi₀]
    exact natFindD_spec hex
  have hmin : ∀ i, qualAtY Q κ pt u (spurClassY Q κ pt r u) (iPoint r i) → i₀ ≤ i :=
    fun i hi => hi₀ ▸ natFindD_le hi
  have hmono := iPoint_fst_strictMono hr
  rw [← hi₀]
  obtain ⟨S, hS⟩ : ∃ S, S = qualSetY Q κ pt (range (iPoint r)) u (spurClassY Q κ pt r u) :=
    ⟨_, rfl⟩
  rw [← hS]
  have hmemS : ∀ z, z ∈ S ↔ ∃ i, z = iPoint r i ∧
      qualAtY Q κ pt u (spurClassY Q κ pt r u) (iPoint r i) := by
    intro z
    rw [hS]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact ⟨⟨i, rfl⟩, h⟩
  have hx : sInf (Prod.fst '' S) = (iPoint r i₀).1 := by
    refine IsLeast.csInf_eq ⟨⟨iPoint r i₀, (hmemS _).mpr ⟨i₀, rfl, hq₀⟩, rfl⟩, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨i, rfl, hi⟩ := (hmemS z).mp hz
    exact hmono.monotone (hmin i hi)
  have hS1 : S ∩ {z | z.1 = sInf (Prod.fst '' S)} = {iPoint r i₀} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff, hx]
    constructor
    · rintro ⟨hz, hz1⟩
      obtain ⟨i, rfl, _⟩ := (hmemS z).mp hz
      rw [hmono.injective hz1]
    · rintro rfl
      exact ⟨(hmemS _).mpr ⟨i₀, rfl, hq₀⟩, rfl⟩
  unfold lexMin
  rw [hS1, hx, Set.image_singleton, csInf_singleton]

/-- The side of a set only depends on the points that can qualify for the step. -/
theorem setSideY_inter (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) {A W : Set Pt} {n : ℕ}
    (hW : ∀ j z, qualAtY Q (κs n) pt (uOf Q n) j z → z ∈ W) :
    SideAgreeY Q (setSideY Q κs pt (A ∩ W)) (setSideY Q κs pt A) n := by
  have h : ∀ j, qualSetY Q (κs n) pt (A ∩ W) (uOf Q n) j = qualSetY Q (κs n) pt A (uOf Q n) j := by
    intro j
    ext z
    exact ⟨fun ⟨⟨hA, _⟩, hq⟩ => ⟨hA, hq⟩, fun ⟨hA, hq⟩ => ⟨⟨hA, hW j z hq⟩, hq⟩⟩
  have hJ : setJY Q (κs n) pt (A ∩ W) (uOf Q n) = setJY Q (κs n) pt A (uOf Q n) := by
    unfold setJY
    simp_rw [h]
  refine ⟨hJ, fun _ => ?_⟩
  change lexMin (qualSetY Q (κs n) pt (A ∩ W) (uOf Q n) (setJY Q (κs n) pt (A ∩ W) (uOf Q n))) =
    lexMin (qualSetY Q (κs n) pt A (uOf Q n) (setJY Q (κs n) pt A (uOf Q n)))
  rw [hJ, h]

/-! ## Rows: direction and extension -/

theorem rowY_some_iff (κ : Q.R.DConf) {δ : ℤ} {e : ℕ} :
    Q.P.rowY κ = some (δ, e) ↔ Q.P.dirY κ ≠ 0 ∧ δ = Q.P.dirY κ ∧ e = Q.P.extY κ := by
  unfold RevSpurParams.rowY
  split_ifs with h
  · simp [h]
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨h, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem dirY_cases (κ : Q.R.DConf) :
    (Q.P.dirY κ = -1 ∧ Q.P.dCell κ ⊆ Ico 0 Q.P.bLo) ∨
      (Q.P.dirY κ = 1 ∧ Q.P.dCell κ ⊆ Ico (Q.R.h - Q.P.bHi) Q.R.h) ∨ Q.P.dirY κ = 0 := by
  unfold RevSpurParams.dirY
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · exact Or.inr (Or.inr rfl)

/-- The designated cell of a configuration with a direction lies in the band of its direction. -/
theorem dCell_subset_band {κ : Q.R.DConf} (h0 : Q.P.dirY κ ≠ 0) :
    Q.P.dCell κ ⊆ Q.P.band (Q.P.dirY κ) := by
  rcases dirY_cases Q κ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · rw [h1]
    unfold RevSpurParams.band
    rw [if_pos rfl]
    exact h2
  · rw [h1]
    unfold RevSpurParams.band
    rw [if_neg (by norm_num)]
    exact h2
  · exact absurd h1 h0

/-- The extension is at most `E`, and the cells of its heights avoid the band of the direction. -/
theorem extY_spec (κ : Q.R.DConf) :
    Q.P.extY κ ≤ Q.P.E ∧ ∀ i ∈ Finset.Icc 1 (Q.P.extY κ),
      Disjoint ((Q.R.Gy (Q.R.yIdx (Q.P.d - i) (by have := Q.P.d_le; omega))).heightSet
        (κ.1 (Q.R.yIdx (Q.P.d - i) (by have := Q.P.d_le; omega)))) (Q.P.band (Q.P.dirY κ)) := by
  classical
  unfold RevSpurParams.extY
  set s := (Finset.range (Q.P.E + 1)).filter fun e => ∀ i ∈ Finset.Icc 1 e,
    Disjoint ((Q.R.Gy (Q.R.yIdx (Q.P.d - i) (by have := Q.P.d_le; omega))).heightSet
      (κ.1 (Q.R.yIdx (Q.P.d - i) (by have := Q.P.d_le; omega)))) (Q.P.band (Q.P.dirY κ)) with hs
  have h0 : 0 ∈ s := by
    rw [hs, Finset.mem_filter]
    exact ⟨by simp, fun i hi => by simp at hi⟩
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup s ⟨0, h0⟩ id
  have heq' : s.sup id = e := heq
  rw [heq']
  rw [hs, Finset.mem_filter] at he
  exact ⟨by have := Finset.mem_range.mp he.1; omega, he.2⟩

theorem mem_heightSet_hCell (G : StripGrid) {y : ℝ} (hy : y ∈ Ico 0 G.h) :
    y ∈ G.heightSet (hCell G y) := by
  rw [← WP_U1.iUnion_heightSet G] at hy
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
  rw [hCell_eq_of_subset subset_rfl hb]
  exact hb

/-- The height of a vertex lies in its cell in `κ_k`. -/
theorem mem_cell_κsOf {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (k a : ℕ) (ha : a ≤ Q.R.w) :
    q.2 (Q.R.w + k - a) ∈ (Q.R.Gy (Q.R.yIdx a ha)).heightSet ((κsOf Q q k).1 (Q.R.yIdx a ha)) := by
  unfold κsOf Ycfg
  dsimp only
  rw [show Q.R.w + k + Q.R.Ly - (Q.R.yIdx a ha).val = Q.R.w + k - a by
    simp only [RevGrids.yIdx]; omega]
  refine mem_heightSet_hCell _ ?_
  rw [Q.R.hy]
  exact hy _

/-- **Window disjointness**: two steps `k < k'` with rows of the same direction satisfy
`k + e_k < k'`. -/
theorem sameDir_lt {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) {k k' : ℕ} (hk : k < k')
    {δ δ' : ℤ} {e e' : ℕ} (hr : Q.P.rowY (κsOf Q q k) = some (δ, e))
    (hr' : Q.P.rowY (κsOf Q q k') = some (δ', e')) (hup : upY δ = upY δ') : k + e < k' := by
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨h0, rfl, rfl⟩ := (rowY_some_iff Q _).mp hr
  obtain ⟨h0', rfl, -⟩ := (rowY_some_iff Q _).mp hr'
  have hdir : Q.P.dirY (κsOf Q q k) = Q.P.dirY (κsOf Q q k') := by
    unfold upY at hup
    rcases dirY_cases Q (κsOf Q q k) with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;>
    rcases dirY_cases Q (κsOf Q q k') with ⟨h2, -⟩ | ⟨h2, -⟩ | h2 <;>
    simp_all
  by_contra hle
  push_neg at hle
  obtain ⟨hE, hdis⟩ := extY_spec Q (κsOf Q q k)
  have hd := hdis (k' - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmem1 := mem_cell_κsOf Q hy k (Q.P.d - (k' - k)) (by omega)
  have hmem2 := mem_cell_κsOf Q hy k' Q.P.d hdw
  rw [show Q.R.w + k - (Q.P.d - (k' - k)) = Q.R.w + k' - Q.P.d by omega] at hmem1
  have hband := dCell_subset_band Q h0' hmem2
  rw [← hdir] at hband
  exact Set.disjoint_left.mp hd hmem1 hband

/-! ## The windows of the pieces -/

/-- The gap `v` is a piece of the designated vertex of a step `n < m` whose direction is `up`. -/
def OwnsY (κs : ℕ → Q.R.DConf) (up : Bool) (m v : ℕ) : Prop :=
  ∃ n < m, ∃ δ e, Q.P.rowY (κs n) = some (δ, e) ∧ upY δ = up ∧ uOf Q n ≤ v ∧
    v ≤ uOf Q n + min e Q.P.E

theorem gLo_idx_lt (x : ℕ) : Q.P.d - 1 - x < Q.R.w := by
  have := Q.P.d_le
  have := Q.P.d_pos
  omega

open Classical in
/-- The length of the window of the gap `v` in the neighbour of direction `up`: the lower end of
the gap cell of the piece in the configuration of its step, `0` if no step owns the gap. -/
def winClY (κs : ℕ → Q.R.DConf) (up : Bool) (m v : ℕ) : ℝ :=
  if h : OwnsY Q κs up m v then
    Q.R.gLo (κs h.choose) (Q.P.d - 1 - (v - uOf Q h.choose)) (gLo_idx_lt Q _)
  else 0

theorem gLo_nonneg (κ : Q.R.DConf) (k : ℕ) (hk : k < Q.R.w) : 0 ≤ Q.R.gLo κ k hk := by
  unfold RevGrids.gLo
  exact WP_U6c.q_nonneg _ _

theorem winClY_nonneg (κs : ℕ → Q.R.DConf) (up : Bool) (m v : ℕ) : 0 ≤ winClY Q κs up m v := by
  unfold winClY
  split_ifs
  · exact gLo_nonneg Q _ _ _
  · exact le_rfl

/-- At most one step of each direction owns a gap. -/
theorem ownsY_unique {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) {up : Bool} {n n' v : ℕ}
    {δ δ' : ℤ} {e e' : ℕ} (hr : Q.P.rowY (κsOf Q q n) = some (δ, e)) (hu : upY δ = up)
    (hv : uOf Q n ≤ v ∧ v ≤ uOf Q n + min e Q.P.E)
    (hr' : Q.P.rowY (κsOf Q q n') = some (δ', e')) (hu' : upY δ' = up)
    (hv' : uOf Q n' ≤ v ∧ v ≤ uOf Q n' + min e' Q.P.E) : n = n' := by
  have hdw := Q.P.d_le
  unfold uOf at hv hv'
  rcases lt_trichotomy n n' with h | h | h
  · have := sameDir_lt Q hy h hr hr' (hu.trans hu'.symm)
    have : min e Q.P.E ≤ e := min_le_left _ _
    omega
  · exact h
  · have := sameDir_lt Q hy h hr' hr (hu'.trans hu.symm)
    have : min e' Q.P.E ≤ e' := min_le_left _ _
    omega

/-- The window length of a piece of a step is the lower end of its gap cell. -/
theorem winClY_eq {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) {m n : ℕ} (hn : n < m) {δ : ℤ}
    {e : ℕ} (hr : Q.P.rowY (κsOf Q q n) = some (δ, e)) {p : ℕ} (hp : p ≤ min e Q.P.E) :
    winClY Q (κsOf Q q) (upY δ) m (uOf Q n + p) =
      Q.R.gLo (κsOf Q q n) (Q.P.d - 1 - p) (gLo_idx_lt Q _) := by
  have hown : OwnsY Q (κsOf Q q) (upY δ) m (uOf Q n + p) :=
    ⟨n, hn, δ, e, hr, rfl, by omega, by omega⟩
  unfold winClY
  rw [dif_pos hown]
  obtain ⟨-, δ', e', hr', hu', hv'⟩ := hown.choose_spec
  have heq : hown.choose = n := ownsY_unique Q hy hr' hu' hv' hr rfl ⟨by omega, by omega⟩
  have hp' : uOf Q n + p - uOf Q n = p := by omega
  simp only [heq, hp']

/-- A point that qualifies for the designated vertex of a step `n < m` lies in a window of its
direction. -/
theorem qual_mem_absWY {q : Samp} (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (m : ℕ) {n : ℕ} (hn : n < m)
    {j : ℕ} {z : Pt} (h : qualAtY Q (κsOf Q q n) (iPoint q) (uOf Q n) j z) :
    z ∈ absW (K := Q.R.w - 1 + m) (fun v => (iPoint q v.val).1)
      (fun v => winClY Q (κsOf Q q) (upAtY Q (κsOf Q q n)) m v.val) := by
  have hw := Q.R.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  unfold qualAtY at h
  rcases hr : Q.P.rowY (κsOf Q q n) with _ | ⟨δ, e⟩
  · rw [hr] at h
    exact h.elim
  rw [hr] at h
  obtain ⟨p, hpe, hp, hmem⟩ := h
  have hup : upAtY Q (κsOf Q q n) = upY δ := by
    unfold upAtY
    rw [hr]
  have hv : uOf Q n + p < Q.R.w - 1 + m := by
    unfold uOf
    have : min e Q.P.E ≤ Q.P.E := min_le_right _ _
    omega
  refine Set.mem_iUnion.mpr ⟨⟨uOf Q n + p, hv⟩, ?_, Set.mem_univ _⟩
  dsimp only
  rw [hup, winClY_eq Q hy hn hr hpe]
  have h1 := hmem.1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

end Y1

end

end TSPConstant3
