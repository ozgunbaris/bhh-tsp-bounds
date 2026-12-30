/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 5: the rule on a strip and its neighbours
(item B1 of RECORD.md Section 5.2; the copy of phase 1's `Spur/StripSpur/Run.lean` lines 554 to
1154 for the revelation rule).

* `Ycfg q v`: the decision configuration of the strip sample `q` at the arrival of the vertex `v`
  (height index `i` reads the vertex `v + Ly - i` in the grid `Gy i`, gap index `i` the gap
  `v + Lg - i - 1` in the grid `Gg i`); `κsOf q n = Ycfg q (w + n)`, `c0Of q = sh (Ycfg q (w - 1))`.
* The qualification of Definition 4: a neighbour point qualifies for the designated vertex `u` of
  the step `n` at the level `j` if it lies in the window of a piece `p ≤ e` (width the lower end of
  the decision-time gap cell of the gap `u + p`) and its bound cost is at most `θ_j`.
* `lenRY q rm rp n`: the cost of the step `n` (`Y1/Run.lean`'s `lenStepY` on these data); the
  fields `len_le` (`lenRY_le`), `path` (`path_lenRY`) and `measurable_len` (`measurable_lenRY`) of
  `WP_U6s.StripSpurBound`.
-/
import TSPConstant3.Upper.Y1.Chain
import TSPConstant3.Upper.Y1.Assembly

open MeasureTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)
open WP_U6c (Samp Samp3 natFindD natFindD_spec natFindD_of_not natFindD_le measurable_natFindD
  measurable_of_data measurableSet_of_data pick tgtPt lamOf)

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-! ## Cells of a strip sample -/

/-- The cell of a height in a grid. -/
def hCell (G : StripGrid) (y : ℝ) : Fin G.Ny := WP_U3.classOf G.Ny_pos G.heightSet y

/-- The cell of a gap in a grid. -/
def gCell (G : StripGrid) (x : ℝ) : Fin G.Ng := WP_U3.classOf G.Ng_pos G.gapSet x

theorem measurable_hCell (G : StripGrid) : Measurable (hCell G) :=
  WP_U3.measurable_classOf G.Ny_pos (WP_U3.measurableSet_heightSet G) (WP_U1.heightSet_disjoint G)

theorem measurable_gCell (G : StripGrid) : Measurable (gCell G) :=
  WP_U3.measurable_classOf G.Ng_pos (WP_U1.measurableSet_gapSet G) (WP_U1.gapSet_disjoint G)

/-- The decision configuration of the strip sample `q` at the arrival of the vertex `v`. -/
def Ycfg (q : Samp) (v : ℕ) : Q.R.DConf :=
  (fun i => hCell (Q.R.Gy i) (q.2 (v + Q.R.Ly - i.val)),
    fun i => gCell (Q.R.Gg i) (q.1 (v + Q.R.Lg - i.val - 1)))

/-- The decision configuration of the step `n` (arrival of the vertex `w + n`). -/
def κsOf (q : Samp) (n : ℕ) : Q.R.DConf := Ycfg Q q (Q.R.w + n)

/-- The cell configuration before the first step. -/
def c0Of (q : Samp) : Q.R.Config := Q.R.shift (Ycfg Q q (Q.R.w - 1))

theorem measurable_Ycfg (v : ℕ) : Measurable fun q : Samp => Ycfg Q q v := by
  unfold Ycfg
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) (measurable_pi_iff.mpr fun i => ?_)
  · exact (measurable_hCell _).comp ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_gCell _).comp ((measurable_pi_apply _).comp measurable_fst)

theorem measurable_κsOf (n : ℕ) : Measurable fun q : Samp => κsOf Q q n :=
  measurable_Ycfg Q _

theorem measurable_c0Of : Measurable fun q : Samp => c0Of Q q :=
  (measurable_of_countable Q.R.shift).comp (measurable_Ycfg Q _)

/-- The lower end of the decision-time cell of the gap `u + p` is at most the gap. -/
theorem gLo_le_gap {q : Samp} (hq : ∀ l, 0 ≤ q.1 l) (n p : ℕ) (hp : p < Q.P.d) :
    Q.R.gLo (κsOf Q q n) (Q.P.d - 1 - p) (by have := Q.P.d_le; omega) ≤
      q.1 (Q.R.w + n - Q.P.d + p) := by
  have hdw := Q.P.d_le
  unfold RevGrids.gLo κsOf Ycfg
  dsimp only
  have hidx : Q.R.w + n + Q.R.Lg - (Q.R.gIdx (Q.P.d - 1 - p) (by omega)).val - 1 =
      Q.R.w + n - Q.P.d + p := by
    simp only [RevGrids.gIdx]
    omega
  rw [hidx]
  exact WP_U6c.q_classOf_le _ (hq _)

/-! ## The qualification of Definition 4 -/

/-- The direction `δ = 1` (the neighbour above). -/
def upY (δ : ℤ) : Bool := decide (δ = 1)

/-- The set of Definition 4 whose area enters `R_J`: the points of the window of the piece `p`
(width `ω_p`) with bound cost `ψ_p` at most `θ`. -/
def pieceSetY (κ : Q.R.DConf) (δ : ℤ) (p : ℕ) (hp : p < Q.P.d) (θ : ℝ) : Set (ℝ × ℝ) :=
  let Gd := Q.R.Gy (Q.R.yIdx Q.P.d Q.P.d_le)
  let yd := κ.1 (Q.R.yIdx Q.P.d Q.P.d_le)
  let mp : ℝ := ∑ i : Fin p, Q.R.gMean κ (Q.P.d - 1 - i) (by have := Q.P.d_le; have := i.isLt; omega)
  let vp : ℝ := ∑ i : Fin p, Q.R.gVar κ (Q.P.d - 1 - i) (by have := Q.P.d_le; have := i.isLt; omega)
  let o : ℝ := if δ = -1 then Gd.hMid yd else Q.R.h - Gd.hMid yd
  {z : ℝ × ℝ | z.1 ∈ Ioc 0 (Q.R.gLo κ (Q.P.d - 1 - p) (by have := Q.P.d_le; omega)) ∧
      z.2 ∈ Icc 0 Q.R.h ∧ 2 * Real.sqrt ((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + Gd.hClassVar yd) ≤ θ}

theorem pieceAreaY_eq (κ : Q.R.DConf) (δ : ℤ) (p : ℕ) (hp : p < Q.P.d) (θ : ℝ) :
    Q.P.pieceAreaY κ δ p hp θ = (volume (pieceSetY Q κ δ p hp θ)).toReal := rfl

theorem measurableSet_pieceShape (a hh M Vv o τ θ : ℝ) :
    MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioc 0 a ∧ z.2 ∈ Icc 0 hh ∧
      2 * Real.sqrt ((M + z.1) ^ 2 + Vv + (o + z.2) ^ 2 + τ) ≤ θ} := by
  have hc : Continuous fun z : ℝ × ℝ => 2 * Real.sqrt ((M + z.1) ^ 2 + Vv + (o + z.2) ^ 2 + τ) := by
    fun_prop
  exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Icc).inter
    (measurableSet_le hc.measurable measurable_const))

theorem measurableSet_pieceSetY (κ : Q.R.DConf) (δ : ℤ) (p : ℕ) (hp : p < Q.P.d) (θ : ℝ) :
    MeasurableSet (pieceSetY Q κ δ p hp θ) := by
  unfold pieceSetY
  exact measurableSet_pieceShape _ _ _ _ _ _ _

theorem pieceSetY_mono (κ : Q.R.DConf) (δ : ℤ) (p : ℕ) (hp : p < Q.P.d) {θ θ' : ℝ}
    (hθ : θ ≤ θ') : pieceSetY Q κ δ p hp θ ⊆ pieceSetY Q κ δ p hp θ' :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hθ⟩

/-- A neighbour point `z` qualifies for the vertex `u` with the decision configuration `κ` at the
level `j`: it lies in the window of a piece `p ≤ e` (the piece starts at the vertex `u + p` of the
points `pt`) and its bound cost is at most `θ_j`. -/
def qualAtY (κ : Q.R.DConf) (pt : ℕ → Pt) (u j : ℕ) (z : Pt) : Prop :=
  match Q.P.rowY κ with
  | some (δ, e) => ∃ p, p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
      (z.1 - (pt (u + p)).1, lamOf Q.toP1.G (upY δ) z.2) ∈ pieceSetY Q κ δ p hp (Q.P.θ j)
  | none => False

/-- The direction of a decision configuration (`true` for the neighbour above, `false` without a
row). -/
def upAtY (κ : Q.R.DConf) : Bool :=
  match Q.P.rowY κ with
  | some (δ, _) => upY δ
  | none => false

/-- The spur class: the least level `j ≤ N_θ` at which a vertex of the neighbour `r` qualifies,
`N_θ + 1` if there is none. -/
def spurClassY (κ : Q.R.DConf) (pt : ℕ → Pt) (r : Samp) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAtY Q κ pt u j (iPoint r i)) (Q.P.Nθ + 1)

/-- The target: the least index of a vertex of `r` that qualifies at the spur class. -/
def tgtIdxY (κ : Q.R.DConf) (pt : ℕ → Pt) (r : Samp) (u : ℕ) : ℕ :=
  natFindD (fun i => qualAtY Q κ pt u (spurClassY Q κ pt r u) (iPoint r i)) 0

/-- The spur class of the step `n` of the real strip, read in the neighbour of its direction. -/
def realJY (q rm rp : Samp) (n : ℕ) : ℕ :=
  spurClassY Q (κsOf Q q n) (iPoint q) (pick (upAtY Q (κsOf Q q n)) rm rp) (Q.R.w + n - Q.P.d)

/-- The target index of the step `n` of the real strip. -/
def realTgtY (q rm rp : Samp) (n : ℕ) : ℕ :=
  tgtIdxY Q (κsOf Q q n) (iPoint q) (pick (upAtY Q (κsOf Q q n)) rm rp) (Q.R.w + n - Q.P.d)

/-- The target point of the step `n`, in the coordinates of the middle strip. -/
def tgtY (q rm rp : Samp) (n : ℕ) : Pt :=
  tgtPt Q.toP1.G (upAtY Q (κsOf Q q n)) rm rp (realTgtY Q q rm rp n)

/-- **The cost of the step `n`** on the strip `q` with the neighbours `rm` (below), `rp` (above). -/
def lenRY (q rm rp : Samp) (n : ℕ) : ℝ :=
  lenStepY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) (iPoint q) (tgtY Q q rm rp n) n

/-! ## Bounds of a qualifying point -/

/-- A qualifying neighbour point of the designated vertex `u` of the step `n` of a strip with
nonnegative gaps lies strictly to the right of `u`, not to the right of `u + d`, and its height
lies in `[0, h]`. -/
theorem qualAtY_bounds {q : Samp} (hq : ∀ l, 0 ≤ q.1 l) {n j : ℕ} {z : Pt}
    (h : qualAtY Q (κsOf Q q n) (iPoint q) (Q.R.w + n - Q.P.d) j z) :
    (iPoint q (Q.R.w + n - Q.P.d)).1 < z.1 ∧
      z.1 ≤ (iPoint q (Q.R.w + n - Q.P.d + Q.P.d)).1 ∧ z.2 ∈ Icc 0 Q.R.h := by
  unfold qualAtY at h
  rcases hr : Q.P.rowY (κsOf Q q n) with _ | ⟨δ, e⟩
  · rw [hr] at h
    exact h.elim
  rw [hr] at h
  obtain ⟨p, -, hp, hmem⟩ := h
  have hmono := WP_U6c.iPoint_fst_mono hq
  have hlo := gLo_le_gap Q hq n p hp
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hmem
  set u := Q.R.w + n - Q.P.d
  have hu1 : (iPoint q u).1 ≤ (iPoint q (u + p)).1 := hmono (Nat.le_add_right u p)
  have hu2 : (iPoint q (u + p + 1)).1 ≤ (iPoint q (u + Q.P.d)).1 := hmono (by omega)
  have hs := WP_U6c.iPoint_fst_succ q (u + p)
  refine ⟨by linarith, by linarith, ?_⟩
  unfold lamOf at h3
  have hh : Q.toP1.G.h = Q.R.h := rfl
  split_ifs at h3
  · exact h3
  · rw [hh] at h3
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- When the spur class of a step is at most `N_θ`, its target qualifies at that level. -/
theorem qualAt_realTgtY {q rm rp : Samp} {n : ℕ} (h : realJY Q q rm rp n ≤ Q.P.Nθ) :
    qualAtY Q (κsOf Q q n) (iPoint q) (Q.R.w + n - Q.P.d) (realJY Q q rm rp n)
      (iPoint (pick (upAtY Q (κsOf Q q n)) rm rp) (realTgtY Q q rm rp n)) := by
  have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAtY Q (κsOf Q q n) (iPoint q)
      (Q.R.w + n - Q.P.d) j (iPoint (pick (upAtY Q (κsOf Q q n)) rm rp) i) := by
    by_contra hne
    unfold realJY spurClassY at h
    rw [natFindD_of_not hne] at h
    omega
  exact natFindD_spec (natFindD_spec hex).2

/-- A spurred step has a spur class in `[1, N_θ]`. -/
theorem realJY_le_of_spur {q rm rp : Samp} {n : ℕ} {f' : Q.A.F}
    (h : runSpurY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) n = some f') :
    realJY Q q rm rp n ≤ Q.P.Nθ :=
  (spurNowY_some Q V h).2.2.2.1

/-- The target point of a spurred step lies to the right of the designated vertex, not to the
right of the vertex `w + n`, with height in `[-h, 2h]`. -/
theorem tgtY_bounds {q rm rp : Samp} (hq : ∀ l, 0 ≤ q.1 l) {n : ℕ} {f' : Q.A.F}
    (h : runSpurY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) n = some f') :
    (iPoint q (Q.R.w + n - Q.P.d)).1 < (tgtY Q q rm rp n).1 ∧
      (tgtY Q q rm rp n).1 ≤ (iPoint q (Q.R.w + n)).1 ∧
      (tgtY Q q rm rp n).2 ∈ Icc (-Q.R.h) (2 * Q.R.h) := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hqual := qualAt_realTgtY Q (realJY_le_of_spur Q V h)
  obtain ⟨hb1, hb2, hb3⟩ := qualAtY_bounds Q hq hqual
  rw [show Q.R.w + n - Q.P.d + Q.P.d = Q.R.w + n by omega] at hb2
  unfold tgtY
  rw [WP_U6c.tgtPt_fst]
  exact ⟨hb1, hb2, WP_U6c.tgtPt_snd_mem Q.toP1.G _ _ _ _ hb3⟩

/-! ## The fields `len_le` and `path` -/

/-- **The pointwise bound of one step** (Step 6 of the proof of Proposition Y1.11): on a strip with
positive gaps and heights in `[0, h)`, the cost of the step `n` is at most
`(maxEdges + 4) (X_{w+n} + h)`. -/
theorem lenRY_le (q rm rp : Samp) (hq : ∀ l, 0 < q.1 l) (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (n : ℕ) :
    lenRY Q V q rm rp n ≤ ((maxEdgesY Q : ℝ) + 4) * ((iPoint q (Q.R.w + n)).1 + Q.R.h) := by
  have hq0 : ∀ l, 0 ≤ q.1 l := fun l => (hq l).le
  have hh := Q.R.h_pos
  have hmono := WP_U6c.iPoint_fst_mono hq0
  have hX0 := WP_U6c.iPoint_fst_nonneg hq0 (Q.R.w + n)
  set X := (iPoint q (Q.R.w + n)).1 with hX
  have hyI : ∀ k, (iPoint q k).2 ∈ Icc 0 Q.R.h := fun k => ⟨(hy k).1, (hy k).2.le⟩
  have hedge := choiceLen_runChoiceY_le Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) (iPoint q) n
    hX0 hh.le fun k hk => ⟨⟨WP_U6c.iPoint_fst_nonneg hq0 k, hmono hk⟩, hyI k⟩
  have hspur : (if (runSpurY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) n).isSome then
      2 * euclidDist (iPoint q (Q.R.w + n - Q.P.d)) (tgtY Q q rm rp n) else 0) ≤ 4 * (X + Q.R.h) := by
    split_ifs with hs
    · obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨hb1, hb2, hb3⟩ := tgtY_bounds Q V hq0 hf'
      set u := Q.R.w + n - Q.P.d
      set z := tgtY Q q rm rp n
      have hu0 := WP_U6c.iPoint_fst_nonneg hq0 u
      have hdx : |(iPoint q u).1 - z.1| ≤ X := by
        rw [abs_le]
        constructor <;> linarith
      have hdy : |(iPoint q u).2 - z.2| ≤ 2 * Q.R.h := by
        have hyu := hyI u
        rw [abs_le]
        constructor <;> linarith [hyu.1, hyu.2, hb3.1, hb3.2]
      have := WP_U6c.euclidDist_le_abs_add (iPoint q u) z
      linarith
    · linarith
  unfold lenRY lenStepY
  nlinarith

/-- **The path with spurs of a strip** (Proposition Y1.11(i), (ii), Steps 4 and 5), as phase 1's
`path_lenR`. -/
theorem path_lenRY (q rm rp : Samp) (hq : ∀ l, 0 < q.1 l) (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) (K : ℕ) :
    ∃ (P Sp : List ℕ) (tgt : ℕ → Bool × ℕ), WP_U6c.SpurPathC Q.toP1.G Q.R.w q rm rp K P Sp tgt
      (∑ n ∈ range (K + 1 - Q.R.w), lenRY Q V q rm rp n +
        ((Q.R.w : ℝ) - 1) * ((iPoint q K).1 - (iPoint q (K + 1 - Q.R.w)).1 + Q.R.h)) := by
  have hw := Q.R.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hq0 : ∀ l, 0 ≤ q.1 l := fun l => (hq l).le
  have hmono := WP_U6c.iPoint_fst_mono hq0
  have hyI : ∀ k, (iPoint q k).2 ∈ Icc 0 Q.R.h := fun k => ⟨(hy k).1, (hy k).2.le⟩
  have hh := Q.R.h_pos
  by_cases hK : Q.R.w ≤ K + 1
  · obtain ⟨M, hM⟩ : ∃ M, K = Q.R.w - 1 + M := ⟨K + 1 - Q.R.w, by omega⟩
    have hKM : K + 1 - Q.R.w = M := by omega
    have hB0 : 0 ≤ (iPoint q K).1 - (iPoint q M).1 + Q.R.h := by
      have := hmono (show M ≤ K by omega)
      dsimp only at this
      linarith
    have hB : ∀ a b : Fin Q.R.w, euclidDist (iPoint q (Q.R.w - 1 + M - a.val))
        (iPoint q (Q.R.w - 1 + M - b.val)) ≤ (iPoint q K).1 - (iPoint q M).1 + Q.R.h := by
      intro a b
      rw [← hM]
      have := euclidDist_window_le hK hmono hyI a b
      rw [hKM] at this
      exact this
    obtain ⟨P, hne, hperm, hhead, hlast, hlen⟩ := exists_path_spurY Q V (c0Of Q q) (κsOf Q q)
      (realJY Q q rm rp) (iPoint q)
      (fun u => tgtY Q q rm rp (u + Q.P.d - Q.R.w)) M hB0 hB
    refine ⟨P, spurVertsY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) M,
      fun u => (upAtY Q (κsOf Q q (u + Q.P.d - Q.R.w)), realTgtY Q q rm rp (u + Q.P.d - Q.R.w)),
      hne, ?_, hhead, ?_, ?_, ?_⟩
    · rw [hM, show Q.R.w - 1 + M + 1 = Q.R.w + M by omega]
      exact hperm
    · rw [hKM]
      exact hlast
    · intro u hu
      obtain ⟨m, hm, hs, rfl⟩ := (mem_spurVertsY Q V).mp hu
      obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
      have hm' : Q.R.w + m - Q.P.d + Q.P.d - Q.R.w = m := by omega
      dsimp only
      rw [hm']
      obtain ⟨hb1, hb2, -⟩ := tgtY_bounds Q V hq0 hf'
      exact ⟨hb1, hb2.trans (hmono (show Q.R.w + m ≤ K by omega))⟩
    · rw [hKM]
      have hz : ∀ n ∈ range M, lenStepY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) (iPoint q)
          (tgtY Q q rm rp (Q.R.w + n - Q.P.d + Q.P.d - Q.R.w)) n = lenRY Q V q rm rp n := by
        intro n _
        rw [show Q.R.w + n - Q.P.d + Q.P.d - Q.R.w = n by omega]
        rfl
      rw [← Finset.sum_congr rfl hz]
      have hsp : ((spurVertsY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) M).map fun u =>
          euclidDist (iPoint q u) (tgtPt Q.toP1.G (upAtY Q (κsOf Q q (u + Q.P.d - Q.R.w))) rm rp
            (realTgtY Q q rm rp (u + Q.P.d - Q.R.w)))) =
          ((spurVertsY Q V (c0Of Q q) (κsOf Q q) (realJY Q q rm rp) M).map fun u =>
          euclidDist (iPoint q u) (tgtY Q q rm rp (u + Q.P.d - Q.R.w))) := rfl
      rw [hsp]
      exact hlen
  · have hK' : K + 1 - Q.R.w = 0 := by omega
    have hw2 : 2 ≤ Q.R.w := by omega
    refine ⟨List.range (K + 1), [], fun _ => (false, 0), by simp, by simp, by simp, ?_,
      by simp, ?_⟩
    · rw [hK']
      exact Nat.zero_le _
    · rw [hK', Finset.range_zero, Finset.sum_empty, WP_U6c.listPathLen_range,
        WP_U6c.iPoint_fst_zero]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, zero_add, sub_zero]
      have hstep : ∀ i ∈ range K, euclidDist (iPoint q i) (iPoint q (i + 1)) ≤
          ((iPoint q (i + 1)).1 - (iPoint q i).1) + Q.R.h := by
        intro i _
        have h1 := hmono (Nat.le_succ i)
        dsimp only at h1
        exact euclidDist_le_of_strip ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ (hyI _) (hyI _)
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => (iPoint q i).1),
        WP_U6c.iPoint_fst_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hXK := WP_U6c.iPoint_fst_nonneg hq0 K
      have hKw : (K : ℝ) + 1 ≤ (Q.R.w : ℝ) - 1 := by
        have : K + 2 ≤ Q.R.w := by omega
        have : ((K + 2 : ℕ) : ℝ) ≤ Q.R.w := by exact_mod_cast this
        push_cast at this
        linarith
      nlinarith

/-! ## Measurability -/

theorem measurableSet_qualAtY (κ : Q.R.DConf) (u j i : ℕ) :
    MeasurableSet {ω : Samp3 |
      qualAtY Q κ (iPoint ω.1) u j (iPoint (pick (upAtY Q κ) ω.2.1 ω.2.2) i)} := by
  unfold qualAtY upAtY
  rcases Q.P.rowY κ with _ | ⟨δ, e⟩
  · exact MeasurableSet.empty
  dsimp only
  have : {ω : Samp3 | ∃ p, p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
      ((iPoint (pick (upY δ) ω.2.1 ω.2.2) i).1 - (iPoint ω.1 (u + p)).1,
        lamOf Q.toP1.G (upY δ) (iPoint (pick (upY δ) ω.2.1 ω.2.2) i).2) ∈
          pieceSetY Q κ δ p hp (Q.P.θ j)} =
      ⋃ p : Fin Q.P.d, {_ω : Samp3 | p.val ≤ min e Q.P.E} ∩ (fun ω : Samp3 =>
          ((iPoint (pick (upY δ) ω.2.1 ω.2.2) i).1 - (iPoint ω.1 (u + p.val)).1,
            lamOf Q.toP1.G (upY δ) (iPoint (pick (upY δ) ω.2.1 ω.2.2) i).2)) ⁻¹'
          pieceSetY Q κ δ p.val p.isLt (Q.P.θ j) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨p, hpe, hp, hmem⟩
      exact ⟨⟨p, hp⟩, hpe, hmem⟩
    · rintro ⟨p, hpe, hmem⟩
      exact ⟨p.val, hpe, p.isLt, hmem⟩
  rw [this]
  refine MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter ?_
  refine measurableSet_preimage ?_ (measurableSet_pieceSetY Q κ δ p.val p.isLt _)
  have hpick : Continuous fun ω : Samp3 => iPoint (pick (upY δ) ω.2.1 ω.2.2) i := by
    unfold pick
    split_ifs
    · exact (WP_U6a.continuous_iPoint i).comp (continuous_snd.comp continuous_snd)
    · exact (WP_U6a.continuous_iPoint i).comp (continuous_fst.comp continuous_snd)
  have hX : Continuous fun ω : Samp3 => iPoint ω.1 (u + p.val) :=
    (WP_U6a.continuous_iPoint _).comp continuous_fst
  refine Continuous.measurable ?_
  refine (hpick.fst.sub hX.fst).prodMk ?_
  unfold lamOf
  split_ifs
  · exact hpick.snd
  · exact continuous_const.sub hpick.snd

theorem measurableSet_qualAtY_real (n j i : ℕ) :
    MeasurableSet {ω : Samp3 | qualAtY Q (κsOf Q ω.1 n) (iPoint ω.1) (Q.R.w + n - Q.P.d) j
      (iPoint (pick (upAtY Q (κsOf Q ω.1 n)) ω.2.1 ω.2.2) i)} :=
  measurableSet_of_data (D := fun ω : Samp3 => κsOf Q ω.1 n)
    ((measurable_κsOf Q n).comp measurable_fst)
    (P := fun κ ω => qualAtY Q κ (iPoint ω.1) (Q.R.w + n - Q.P.d) j
      (iPoint (pick (upAtY Q κ) ω.2.1 ω.2.2) i))
    fun κ => measurableSet_qualAtY Q κ _ j i

theorem measurable_realJY (n : ℕ) :
    Measurable fun ω : Samp3 => realJY Q ω.1 ω.2.1 ω.2.2 n := by
  unfold realJY spurClassY
  refine measurable_natFindD _ (fun j => ?_) _
  have : {ω : Samp3 | (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAtY Q (κsOf Q ω.1 n) (iPoint ω.1)
      (Q.R.w + n - Q.P.d) j (iPoint (pick (upAtY Q (κsOf Q ω.1 n)) ω.2.1 ω.2.2) i)} =
      {_ω | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, {ω : Samp3 | qualAtY Q (κsOf Q ω.1 n) (iPoint ω.1)
        (Q.R.w + n - Q.P.d) j (iPoint (pick (upAtY Q (κsOf Q ω.1 n)) ω.2.1 ω.2.2) i)} := by
    ext ω
    simp
  rw [this]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun i => measurableSet_qualAtY_real Q n j i)

theorem measurable_realTgtY (n : ℕ) :
    Measurable fun ω : Samp3 => realTgtY Q ω.1 ω.2.1 ω.2.2 n := by
  unfold realTgtY tgtIdxY
  refine measurable_natFindD _ (fun i => ?_) _
  exact measurableSet_of_data (D := fun ω : Samp3 => realJY Q ω.1 ω.2.1 ω.2.2 n)
    (measurable_realJY Q n) (P := fun j ω =>
    qualAtY Q (κsOf Q ω.1 n) (iPoint ω.1) (Q.R.w + n - Q.P.d) j
      (iPoint (pick (upAtY Q (κsOf Q ω.1 n)) ω.2.1 ω.2.2) i))
    fun j => measurableSet_qualAtY_real Q n j i

theorem lenStepY_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {Js Js' : ℕ → ℕ} {n : ℕ}
    (hκ : ∀ k ≤ n, κs k = κs' k) (hJ : ∀ k ≤ n, Js k = Js' k) (pt : ℕ → Pt) (z : Pt) :
    lenStepY Q V c0 κs Js pt z n = lenStepY Q V c0 κs' Js' pt z n := by
  unfold lenStepY runChoiceY runSpurY
  rw [runStateY_congr Q V n (fun k hk => hκ k hk.le) (fun k hk => hJ k hk.le), hκ n le_rfl,
    hJ n le_rfl]

/-- The cost of a step is a measurable function of the sample of three strips (the field
`measurable_len` of `WP_U6s.StripSpurBound`). -/
theorem measurable_lenRY (n : ℕ) :
    Measurable fun ω : Samp3 => lenRY Q V ω.1 ω.2.1 ω.2.2 n := by
  obtain ⟨D, hD⟩ : ∃ D : Samp3 → Q.R.Config × (Fin (n + 1) → Q.R.DConf) × (Fin (n + 1) → ℕ) × ℕ,
      D = fun ω => (c0Of Q ω.1, fun k => κsOf Q ω.1 k.val,
        fun k => realJY Q ω.1 ω.2.1 ω.2.2 k.val, realTgtY Q ω.1 ω.2.1 ω.2.2 n) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Q.R.Config × (Fin (n + 1) → Q.R.DConf) × (Fin (n + 1) → ℕ) × ℕ →
      Samp3 → ℝ, F = fun b ω => lenStepY Q V b.1 (extD Q b.2.1) (WP_U6c.extN b.2.2.1)
        (iPoint ω.1) (tgtPt Q.toP1.G (upAtY Q (extD Q b.2.1 n)) ω.2.1 ω.2.2 b.2.2.2) n :=
    ⟨_, rfl⟩
  have h1 : Measurable fun ω : Samp3 => c0Of Q ω.1 := (measurable_c0Of Q).comp measurable_fst
  have h2 : Measurable fun ω : Samp3 => (fun k : Fin (n + 1) => κsOf Q ω.1 k.val) :=
    measurable_pi_iff.mpr fun k => (measurable_κsOf Q k.val).comp measurable_fst
  have h3 : Measurable fun ω : Samp3 => (fun k : Fin (n + 1) => realJY Q ω.1 ω.2.1 ω.2.2 k.val) :=
    measurable_pi_iff.mpr fun k => measurable_realJY Q k.val
  have h4 := measurable_realTgtY Q n
  have hDm : Measurable D := by
    rw [hD]
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  have hFm : ∀ b, Measurable (F b) := by
    intro b
    rw [hF]
    dsimp only
    unfold lenStepY
    refine Continuous.measurable ?_
    refine ((WP_U6c.continuous_choiceLen_iPoint _ _).comp continuous_fst).add ?_
    split_ifs
    · refine continuous_const.mul ?_
      have h1 := (WP_U6a.continuous_iPoint (Q.R.w + n - Q.P.d)).comp
        (continuous_fst : Continuous fun ω : Samp3 => ω.1)
      have h2 := (WP_U6c.continuous_tgtPt Q.toP1.G (upAtY Q (extD Q b.2.1 n)) b.2.2.2).comp
          (continuous_snd : Continuous fun ω : Samp3 => ω.2)
      simp only [BHHBounds.euclidDist, BHHBounds.sqDist]
      exact Real.continuous_sqrt.comp
        (((h1.fst.sub h2.fst).pow 2).add ((h1.snd.sub h2.snd).pow 2))
    · exact continuous_const
  have hext : ∀ ω : Samp3, ∀ k ≤ n, κsOf Q ω.1 k =
      extD Q (fun k : Fin (n + 1) => κsOf Q ω.1 k.val) k := by
    intro ω k hk
    unfold extD
    rw [dif_pos (by omega)]
  have heq : ∀ ω : Samp3, lenRY Q V ω.1 ω.2.1 ω.2.2 n = F (D ω) ω := by
    intro ω
    rw [hF, hD]
    dsimp only
    unfold lenRY tgtY
    rw [← hext ω n le_rfl]
    exact lenStepY_congr Q V (hext ω) (fun k hk => (WP_U6c.extN_truncW _ (by omega)).symm) _ _
  have hfun : (fun ω : Samp3 => lenRY Q V ω.1 ω.2.1 ω.2.2 n) = fun ω => F (D ω) ω :=
    funext heq
  rw [hfun]
  exact measurable_of_data (D := D) (F := F) hDm hFm

theorem lenRY_nonneg (q rm rp : Samp) (n : ℕ) : 0 ≤ lenRY Q V q rm rp n :=
  lenStepY_nonneg Q V _ _ _ _ _ _

end Y1

end

end TSPConstant3
