/-
Theorem Y1 in Lean (task B3, 16 December 2026), file 15: the decoupling of both neighbours (item
B3 (c) of RECORD.md Section 5.2; copy of phase 1 `StripSpur/Main.lean` lines 91 to 311 and of the
measurability part of `StripSpur/Summary.lean`).

* Measurability: `measurableSet_qualAtY_pt`, `measurable_realSideY_J`, `measurable_realSideY_z`,
  `measurable_setJY`, `measurable_setZY`, `measurable_lenStepY`, `measurable_lenGenY`.
* `lintegral_side_decoupleY`: a function of the side of a neighbour that only reads the steps of one
  direction has the same mean under the infinite strip and under independent Poisson families in
  the windows of the pieces (Lemma 9.12 with the windows `winClY`).
* `lintegral_two_sidesY`: the decoupling of both neighbours for the cost of the step `n`.
* `winClY_congr`, `lenGenY_dec_congr`: the windows and the cost read only the configurations of the
  steps `k ≤ n`.
-/
import TSPConstant3.Upper.Y1.BoundY

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)
open WP_U6c (Samp natFindD natFindD_spec natFindD_of_not natFindD_le natFindD_congr
  measurable_natFindD measurable_of_data measurableSet_of_data lamOf lexMin absW trX famPts decSum)

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-! ## Measurability -/

theorem measurableSet_qualAtY_pt (κ : Q.R.DConf) (pt : ℕ → Pt) (u j : ℕ) :
    MeasurableSet {z : Pt | qualAtY Q κ pt u j z} := by
  unfold qualAtY
  rcases Q.P.rowY κ with _ | ⟨δ, e⟩
  · exact MeasurableSet.empty
  dsimp only
  have : {z : Pt | ∃ p, p ≤ min e Q.P.E ∧ ∃ hp : p < Q.P.d,
      (z.1 - (pt (u + p)).1, lamOf Q.toP1.G (upY δ) z.2) ∈ pieceSetY Q κ δ p hp (Q.P.θ j)} =
      ⋃ p : Fin Q.P.d, {_z : Pt | p.val ≤ min e Q.P.E} ∩ (fun z : Pt =>
        (z.1 - (pt (u + p.val)).1, lamOf Q.toP1.G (upY δ) z.2)) ⁻¹'
          pieceSetY Q κ δ p.val p.isLt (Q.P.θ j) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨p, hpe, hp, hmem⟩
      exact ⟨⟨p, hp⟩, hpe, hmem⟩
    · rintro ⟨p, hpe, hmem⟩
      exact ⟨p.val, hpe, p.isLt, hmem⟩
  rw [this]
  refine MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter ?_
  refine measurableSet_preimage ?_ (measurableSet_pieceSetY Q κ δ p.val p.isLt _)
  refine Continuous.measurable ((continuous_fst.sub continuous_const).prodMk ?_)
  unfold lamOf
  split_ifs
  · exact continuous_snd
  · exact continuous_const.sub continuous_snd

theorem measurable_spurClassY_r (κ : Q.R.DConf) (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun r : Samp => spurClassY Q κ pt r u := by
  unfold spurClassY
  refine measurable_natFindD _ (fun j => ?_) _
  have : {r : Samp | (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAtY Q κ pt u j (iPoint r i)} =
      {_r | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, (fun r : Samp => iPoint r i) ⁻¹'
        {z | qualAtY Q κ pt u j z} := by
    ext r
    simp
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i =>
    measurableSet_preimage (WP_U6a.continuous_iPoint i).measurable
      (measurableSet_qualAtY_pt Q κ pt u j))

theorem measurable_tgtIdxY_r (κ : Q.R.DConf) (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun r : Samp => tgtIdxY Q κ pt r u := by
  unfold tgtIdxY
  refine measurable_natFindD _ (fun i => ?_) _
  exact measurableSet_of_data (measurable_spurClassY_r Q κ pt u)
    (P := fun j r => qualAtY Q κ pt u j (iPoint r i)) fun j =>
      measurableSet_preimage (WP_U6a.continuous_iPoint i).measurable
        (measurableSet_qualAtY_pt Q κ pt u j)

theorem measurable_realSideY_J (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (n : ℕ) :
    Measurable fun r : Samp => (realSideY Q κs pt r).J n :=
  measurable_spurClassY_r Q (κs n) pt (uOf Q n)

theorem measurable_realSideY_z (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (n : ℕ) :
    Measurable fun r : Samp => (realSideY Q κs pt r).z n :=
  measurable_of_data (measurable_tgtIdxY_r Q (κs n) pt (uOf Q n)) (F := fun i r => iPoint r i)
    fun i => (WP_U6a.continuous_iPoint i).measurable

theorem qualSetY_range {ι : Type*} (κ : Q.R.DConf) (pt : ℕ → Pt) (P : ι → Pt) (u j : ℕ) :
    qualSetY Q κ pt (range P) u j = P '' {i | qualAtY Q κ pt u j (P i)} := by
  ext z
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

theorem measurable_setJY {ι : Type*} [Countable ι] (κ : Q.R.DConf) (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun P : ι → Pt => setJY Q κ pt (range P) u := by
  unfold setJY
  refine measurable_natFindD _ (fun j => ?_) _
  have : {P : ι → Pt | (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ (qualSetY Q κ pt (range P) u j).Nonempty} =
      {_P | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, (fun P : ι → Pt => P i) ⁻¹'
        {z | qualAtY Q κ pt u j z} := by
    ext P
    simp only [qualSetY_range, Set.image_nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_preimage]
    rfl
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i =>
    measurableSet_preimage (measurable_pi_apply i) (measurableSet_qualAtY_pt Q κ pt u j))

theorem measurable_setZY {ι : Type*} [Finite ι] (κs : ℕ → Q.R.DConf) (pt : ℕ → Pt) (n : ℕ) :
    Measurable fun P : ι → Pt => (setSideY Q κs pt (range P)).z n := by
  classical
  have hJm := measurable_setJY (ι := ι) Q (κs n) pt (uOf Q n)
  obtain ⟨bq, hbq⟩ : ∃ bq : (ι → Pt) → ι → Bool,
      bq = fun (P : ι → Pt) (i : ι) =>
        decide (qualAtY Q (κs n) pt (uOf Q n) (setJY Q (κs n) pt (range P) (uOf Q n)) (P i)) :=
    ⟨_, rfl⟩
  have hbqm : Measurable bq := by
    rw [hbq]
    refine measurable_pi_iff.mpr fun i => WP_U6c.measurable_bool_of_set ?_
    exact measurableSet_of_data hJm (P := fun j P => qualAtY Q (κs n) pt (uOf Q n) j (P i))
      fun j => measurableSet_preimage (t := {z | qualAtY Q (κs n) pt (uOf Q n) j z})
        (measurable_pi_apply i) (measurableSet_qualAtY_pt Q (κs n) pt (uOf Q n) j)
  obtain ⟨xs, hxs⟩ : ∃ xs : (ι → Pt) → ℝ,
      xs = fun (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | bq P i = true}) := ⟨_, rfl⟩
  have hxsm : Measurable xs := by
    rw [hxs]
    exact measurable_of_data hbqm
      (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | b i = true}))
      fun b => WP_U6c.measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).1)
        (fun i => measurable_fst.comp (measurable_pi_apply i)) b
  obtain ⟨by', hby'⟩ : ∃ by' : (ι → Pt) → ι → Bool,
      by' = fun (P : ι → Pt) (i : ι) => decide (bq P i = true ∧ (P i).1 = xs P) := ⟨_, rfl⟩
  have hby'm : Measurable by' := by
    rw [hby']
    refine measurable_pi_iff.mpr fun i => WP_U6c.measurable_bool_of_set ?_
    change MeasurableSet ({P | bq P i = true} ∩ {P | (P i).1 = xs P})
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply i |>.comp hbqm) (measurableSet_singleton true)
    · exact measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) hxsm
  have heq : ∀ P : ι → Pt, (setSideY Q κs pt (range P)).z n =
      (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := by
    intro P
    change lexMin (qualSetY Q (κs n) pt (range P) (uOf Q n)
      (setJY Q (κs n) pt (range P) (uOf Q n))) = _
    rw [qualSetY_range, WP_U6c.lexMin_image]
    have hs : {i | qualAtY Q (κs n) pt (uOf Q n) (setJY Q (κs n) pt (range P) (uOf Q n)) (P i)} =
        {i | bq P i = true} := by
      ext i
      rw [hbq]
      simp
    have hx : xs P = sInf ((fun i => (P i).1) '' {i | bq P i = true}) := by rw [hxs]
    rw [hs, ← hx]
    congr 2
    ext i
    rw [hby']
    simp
  have hfun : (fun P : ι → Pt => (setSideY Q κs pt (range P)).z n) =
      fun P => (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := funext heq
  rw [hfun]
  refine hxsm.prodMk ?_
  exact measurable_of_data hby'm
    (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).2) '' {i | b i = true}))
    fun b => WP_U6c.measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).2)
      (fun i => measurable_snd.comp (measurable_pi_apply i)) b

theorem continuous_lenStepY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) :
    Continuous fun x : (ℕ → Pt) × Pt => lenStepY Q V c0 κs Js x.1 x.2 n := by
  unfold lenStepY
  refine ((WP_U6c.continuous_choiceLen_pt _ _).comp continuous_fst).add ?_
  split_ifs
  · refine continuous_const.mul ?_
    have h1 := (continuous_apply (A := fun _ : ℕ => Pt) (Q.R.w + n - Q.P.d)).comp
      (continuous_fst : Continuous fun x : (ℕ → Pt) × Pt => x.1)
    have h2 : Continuous fun x : (ℕ → Pt) × Pt => x.2 := continuous_snd
    simp only [BHHBounds.euclidDist, BHHBounds.sqDist]
    exact Real.continuous_sqrt.comp
      (((h1.fst.sub h2.fst).pow 2).add ((h1.snd.sub h2.snd).pow 2))
  · exact continuous_const

/-- **The cost of a step is measurable** in the spur classes, the points of the strip and the
target. -/
theorem measurable_lenStepY {Ω : Type*} [MeasurableSpace Ω] (c0 : Q.R.Config)
    (κs : ℕ → Q.R.DConf) {Js : Ω → ℕ → ℕ} (hJ : ∀ k, Measurable fun ω => Js ω k)
    {pt : Ω → ℕ → Pt} (hpt : Measurable pt) {z : Ω → Pt} (hz : Measurable z) (n : ℕ) :
    Measurable fun ω => lenStepY Q V c0 κs (Js ω) (pt ω) (z ω) n := by
  have hDm : Measurable fun ω => WP_U6c.truncW (Js ω) (n + 1) :=
    measurable_pi_iff.mpr fun i => hJ i.val
  have heq : ∀ ω, lenStepY Q V c0 κs (Js ω) (pt ω) (z ω) n =
      lenStepY Q V c0 κs (WP_U6c.extN (WP_U6c.truncW (Js ω) (n + 1))) (pt ω) (z ω) n := fun ω =>
    lenStepY_congr Q V (fun _ _ => rfl) (fun k hk => (WP_U6c.extN_truncW _ (by omega)).symm) _ _
  have hfun : (fun ω => lenStepY Q V c0 κs (Js ω) (pt ω) (z ω) n) =
      fun ω => lenStepY Q V c0 κs (WP_U6c.extN (WP_U6c.truncW (Js ω) (n + 1))) (pt ω) (z ω) n :=
    funext heq
  rw [hfun]
  refine measurable_of_data hDm
    (F := fun b ω => lenStepY Q V c0 κs (WP_U6c.extN b) (pt ω) (z ω) n) fun b => ?_
  have h3 : Measurable ((fun x : (ℕ → Pt) × Pt => lenStepY Q V c0 κs (WP_U6c.extN b) x.1 x.2 n) ∘
      fun ω => (pt ω, z ω)) :=
    (continuous_lenStepY Q V c0 κs (WP_U6c.extN b) n).measurable.comp (hpt.prodMk hz)
  exact h3

/-- The cost of a step is measurable in the sides and the points. -/
theorem measurable_lenGenY {Ω : Type*} [MeasurableSpace Ω] (c0 : Q.R.Config)
    (κs : ℕ → Q.R.DConf) {pt : Ω → ℕ → Pt} (hpt : Measurable pt) {sm sp : Ω → SideY}
    (hmJ : ∀ k, Measurable fun ω => (sm ω).J k) (hmZ : ∀ k, Measurable fun ω => (sm ω).z k)
    (hpJ : ∀ k, Measurable fun ω => (sp ω).J k) (hpZ : ∀ k, Measurable fun ω => (sp ω).z k)
    (n : ℕ) : Measurable fun ω => lenGenY Q V c0 κs (pt ω) (sm ω) (sp ω) n := by
  unfold lenGenY
  have hJ : ∀ k, Measurable fun ω => combJY Q κs (sm ω) (sp ω) k := fun k => by
    unfold combJY
    split_ifs
    · exact hpJ k
    · exact hmJ k
  have hZ : Measurable fun ω => combZY Q (upAtY Q (κs n)) (sm ω) (sp ω) n := by
    unfold combZY
    split_ifs
    · exact (hpZ n).fst.prodMk (measurable_const.add (hpZ n).snd)
    · exact (hmZ n).fst.prodMk ((hmZ n).snd.sub measurable_const)
  exact measurable_lenStepY Q V c0 κs hJ hpt hZ n

/-! ## The decoupling of one neighbour -/

theorem SideAgreeY.refl (s : SideY) (n : ℕ) : SideAgreeY Q s s n := ⟨rfl, fun _ => rfl⟩

/-- **The decoupling of one neighbour** (Lemma 9.12 for the windows of the pieces, as phase 1's
`lintegral_side_decouple`): for a middle strip `q` with nonnegative gaps and heights in `[0, h)`,
let `Lf` be a function of a side that only reads the steps `n < m` of the direction `up`. Its mean
over the infinite neighbour strip, read through the real side, is its mean over independent
Poisson families in the windows `winClY` of the pieces, read through `decSideY`. -/
theorem lintegral_side_decoupleY {q : Samp} (hq0 : ∀ l, 0 ≤ q.1 l)
    (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h) {m : ℕ} (up : Bool) (Lf : SideY → ℝ≥0∞)
    (hL : ∀ s s' : SideY, (∀ n < m, upAtY Q (κsOf Q q n) = up → SideAgreeY Q s s' n) →
      Lf s = Lf s')
    (hLm : ∀ (ι : Type) [Fintype ι], Measurable fun P : ι → Pt =>
      Lf (setSideY Q (κsOf Q q) (iPoint q) (range P))) :
    ∫⁻ r, Lf (realSideY Q (κsOf Q q) (iPoint q) r) ∂(iStrip Q.toP1.G) =
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) up m v.val)
        (fun k y => Lf (decSideY Q (κsOf Q q) (iPoint q) k y)) := by
  have hmono := WP_U6c.iPoint_fst_mono hq0
  obtain ⟨a, ha_def⟩ : ∃ a : Fin (Q.R.w - 1 + m) → ℝ, a = fun v => (iPoint q v.val).1 :=
    ⟨_, rfl⟩
  obtain ⟨cl, hcl_def⟩ : ∃ cl : Fin (Q.R.w - 1 + m) → ℝ,
      cl = fun v => winClY Q (κsOf Q q) up m v.val := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (iPoint q (Q.R.w - 1 + m)).1 + 1 := ⟨_, rfl⟩
  have ha : ∀ v, 0 ≤ a v := fun v => by
    rw [ha_def]
    exact WP_U6c.iPoint_fst_nonneg hq0 _
  have hcl : ∀ v, 0 ≤ cl v := fun v => by
    rw [hcl_def]
    exact winClY_nonneg Q _ _ _ _
  have hnext : ∀ v : Fin (Q.R.w - 1 + m), a v + cl v ≤ (iPoint q (v.val + 1)).1 := fun v => by
    rw [ha_def, hcl_def, WP_U6c.iPoint_fst_succ]
    have h1 := winClY_le_gap Q hq0 up m v.val
    dsimp only
    linarith
  have hdis : ∀ v v' : Fin (Q.R.w - 1 + m), v < v' → a v + cl v ≤ a v' := fun v v' hvv' => by
    have h1 := hnext v
    have h2 := hmono (show v.val + 1 ≤ v'.val from hvv')
    rw [ha_def] at h1 ⊢
    dsimp only at h1 h2 ⊢
    linarith
  have haT : ∀ v, a v + cl v ≤ T := fun v => by
    have h1 := hnext v
    have h2 := hmono (show v.val + 1 ≤ Q.R.w - 1 + m from v.isLt)
    rw [hT_def]
    dsimp only at h2
    linarith
  have hT : 0 < T := by
    have := WP_U6c.iPoint_fst_nonneg hq0 (Q.R.w - 1 + m)
    rw [hT_def]
    linarith
  -- the windows contain the qualifying points of the steps of the direction `up`
  have hW : ∀ n < m, upAtY Q (κsOf Q q n) = up → ∀ j z,
      qualAtY Q (κsOf Q q n) (iPoint q) (uOf Q n) j z → z ∈ absW a cl := by
    intro n hn hup j z hz
    have h := qual_mem_absWY Q hy m hn hz
    rw [hup] at h
    rw [ha_def, hcl_def]
    exact h
  have hΨW : ∀ A, Lf (setSideY Q (κsOf Q q) (iPoint q) A) =
      Lf (setSideY Q (κsOf Q q) (iPoint q) (A ∩ absW a cl)) :=
    fun A => hL _ _ fun n hn hup => (setSideY_inter Q _ _ (hW n hn hup)).symm
  have hΦ : ∀ k, ∀ᵐ r ∂(iStrip Q.toP1.G), r ∈ WP_U6a.iWinEvent T k →
      Lf (realSideY Q (κsOf Q q) (iPoint q) r) =
        Lf (setSideY Q (κsOf Q q) (iPoint q) (range fun i : Fin k => iPoint r (i.val + 1))) := by
    intro k
    filter_upwards [WP_U6c.ae_iStrip_good Q.toP1.G] with r hr hk
    refine hL _ _ fun n hn hup => ?_
    have hrange := WP_U6c.range_inter_of_win hr.1 hk (WP_U6c.absW_subset ha haT)
    have h1 := realSideY_agree Q (κsOf Q q) (iPoint q) hr.1 n
    have h2 := SideAgreeY.symm Q (setSideY_inter Q (κsOf Q q) (iPoint q)
      (A := range (iPoint r)) (hW n hn hup))
    have h3 := setSideY_inter Q (κsOf Q q) (iPoint q)
      (A := range fun i : Fin k => iPoint r (i.val + 1)) (hW n hn hup)
    rw [hrange] at h2
    exact SideAgreeY.trans Q h1 (SideAgreeY.trans Q h2 h3)
  rw [WP_U6c.lintegral_iStrip_decouple Q.toP1.G hT a cl ha hcl hdis haT
    (fun A => Lf (setSideY Q (κsOf Q q) (iPoint q) A)) hΨW hLm
    (fun r => Lf (realSideY Q (κsOf Q q) (iPoint q) r)) hΦ]
  rw [hcl_def]
  refine WP_U6c.decSum_congr_ae fun k => ?_
  filter_upwards [WP_U6c.ae_famMeasure_mem Q.toP1.G
    (fun v : Fin (Q.R.w - 1 + m) => winClY Q (κsOf Q q) up m v.val) k] with y hy'
  refine hL _ _ fun n hn hup => ?_
  rw [ha_def]
  exact decSideY_agree Q hq0 hy hy' hn hup

/-! ## Both neighbours -/

theorem lenGenY_congr_up {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {pt : ℕ → Pt} (sm : SideY)
    {sp sp' : SideY} {n : ℕ}
    (h : ∀ k < n + 1, upAtY Q (κs k) = true → SideAgreeY Q sp sp' k) :
    lenGenY Q V c0 κs pt sm sp n = lenGenY Q V c0 κs pt sm sp' n := by
  refine lenGenY_congr Q V pt fun k hk => ?_
  split_ifs with hup
  · exact h k (by omega) hup
  · exact SideAgreeY.refl Q _ _

theorem lenGenY_congr_down {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {pt : ℕ → Pt} {sm sm' : SideY}
    (sp : SideY) {n : ℕ}
    (h : ∀ k < n + 1, upAtY Q (κs k) = false → SideAgreeY Q sm sm' k) :
    lenGenY Q V c0 κs pt sm sp n = lenGenY Q V c0 κs pt sm' sp n := by
  refine lenGenY_congr Q V pt fun k hk => ?_
  split_ifs with hup
  · exact SideAgreeY.refl Q _ _
  · exact h k (by omega) (by simpa using hup)

/-- **The decoupling of both neighbours** (Lemma 9.12, Step 1 of the proof of Proposition Y1.11):
for a middle strip `q` with nonnegative gaps and heights in `[0, h)`, the mean of the cost of the
step `n` over the two independent infinite neighbours is its mean over independent Poisson families
in the windows of the pieces of the steps `0, …, n` of both directions. -/
theorem lintegral_two_sidesY {q : Samp} (hq0 : ∀ l, 0 ≤ q.1 l) (hy : ∀ j, q.2 j ∈ Ico 0 Q.R.h)
    (c0 : Q.R.Config) (n : ℕ) :
    ∫⁻ rm, ∫⁻ rp, ENNReal.ofReal (lenGenY Q V c0 (κsOf Q q) (iPoint q)
        (realSideY Q (κsOf Q q) (iPoint q) rm) (realSideY Q (κsOf Q q) (iPoint q) rp) n)
        ∂(iStrip Q.toP1.G) ∂(iStrip Q.toP1.G) =
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) => winClY Q (κsOf Q q) true (n + 1) v.val)
        (fun kp yp => decSum Q.toP1.G
          (fun v : Fin (Q.R.w - 1 + (n + 1)) => winClY Q (κsOf Q q) false (n + 1) v.val)
          (fun km ym => ENNReal.ofReal (lenGenY Q V c0 (κsOf Q q) (iPoint q)
            (decSideY Q (κsOf Q q) (iPoint q) km ym) (decSideY Q (κsOf Q q) (iPoint q) kp yp) n))) := by
  set κs := κsOf Q q with hκs
  set pt := iPoint q with hpt
  have h1 : ∀ rm : Samp, ∫⁻ rp, ENNReal.ofReal (lenGenY Q V c0 κs pt (realSideY Q κs pt rm)
      (realSideY Q κs pt rp) n) ∂(iStrip Q.toP1.G) =
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) => winClY Q κs true (n + 1) v.val)
        (fun kp yp => ENNReal.ofReal (lenGenY Q V c0 κs pt (realSideY Q κs pt rm)
          (decSideY Q κs pt kp yp) n)) := by
    intro rm
    refine lintegral_side_decoupleY Q hq0 hy true
      (fun s => ENNReal.ofReal (lenGenY Q V c0 κs pt (realSideY Q κs pt rm) s n))
      (fun s s' h => congrArg ENNReal.ofReal (lenGenY_congr_up Q V _ h)) fun ι _ => ?_
    refine Measurable.ennreal_ofReal ?_
    exact measurable_lenGenY Q V c0 κs measurable_const (fun _ => measurable_const)
      (fun _ => measurable_const) (fun k => measurable_setJY Q (κs k) pt (uOf Q k))
      (fun k => measurable_setZY Q κs pt k) n
  rw [lintegral_congr h1]
  rw [WP_U6c.lintegral_decSum (iStrip Q.toP1.G) fun kp => ?_]
  · congr 1
    funext kp yp
    refine lintegral_side_decoupleY Q hq0 hy false
      (fun s => ENNReal.ofReal (lenGenY Q V c0 κs pt s (decSideY Q κs pt kp yp) n))
      (fun s s' h => congrArg ENNReal.ofReal (lenGenY_congr_down Q V _ h)) fun ι _ => ?_
    refine Measurable.ennreal_ofReal ?_
    exact measurable_lenGenY Q V c0 κs measurable_const
      (fun k => measurable_setJY Q (κs k) pt (uOf Q k)) (fun k => measurable_setZY Q κs pt k)
      (fun _ => measurable_const) (fun _ => measurable_const) n
  · refine Measurable.ennreal_ofReal ?_
    exact measurable_lenGenY Q V c0 κs measurable_const
      (fun k => (measurable_realSideY_J Q κs pt k).comp measurable_fst)
      (fun k => (measurable_realSideY_z Q κs pt k).comp measurable_fst)
      (fun k => (measurable_decJY Q (κs k) kp (uOf Q k)).comp measurable_snd)
      (fun k => measurable_decZY Q κs kp measurable_const measurable_snd k) n

/-! ## Dependence on the configurations of the first steps -/

theorem exists_choose_congr {α : Sort*} {P P' : α → Prop} (hPP : P = P') (h : ∃ x, P x)
    (h' : ∃ x, P' x) : h.choose = h'.choose := by
  subst hPP
  rfl

/-- The windows of the steps `n < m` read only the configurations of these steps. -/
theorem winClY_congr {κs κs' : ℕ → Q.R.DConf} {m : ℕ} (h : ∀ k < m, κs k = κs' k) (up : Bool)
    (v : ℕ) : winClY Q κs up m v = winClY Q κs' up m v := by
  have hPP : (fun n => n < m ∧ ∃ δ e, Q.P.rowY (κs n) = some (δ, e) ∧ upY δ = up ∧
      uOf Q n ≤ v ∧ v ≤ uOf Q n + min e Q.P.E) =
      (fun n => n < m ∧ ∃ δ e, Q.P.rowY (κs' n) = some (δ, e) ∧ upY δ = up ∧
        uOf Q n ≤ v ∧ v ≤ uOf Q n + min e Q.P.E) := by
    funext n
    apply propext
    constructor
    · rintro ⟨hn, rest⟩
      rw [h n hn] at rest
      exact ⟨hn, rest⟩
    · rintro ⟨hn, rest⟩
      rw [← h n hn] at rest
      exact ⟨hn, rest⟩
  by_cases hown : OwnsY Q κs up m v
  · have hown' : OwnsY Q κs' up m v := Eq.mp (congrArg Exists hPP) hown
    unfold winClY
    rw [dif_pos hown, dif_pos hown']
    have key : ∀ a b : ℕ, a = b → a < m →
        Q.R.gLo (κs a) (Q.P.d - 1 - (v - uOf Q a)) (gLo_idx_lt Q _) =
          Q.R.gLo (κs' b) (Q.P.d - 1 - (v - uOf Q b)) (gLo_idx_lt Q _) := by
      rintro a b rfl ha
      rw [h a ha]
    exact key _ _ (exists_choose_congr hPP hown hown') hown.choose_spec.1
  · have hown' : ¬OwnsY Q κs' up m v := fun h' => hown (Eq.mpr (congrArg Exists hPP) h')
    unfold winClY
    rw [dif_neg hown, dif_neg hown']

/-- The cost of the step `n` with the sides read in the families reads only the configurations of
the steps `k ≤ n`. -/
theorem lenGenY_dec_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {n : ℕ}
    (h : ∀ k ≤ n, κs k = κs' k) (pt : ℕ → Pt) {K' : ℕ} (km : Fin K' → ℕ)
    (ym : (v : Fin K') → Fin (km v) → Pt) (kp : Fin K' → ℕ) (yp : (v : Fin K') → Fin (kp v) → Pt) :
    lenGenY Q V c0 κs pt (decSideY Q κs pt km ym) (decSideY Q κs pt kp yp) n =
      lenGenY Q V c0 κs' pt (decSideY Q κs' pt km ym) (decSideY Q κs' pt kp yp) n := by
  unfold lenGenY
  have hJ : ∀ k ≤ n, combJY Q κs (decSideY Q κs pt km ym) (decSideY Q κs pt kp yp) k =
      combJY Q κs' (decSideY Q κs' pt km ym) (decSideY Q κs' pt kp yp) k := by
    intro k hk
    change (if upAtY Q (κs k) then decJY Q (κs k) kp yp (uOf Q k)
        else decJY Q (κs k) km ym (uOf Q k)) =
      (if upAtY Q (κs' k) then decJY Q (κs' k) kp yp (uOf Q k)
        else decJY Q (κs' k) km ym (uOf Q k))
    rw [h k hk]
  have hz : combZY Q (upAtY Q (κs n)) (decSideY Q κs pt km ym) (decSideY Q κs pt kp yp) n =
      combZY Q (upAtY Q (κs' n)) (decSideY Q κs' pt km ym) (decSideY Q κs' pt kp yp) n := by
    unfold combZY decSideY
    dsimp only
    rw [h n le_rfl]
  rw [hz]
  exact lenStepY_congr Q V h hJ pt _

end Y1

end

end TSPConstant3
