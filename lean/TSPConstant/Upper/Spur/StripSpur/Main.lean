/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Bound

/-!
# The expected cost of the rule with spurs

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Steps 1 to 3 of the proof of Proposition 9.16
`ub:prop:spurstrip`). The expected cost of the first `m` steps of the rule with spurs on three
independent infinite strips is at most `m g + 2 ∑ |V|` under the certificate (9.3).

* `ae_iStrip_good`: almost every sample of an infinite strip has positive gaps and heights in
  `[0, h)`;
* `lintegral_side_decouple`: the decoupling of one neighbour (Lemma 9.12): a function of the side
  of a neighbour that only reads the vertices of one direction has the same mean under the
  infinite strip and under independent Poisson families in the windows of the pieces;
* `lintegral_lenR_le`: the bound of the expected cost (Steps 1 to 3).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt euclidDist)
open WP_U6a (iStrip iPoint)

noncomputable section

/-! ## Good samples -/

/-- Almost every sample of an infinite strip has positive gaps and heights in `[0, h)`. -/
theorem ae_iStrip_good (G : StripGrid) :
    ∀ᵐ r ∂(iStrip G), (∀ l, 0 < r.1 l) ∧ ∀ j, r.2 j ∈ Ico 0 G.h := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hg : ∀ᵐ x ∂G.gapLaw, x ∈ Ioi (0 : ℝ) := by
    refine ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr ?_)
    rw [WP_U4.gapLaw_Ioi G le_rfl, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hy : ∀ᵐ x ∂G.heightLaw, x ∈ Ico 0 G.h := ae_cond_mem measurableSet_Ico
  have hE : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => G.gapLaw), ∀ l, 0 < x l :=
    ae_all_iff.mpr fun l =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => G.gapLaw) l).quasiMeasurePreserving.ae hg
  have hY : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => G.heightLaw), ∀ j, x j ∈ Ico 0 G.h :=
    ae_all_iff.mpr fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => G.heightLaw) j).quasiMeasurePreserving.ae hy
  unfold iStrip
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE,
    Measure.quasiMeasurePreserving_snd.ae hY] with r h1 h2
  exact ⟨h1, h2⟩

/-- Under the law of the strip given the classes, almost surely every gap lies in its class and
every height in its class. -/
theorem ae_binMeasure_mem (G : StripGrid) {K : ℕ} (gc : Fin K → Fin G.Ng)
    (hc : Fin (K + 1) → Fin G.Ny) :
    ∀ᵐ p ∂(WP_U3.binMeasure G gc hc), (∀ l, p.1 l ∈ G.gapSet (gc l)) ∧
      ∀ k, p.2 k ∈ G.heightSet (hc k) := by
  have := WP_U1.isProbabilityMeasure_gapClassLaw G
  have := WP_U1.isProbabilityMeasure_heightClassLaw G
  have hE : ∀ᵐ x ∂(Measure.pi fun l => G.gapClassLaw (gc l)), ∀ l, x l ∈ G.gapSet (gc l) := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun l => G.gapClassLaw (gc l)) l).quasiMeasurePreserving.ae
      (ae_cond_mem (WP_U1.measurableSet_gapSet G (gc l)))
  have hY : ∀ᵐ y ∂(Measure.pi fun k => G.heightClassLaw (hc k)),
      ∀ k, y k ∈ G.heightSet (hc k) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun k => G.heightClassLaw (hc k)) k).quasiMeasurePreserving.ae
      (ae_cond_mem (WP_U3.measurableSet_heightSet G (hc k)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE,
    Measure.quasiMeasurePreserving_snd.ae hY] with p h1 h2
  exact ⟨h1, h2⟩

/-- Under the law of the families, almost surely every point lies in its window. -/
theorem ae_famMeasure_mem (G : StripGrid) {K : ℕ} (c : Fin K → ℝ) (k : Fin K → ℕ) :
    ∀ᵐ y ∂(famMeasure G c k), ∀ v l, (y v l).1 ∈ Ioc 0 (c v) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  refine ae_all_iff.mpr fun v => ae_all_iff.mpr fun l => ?_
  rw [ae_iff]
  have h0 : ∀ᵐ z ∂(winLaw G (c v)), z.1 ∈ Ioc 0 (c v) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_cond_mem measurableSet_Ioc)
  rw [ae_iff] at h0
  have h1 : (Measure.pi fun _ : Fin (k v) => winLaw G (c v)) {x | ¬(x l).1 ∈ Ioc 0 (c v)} = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin (k v) => winLaw G (c v)) h0
  exact Measure.pi_eval_preimage_null
    (fun v => Measure.pi fun _ : Fin (k v) => winLaw G (c v)) h1

variable (Q : SpurProblem) (V : Q.State → ℝ)

/-! ## Agreement of sides -/

theorem SideAgree.refl (s : Side) (u : ℕ) : SideAgree Q s s u := ⟨rfl, fun _ => rfl⟩

/-- The real side at a vertex only depends on the qualification of points for this vertex. -/
theorem realSide_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {pt pt' : ℕ → Pt}
    (r : Samp) {u : ℕ} (h : ∀ j z, qualAt Q gs ys pt u j z ↔ qualAt Q gs' ys' pt' u j z) :
    SideAgree Q (realSide Q gs ys pt r) (realSide Q gs' ys' pt' r) u := by
  have hJ : spurClass Q gs ys pt r u = spurClass Q gs' ys' pt' r u := by
    unfold spurClass
    exact natFindD_congr (fun j => and_congr Iff.rfl (exists_congr fun i => h j _)) _
  refine ⟨hJ, fun _ => ?_⟩
  change iPoint r (tgtIdx Q gs ys pt r u) = iPoint r (tgtIdx Q gs' ys' pt' r u)
  unfold tgtIdx
  rw [hJ]
  rw [natFindD_congr (fun i => h (spurClass Q gs' ys' pt' r u) (iPoint r i)) 0]

/-- The cost of a step with the real sides only depends on the classes and the points of the
first `K + 1` vertices, `K = w - 1 + m`, for the steps `n < m`. -/
theorem lenGen_real_congr {m : ℕ} {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny}
    {pt pt' : ℕ → Pt} (hg : ∀ l < Q.w - 1 + m, gs l = gs' l)
    (hy : ∀ l ≤ Q.w - 1 + m, ys l = ys' l) (hpt : ∀ j ≤ Q.w - 1 + m, pt j = pt' j)
    (rm rp : Samp) {n : ℕ} (hn : n < m) :
    lenGen Q V gs ys pt (realSide Q gs ys pt rm) (realSide Q gs ys pt rp) n =
      lenGen Q V gs' ys' pt' (realSide Q gs' ys' pt' rm) (realSide Q gs' ys' pt' rp) n := by
  have hw := Q.w_pos
  have hdw := Q.P.d_le
  have hq : ∀ m' ≤ n, ∀ j z, qualAt Q gs ys pt (Q.w + m' - Q.P.d) j z ↔
      qualAt Q gs' ys' pt' (Q.w + m' - Q.P.d) j z := fun m' hm' j z =>
    (qualAt_congr Q pt (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega)) j z).trans
      (qualAt_pt_congr Q gs' ys' (fun j hj => hpt j (by omega)) j z)
  refine lenGen_congr' Q V (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega))
    (fun j hj => hpt j (by omega)) fun m' hm' => ?_
  split_ifs
  · exact realSide_congr Q rp (hq m' hm')
  · exact realSide_congr Q rm (hq m' hm')

/-! ## Measurability of the cost of the first steps -/

/-- The cost of the first `m` steps for the sides `sm` (below) and `sp` (above). -/
def sumLen (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (sm sp : Side) (m : ℕ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (∑ n ∈ range m, lenGen Q V gs ys pt sm sp n)

/-- The cost of the first `m` steps is measurable in the sides and the points. -/
theorem measurable_sumLen {Ω : Type*} [MeasurableSpace Ω] (gs : ℕ → Fin Q.G.Ng)
    (ys : ℕ → Fin Q.G.Ny) {pt : Ω → ℕ → Pt} (hpt : Measurable pt) {sm sp : Ω → Side}
    (hmJ : ∀ u, Measurable fun ω => (sm ω).J u) (hmZ : ∀ u, Measurable fun ω => (sm ω).z u)
    (hpJ : ∀ u, Measurable fun ω => (sp ω).J u) (hpZ : ∀ u, Measurable fun ω => (sp ω).z u)
    (m : ℕ) :
    Measurable fun ω => sumLen Q V gs ys (pt ω) (sm ω) (sp ω) m := by
  unfold sumLen
  refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun n _ => ?_)
  have hJ : ∀ u, Measurable fun ω => combJ Q gs ys (sm ω) (sp ω) u := fun u => by
    unfold combJ
    split_ifs
    · exact hpJ u
    · exact hmJ u
  have hZ : Measurable fun ω => combZ Q.G (upAt Q gs ys (Q.w + n - Q.P.d)) (sm ω) (sp ω)
      (Q.w + n - Q.P.d) := by
    unfold combZ
    split_ifs
    · exact (hpZ _).fst.prodMk (measurable_const.add (hpZ _).snd)
    · exact (hmZ _).fst.prodMk ((hmZ _).snd.sub measurable_const)
  exact measurable_lenStep Q V gs ys hJ hpt hZ n

/-! ## The decoupling of one neighbour -/

/-- **The decoupling of one neighbour** (Lemma 9.12 for the windows of the pieces, Step 1 of the
proof of Proposition 9.16): let the strip have the points `pt` with gaps at least the lower ends
`q` of their classes, and let `Lf` be a function of a side that only reads the vertices of the
direction `up` (the designated vertices of the first `m` steps). Its mean over the infinite
neighbour strip, read through the real side, is its mean over independent Poisson families in
the windows `winCl` of the pieces, read through `decSide`. -/
theorem lintegral_side_decouple {m : ℕ} {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny}
    {pt : ℕ → Pt} (h0 : ∀ v ≤ Q.w - 1 + m, 0 ≤ (pt v).1)
    (hgap : ∀ v < Q.w - 1 + m, (pt v).1 + Q.G.q (gs v) ≤ (pt (v + 1)).1) (up : Bool)
    (Lf : Side → ℝ≥0∞)
    (hL : ∀ s s' : Side, (∀ n < m, upAt Q gs ys (Q.w + n - Q.P.d) = up →
      SideAgree Q s s' (Q.w + n - Q.P.d)) → Lf s = Lf s')
    (hLm : ∀ (ι : Type) [Fintype ι], Measurable fun P : ι → Pt =>
      Lf (setSide Q gs ys pt (range P))) :
    ∫⁻ r, Lf (realSide Q gs ys pt r) ∂(iStrip Q.G) =
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys up m v.val)
        (fun k y => Lf (decSide Q gs ys pt k y)) := by
  have hmono : ∀ v v', v ≤ v' → v' ≤ Q.w - 1 + m → (pt v).1 ≤ (pt v').1 := by
    intro v v' hvv'
    induction v', hvv' using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ v' hvv' ih =>
      intro hv'
      have h1 := ih (by omega)
      have h2 := hgap v' (by omega)
      have h3 := q_nonneg Q.G (gs v')
      linarith
  obtain ⟨a, ha_def⟩ : ∃ a : Fin (Q.w - 1 + m) → ℝ, a = fun v => (pt v.val).1 := ⟨_, rfl⟩
  obtain ⟨cl, hcl_def⟩ : ∃ cl : Fin (Q.w - 1 + m) → ℝ, cl = fun v => winCl Q gs ys up m v.val :=
    ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (pt (Q.w - 1 + m)).1 + 1 := ⟨_, rfl⟩
  have ha : ∀ v, 0 ≤ a v := fun v => by rw [ha_def]; exact h0 _ v.isLt.le
  have hcl : ∀ v, 0 ≤ cl v := fun v => by rw [hcl_def]; exact winCl_nonneg Q _ _ _ _ _
  have hnext : ∀ v : Fin (Q.w - 1 + m), a v + cl v ≤ (pt (v.val + 1)).1 := fun v => by
    rw [ha_def, hcl_def]
    have h1 := winCl_le Q gs ys up m v.val
    have h2 := hgap v.val v.isLt
    dsimp only
    linarith
  have hdis : ∀ v v' : Fin (Q.w - 1 + m), v < v' → a v + cl v ≤ a v' := fun v v' hvv' => by
    have h1 := hnext v
    have h2 := hmono (v.val + 1) v'.val hvv' v'.isLt.le
    rw [ha_def] at h1 ⊢
    dsimp only at h1 ⊢
    linarith
  have haT : ∀ v, a v + cl v ≤ T := fun v => by
    have h1 := hnext v
    have h2 := hmono (v.val + 1) (Q.w - 1 + m) v.isLt le_rfl
    rw [hT_def]
    linarith
  have hT : 0 < T := by
    have := h0 (Q.w - 1 + m) le_rfl
    rw [hT_def]
    linarith
  -- the windows contain the qualifying points of the vertices of the direction `up`
  have hW : ∀ n < m, upAt Q gs ys (Q.w + n - Q.P.d) = up → ∀ j z,
      qualAt Q gs ys pt (Q.w + n - Q.P.d) j z → z ∈ absW a cl := by
    intro n hn hup j z hz
    have h := qual_mem_absW Q gs ys pt m hn hz
    rw [hup] at h
    rw [ha_def, hcl_def]
    exact h
  have hΨW : ∀ A, Lf (setSide Q gs ys pt A) = Lf (setSide Q gs ys pt (A ∩ absW a cl)) :=
    fun A => hL _ _ fun n hn hup => (setSide_inter Q (hW n hn hup)).symm
  have hΦ : ∀ k, ∀ᵐ r ∂(iStrip Q.G), r ∈ WP_U6a.iWinEvent T k →
      Lf (realSide Q gs ys pt r) =
        Lf (setSide Q gs ys pt (range fun i : Fin k => iPoint r (i.val + 1))) := by
    intro k
    filter_upwards [ae_iStrip_good Q.G] with r hr hk
    refine hL _ _ fun n hn hup => ?_
    have hrange := range_inter_of_win hr.1 hk (absW_subset ha haT)
    have h1 := realSide_agree Q (gs := gs) (ys := ys) (pt := pt) hr.1 (Q.w + n - Q.P.d)
    have h2 := SideAgree.symm Q (setSide_inter Q (A := range (iPoint r)) (hW n hn hup))
    have h3 := setSide_inter Q (A := range fun i : Fin k => iPoint r (i.val + 1)) (hW n hn hup)
    rw [hrange] at h2
    exact SideAgree.trans Q h1 (SideAgree.trans Q h2 h3)
  rw [lintegral_iStrip_decouple Q.G hT a cl ha hcl hdis haT
    (fun A => Lf (setSide Q gs ys pt A)) hΨW hLm (fun r => Lf (realSide Q gs ys pt r)) hΦ]
  rw [hcl_def]
  refine decSum_congr_ae fun k => ?_
  filter_upwards [ae_famMeasure_mem Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys up m v.val) k]
    with y hy
  refine hL _ _ fun n hn hup => ?_
  rw [ha_def]
  exact decSide_agree Q hgap hy hn hup

/-! ## Both neighbours -/

theorem sumLen_congr_up {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt}
    (sm : Side) {sp sp' : Side} {m : ℕ}
    (h : ∀ n < m, upAt Q gs ys (Q.w + n - Q.P.d) = true → SideAgree Q sp sp' (Q.w + n - Q.P.d)) :
    sumLen Q V gs ys pt sm sp m = sumLen Q V gs ys pt sm sp' m := by
  unfold sumLen
  congr 1
  refine Finset.sum_congr rfl fun n hn => lenGen_congr Q V pt fun m' hm' => ?_
  rw [Finset.mem_range] at hn
  split_ifs with hup
  · exact h m' (by omega) hup
  · exact SideAgree.refl Q _ _

theorem sumLen_congr_down {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt}
    {sm sm' : Side} (sp : Side) {m : ℕ}
    (h : ∀ n < m, upAt Q gs ys (Q.w + n - Q.P.d) = false →
      SideAgree Q sm sm' (Q.w + n - Q.P.d)) :
    sumLen Q V gs ys pt sm sp m = sumLen Q V gs ys pt sm' sp m := by
  unfold sumLen
  congr 1
  refine Finset.sum_congr rfl fun n hn => lenGen_congr Q V pt fun m' hm' => ?_
  rw [Finset.mem_range] at hn
  split_ifs with hup
  · exact SideAgree.refl Q _ _
  · exact h m' (by omega) (by simpa using hup)

/-- **The decoupling of both neighbours** (Lemma 9.12, Step 1 of the proof of Proposition 9.16):
for a strip with the points `pt` whose gaps are at least the lower ends of their classes, the
mean of the cost of the first `m` steps over the two independent infinite neighbours is its mean
over independent Poisson families in the windows of the pieces of both directions. -/
theorem lintegral_two_sides {m : ℕ} {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny}
    {pt : ℕ → Pt} (h0 : ∀ v ≤ Q.w - 1 + m, 0 ≤ (pt v).1)
    (hgap : ∀ v < Q.w - 1 + m, (pt v).1 + Q.G.q (gs v) ≤ (pt (v + 1)).1) :
    ∫⁻ rm, ∫⁻ rp, sumLen Q V gs ys pt (realSide Q gs ys pt rm) (realSide Q gs ys pt rp) m
        ∂(iStrip Q.G) ∂(iStrip Q.G) =
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys true m v.val) (fun kp yp =>
        decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          sumLen Q V gs ys pt (decSide Q gs ys pt km ym) (decSide Q gs ys pt kp yp) m)) := by
  have h1 : ∀ rm : Samp, ∫⁻ rp, sumLen Q V gs ys pt (realSide Q gs ys pt rm)
      (realSide Q gs ys pt rp) m ∂(iStrip Q.G) =
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys true m v.val) (fun kp yp =>
        sumLen Q V gs ys pt (realSide Q gs ys pt rm) (decSide Q gs ys pt kp yp) m) := by
    intro rm
    refine lintegral_side_decouple Q h0 hgap true
      (fun s => sumLen Q V gs ys pt (realSide Q gs ys pt rm) s m)
      (fun s s' h => sumLen_congr_up Q V _ h) fun ι _ => ?_
    exact measurable_sumLen Q V gs ys measurable_const (fun _ => measurable_const)
      (fun _ => measurable_const) (fun u => measurable_setJ Q gs ys pt u)
      (fun u => measurable_setZ Q gs ys pt u) m
  rw [lintegral_congr h1]
  rw [lintegral_decSum (iStrip Q.G) fun kp => ?_]
  · congr 1
    funext kp yp
    refine lintegral_side_decouple Q h0 hgap false
      (fun s => sumLen Q V gs ys pt s (decSide Q gs ys pt kp yp) m)
      (fun s s' h => sumLen_congr_down Q V _ h) fun ι _ => ?_
    exact measurable_sumLen Q V gs ys measurable_const (fun u => measurable_setJ Q gs ys pt u)
      (fun u => measurable_setZ Q gs ys pt u) (fun _ => measurable_const)
      (fun _ => measurable_const) m
  · exact measurable_sumLen Q V gs ys measurable_const
      (fun u => (measurable_realJ_r Q gs ys pt u).comp measurable_fst)
      (fun u => (measurable_realZ Q gs ys pt u).comp measurable_fst)
      (fun u => (measurable_decJ Q gs ys kp u).comp measurable_snd)
      (fun u => measurable_decZ Q gs ys kp measurable_const measurable_snd u) m

/-! ## Given the classes -/

/-- The cost of the first `m` steps is a function of the classes of the gaps and the spur
classes; it is nonnegative. -/
theorem costSum_nonneg (hcost : IsEdgeBound Q.G Q.cost) (gs : ℕ → Fin Q.G.Ng)
    (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (m : ℕ) : 0 ≤ costSum Q V gs ys Js m :=
  Finset.sum_nonneg fun n _ => spurCost_run_nonneg Q V hcost _ _ _ n

/-- A finite strip with gaps in their classes: the first coordinates of its vertices are
nonnegative and the gaps are at least the lower ends of their classes. -/
theorem stripPoint_gaps {K : ℕ} {gc : Fin K → Fin Q.G.Ng} {p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)}
    (hp : ∀ l, p.1 l ∈ Q.G.gapSet (gc l)) :
    (∀ v, 0 ≤ (WP_U3.stripPoint p v).1) ∧ ∀ v < K, (WP_U3.stripPoint p v).1 +
      Q.G.q (WP_U3.ext Q.G.Ng_pos gc v) ≤ (WP_U3.stripPoint p (v + 1)).1 := by
  have hq : ∀ l, Q.G.q (gc l) ≤ p.1 l := fun l => WP_U1.gapSet_subset_Ici Q.G _ (hp l)
  have hpos : ∀ l, 0 ≤ p.1 l := fun l => (q_nonneg Q.G _).trans (hq l)
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · change 0 ≤ ∑ l ∈ range v, WP_U3.extR p.1 l
    refine Finset.sum_nonneg fun l _ => ?_
    unfold WP_U3.extR
    split_ifs
    · exact hpos _
    · exact le_rfl
  · rw [stripPoint_fst_add p (show v + 1 ≤ K by omega), WP_U3.ext_of_lt _ _ hv]
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
    linarith [hq ⟨v, hv⟩]

/-- **The expected cost given the classes** (Steps 1 and 2 of the proof of Proposition 9.16):
under the law of the strip given the classes `(gc, hc)`, the mean over both neighbours of the
cost of the first `m` steps is at most the mean over the words of spur classes, with the weights
`rowWAt` (Lemma 9.13(a)), of the cost bounds of the rule with spurs. -/
theorem lintegral_bin_le (hcost : IsEdgeBound Q.G Q.cost) {m : ℕ}
    (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny)
    (F : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ) → ℝ≥0∞)
    (hF : ∀ᵐ p ∂(WP_U3.binMeasure Q.G gc hc), F p = ∫⁻ rm, ∫⁻ rp,
      sumLen Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
        (realSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) rm)
        (realSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) rp)
        m ∂(iStrip Q.G) ∂(iStrip Q.G)) :
    ∫⁻ p, F p ∂(WP_U3.binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
        (∏ n : Fin m, rowWAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) n.val
          (Jv n).val) *
        costSum Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (vJ Q m Jv) m) := by
  obtain ⟨gs, hgs⟩ : ∃ f, f = WP_U3.ext Q.G.Ng_pos gc := ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ : ∃ f, f = WP_U3.ext Q.G.Ny_pos hc := ⟨_, rfl⟩
  have hspt := measurable_stripPoint (Q.w - 1 + m)
  have hae : ∀ᵐ p ∂(WP_U3.binMeasure Q.G gc hc), F p =
      decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys true m v.val) (fun kp yp =>
        decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          sumLen Q V gs ys (WP_U3.stripPoint p) (decSide Q gs ys (WP_U3.stripPoint p) km ym)
            (decSide Q gs ys (WP_U3.stripPoint p) kp yp) m)) := by
    filter_upwards [hF, ae_binMeasure_mem Q.G gc hc] with p hp hmem
    obtain ⟨h0, hgap⟩ := stripPoint_gaps Q hmem.1
    rw [hp, ← hgs, ← hys]
    exact lintegral_two_sides Q V (fun v _ => h0 v) (fun v hv => hgs ▸ hgap v hv)
  have := WP_U1.isProbabilityMeasure_gapClassLaw Q.G
  have := WP_U1.isProbabilityMeasure_heightClassLaw Q.G
  have : IsProbabilityMeasure (WP_U3.binMeasure Q.G gc hc) := by
    unfold WP_U3.binMeasure
    infer_instance
  have hm1 : ∀ kp : Fin (Q.w - 1 + m) → ℕ, Measurable (Function.uncurry fun
      (p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ))
      (yp : (v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt) =>
        decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          sumLen Q V gs ys (WP_U3.stripPoint p) (decSide Q gs ys (WP_U3.stripPoint p) km ym)
            (decSide Q gs ys (WP_U3.stripPoint p) kp yp) m)) := by
    intro kp
    refine measurable_decSum (F := fun (x : ((Fin (Q.w - 1 + m) → ℝ) ×
      (Fin (Q.w - 1 + m + 1) → ℝ)) × ((v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt)) km ym =>
        sumLen Q V gs ys (WP_U3.stripPoint x.1) (decSide Q gs ys (WP_U3.stripPoint x.1) km ym)
          (decSide Q gs ys (WP_U3.stripPoint x.1) kp x.2) m) fun km => ?_
    have hpt : Measurable fun x : (((Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ)) ×
        ((v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt)) ×
        ((v : Fin (Q.w - 1 + m)) → Fin (km v) → Pt) => WP_U3.stripPoint x.1.1 :=
      hspt.comp (measurable_fst.comp measurable_fst)
    exact measurable_sumLen Q V gs ys hpt
      (sm := fun x => decSide Q gs ys (WP_U3.stripPoint x.1.1) km x.2)
      (sp := fun x => decSide Q gs ys (WP_U3.stripPoint x.1.1) kp x.1.2)
      (fun u => (measurable_decJ Q gs ys km u).comp measurable_snd)
      (fun u => measurable_decZ Q gs ys km hpt measurable_snd u)
      (fun u => (measurable_decJ Q gs ys kp u).comp (measurable_snd.comp measurable_fst))
      (fun u => measurable_decZ Q gs ys kp hpt (measurable_snd.comp measurable_fst) u) m
  rw [lintegral_congr_ae hae, lintegral_decSum _ hm1]
  have hinner : ∀ (kp : Fin (Q.w - 1 + m) → ℕ) (yp : (v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt),
      ∫⁻ p, decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          sumLen Q V gs ys (WP_U3.stripPoint p) (decSide Q gs ys (WP_U3.stripPoint p) km ym)
            (decSide Q gs ys (WP_U3.stripPoint p) kp yp) m) ∂(WP_U3.binMeasure Q.G gc hc) =
        decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          ∫⁻ p, sumLen Q V gs ys (WP_U3.stripPoint p) (decSide Q gs ys (WP_U3.stripPoint p) km ym)
            (decSide Q gs ys (WP_U3.stripPoint p) kp yp) m ∂(WP_U3.binMeasure Q.G gc hc)) := by
    intro kp yp
    refine lintegral_decSum _ fun km => ?_
    have hpt : Measurable fun x : ((Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ)) ×
        ((v : Fin (Q.w - 1 + m)) → Fin (km v) → Pt) => WP_U3.stripPoint x.1 :=
      hspt.comp measurable_fst
    exact measurable_sumLen Q V gs ys hpt
      (sm := fun x => decSide Q gs ys (WP_U3.stripPoint x.1) km x.2)
      (sp := fun x => decSide Q gs ys (WP_U3.stripPoint x.1) kp yp)
      (fun u => (measurable_decJ Q gs ys km u).comp measurable_snd)
      (fun u => measurable_decZ Q gs ys km hpt measurable_snd u)
      (fun _ => measurable_const)
      (fun u => measurable_decZ Q gs ys kp hpt measurable_const u) m
  simp_rw [hinner]
  have hF2 : ∀ js js' : ℕ → ℕ, (∀ n < m, js (Q.w + n - Q.P.d) = js' (Q.w + n - Q.P.d)) →
      ENNReal.ofReal (costSum Q V gs ys js m) = ENNReal.ofReal (costSum Q V gs ys js' m) :=
    fun js js' h => congrArg ENNReal.ofReal (costSum_congr Q V (fun _ _ => rfl) (fun _ _ => rfl) h)
  calc _ ≤ decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys true m v.val) (fun kp yp =>
        decSum Q.G (fun v : Fin (Q.w - 1 + m) => winCl Q gs ys false m v.val) (fun km ym =>
          ENNReal.ofReal (costSum Q V gs ys (jsDec Q gs ys km ym kp yp) m))) := by
        refine decSum_mono fun kp yp => decSum_mono fun km ym => ?_
        rw [hgs, hys]
        exact lintegral_lenGen_dec_le Q V hcost gc hc km ym kp yp
    _ = ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (∏ n, ENNReal.ofReal (rowWAt Q gs ys n.val (Jv n).val)) *
          ENNReal.ofReal (costSum Q V gs ys (vJ Q m Jv) m) :=
        decSum_two_law Q gs ys m (fun js => ENNReal.ofReal (costSum Q V gs ys js m))
          (fun _ => ENNReal.ofReal_ne_top) hF2
    _ = _ := by
        rw [← hgs, ← hys, ENNReal.ofReal_sum_of_nonneg fun Jv _ => mul_nonneg
          (prod_rowWAt_nonneg Q gs ys Jv) (costSum_nonneg Q V hcost _ _ _ _)]
        refine Finset.sum_congr rfl fun Jv _ => ?_
        rw [ENNReal.ofReal_mul (prod_rowWAt_nonneg Q gs ys Jv),
          ENNReal.ofReal_prod_of_nonneg fun n _ => rowWAt_nonneg Q gs ys _ _]

/-! ## The expected cost on three strips -/

/-- A finite strip as a sample of an infinite strip (continued by `0`). -/
def ofTrunc {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : Samp :=
  (WP_U3.extR p.1, WP_U3.extR p.2)

theorem measurable_ofTrunc (K : ℕ) : Measurable (ofTrunc (K := K)) := by
  unfold ofTrunc
  refine Measurable.prodMk (measurable_pi_iff.mpr fun l => ?_) (measurable_pi_iff.mpr fun l => ?_)
  · exact (WP_U3.continuous_extR continuous_fst l).measurable
  · exact (WP_U3.continuous_extR continuous_snd l).measurable

/-- The cost of a step `n < m` on a strip only depends on its first `w - 1 + m` gaps and
`w + m` heights. -/
theorem lenR_trunc (q rm rp : Samp) {m n : ℕ} (hn : n < m) :
    lenR Q V q rm rp n = lenR Q V (ofTrunc (WP_U6a.truncStrip (Q.w - 1 + m) q)) rm rp n := by
  rw [lenR_eq_lenGen, lenR_eq_lenGen]
  refine lenGen_real_congr Q V (m := m) (fun l hl => ?_) (fun l hl => ?_) (fun j hj => ?_) rm rp hn
  · unfold classG ofTrunc WP_U6a.truncStrip
    dsimp only
    rw [WP_U3.extR_of_lt _ hl]
  · unfold classH ofTrunc WP_U6a.truncStrip
    dsimp only
    rw [WP_U3.extR_of_lt _ (by omega)]
  · unfold iPoint ofTrunc WP_U6a.truncStrip
    refine Prod.ext ?_ ?_
    · change ∑ l ∈ range j, q.1 l =
        ∑ l ∈ range j, WP_U3.extR (fun i : Fin (Q.w - 1 + m) => q.1 i.val) l
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [WP_U3.extR_of_lt _ (by omega)]
    · change q.2 j = WP_U3.extR (fun i : Fin (Q.w - 1 + m + 1) => q.2 i.val) j
      rw [WP_U3.extR_of_lt _ (by omega)]

/-- On a finite strip with gaps and heights in the classes `(gc, hc)`, the cost of a step `n < m`
is the cost with the classes `(gc, hc)` and the vertices `stripPoint p`. -/
theorem lenR_ofTrunc {m : ℕ} {gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng}
    {hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny}
    {p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ)}
    (hg : ∀ l, p.1 l ∈ Q.G.gapSet (gc l)) (hy : ∀ k, p.2 k ∈ Q.G.heightSet (hc k))
    (rm rp : Samp) {n : ℕ} (hn : n < m) :
    lenR Q V (ofTrunc p) rm rp n =
      lenGen Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
        (realSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) rm)
        (realSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) rp)
        n := by
  rw [lenR_eq_lenGen]
  refine lenGen_real_congr Q V (m := m) (fun l hl => ?_) (fun l hl => ?_) (fun j _ => rfl) rm rp hn
  · unfold classG ofTrunc
    dsimp only
    rw [WP_U3.extR_of_lt _ hl, WP_U3.ext_of_lt _ _ hl]
    exact WP_U3.classOf_eq (WP_U1.gapSet_disjoint Q.G) (hg _)
  · unfold classH ofTrunc
    dsimp only
    rw [WP_U3.extR_of_lt _ (by omega), WP_U3.ext_of_lt _ _ (by omega)]
    exact WP_U3.classOf_eq (WP_U1.heightSet_disjoint Q.G) (hy _)

/-- **The expected cost of the first `m` steps** (Steps 1 to 3 of the proof of Proposition
9.16, the field `lintegral_len_le` of `WP_U6s.StripSpurBound`): on three independent infinite
strips, under the certificate (9.3), the expected cost of the first `m` steps of the rule with
spurs is at most `m g + 2 ∑ |V|`. -/
theorem lintegral_lenR_le (hcost : IsEdgeBound Q.G Q.cost) {g : ℝ}
    (hcert : ∀ s, Q.certOp V s ≤ V s + g) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ range m, lenR Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.G).prod ((iStrip Q.G).prod (iStrip Q.G))) ≤
      ENNReal.ofReal (m * g + 2 * ∑ s, |V s|) := by
  obtain ⟨f, hf_def⟩ : ∃ f : Samp × Samp × Samp → ℝ≥0∞,
      f = fun ω => ENNReal.ofReal (∑ n ∈ range m, lenR Q V ω.1 ω.2.1 ω.2.2 n) := ⟨_, rfl⟩
  have hf : Measurable f := by
    rw [hf_def]
    exact (Finset.measurable_sum _ fun n _ => measurable_lenR Q V n).ennreal_ofReal
  rw [← hf_def, lintegral_prod f hf.aemeasurable]
  obtain ⟨H, hH_def⟩ : ∃ H : Samp → ℝ≥0∞,
      H = fun q => ∫⁻ z, f (q, z) ∂((iStrip Q.G).prod (iStrip Q.G)) := ⟨_, rfl⟩
  have hH : Measurable H := by
    rw [hH_def]
    exact hf.lintegral_prod_right'
  have hHz : ∀ q, H q = ∫⁻ rm, ∫⁻ rp, f (q, (rm, rp)) ∂(iStrip Q.G) ∂(iStrip Q.G) := fun q => by
    rw [hH_def]
    exact lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
  have hHtr : ∀ q, H q = H (ofTrunc (WP_U6a.truncStrip (Q.w - 1 + m) q)) := fun q => by
    rw [hHz, hHz]
    refine lintegral_congr fun rm => lintegral_congr fun rp => ?_
    rw [hf_def]
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun n hn => lenR_trunc Q V q rm rp (Finset.mem_range.mp hn)
  have hbin : ∀ (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny),
      ∫⁻ p, H (ofTrunc p) ∂(WP_U3.binMeasure Q.G gc hc) ≤
        ENNReal.ofReal (∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
          (∏ n : Fin m, rowWAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) n.val
            (Jv n).val) *
          costSum Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (vJ Q m Jv) m) := by
    intro gc hc
    refine lintegral_bin_le Q V hcost gc hc _ ?_
    filter_upwards [ae_binMeasure_mem Q.G gc hc] with p hp
    rw [hHz]
    refine lintegral_congr fun rm => lintegral_congr fun rp => ?_
    rw [hf_def]
    unfold sumLen
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun n hn =>
      lenR_ofTrunc Q V hp.1 hp.2 rm rp (Finset.mem_range.mp hn)
  have hW : ∀ (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny),
      0 ≤ (∏ l, Q.G.pGap (gc l)) * ∏ k, Q.G.pHeight (hc k) := fun gc hc =>
    mul_nonneg (Finset.prod_nonneg fun l _ => WP_U3.pGap_nonneg _ _)
      (Finset.prod_nonneg fun k _ => WP_U3.pHeight_nonneg _ _)
  have hY : ∀ (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny),
      0 ≤ ∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
          (∏ n : Fin m, rowWAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) n.val
            (Jv n).val) *
          costSum Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (vJ Q m Jv) m :=
    fun gc hc => Finset.sum_nonneg fun Jv _ =>
      mul_nonneg (prod_rowWAt_nonneg Q _ _ Jv) (costSum_nonneg Q V hcost _ _ _ _)
  calc ∫⁻ x, ∫⁻ y, f (x, y) ∂((iStrip Q.G).prod (iStrip Q.G)) ∂(iStrip Q.G)
      = ∫⁻ q, H q ∂(iStrip Q.G) := by rw [hH_def]
    _ = ∫⁻ q, H (ofTrunc (WP_U6a.truncStrip (Q.w - 1 + m) q)) ∂(iStrip Q.G) :=
        lintegral_congr hHtr
    _ = ∫⁻ p, H (ofTrunc p) ∂(WP_U3.stripMeasure Q.G (Q.w - 1 + m)) :=
        (WP_U6a.measurePreserving_truncStrip Q.G (Q.w - 1 + m)).lintegral_comp
          (hH.comp (measurable_ofTrunc _))
    _ = ∑ gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng, ∑ hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny,
          ENNReal.ofReal ((∏ l, Q.G.pGap (gc l)) * ∏ k, Q.G.pHeight (hc k)) *
            ∫⁻ p, H (ofTrunc p) ∂(WP_U3.binMeasure Q.G gc hc) :=
        WP_U3.lintegral_stripMeasure _ _ _
    _ ≤ ∑ gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng, ∑ hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny,
          ENNReal.ofReal ((∏ l, Q.G.pGap (gc l)) * ∏ k, Q.G.pHeight (hc k)) *
            ENNReal.ofReal (∑ Jv : Fin m → Fin (Q.P.Nθ + 2),
              (∏ n : Fin m, rowWAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) n.val
                (Jv n).val) *
              costSum Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (vJ Q m Jv) m) := by
        gcongr with gc _ hc _
        exact hbin gc hc
    _ = ENNReal.ofReal (chainW Q m (fun gs ys Js => costSum Q V gs ys Js m)) := by
        unfold chainW WP_U3.wordMean
        beta_reduce
        simp only [← vJ_eq]
        rw [ENNReal.ofReal_sum_of_nonneg fun gc _ => Finset.sum_nonneg fun hc _ =>
          mul_nonneg (hW gc hc) (hY gc hc)]
        refine Finset.sum_congr rfl fun gc _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun hc _ => mul_nonneg (hW gc hc) (hY gc hc)]
        refine Finset.sum_congr rfl fun hc _ => ?_
        rw [ENNReal.ofReal_mul (hW gc hc)]
    _ ≤ ENNReal.ofReal (m * g + 2 * ∑ s, |V s|) :=
        ENNReal.ofReal_le_ofReal (chainW_cost_le Q V hcert m)

end

end TSPConstant.WP_U6c
