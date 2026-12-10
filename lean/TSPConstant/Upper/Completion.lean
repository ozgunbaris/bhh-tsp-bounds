/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.LateRule

/-!
# Completion of a path

Lemma 9.8 (`ub:lem:complete`, paper:3361-3374) with the cost of its edges (Step 5 of the proof of
Proposition 9.16, paper:3760-3770), owned by WP-U2 (BLUEPRINT.md Section 4.3).

* `exists_completion`: if the window labels describe a path forest (`LabMatches`), one edge per
  component besides the main path, each between two window vertices, turns the forest into one
  path through all its vertices with end vertex `0`; the other end is a window vertex.
* `LabMatches.others_length_le`: there are at most `w - 1` such components, so at most `w - 1`
  completion edges.
* `exists_completion_le`: the completed path is at most the forest's length plus `(w - 1) B` when
  every distance between two window vertices is at most `B`.
* `FrontierAutomaton.Sound.exists_path`: a walk of a sound automaton from its start, completed,
  is one path through all points of the strip from `0` to one of the last `w` points (Step 4 of
  the proof of Proposition 9.16 without spurs).
* `euclidDist_le_of_strip`, `euclidDist_window_le`: in a strip of height `h`, two window vertices
  at time `t` are at most `X_t - X_{t+1-w} + h` apart.
* `integral_completionBound_le`: with independent exponential gaps of rate `h` (the law
  `StripGrid.gapLaw`), the bound `(w - 1)(sum of at most w - 1 gaps + h)` has expectation at most
  `(w - 1)(w/h + h)`, the term of Proposition 9.16(iii).
* `WP_U2.integral_id_expMeasure`, `WP_U2.integrable_id_expMeasure`: the exponential law of rate
  `r` has the finite mean `1/r`.
-/

namespace TSPConstant

open MeasureTheory Set

namespace WP_U2

/-- The density of the exponential law with rate `r` against Lebesgue measure. -/
lemma gammaPDFReal_one {r x : ℝ} :
    ProbabilityTheory.gammaPDFReal 1 r x =
      (Ici (0 : ℝ)).indicator (fun x => r * Real.exp (-(r * x))) x := by
  unfold ProbabilityTheory.gammaPDFReal
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, indicator_of_mem (mem_Ici.mpr hx)]
    simp
  · rw [ite_eq_right hx, indicator_of_notMem (by simpa using hx)]

lemma integrableOn_mul_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(r * x))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := r) (by norm_num)
    (by norm_num) hr
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

/-- The mean of the exponential law with rate `r` is `1 / r`. -/
lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(ProbabilityTheory.expMeasure r) = 1 / r := by
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 r) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 r).ennreal_ofReal
  change ∫ x, x ∂(volume.withDensity (ProbabilityTheory.gammaPDF 1 r)) = 1 / r
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x : ℝ => (ProbabilityTheory.gammaPDF 1 r x).toReal • x) =
      (Ici (0 : ℝ)).indicator (fun x => r * (x * Real.exp (-(r * x)))) := by
    funext x
    unfold ProbabilityTheory.gammaPDF
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg one_pos hr x), smul_eq_mul,
      gammaPDFReal_one]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx)]; ring
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx),
        zero_mul]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have h2 : (fun t : ℝ => t ^ ((2 : ℝ) - 1) * Real.exp (-(r * t))) =
      fun t => t * Real.exp (-(r * t)) := by
    funext t; norm_num
  rw [h2, Real.Gamma_two, Real.rpow_two] at this
  rw [this]
  have hr' : r ≠ 0 := hr.ne'
  field_simp

/-- The exponential law has a finite mean. -/
lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (ProbabilityTheory.expMeasure r) := by
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 r) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 r).ennreal_ofReal
  change Integrable (fun x : ℝ => x) (volume.withDensity (ProbabilityTheory.gammaPDF 1 r))
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun x : ℝ => (ProbabilityTheory.gammaPDF 1 r x).toReal • x) =
      (Ici (0 : ℝ)).indicator (fun x => r * (x * Real.exp (-(r * x)))) := by
    funext x
    unfold ProbabilityTheory.gammaPDF
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg one_pos hr x), smul_eq_mul,
      gammaPDFReal_one]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx)]; ring
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx),
        zero_mul]
  rw [hfun, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_mul_exp hr).const_mul r

end WP_U2

section Completion

variable {w : ℕ} {α : Type*} (dist : α → α → ℝ) (hsym : ∀ x y, dist x y = dist y x) (p : ℕ → α)

include hsym in
/-- **Lemma 9.8** (`ub:lem:complete`) for a forest with `N` other components: `N` edges between
label indices, each from the main end to an end of another component, turn the forest into one
path through all its vertices that starts at vertex `0` and ends at a vertex of the window. -/
theorem exists_completion_aux {t : ℕ} {L : List ℕ} (N : ℕ) :
    ∀ {lab : Fin w → Lab w} {F : PathForest L}, LabMatches lab t F → F.others.length = N →
      ∃ (es : List (Fin w × Fin w)) (path : List ℕ) (hne : path ≠ []),
        es.length = N ∧ path.Perm L ∧ path.head hne = 0 ∧
        (∃ i : Fin w, path.getLast hne = t - i.val) ∧
        BHHBounds.Upper.pathLen dist path p =
          F.len dist p + (es.map fun e => dist (p (t - e.1.val)) (p (t - e.2.val))).sum := by
  induction N with
  | zero =>
    intro lab F hm hN
    have hnil : F.others = [] := List.eq_nil_of_length_eq_zero hN
    obtain ⟨im, _, hime⟩ := hm.main_end
    refine ⟨[], F.main, F.main_ne, rfl, ?_, F.main_head, ⟨im, hime.symm⟩, ?_⟩
    · have := F.cover
      rwa [hnil, List.flatten_nil, List.append_nil] at this
    · simp [PathForest.len, hnil]
  | succ N ih =>
    intro lab F hm hN
    obtain ⟨l, hl⟩ : ∃ l, l ∈ F.others :=
      List.exists_mem_of_ne_nil _ (by intro h; rw [h] at hN; simp at hN)
    obtain ⟨hlne, u, v, huv, he⟩ := hm.others_ends l hl
    obtain ⟨im, him, hime⟩ := hm.main_end
    have hne : im ≠ u := by
      rintro rfl
      exact F.main_others_disjoint hl (hime ▸ F.mainEnd_mem) he.left_mem
    obtain ⟨lab', hj⟩ : ∃ lab', labJoin lab im u = some lab' := by
      unfold labJoin
      rw [ite_eq_right hne, him]
      rcases huv with ⟨_, hu⟩ | ⟨_, hu, _⟩ <;> rw [hu] <;> exact ⟨_, rfl⟩
    obtain ⟨F', hm', hlen', hcost'⟩ := LabMatches.labJoin_sound dist hsym p hm hj
    obtain ⟨es, path, hpne, hes, hperm, hhead, hlast, hplen⟩ := ih hm' (by omega)
    refine ⟨(im, u) :: es, path, hpne, by simp [hes], hperm, hhead, hlast, ?_⟩
    rw [hplen, hcost', List.map_cons, List.sum_cons]
    ring

include hsym in
/-- **Lemma 9.8** (`ub:lem:complete`): if the window labels describe a path forest on `L` at time
`t`, there are as many edges between window vertices as there are components besides the main
path, which turn the forest into one path through all vertices of `L` with end vertex `0`; its
other end is a window vertex. The path is the forest's length plus the lengths of these edges. -/
theorem exists_completion {t : ℕ} {L : List ℕ} {lab : Fin w → Lab w} {F : PathForest L}
    (hm : LabMatches lab t F) :
    ∃ (es : List (Fin w × Fin w)) (path : List ℕ) (hne : path ≠ []),
      es.length = F.others.length ∧ path.Perm L ∧ path.head hne = 0 ∧
      (∃ i : Fin w, path.getLast hne = t - i.val) ∧
      BHHBounds.Upper.pathLen dist path p =
        F.len dist p + (es.map fun e => dist (p (t - e.1.val)) (p (t - e.2.val))).sum :=
  exists_completion_aux dist hsym p _ hm rfl

/-- A configuration has at most `w - 1` components besides the main path (proof of Lemma 9.8):
every other component has an end in the window, different components have different ends, and
the main end is a further window vertex. -/
theorem LabMatches.others_length_le {t : ℕ} {L : List ℕ} {lab : Fin w → Lab w}
    {F : PathForest L} (hm : LabMatches lab t F) : F.others.length ≤ w - 1 := by
  classical
  obtain ⟨im, _, hime⟩ := hm.main_end
  -- the first vertex of every other component, as a label index
  have hidx : ∀ l ∈ F.others, ∃ u : Fin w, u ≠ im ∧ t - u.val = l.headD 0 := by
    intro l hl
    obtain ⟨hlne, u, v, _, he⟩ := hm.others_ends l hl
    have hh : l.headD 0 = l.head hlne := by
      cases l with
      | nil => exact absurd rfl hlne
      | cons a l => rfl
    have hfar : ∀ x : Fin w, t - x.val ∈ l → x ≠ im := by
      rintro x hx rfl
      exact F.main_others_disjoint hl (hime ▸ F.mainEnd_mem) hx
    rcases he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact ⟨u, hfar u (h1 ▸ List.head_mem hlne), by rw [hh, h1]⟩
    · exact ⟨v, hfar v (h1 ▸ List.head_mem hlne), by rw [hh, h1]⟩
  have hnd : (F.others.map fun l => l.headD 0).Nodup := by
    refine F.others_nodup.map_on fun l₁ h₁ l₂ h₂ heq => ?_
    have hne₁ := F.others_ne l₁ h₁
    have hne₂ := F.others_ne l₂ h₂
    have m₁ : l₁.headD 0 ∈ l₁ := by
      cases l₁ with
      | nil => exact absurd rfl hne₁
      | cons a l => exact List.mem_cons_self ..
    have m₂ : l₂.headD 0 ∈ l₂ := by
      cases l₂ with
      | nil => exact absurd rfl hne₂
      | cons a l => exact List.mem_cons_self ..
    exact F.others_disjoint h₁ h₂ m₁ (heq ▸ m₂)
  have hsub : (F.others.map fun l => l.headD 0).toFinset ⊆
      (Finset.univ.erase im).image fun u : Fin w => t - u.val := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨u, hu, hut⟩ := hidx l hl
    exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, hut⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  calc F.others.length ≤ ((Finset.univ.erase im).image fun u : Fin w => t - u.val).card := this
    _ ≤ (Finset.univ.erase im).card := Finset.card_image_le
    _ = w - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]

include hsym in
/-- **Lemma 9.8 with the cost of the completion edges** (paper:3760-3768): if every distance
between two window vertices is at most `B`, the completed path is at most the forest's length plus
`(w - 1) B`. -/
theorem exists_completion_le {t : ℕ} {L : List ℕ} {lab : Fin w → Lab w} {F : PathForest L}
    (hm : LabMatches lab t F) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b : Fin w, dist (p (t - a.val)) (p (t - b.val)) ≤ B) :
    ∃ (path : List ℕ) (hne : path ≠ []), path.Perm L ∧ path.head hne = 0 ∧
      (∃ i : Fin w, path.getLast hne = t - i.val) ∧
      BHHBounds.Upper.pathLen dist path p ≤ F.len dist p + ((w : ℝ) - 1) * B := by
  obtain ⟨es, path, hne, hes, hperm, hhead, hlast, hlen⟩ := exists_completion dist hsym p hm
  refine ⟨path, hne, hperm, hhead, hlast, ?_⟩
  rw [hlen]
  have hw : 1 ≤ w := by
    obtain ⟨im, _⟩ := hm.main_end
    exact Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact im.elim0)
  have hsum : (es.map fun e => dist (p (t - e.1.val)) (p (t - e.2.val))).sum ≤
      es.length * B := by
    have := List.sum_le_length_nsmul (es.map fun e => dist (p (t - e.1.val)) (p (t - e.2.val))) B
      (fun x hx => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        exact hB e.1 e.2)
    simpa using this
  have hlen' : (es.length : ℝ) ≤ (w : ℝ) - 1 := by
    have := hm.others_length_le
    rw [hes]
    have h' : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw, Nat.cast_one]
    rw [← h']
    exact_mod_cast this
  nlinarith

include hsym in
/-- **The path of a strip** (Lemma 9.8 at the end of a walk, Step 4 of the proof of
Proposition 9.16 without spurs): a walk of `M` steps from the start of a sound frontier automaton,
completed by at most `w - 1` edges between window vertices, is one path through the vertices
`0, ..., w + M - 1` that starts at `0` and ends at one of the last `w` vertices; its length is at
most the sum of the edge lengths of the choices plus `(w - 1) B`, where `B` bounds the distance of
two window vertices at the end. -/
theorem FrontierAutomaton.Sound.exists_path {A : FrontierAutomaton w} {d : ℕ} (hA : A.Sound d)
    (hw : 1 ≤ w) (f : ℕ → A.F) (ch : ℕ → List (Edge w)) (h0 : f 0 = A.start) (M : ℕ)
    (hstep : ∀ m < M, (ch m, f (m + 1)) ∈ A.trans (f m)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b : Fin w, dist (p (w - 1 + M - a.val)) (p (w - 1 + M - b.val)) ≤ B) :
    ∃ (path : List ℕ) (hne : path ≠ []), path.Perm (List.range (w + M)) ∧ path.head hne = 0 ∧
      M ≤ path.getLast hne ∧
      BHHBounds.Upper.pathLen dist path p ≤ ∑ m ∈ Finset.range M,
        ((ch m).map fun e => dist (p (w + m - e.1.1.val)) (p (w + m - e.1.2.val))).sum +
        ((w : ℝ) - 1) * B := by
  obtain ⟨F, hm, hlen⟩ := hA.run dist hsym p hw f ch h0 M hstep
  obtain ⟨path, hne, hperm, hhead, ⟨i, hi⟩, hplen⟩ := exists_completion_le dist hsym p hm hB0 hB
  refine ⟨path, hne, hperm, hhead, ?_, by rw [← hlen]; exact hplen⟩
  rw [hi]
  have := i.isLt
  omega

end Completion

/-! ## The cost of the completion edges in a strip -/

/-- In a strip of height `h`, two points with first coordinates in `[x₀, x₁]` and second
coordinates in `[0, h]` are at most `x₁ - x₀ + h` apart (paper:3762). -/
lemma euclidDist_le_of_strip {P Q : BHHBounds.Pt} {x₀ x₁ h : ℝ} (hP : P.1 ∈ Icc x₀ x₁)
    (hQ : Q.1 ∈ Icc x₀ x₁) (hPy : P.2 ∈ Icc 0 h) (hQy : Q.2 ∈ Icc 0 h) :
    BHHBounds.euclidDist P Q ≤ x₁ - x₀ + h := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  have hX : 0 ≤ x₁ - x₀ := by linarith [hP.1, hP.2]
  have hh : 0 ≤ h := le_trans hPy.1 hPy.2
  rw [Real.sqrt_le_left (by linarith)]
  have h1 : (P.1 - Q.1) ^ 2 ≤ (x₁ - x₀) ^ 2 :=
    sq_le_sq' (by linarith [hP.1, hQ.2]) (by linarith [hP.2, hQ.1])
  have h2 : (P.2 - Q.2) ^ 2 ≤ h ^ 2 :=
    sq_le_sq' (by linarith [hPy.1, hQy.2]) (by linarith [hPy.2, hQy.1])
  nlinarith

/-- Two window vertices at time `t` (the vertices `t - a`, `a < w`) of points `p k = (X k, Y k)`
with nondecreasing first coordinates and heights in `[0, h]` are at most
`X t - X (t + 1 - w) + h` apart (Step 5 of the proof of Proposition 9.16, paper:3760-3763). -/
lemma euclidDist_window_le {w t : ℕ} (hwt : w ≤ t + 1) {p : ℕ → BHHBounds.Pt} {h : ℝ}
    (hmono : Monotone fun k => (p k).1) (hy : ∀ k, (p k).2 ∈ Icc 0 h) (a b : Fin w) :
    BHHBounds.euclidDist (p (t - a.val)) (p (t - b.val)) ≤ (p t).1 - (p (t + 1 - w)).1 + h := by
  have hmem : ∀ c : Fin w, (p (t - c.val)).1 ∈ Icc (p (t + 1 - w)).1 (p t).1 := fun c =>
    ⟨hmono (by have := c.isLt; omega), hmono (Nat.sub_le t c.val)⟩
  exact euclidDist_le_of_strip (hmem a) (hmem b) (hy _) (hy _)

/-- **The expected cost of the completion edges** (paper:3765-3770): if the gaps `g l` are
independent with the law `G.gapLaw` (exponential with rate `h`), the bound
`(w - 1) (∑_{l ∈ S} g l + h)` over a set `S` of at most `w - 1` gaps (the gaps between the window
vertices) is integrable and has expectation at most `(w - 1)(w/h + h)`. -/
theorem integral_completionBound_le (G : StripGrid) {K w : ℕ} (hw : 1 ≤ w) {S : Finset (Fin K)}
    (hS : S.card + 1 ≤ w) :
    Integrable (fun g : Fin K → ℝ => ((w : ℝ) - 1) * (∑ l ∈ S, g l + G.h))
        (Measure.pi fun _ => G.gapLaw) ∧
      ∫ g : Fin K → ℝ, ((w : ℝ) - 1) * (∑ l ∈ S, g l + G.h) ∂(Measure.pi fun _ => G.gapLaw) ≤
        ((w : ℝ) - 1) * (w / G.h + G.h) := by
  have : IsProbabilityMeasure G.gapLaw := ProbabilityTheory.isProbabilityMeasure_expMeasure G.h_pos
  have hint1 : ∀ l : Fin K, Integrable (fun g : Fin K → ℝ => g l) (Measure.pi fun _ => G.gapLaw) :=
    fun l => integrable_eval (WP_U2.integrable_id_expMeasure G.h_pos)
  have hint2 : Integrable (fun g : Fin K → ℝ => ∑ l ∈ S, g l) (Measure.pi fun _ => G.gapLaw) :=
    integrable_finsetSum _ fun l _ => hint1 l
  have hint3 : Integrable (fun g : Fin K → ℝ => ∑ l ∈ S, g l + G.h)
      (Measure.pi fun _ => G.gapLaw) := hint2.add (integrable_const _)
  refine ⟨hint3.const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hint2 (integrable_const _), integral_finsetSum _
    fun l _ => hint1 l, integral_const, probReal_univ, one_smul]
  have hmean : ∀ l : Fin K, ∫ g : Fin K → ℝ, g l ∂(Measure.pi fun _ => G.gapLaw) = 1 / G.h :=
    fun l => by rw [integral_eval]; exact WP_U2.integral_id_expMeasure G.h_pos
  rw [Finset.sum_congr rfl fun l _ => hmean l, Finset.sum_const, nsmul_eq_mul]
  have hw' : (0 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hcard : (S.card : ℝ) ≤ w := by exact_mod_cast (by omega : S.card ≤ w)
  have hh := G.h_pos
  have : (S.card : ℝ) * (1 / G.h) ≤ w / G.h := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hcard hh.le
  exact mul_le_mul_of_nonneg_left (by linarith) hw'

end TSPConstant
