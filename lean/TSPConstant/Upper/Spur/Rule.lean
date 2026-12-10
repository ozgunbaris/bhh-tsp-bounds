/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Area
import TSPConstant.Upper.Strip

/-!
# The rule with spurs

Owned by WP-U6a (BLUEPRINT.md Section 4.3): Definition 9.15 (`ub:def:spurrule`) and the algebra
of the certificate (9.3) used by Proposition 9.16 with spurs (`ub:prop:spurstrip`). All
declarations are in the namespace `TSPConstant.WP_U6a`.

* `pieceArea_mono`, `RJ_nonneg`, `RJ_le_one`, `RJ_mono`, `ThetaJ_nonneg`, `sum_RJ_sub`,
  `bracket_eq`: the numbers `R_J` and `Θ_J` of (9.5); `bracket_eq` is the identity
  `(1 - R_J) A + ∑_{j ≤ J} (R_j - R_{j-1}) (θ_j + B) = (1 - R_J) A + R_J B + Θ_J` of Step 3 of the
  proof of Proposition 9.16 (paper:3743-3746).
* `certOp_add_const`: `certOp (V + c) = certOp V + c`, so the certificate needs no sign condition
  on `V`; `g_nonneg`: a certificate forces `g ≥ 0` (paper:3753-3754).
* `chainMean`, `chainMean_le`: a finite Markov chain whose weights satisfy a certificate; the
  telescoped bound `E[cost of M steps + V(last state)] ≤ V(start) + M g`.
* `spurW`, `sum_spurW`, `sum_spurW_mul`: the law of the spur class of a point with row `ρ`
  (Lemma 9.13(a)) and the mean of the bracket over it.
* `bestJ`, `innovW`, `spurStep`, `spurCost`: the rule with spurs that takes the minimising
  threshold index and the minimising choices (Definition 9.15), with the weights (9.6) of one
  arrival; `sum_innovW_mul`: the mean of one arrival is `certOp V s`; `chainMean_spur_le`: the
  telescoped certificate (9.3) for this rule.
-/

open MeasureTheory Set

namespace TSPConstant.WP_U6a

open BHHBounds (Pt euclidDist)

noncomputable section

variable {G : StripGrid} {w : ℕ} (P : SpurParams G w)

/-! ## Areas, `R_J` and `Θ_J` -/

theorem volume_pieceSet_ne_top (ρ : Row G) (p : Fin (ρ.e + 1)) (θ : ℝ) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 (G.q (ρ.gaps p)) ∧ z.2 ∈ Icc 0 G.h ∧
      2 * Real.sqrt ((∑ i : Fin p.val, G.classMean (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩)
        + z.1) ^ 2 + (∑ i : Fin p.val, G.classVar (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩)) +
        (P.sideDist ρ.b + z.2) ^ 2 + G.hClassVar ρ.b) ≤ θ} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (Ioc 0 (G.q (ρ.gaps p)) ×ˢ Icc 0 G.h)) ?_
    (measure_mono fun z hz => ⟨hz.1, hz.2.1⟩)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [ENNReal.mul_eq_top]

theorem pieceArea_nonneg (ρ : Row G) (p : Fin (ρ.e + 1)) (θ : ℝ) : 0 ≤ P.pieceArea ρ p θ :=
  ENNReal.toReal_nonneg

theorem pieceArea_mono (ρ : Row G) (p : Fin (ρ.e + 1)) {θ θ' : ℝ} (hθ : θ ≤ θ') :
    P.pieceArea ρ p θ ≤ P.pieceArea ρ p θ' := by
  unfold SpurParams.pieceArea
  exact ENNReal.toReal_mono (volume_pieceSet_ne_top P ρ p θ')
    (measure_mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hθ⟩)

theorem RJ_zero (ρ : Row G) : P.RJ ρ 0 = 0 := by simp [SpurParams.RJ]

theorem RJ_of_pos (ρ : Row G) {J : ℕ} (hJ : J ≠ 0) :
    P.RJ ρ J = 1 - Real.exp (-(∑ p : Fin (ρ.e + 1), P.pieceArea ρ p (P.θ J))) := by
  simp [SpurParams.RJ, hJ]

theorem RJ_nonneg (ρ : Row G) (J : ℕ) : 0 ≤ P.RJ ρ J := by
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [RJ_zero]
  · rw [RJ_of_pos P ρ hJ, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun p _ => pieceArea_nonneg P ρ p _))

theorem RJ_le_one (ρ : Row G) (J : ℕ) : P.RJ ρ J ≤ 1 := by
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [RJ_zero]; exact zero_le_one
  · rw [RJ_of_pos P ρ hJ]
    linarith [Real.exp_pos (-(∑ p : Fin (ρ.e + 1), P.pieceArea ρ p (P.θ J)))]

/-- `R_j` is nondecreasing in `j` on `0, ..., N_θ`. -/
theorem RJ_mono (ρ : Row G) {j j' : ℕ} (hjj : j ≤ j') (hj' : j' ≤ P.Nθ) :
    P.RJ ρ j ≤ P.RJ ρ j' := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [RJ_zero]; exact RJ_nonneg P ρ j'
  have hj'0 : j' ≠ 0 := by omega
  rw [RJ_of_pos P ρ hj, RJ_of_pos P ρ hj'0]
  have hθ : P.θ j ≤ P.θ j' :=
    P.θ_strictMono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hj'⟩ hjj
  have : ∑ p : Fin (ρ.e + 1), P.pieceArea ρ p (P.θ j) ≤
      ∑ p : Fin (ρ.e + 1), P.pieceArea ρ p (P.θ j') :=
    Finset.sum_le_sum fun p _ => pieceArea_mono P ρ p hθ
  have := Real.exp_le_exp.mpr (neg_le_neg this)
  linarith

theorem θ_pos_of_mem {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.Nθ) : 0 < P.θ j := by
  rcases eq_or_lt_of_le hj1 with rfl | hlt
  · exact P.θ_pos
  · exact P.θ_pos.trans (P.θ_strictMono ⟨le_rfl, hj1.trans hj⟩ ⟨hj1, hj⟩ hlt)

theorem ThetaJ_zero (ρ : Row G) : P.ThetaJ ρ 0 = 0 := by simp [SpurParams.ThetaJ]

theorem ThetaJ_nonneg (ρ : Row G) {J : ℕ} (hJ : J ≤ P.Nθ) : 0 ≤ P.ThetaJ ρ J := by
  unfold SpurParams.ThetaJ
  refine Finset.sum_nonneg fun j hj => ?_
  obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
  exact mul_nonneg (sub_nonneg.mpr (RJ_mono P ρ (Nat.sub_le j 1) (hjJ.trans hJ)))
    (θ_pos_of_mem P hj1 (hjJ.trans hJ)).le

/-- `∑_{j=1}^{J} (R_j - R_{j-1}) = R_J`, since `R_0 = 0`. -/
theorem sum_RJ_sub (ρ : Row G) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) = P.RJ ρ J := by
  induction J with
  | zero => simp [RJ_zero]
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- The bracket of (9.3) in the form of the proof of Proposition 9.16, Step 3:
`(1 - R_J) A + ∑_{j=1}^{J} (R_j - R_{j-1}) (θ_j + B) = (1 - R_J) A + R_J B + Θ_J`. -/
theorem bracket_eq (ρ : Row G) (J : ℕ) (A B : ℝ) :
    (1 - P.RJ ρ J) * A + ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) * (P.θ j + B) =
      (1 - P.RJ ρ J) * A + P.RJ ρ J * B + P.ThetaJ ρ J := by
  have h : ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) * (P.θ j + B) =
      P.ThetaJ ρ J + (∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1))) * B := by
    rw [Finset.sum_mul, SpurParams.ThetaJ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, sum_RJ_sub]
  ring

end

/-! ## The certificate operator -/

section Cert

variable (Q : SpurProblem)

theorem listMin_add_const {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ (l : List α) (hl : l ≠ []),
      SpurProblem.listMin (fun x => f x + c) l hl = SpurProblem.listMin f l hl + c
  | [a], _ => rfl
  | a :: b :: rest, _ => by
    rw [SpurProblem.listMin, SpurProblem.listMin, listMin_add_const f c (b :: rest)]
    exact min_add_add_right _ _ _

theorem bestValue_add_const (V : Q.State → ℝ) (c : ℝ) (f : Q.A.F) (cf : Q.Config)
    (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    Q.bestValue (fun s => V s + c) f cf a b = Q.bestValue V f cf a b + c := by
  unfold SpurProblem.bestValue
  rw [← listMin_add_const]
  congr 1
  funext p
  ring

theorem inf'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (F : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun i => F i + c) = s.inf' hs F + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs F
    rw [heq]
    exact Finset.inf'_le _ hi
  · refine Finset.le_inf' hs _ fun i hi => ?_
    have : s.inf' hs F ≤ F i := Finset.inf'_le _ hi
    linarith

theorem term_add_const (V : Q.State → ℝ) (c : ℝ) (s : Q.State) (a : Fin Q.G.Ng)
    (b : Fin Q.G.Ny) : Q.term (fun s => V s + c) s a b = Q.term V s a b + c := by
  unfold SpurProblem.term
  rcases Q.A.spurTo s.1 with _ | f' <;> rcases Q.rowOf s.2 a with _ | ρ
  · exact bestValue_add_const Q V c _ _ _ _
  · exact bestValue_add_const Q V c _ _ _ _
  · exact bestValue_add_const Q V c _ _ _ _
  · simp only [bestValue_add_const]
    convert inf'_add_const (Finset.range (Q.P.Nθ + 1)) ⟨0, by simp⟩ (fun J =>
      (1 - Q.P.RJ ρ J) * Q.bestValue V s.1 s.2 a b + Q.P.RJ ρ J * Q.bestValue V f' s.2 a b +
        Q.P.ThetaJ ρ J) c using 2
    funext J
    ring

theorem certOp_add_const (V : Q.State → ℝ) (c : ℝ) (s : Q.State) :
    Q.certOp (fun s => V s + c) s = Q.certOp V s + c := by
  unfold SpurProblem.certOp
  simp only [term_add_const, mul_add, Finset.sum_add_distrib]
  congr 1
  calc ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b * c
      = ∑ a : Fin Q.G.Ng, Q.G.pGap a * ((∑ b : Fin Q.G.Ny, Q.G.pHeight b) * c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = c := by rw [WP_U1.sum_pHeight, one_mul, ← Finset.sum_mul, WP_U1.sum_pGap, one_mul]

end Cert

noncomputable section

/-! ## A finite Markov chain with a certificate -/

section Chain

variable {S X : Type*} [Fintype X]

/-- The mean of the cost of `M` steps plus `V` of the last state of a chain that starts in `s`,
moves by `step` with the weights `wt s x` and pays `cost s x` (the expectation of the left side
of the telescoped certificate, Step 3 of the proof of Proposition 9.16). -/
def chainMean (wt : S → X → ℝ) (step : S → X → S) (cost : S → X → ℝ) (V : S → ℝ) :
    ℕ → S → ℝ
  | 0, s => V s
  | M + 1, s => ∑ x, wt s x * (cost s x + chainMean wt step cost V M (step s x))

/-- The telescoped certificate: a certificate with nonnegative weights that sum to `1` bounds
the mean cost of `M` steps plus `V` of the last state by `V s + M g`. -/
theorem chainMean_le (wt : S → X → ℝ) (step : S → X → S) (cost : S → X → ℝ) (V : S → ℝ)
    (g : ℝ) (hwt : ∀ s x, 0 ≤ wt s x) (hsum : ∀ s, ∑ x, wt s x = 1)
    (hcert : ∀ s, ∑ x, wt s x * (cost s x + V (step s x)) ≤ V s + g) :
    ∀ M s, chainMean wt step cost V M s ≤ V s + M * g
  | 0, s => by simp [chainMean]
  | M + 1, s => by
    have IH := chainMean_le wt step cost V g hwt hsum hcert M
    calc chainMean wt step cost V (M + 1) s
        = ∑ x, wt s x * (cost s x + chainMean wt step cost V M (step s x)) := rfl
      _ ≤ ∑ x, wt s x * (cost s x + V (step s x) + M * g) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (by linarith [IH (step s x)]) (hwt s x)
      _ = ∑ x, wt s x * (cost s x + V (step s x)) + M * g := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      _ ≤ V s + (M + 1 : ℕ) * g := by push_cast; linarith [hcert s]

end Chain

/-! ## The weights of the spur class -/

section Weights

variable {G : StripGrid} {w : ℕ} (P : SpurParams G w)

/-- The probability that the spur class of a point with row `ρ` is `j` (Lemma 9.13(a)):
`R_j - R_{j-1}` for `1 ≤ j ≤ N_θ`, `1 - R_{N_θ}` for `j = N_θ + 1` (no point with bound cost at
most `θ_{N_θ}`), and `0` otherwise. -/
def spurW (ρ : Row G) (j : ℕ) : ℝ :=
  if j ≤ P.Nθ then P.RJ ρ j - P.RJ ρ (j - 1) else if j = P.Nθ + 1 then 1 - P.RJ ρ P.Nθ else 0

theorem spurW_of_le (ρ : Row G) {j : ℕ} (hj : j ≤ P.Nθ) :
    spurW P ρ j = P.RJ ρ j - P.RJ ρ (j - 1) := by
  simp [spurW, hj]

theorem spurW_nonneg (ρ : Row G) (j : ℕ) : 0 ≤ spurW P ρ j := by
  unfold spurW
  split_ifs with h1 h2
  · exact sub_nonneg.mpr (RJ_mono P ρ (Nat.sub_le j 1) h1)
  · exact sub_nonneg.mpr (RJ_le_one P ρ _)
  · exact le_rfl

theorem sum_range_sub_pred (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (f j - f (j - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]; ring

theorem sum_spurW (ρ : Row G) : ∑ j ∈ Finset.range (P.Nθ + 2), spurW P ρ j = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj =>
    spurW_of_le P ρ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sum_range_sub_pred,
    RJ_zero]
  simp [spurW]

/-- The mean of the bracket over the spur class: with the spur for `1 ≤ j ≤ J` (cost
`θ_j + B`) and without it otherwise (cost `A`), the mean is the bracket of (9.3). -/
theorem sum_spurW_mul (ρ : Row G) {J : ℕ} (hJ : J ≤ P.Nθ) (A B : ℝ) :
    ∑ j ∈ Finset.range (P.Nθ + 2),
        spurW P ρ j * (if 1 ≤ j ∧ j ≤ J then P.θ j + B else A) =
      (1 - P.RJ ρ J) * A + P.RJ ρ J * B + P.ThetaJ ρ J := by
  have hsplit : ∀ j, spurW P ρ j * (if 1 ≤ j ∧ j ≤ J then P.θ j + B else A) =
      spurW P ρ j * A + (if j ∈ Finset.Icc 1 J then spurW P ρ j * (P.θ j + B - A) else 0) := by
    intro j
    simp only [Finset.mem_Icc]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_spurW, one_mul, ← Finset.sum_filter]
  have hfil : (Finset.range (P.Nθ + 2)).filter (fun j => j ∈ Finset.Icc 1 J) =
      Finset.Icc 1 J := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfil, Finset.sum_congr rfl fun j hj =>
    by rw [spurW_of_le P ρ ((Finset.mem_Icc.mp hj).2.trans hJ)]]
  have h := bracket_eq P ρ J A B
  have h2 : ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) * (P.θ j + B - A) =
      ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) * (P.θ j + B) -
        (∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1))) * A := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, sum_RJ_sub]
  linarith

end Weights

end


/-! ## The rule of the minimising threshold index and choices (Definition 9.15) -/

noncomputable section SpurRule

variable (Q : SpurProblem) (V : Q.State → ℝ)

/-- The bracket of (9.3) for the threshold index `J`, with the minimised values of the two
choices. -/
def bracket (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (f' : Q.A.F) (ρ : Row Q.G)
    (J : ℕ) : ℝ :=
  (1 - Q.P.RJ ρ J) * Q.bestValue V s.1 s.2 a b + Q.P.RJ ρ J * Q.bestValue V f' s.2 a b +
    Q.P.ThetaJ ρ J

theorem exists_bestJ (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (f' : Q.A.F)
    (ρ : Row Q.G) : ∃ J ∈ Finset.range (Q.P.Nθ + 1), bracket Q V s a b f' ρ J =
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ (bracket Q V s a b f' ρ) := by
  obtain ⟨J, hJ, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (Q.P.Nθ + 1)) ⟨0, by simp⟩
    (bracket Q V s a b f' ρ)
  exact ⟨J, hJ, h.symm⟩

/-- A threshold index that minimises the bracket. -/
def bestJ (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (f' : Q.A.F) (ρ : Row Q.G) : ℕ :=
  (exists_bestJ Q V s a b f' ρ).choose

theorem bestJ_le (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (f' : Q.A.F) (ρ : Row Q.G) :
    bestJ Q V s a b f' ρ ≤ Q.P.Nθ :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (exists_bestJ Q V s a b f' ρ).choose_spec.1)

theorem bracket_bestJ (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (f' : Q.A.F)
    (ρ : Row Q.G) : bracket Q V s a b f' ρ (bestJ Q V s a b f' ρ) =
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ (bracket Q V s a b f' ρ) :=
  (exists_bestJ Q V s a b f' ρ).choose_spec.2

/-- The innovation of one arrival: the gap class and the height class of the new point and the
spur class `J ∈ {0, ..., N_θ + 1}` of the designated point. -/
abbrev Innov := Fin Q.G.Ng × Fin Q.G.Ny × Fin (Q.P.Nθ + 2)

/-- The law of the spur class of the designated point given the state and the new gap class
(the factor `R_j(ρ(s, a)) - R_{j-1}(ρ(s, a))` of (9.6)); without a row the spur class is
`N_θ + 1`. -/
def rowW (s : Q.State) (a : Fin Q.G.Ng) (j : ℕ) : ℝ :=
  match Q.rowOf s.2 a with
  | some ρ => spurW Q.P ρ j
  | none => if j = Q.P.Nθ + 1 then 1 else 0

/-- The weight (9.6) of an innovation. -/
def innovW (s : Q.State) (x : Innov Q) : ℝ :=
  Q.G.pGap x.1 * Q.G.pHeight x.2.1 * rowW Q s x.1 x.2.2

/-- The frontier state after the spur, when the designated point is spurred: the state allows
a spur, the designated point has a row, and its spur class is at most the threshold index. -/
def spurNow (s : Q.State) (x : Innov Q) : Option Q.A.F :=
  match Q.A.spurTo s.1, Q.rowOf s.2 x.1 with
  | some f', some ρ =>
      if 1 ≤ x.2.2.val ∧ x.2.2.val ≤ bestJ Q V s x.1 x.2.1 f' ρ then some f' else none
  | _, _ => none

/-- The next state `Φ⁰` or `Φ¹` of the rule with spurs. -/
def spurStep (s : Q.State) (x : Innov Q) : Q.State :=
  match spurNow Q V s x with
  | some f' => (WP_U3.bestRule Q V).next (f', s.2) x.1 x.2.1
  | none => (WP_U3.bestRule Q V).next s x.1 x.2.1

/-- The cost bound of one arrival: `c̄⁰`, or `θ_J + c̄¹` with the spur. -/
def spurCost (s : Q.State) (x : Innov Q) : ℝ :=
  match spurNow Q V s x with
  | some f' => Q.P.θ x.2.2.val + (WP_U3.bestRule Q V).cost (f', s.2) x.1 x.2.1
  | none => (WP_U3.bestRule Q V).cost s x.1 x.2.1

theorem rowW_nonneg (s : Q.State) (a : Fin Q.G.Ng) (j : ℕ) : 0 ≤ rowW Q s a j := by
  unfold rowW
  rcases Q.rowOf s.2 a with _ | ρ
  · dsimp only
    split_ifs <;> norm_num
  · exact spurW_nonneg Q.P ρ j

theorem sum_rowW (s : Q.State) (a : Fin Q.G.Ng) :
    ∑ j : Fin (Q.P.Nθ + 2), rowW Q s a j.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => rowW Q s a j)]
  unfold rowW
  rcases Q.rowOf s.2 a with _ | ρ
  · simp
  · exact sum_spurW Q.P ρ

theorem innovW_nonneg (s : Q.State) (x : Innov Q) : 0 ≤ innovW Q s x :=
  mul_nonneg (mul_nonneg (WP_U3.pGap_nonneg _ _) (WP_U3.pHeight_nonneg _ _)) (rowW_nonneg Q s _ _)

theorem sum_innov {β : Type*} [AddCommMonoid β] (F : Innov Q → β) :
    ∑ x, F x = ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, ∑ j : Fin (Q.P.Nθ + 2), F (a, b, j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

theorem sum_innovW (s : Q.State) : ∑ x, innovW Q s x = 1 := by
  rw [sum_innov]
  unfold innovW
  simp_rw [← Finset.mul_sum, sum_rowW, mul_one, ← Finset.mul_sum, WP_U1.sum_pHeight, mul_one,
    WP_U1.sum_pGap]

theorem spurCost_add (s : Q.State) (x : Innov Q) :
    spurCost Q V s x + V (spurStep Q V s x) =
      match spurNow Q V s x with
      | some f' => Q.P.θ x.2.2.val + Q.bestValue V f' s.2 x.1 x.2.1
      | none => Q.bestValue V s.1 s.2 x.1 x.2.1 := by
  unfold spurCost spurStep
  rcases spurNow Q V s x with _ | f'
  · exact WP_U3.bestRule_cost_add V s x.1 x.2.1
  · dsimp only
    rw [← WP_U3.bestRule_cost_add V (f', s.2) x.1 x.2.1]
    ring

theorem spurNow_of_spurTo_none (s : Q.State) (x : Innov Q) (h : Q.A.spurTo s.1 = none) :
    spurNow Q V s x = none := by
  unfold spurNow
  rw [h]

theorem spurNow_of_rowOf_none (s : Q.State) (x : Innov Q) (h : Q.rowOf s.2 x.1 = none) :
    spurNow Q V s x = none := by
  unfold spurNow
  rw [h]
  rcases Q.A.spurTo s.1 <;> rfl

theorem spurNow_of_some (s : Q.State) (x : Innov Q) {f' : Q.A.F} {ρ : Row Q.G}
    (h1 : Q.A.spurTo s.1 = some f') (h2 : Q.rowOf s.2 x.1 = some ρ) :
    spurNow Q V s x =
      if 1 ≤ x.2.2.val ∧ x.2.2.val ≤ bestJ Q V s x.1 x.2.1 f' ρ then some f' else none := by
  unfold spurNow
  rw [h1, h2]

/-- **The mean of one arrival is the left side of (9.3)** (Step 3 of the proof of Proposition
9.16, paper:3741-3748): under the weights (9.6), the mean of the cost bound plus `V` of the next
state is `certOp V s`. -/
theorem sum_innovW_mul (s : Q.State) :
    ∑ x, innovW Q s x * (spurCost Q V s x + V (spurStep Q V s x)) = Q.certOp V s := by
  rw [sum_innov]
  unfold SpurProblem.certOp
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold innovW
  simp_rw [mul_assoc (Q.G.pGap a * Q.G.pHeight b), spurCost_add]
  rw [← Finset.mul_sum]
  congr 1
  have hconst : ∀ c : ℝ, ∑ j : Fin (Q.P.Nθ + 2), rowW Q s a j.val * c = c := fun c => by
    rw [← Finset.sum_mul, sum_rowW, one_mul]
  unfold SpurProblem.term
  rcases h1 : Q.A.spurTo s.1 with _ | f'
  · simp only [spurNow_of_spurTo_none Q V s _ h1]
    exact hconst _
  rcases h2 : Q.rowOf s.2 a with _ | ρ
  · simp only [spurNow_of_rowOf_none Q V s (a, _, _) h2]
    exact hconst _
  have hJ := bestJ_le Q V s a b f' ρ
  have hrow : ∀ j : ℕ, rowW Q s a j = spurW Q.P ρ j := fun j => by
    unfold rowW; rw [h2]
  have key : ∀ j : Fin (Q.P.Nθ + 2), rowW Q s a j.val *
      (match spurNow Q V s (a, b, j) with
        | some f'' => Q.P.θ j.val + Q.bestValue V f'' s.2 a b
        | none => Q.bestValue V s.1 s.2 a b) =
      spurW Q.P ρ j.val * (if 1 ≤ j.val ∧ j.val ≤ bestJ Q V s a b f' ρ
        then Q.P.θ j.val + Q.bestValue V f' s.2 a b else Q.bestValue V s.1 s.2 a b) := by
    intro j
    rw [spurNow_of_some Q V s (a, b, j) h1 h2, hrow]
    dsimp only
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun j _ => key j,
    Fin.sum_univ_eq_sum_range (fun j => spurW Q.P ρ j * (if 1 ≤ j ∧ j ≤ bestJ Q V s a b f' ρ
      then Q.P.θ j + Q.bestValue V f' s.2 a b else Q.bestValue V s.1 s.2 a b)),
    sum_spurW_mul Q.P ρ hJ]
  exact bracket_bestJ Q V s a b f' ρ

/-- The telescoped certificate (9.3) for the rule with spurs: with the certificate of
`expectedTourLength_div_sqrt_le_of_cert`, the mean cost bound of `M` arrivals plus `V` of the
last state is at most `V s + M g`. -/
theorem chainMean_spur_le {g : ℝ} (hcert : ∀ s, Q.certOp V s ≤ V s + g) (M : ℕ) (s : Q.State) :
    chainMean (innovW Q) (spurStep Q V) (spurCost Q V) V M s ≤ V s + M * g :=
  chainMean_le _ _ _ V g (innovW_nonneg Q) (sum_innovW Q)
    (fun s => (sum_innovW_mul Q V s).le.trans (hcert s)) M s

/-- The minimised value of a state is at least the smallest value of `V`, because the cost
bounds are nonnegative. -/
theorem le_bestValue (hcost : IsEdgeBound Q.G Q.cost) {m : ℝ} (hm : ∀ s, m ≤ V s) (f : Q.A.F)
    (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : m ≤ Q.bestValue V f c a b := by
  obtain ⟨p, _, hp⟩ := WP_U3.exists_mem_listMin_eq
    (fun p : List (Edge Q.w) × Q.A.F => Q.choiceCost c a b p.1 + V (p.2, Q.nextConfig c a b))
    (Q.A.trans f) (Q.A.trans_ne f)
  unfold SpurProblem.bestValue
  rw [← hp]
  linarith [WP_U3.choiceCost_nonneg hcost c a b p.1, hm (p.2, Q.nextConfig c a b)]

theorem le_term (hcost : IsEdgeBound Q.G Q.cost) {m : ℝ} (hm : ∀ s, m ≤ V s) (s : Q.State)
    (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : m ≤ Q.term V s a b := by
  unfold SpurProblem.term
  rcases Q.A.spurTo s.1 with _ | f'
  · exact le_bestValue Q V hcost hm _ _ _ _
  rcases Q.rowOf s.2 a with _ | ρ
  · exact le_bestValue Q V hcost hm _ _ _ _
  dsimp only
  refine Finset.le_inf' _ _ fun J hJ => ?_
  have hJ' : J ≤ Q.P.Nθ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
  have h1 := le_bestValue Q V hcost hm s.1 s.2 a b
  have h2 := le_bestValue Q V hcost hm f' s.2 a b
  have hR0 := RJ_nonneg Q.P ρ J
  have hR1 := RJ_le_one Q.P ρ J
  have hT := ThetaJ_nonneg Q.P ρ hJ'
  nlinarith

/-- A certificate (9.3) forces `g ≥ 0` (end of Step 3 of the proof of Proposition 9.16,
paper:3753-3754), for any table `V`. -/
theorem g_nonneg (hcost : IsEdgeBound Q.G Q.cost) {g : ℝ}
    (hcert : ∀ s, Q.certOp V s ≤ V s + g) : 0 ≤ g := by
  have hne : (Finset.univ : Finset Q.State).Nonempty :=
    ⟨(Q.A.start, (fun _ => ⟨0, Q.G.Ng_pos⟩, fun _ => ⟨0, Q.G.Ny_pos⟩)), Finset.mem_univ _⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ V hne
  have hm : ∀ s, V s₀ ≤ V s := fun s => hs₀ s (Finset.mem_univ s)
  have hlow : V s₀ ≤ Q.certOp V s₀ := by
    unfold SpurProblem.certOp
    calc V s₀ = ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b * V s₀ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, WP_U1.sum_pHeight, mul_one,
            WP_U1.sum_pGap, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (le_term Q V hcost hm s₀ a b)
            (mul_nonneg (WP_U3.pGap_nonneg _ _) (WP_U3.pHeight_nonneg _ _))
  linarith [hcert s₀]

end SpurRule

end TSPConstant.WP_U6a
