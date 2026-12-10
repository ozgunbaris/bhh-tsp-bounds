/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Law

/-!
# The chain bound with spurs

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Steps 1 and 3 of the proof of Proposition
9.16 `ub:prop:spurstrip`). The mean over the class words of the strip and the words of spur
classes of the designated vertices, with the weights `p_a π_b` of the classes and `rowWAt` of
the spur classes (Lemma 9.13(a)), of the cost bounds `spurCost` of the first `M` steps of the
rule with spurs is at most `M g + 2 ∑ |V|` under the certificate (9.3).

* `stepJ`, `runJ`: a word of spur classes of the steps, read at the designated vertices;
* `costSum`: the sum of the cost bounds of the first `M` steps;
* `chainW`: the mean over the words;
* `chainW_le`: the telescoped certificate (Step 3), by one more letter per step as in WP-U3's
  `wordMean_runCost_add_le`, with the weights `innovW` of `WP_U6a.sum_innovW_mul`;
* `chainW_cost_le`: the bound `M g + 2 ∑ |V|`.
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

noncomputable section

variable (Q : SpurProblem) (V : Q.State → ℝ)

/-- A word of spur classes of the first `M` steps as a sequence (continued by `0`). -/
def stepJ (M : ℕ) (Jv : Fin M → Fin (Q.P.Nθ + 2)) (n : ℕ) : ℕ :=
  if h : n < M then (Jv ⟨n, h⟩).val else 0

/-- The spur classes of the steps read at the vertices: the designated vertex of the step `n`
is `w + n - d`. -/
def runJ (jn : ℕ → ℕ) (u : ℕ) : ℕ := jn (u + Q.P.d - Q.w)

theorem vJ_eq (m : ℕ) (Jv : Fin m → Fin (Q.P.Nθ + 2)) : vJ Q m Jv = runJ Q (stepJ Q m Jv) :=
  rfl

theorem runJ_at (jn : ℕ → ℕ) (n : ℕ) : runJ Q jn (Q.w + n - Q.P.d) = jn n := by
  have hdw := Q.P.d_le
  unfold runJ
  congr 1
  omega

theorem stepJ_snoc (M : ℕ) (Jv : Fin M → Fin (Q.P.Nθ + 2)) (j : Fin (Q.P.Nθ + 2)) :
    stepJ Q (M + 1) (Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j) =
      Function.update (stepJ Q M Jv) M j.val := by
  funext l
  unfold stepJ
  rcases lt_trichotomy l M with h | h | h
  · rw [dite_eq_left (by omega), Function.update_of_ne (by omega), dite_eq_left h]
    simp [Fin.snoc, h]
  · subst h
    rw [dite_eq_left (by omega), Function.update_self]
    simp [Fin.snoc]
  · rw [dite_eq_right (by omega), Function.update_of_ne (by omega), dite_eq_right (by omega)]

/-- The sum of the cost bounds `c̄⁰` or `θ_J + c̄¹` of the first `M` steps of the rule with
spurs. -/
def costSum (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (M : ℕ) : ℝ :=
  ∑ n ∈ range M, WP_U6a.spurCost Q V (runState Q V gs ys Js n) (innov Q gs ys Js n)

theorem costSum_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {Js Js' : ℕ → ℕ}
    {M : ℕ} (hg : ∀ l < Q.w - 1 + M, gs l = gs' l) (hy : ∀ l < Q.w + M, ys l = ys' l)
    (hJ : ∀ k < M, Js (Q.w + k - Q.P.d) = Js' (Q.w + k - Q.P.d)) :
    costSum Q V gs ys Js M = costSum Q V gs' ys' Js' M := by
  have hw := Q.w_pos
  unfold costSum
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  obtain ⟨h1, h2⟩ := step_congr Q V (n := n) (fun l hl => hg l (by omega))
    (fun l hl => hy l (by omega)) (fun k hk => hJ k (by omega))
  rw [h1, h2]

theorem rowWAt_eq_rowW (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n j : ℕ) :
    rowWAt Q gs ys n j = WP_U6a.rowW Q (runState Q V gs ys Js n) (gs (Q.w - 1 + n)) j := by
  unfold rowWAt WP_U6a.rowW
  rw [rowOf_runState]
  rcases rowAt Q gs ys (Q.w + n - Q.P.d) with _ | ρ <;> rfl

theorem rowWAt_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {n : ℕ}
    (hg : ∀ l < Q.w + n, gs l = gs' l) (hy : ∀ l < Q.w + n, ys l = ys' l) (j : ℕ) :
    rowWAt Q gs ys n j = rowWAt Q gs' ys' n j := by
  have hdw := Q.P.d_le
  unfold rowWAt
  rw [rowAt_congr Q (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega))]

theorem sum_rowWAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (n : ℕ) :
    ∑ j : Fin (Q.P.Nθ + 2), rowWAt Q gs ys n j.val = 1 := by
  simp_rw [rowWAt_eq_rowW Q (fun _ => 0) gs ys (fun _ => 0) n]
  exact WP_U6a.sum_rowW Q _ _

theorem sum_prod_rowWAt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) :
    ∑ Jv : Fin M → Fin (Q.P.Nθ + 2), ∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val = 1 := by
  rw [← Fintype.prod_sum (fun (n : Fin M) (j : Fin (Q.P.Nθ + 2)) => rowWAt Q gs ys n.val j.val)]
  exact Finset.prod_eq_one fun n _ => sum_rowWAt Q gs ys n.val

theorem prod_rowWAt_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) {M : ℕ}
    (Jv : Fin M → Fin (Q.P.Nθ + 2)) : 0 ≤ ∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val :=
  Finset.prod_nonneg fun _ _ => rowWAt_nonneg Q gs ys _ _

/-- The mean of `F` over the class words of the first `w - 1 + M` gaps and `w + M` heights and
the words of spur classes of the first `M` steps. -/
def chainW (M : ℕ) (F : (ℕ → Fin Q.G.Ng) → (ℕ → Fin Q.G.Ny) → (ℕ → ℕ) → ℝ) : ℝ :=
  WP_U3.wordMean Q.G (Q.w - 1 + M) (fun gs ys => ∑ Jv : Fin M → Fin (Q.P.Nθ + 2),
    (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) * F gs ys (runJ Q (stepJ Q M Jv)))

theorem chainW_mono (M : ℕ) {F F' : (ℕ → Fin Q.G.Ng) → (ℕ → Fin Q.G.Ny) → (ℕ → ℕ) → ℝ}
    (h : ∀ gs ys Js, F gs ys Js ≤ F' gs ys Js) : chainW Q M F ≤ chainW Q M F' := by
  unfold chainW
  refine WP_U3.wordMean_mono _ _ fun gs ys => Finset.sum_le_sum fun Jv _ => ?_
  exact mul_le_mul_of_nonneg_left (h _ _ _) (prod_rowWAt_nonneg Q gs ys Jv)

theorem chainW_add (M : ℕ) (F F' : (ℕ → Fin Q.G.Ng) → (ℕ → Fin Q.G.Ny) → (ℕ → ℕ) → ℝ) :
    chainW Q M (fun gs ys Js => F gs ys Js + F' gs ys Js) = chainW Q M F + chainW Q M F' := by
  unfold chainW
  rw [← WP_U3.wordMean_add]
  congr 1
  funext gs ys
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Jv _ => ?_
  ring

theorem chainW_const (M : ℕ) (c : ℝ) : chainW Q M (fun _ _ _ => c) = c := by
  unfold chainW
  have h : ∀ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny),
      ∑ Jv : Fin M → Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) * c = c :=
    fun gs ys => by rw [← Finset.sum_mul, sum_prod_rowWAt Q, one_mul]
  simp_rw [h]
  exact WP_U3.wordMean_const _ _ _

theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ e, ∑ a, ∑ b, ∑ c, f a b c e := by
  have e1 : ∀ a b, ∑ c, ∑ e, f a b c e = ∑ e, ∑ c, f a b c e := fun a b => Finset.sum_comm
  have e2 : ∀ a, ∑ b, ∑ e, ∑ c, f a b c e = ∑ e, ∑ b, ∑ c, f a b c e := fun a => Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e1 a b,
    Finset.sum_congr rfl fun a _ => e2 a]
  exact Finset.sum_comm

/-- One step of the chain: the classes `(a, b)` of the new gap and height and the spur class `j`
of the new step, with the earlier spur classes `Jv`, give the weight `innovW` (9.6) of the
innovation `(a, b, j)` of the state after the first `M` steps. -/
theorem chain_term (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) (a : Fin Q.G.Ng)
    (b : Fin Q.G.Ny) (j : Fin (Q.P.Nθ + 2)) (Jv : Fin M → Fin (Q.P.Nθ + 2)) :
    Q.G.pGap a * Q.G.pHeight b *
      ((∏ n : Fin (M + 1), rowWAt Q (Function.update gs (Q.w - 1 + M) a)
          (Function.update ys (Q.w - 1 + M + 1) b) n.val
          ((Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j) n).val) *
        (costSum Q V (Function.update gs (Q.w - 1 + M) a)
            (Function.update ys (Q.w - 1 + M + 1) b)
            (runJ Q (stepJ Q (M + 1) (Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j))) (M + 1) +
          V (runState Q V (Function.update gs (Q.w - 1 + M) a)
            (Function.update ys (Q.w - 1 + M + 1) b)
            (runJ Q (stepJ Q (M + 1) (Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j))) (M + 1)))) =
      (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
        (WP_U6a.innovW Q (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M) (a, b, j) *
          (costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M +
            (WP_U6a.spurCost Q V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M) (a, b, j) +
              V (WP_U6a.spurStep Q V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M)
                (a, b, j))))) := by
  have hw := Q.w_pos
  have hdw := Q.P.d_le
  have hd1 := Q.P.d_pos
  obtain ⟨gs', hgs'⟩ : ∃ f, f = Function.update gs (Q.w - 1 + M) a := ⟨_, rfl⟩
  obtain ⟨ys', hys'⟩ : ∃ f, f = Function.update ys (Q.w - 1 + M + 1) b := ⟨_, rfl⟩
  obtain ⟨Js', hJs'⟩ : ∃ f, f = runJ Q (stepJ Q (M + 1)
      (Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j)) := ⟨_, rfl⟩
  obtain ⟨Js, hJs⟩ : ∃ f, f = runJ Q (stepJ Q M Jv) := ⟨_, rfl⟩
  rw [← hgs', ← hys', ← hJs', ← hJs]
  have hg : ∀ l < Q.w - 1 + M, gs' l = gs l := fun l hl => by
    rw [hgs']
    exact Function.update_of_ne (by omega) _ _
  have hy : ∀ l < Q.w + M, ys' l = ys l := fun l hl => by
    rw [hys']
    exact Function.update_of_ne (by omega) _ _
  have hJ : ∀ k < M, Js' (Q.w + k - Q.P.d) = Js (Q.w + k - Q.P.d) := fun k hk => by
    rw [hJs', hJs, runJ_at, runJ_at, stepJ_snoc, Function.update_of_ne (by omega)]
  have hS : runState Q V gs' ys' Js' M = runState Q V gs ys Js M :=
    runState_congr Q V hg hy hJ M le_rfl
  have hI : innov Q gs' ys' Js' M = (a, b, j) := by
    unfold innov
    have h1 : gs' (Q.w - 1 + M) = a := by rw [hgs']; exact Function.update_self ..
    have h2 : ys' (Q.w + M) = b := by
      rw [hys', show Q.w + M = Q.w - 1 + M + 1 by omega]
      exact Function.update_self ..
    have h3 : clampJ Q (Js' (Q.w + M - Q.P.d)) = j := by
      rw [hJs', runJ_at, stepJ_snoc, Function.update_self]
      unfold clampJ
      exact Fin.ext (min_eq_left (by omega))
    rw [h1, h2, h3]
  have hC : costSum Q V gs' ys' Js' (M + 1) = costSum Q V gs ys Js M +
      WP_U6a.spurCost Q V (runState Q V gs ys Js M) (a, b, j) := by
    rw [costSum, Finset.sum_range_succ, ← costSum, costSum_congr Q V hg hy hJ, hS, hI]
  have hN : runState Q V gs' ys' Js' (M + 1) =
      WP_U6a.spurStep Q V (runState Q V gs ys Js M) (a, b, j) := by
    change WP_U6a.spurStep Q V (runState Q V gs' ys' Js' M) (innov Q gs' ys' Js' M) = _
    rw [hS, hI]
  have hP : ∏ n : Fin (M + 1), rowWAt Q gs' ys' n.val
      ((Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j) n).val =
      (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
        WP_U6a.rowW Q (runState Q V gs ys Js M) a j.val := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.prod_congr rfl fun n _ => ?_
      have := n.isLt
      exact rowWAt_congr Q (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega)) _
    · rw [rowWAt_eq_rowW Q V gs' ys' Js' M, hS]
      congr 1
      rw [hgs']
      exact Function.update_self ..
  rw [hP, hC, hN]
  unfold WP_U6a.innovW
  dsimp only
  ring

/-- **The telescoped certificate with spurs** (Step 3 of the proof of Proposition 9.16): the
mean over the words of the cost bounds of the first `M` steps plus `V` of the state after them
is at most the mean of `V` of the first state plus `M g`. -/
theorem chainW_le {g : ℝ} (hcert : ∀ s, Q.certOp V s ≤ V s + g) : ∀ M : ℕ,
    chainW Q M (fun gs ys Js => costSum Q V gs ys Js M + V (runState Q V gs ys Js M)) ≤
      WP_U3.wordMean Q.G (Q.w - 1) (fun gs ys => V (runState Q V gs ys (fun _ => 0) 0)) +
        M * g
  | 0 => by
    unfold chainW
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, costSum,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, add_zero]
    refine le_of_eq (congrArg _ (funext fun gs => funext fun ys => ?_))
    rw [Fintype.sum_unique]
    rfl
  | M + 1 => by
    have IH := chainW_le hcert M
    unfold chainW at IH ⊢
    rw [show Q.w - 1 + (M + 1) = Q.w - 1 + M + 1 from rfl, WP_U3.wordMean_succ]
    have hstep : ∀ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny),
        ∑ a, ∑ b, Q.G.pGap a * Q.G.pHeight b *
          (∑ Jv' : Fin (M + 1) → Fin (Q.P.Nθ + 2),
            (∏ n : Fin (M + 1), rowWAt Q (Function.update gs (Q.w - 1 + M) a)
              (Function.update ys (Q.w - 1 + M + 1) b) n.val (Jv' n).val) *
            (costSum Q V (Function.update gs (Q.w - 1 + M) a)
                (Function.update ys (Q.w - 1 + M + 1) b) (runJ Q (stepJ Q (M + 1) Jv'))
                (M + 1) +
              V (runState Q V (Function.update gs (Q.w - 1 + M) a)
                (Function.update ys (Q.w - 1 + M + 1) b) (runJ Q (stepJ Q (M + 1) Jv'))
                (M + 1)))) ≤
        (∑ Jv : Fin M → Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
          (costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M +
            V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M))) + g := by
      intro gs ys
      simp_rw [WP_U3.sum_snoc (n := M) (α := Fin (Q.P.Nθ + 2)), Finset.mul_sum, chain_term Q V]
      rw [sum4_comm]
      have hJv : ∀ Jv : Fin M → Fin (Q.P.Nθ + 2),
          ∑ a, ∑ b, ∑ j : Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
            (WP_U6a.innovW Q (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M) (a, b, j) *
              (costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M +
                (WP_U6a.spurCost Q V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M) (a, b, j) +
                  V (WP_U6a.spurStep Q V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M)
                    (a, b, j))))) ≤
            (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
              (costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M +
                V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M) + g) := by
        intro Jv
        obtain ⟨s, hs⟩ : ∃ s, s = runState Q V gs ys (runJ Q (stepJ Q M Jv)) M := ⟨_, rfl⟩
        obtain ⟨c, hc⟩ : ∃ c, c = costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M := ⟨_, rfl⟩
        rw [← hs, ← hc]
        have h1 : ∑ a, ∑ b, ∑ j : Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val
            (Jv n).val) * (WP_U6a.innovW Q s (a, b, j) * (c + (WP_U6a.spurCost Q V s (a, b, j) +
              V (WP_U6a.spurStep Q V s (a, b, j))))) =
            (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) * (c + Q.certOp V s) := by
          have e : ∑ a, ∑ b, ∑ j : Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val
              (Jv n).val) * (WP_U6a.innovW Q s (a, b, j) * (c + (WP_U6a.spurCost Q V s (a, b, j) +
                V (WP_U6a.spurStep Q V s (a, b, j))))) =
              (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) * ∑ x, WP_U6a.innovW Q s x *
                (c + (WP_U6a.spurCost Q V s x + V (WP_U6a.spurStep Q V s x))) := by
            rw [WP_U6a.sum_innov, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
          rw [e]
          congr 1
          rw [Finset.sum_congr rfl fun x _ => mul_add .., Finset.sum_add_distrib,
            ← Finset.sum_mul, WP_U6a.sum_innovW, one_mul, WP_U6a.sum_innovW_mul]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (prod_rowWAt_nonneg Q gs ys Jv)
        linarith [hcert s]
      refine (Finset.sum_le_sum fun Jv _ => hJv Jv).trans (le_of_eq ?_)
      simp_rw [mul_add (∏ n : Fin M, rowWAt Q gs ys _ _), Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_prod_rowWAt Q, one_mul]
    calc _ ≤ WP_U3.wordMean Q.G (Q.w - 1 + M) (fun gs ys =>
          (∑ Jv : Fin M → Fin (Q.P.Nθ + 2), (∏ n : Fin M, rowWAt Q gs ys n.val (Jv n).val) *
            (costSum Q V gs ys (runJ Q (stepJ Q M Jv)) M +
              V (runState Q V gs ys (runJ Q (stepJ Q M Jv)) M))) + g) :=
          WP_U3.wordMean_mono _ _ hstep
      _ = _ + g := by rw [WP_U3.wordMean_add, WP_U3.wordMean_const]
      _ ≤ _ := by push_cast; linarith

/-- **The chain bound with spurs** (Step 3 of the proof of Proposition 9.16): the mean over the
words of the cost bounds of the first `M` steps is at most `M g + 2 ∑ |V|`. -/
theorem chainW_cost_le {g : ℝ} (hcert : ∀ s, Q.certOp V s ≤ V s + g) (M : ℕ) :
    chainW Q M (fun gs ys Js => costSum Q V gs ys Js M) ≤ M * g + 2 * ∑ s, |V s| := by
  have h := chainW_le Q V hcert M
  rw [chainW_add] at h
  have hV : ∀ s, |V s| ≤ ∑ s, |V s| := fun s =>
    Finset.single_le_sum (f := fun s => |V s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s)
  have h1 : -∑ s, |V s| ≤ chainW Q M (fun gs ys Js => V (runState Q V gs ys Js M)) := by
    rw [← chainW_const Q M (-∑ s, |V s|)]
    refine chainW_mono Q M fun gs ys Js => ?_
    have h3 := neg_abs_le (V (runState Q V gs ys Js M))
    have h4 := hV (runState Q V gs ys Js M)
    linarith
  have h2 : WP_U3.wordMean Q.G (Q.w - 1) (fun gs ys => V (runState Q V gs ys (fun _ => 0) 0)) ≤
      ∑ s, |V s| := by
    rw [← WP_U3.wordMean_const Q.G (Q.w - 1) (∑ s, |V s|)]
    exact WP_U3.wordMean_mono _ _ fun gs ys => (le_abs_self _).trans (hV _)
  linarith

end

end TSPConstant.WP_U6c
