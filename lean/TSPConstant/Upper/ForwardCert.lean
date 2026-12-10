/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.EdgeBound

/-!
# The forward certificate

The chain of Definition 9.10 (`ub:def:chain`, paper:3388-3405) and the bound that the
certificate (9.1) (`ub:eq:cert`, paper:3046-3048) gives for it, Step 3 of the proof of
Proposition 9.16 (`ub:prop:spurstrip`, paper:3741-3754) without spurs. Owned by WP-U3 (BLUEPRINT.md
Section 4.3); the file has no frozen declaration. All declarations are in the namespace
`TSPConstant.WP_U3`.

* `Rule Q`: a rule of window `w` (Definition 9.9, `ub:def:rule`), an allowed choice of the frontier
  state of `s` for every state `s` and every pair `(a, b)` of a gap class and a height class.
  `Rule.next` is the map `Φ` and `Rule.cost` the cost bound `c̄` of Definition 9.10;
  `Rule.Certifies V g` is the certificate (9.1).
* `timeConfig`, `Rule.state`, `Rule.runCost`: the run of a rule on the class sequence of a strip
  of the late family (paper:3352). The sequence `gs` gives the class `gs l` of the gap between the
  vertices `l` and `l + 1`, the sequence `ys` the class `ys k` of the height of the vertex `k`
  (vertex `k` is the paper's point `P_{k+1}`). The run starts at the time `n₀ = w` with the frontier
  state `A.start` and the classes of the vertices `0, ..., w - 1`; its arrival `m` brings the vertex
  `w + m` with the classes `gs (w - 1 + m)` and `ys (w + m)`, and `Rule.runCost gs ys M` is the sum
  of the cost bounds of the first `M` arrivals.
* `wordMean G K F`: the mean of `F` over the class words of a strip with `K` gaps and `K + 1`
  heights, with the weights `∏ p_{a_l} ∏ π_{b_k}` of the class laws (paper:3131-3135); the classes
  are independent with these laws by Lemma 9.2 (`ub:lem:strip`).
* `Rule.wordMean_runCost_add_le`: the chain bound (paper:3749-3752): the mean of the cost bound of
  `M` arrivals plus `V` of the last state is at most the mean of `V` of the first state plus `M g`.
  `Rule.wordMean_runCost_le`: the mean of the cost bound of `M` arrivals is at most
  `M g + 2 ∑ |V|`, with no sign condition on `V` or `g`.
* `bestRule Q V`, `bestRule_certifies`: the rule of the minimising choices satisfies (9.1) when the
  minimised form of (9.1), the hypothesis of `expectedTourLength_div_sqrt_le_of_cert_noSpur`
  (`Upper/Coupling`), holds; `Rule.hcert_of_certifies`: (9.1) for any rule gives the minimised
  form; `certOp_eq_of_ke_zero`: without side classes (`k_e = 0`) the operator `certOp` of
  `Upper/Statements` is the left side of the minimised form, so the certificate (9.3) is (9.1)
  (proof of Theorem 9.1(a), paper:3854-3859).
-/

open Finset

namespace TSPConstant

namespace WP_U3

noncomputable section

/-- A rule of window `w` (Definition 9.9, `ub:def:rule`, paper:3376-3382): an allowed choice of
the frontier state of `s`, with the frontier state that it leads to, for every state `s` and every
pair `(a, b)` of a gap class and a height class. -/
structure Rule (Q : SpurProblem) where
  choice : Q.State → Fin Q.G.Ng → Fin Q.G.Ny → List (Edge Q.w) × Q.A.F
  choice_mem : ∀ s a b, choice s a b ∈ Q.A.trans s.1

variable {Q : SpurProblem}

namespace Rule

variable (σ : Rule Q)

/-- The next state `Φ(s, a, b)` of Definition 9.10 (paper:3390-3393). -/
def next (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : Q.State :=
  ((σ.choice s a b).2, Q.nextConfig s.2 a b)

/-- The cost bound `c̄(s, a, b)` of Definition 9.10 (paper:3395-3398). -/
def cost (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : ℝ :=
  Q.choiceCost s.2 a b (σ.choice s a b).1

/-- The certificate (9.1) (`ub:eq:cert`, paper:3046-3048) for the rule `σ`, the table `V` and the
number `g`. -/
def Certifies (V : Q.State → ℝ) (g : ℝ) : Prop :=
  ∀ s, ∑ a, ∑ b, Q.G.pGap a * Q.G.pHeight b * (σ.cost s a b + V (σ.next s a b)) ≤ V s + g

end Rule

variable (Q) in
/-- The class configuration when the vertices `0, ..., t` have arrived (Definition 9.9): the
label index `i` is the vertex `t - i`, with height class `ys (t - i)`, and the gap between the label
indices `k` and `k + 1` is the gap `t - 1 - k`. -/
def timeConfig (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (t : ℕ) : Q.Config :=
  (fun k => gs (t - 1 - k.val), fun i => ys (t - i.val))

/-- The gap classes `γ_n` of Definition 9.10 at the arrival of the vertex `t + 1`: `γ_n` is the
class of the gap `t - n`. -/
theorem gammaOf_timeConfig (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (t : ℕ) (n : Fin Q.w) :
    Q.gammaOf (timeConfig Q gs ys t) (gs t) n = gs (t - n.val) := by
  unfold SpurProblem.gammaOf timeConfig
  by_cases hn : n.val = 0
  · rw [dite_eq_left hn, hn, Nat.sub_zero]
  · rw [dite_eq_right hn]
    change gs (t - 1 - (n.val - 1)) = gs (t - n.val)
    congr 1
    omega

/-- The height classes `η_n` of Definition 9.10 at the arrival of the vertex `t + 1`: `η_n` is the
class of the height of the vertex `t + 1 - n`, the present vertex `n`. -/
theorem etaOf_timeConfig (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (t : ℕ)
    (n : Fin (Q.w + 1)) :
    Q.etaOf (timeConfig Q gs ys t) (ys (t + 1)) n = ys (t + 1 - n.val) := by
  unfold SpurProblem.etaOf timeConfig
  by_cases hn : n.val = 0
  · rw [dite_eq_left hn, hn, Nat.sub_zero]
  · rw [dite_eq_right hn]
    change ys (t - (n.val - 1)) = ys (t + 1 - n.val)
    congr 1
    omega

/-- The class configuration of `Φ` (paper:3391) after the arrival of the vertex `t + 1`. -/
theorem nextConfig_timeConfig (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (t : ℕ) :
    Q.nextConfig (timeConfig Q gs ys t) (gs t) (ys (t + 1)) = timeConfig Q gs ys (t + 1) := by
  unfold SpurProblem.nextConfig
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · dsimp only
    rw [gammaOf_timeConfig]
    change gs (t - k.val) = gs (t + 1 - 1 - k.val)
    congr 1
  · dsimp only
    rw [etaOf_timeConfig]
    rfl

namespace Rule

variable (σ : Rule Q)

/-- The state `s_{w + m}` of the run of `σ` on the class sequences `gs`, `ys` (paper:3381, :3403):
the start of the late family at the time `n₀ = w` (paper:3352), then one arrival per step; the
arrival `m` brings the vertex `w + m` with the gap class `gs (w - 1 + m)` and the height class
`ys (w + m)`. -/
def state (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) : ℕ → Q.State
  | 0 => (Q.A.start, timeConfig Q gs ys (Q.w - 1))
  | m + 1 => σ.next (state gs ys m) (gs (Q.w - 1 + m)) (ys (Q.w + m))

/-- The sum of the cost bounds `c̄` of the first `M` arrivals of the run. -/
def runCost (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) : ℝ :=
  ∑ m ∈ range M, σ.cost (σ.state gs ys m) (gs (Q.w - 1 + m)) (ys (Q.w + m))

theorem state_zero (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) :
    σ.state gs ys 0 = (Q.A.start, timeConfig Q gs ys (Q.w - 1)) := rfl

theorem state_succ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (m : ℕ) :
    σ.state gs ys (m + 1) = σ.next (σ.state gs ys m) (gs (Q.w - 1 + m)) (ys (Q.w + m)) := rfl

/-- After `m` arrivals the class configuration is that of the vertices `0, ..., w - 1 + m`. -/
theorem state_snd (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) :
    ∀ m, (σ.state gs ys m).2 = timeConfig Q gs ys (Q.w - 1 + m)
  | 0 => rfl
  | m + 1 => by
    rw [state_succ]
    change Q.nextConfig (σ.state gs ys m).2 _ _ = _
    rw [state_snd gs ys m]
    have h : Q.w + m = Q.w - 1 + m + 1 := by have := Q.w_pos; omega
    rw [h, nextConfig_timeConfig]
    rfl

/-- The states up to the arrival `M` depend only on the classes of the vertices
`0, ..., w - 1 + M` (the states are functions of the past classes, paper:3384). -/
theorem state_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {M : ℕ}
    (hg : ∀ l < Q.w - 1 + M, gs l = gs' l) (hy : ∀ k < Q.w + M, ys k = ys' k) :
    ∀ m ≤ M, σ.state gs ys m = σ.state gs' ys' m
  | 0, _ => by
    rw [state_zero, state_zero]
    congr 1
    unfold timeConfig
    refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
    · exact hg _ (by have := k.isLt; omega)
    · exact hy _ (by have := i.isLt; omega)
  | m + 1, hm => by
    rw [state_succ, state_succ, state_congr hg hy m (by omega), hg _ (by omega), hy _ (by omega)]

/-- The cost bound of the first `M` arrivals depends only on the classes of the vertices
`0, ..., w - 1 + M`. -/
theorem runCost_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {M : ℕ}
    (hg : ∀ l < Q.w - 1 + M, gs l = gs' l) (hy : ∀ k < Q.w + M, ys k = ys' k) :
    σ.runCost gs ys M = σ.runCost gs' ys' M := by
  unfold runCost
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [σ.state_congr hg hy m hm.le, hg _ (by omega), hy _ (by omega)]

end Rule

/-! ## Means over the class words -/

/-- A finite word of classes as a sequence, continued by the class `0`. -/
def ext {n N : ℕ} (hN : 0 < N) (f : Fin n → Fin N) : ℕ → Fin N :=
  fun l => if h : l < n then f ⟨l, h⟩ else ⟨0, hN⟩

/-- A word with one more letter changes its sequence at one place. -/
theorem ext_snoc {n N : ℕ} (hN : 0 < N) (f : Fin n → Fin N) (x : Fin N) :
    ext hN (Fin.snoc (α := fun _ => Fin N) f x) = Function.update (ext hN f) n x := by
  funext l
  unfold ext
  rcases lt_trichotomy l n with h | h | h
  · rw [dite_eq_left (by omega), Function.update_of_ne (by omega), dite_eq_left h]
    simp [Fin.snoc, h]
  · subst h
    rw [dite_eq_left (by omega), Function.update_self]
    simp [Fin.snoc]
  · rw [dite_eq_right (by omega), Function.update_of_ne (by omega), dite_eq_right (by omega)]

/-- The mean of `F` over the class words of a strip with `K` gaps and `K + 1` heights, each word
`(gc, hc)` weighted by `∏_l p_{gc l} ∏_k π_{hc k}` (the law of the classes, paper:3131-3135, of
independent gaps and heights, Lemma 9.2). -/
def wordMean (G : StripGrid) (K : ℕ) (F : (ℕ → Fin G.Ng) → (ℕ → Fin G.Ny) → ℝ) : ℝ :=
  ∑ gc : Fin K → Fin G.Ng, ∑ hc : Fin (K + 1) → Fin G.Ny,
    ((∏ l, G.pGap (gc l)) * ∏ k, G.pHeight (hc k)) * F (ext G.Ng_pos gc) (ext G.Ny_pos hc)

theorem sum_prod_pGap (G : StripGrid) (n : ℕ) :
    ∑ gc : Fin n → Fin G.Ng, ∏ l, G.pGap (gc l) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin G.Ng) => G.pGap a)]
  simp [WP_U1.sum_pGap]

theorem sum_prod_pHeight (G : StripGrid) (n : ℕ) :
    ∑ hc : Fin n → Fin G.Ny, ∏ k, G.pHeight (hc k) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin G.Ny) => G.pHeight b)]
  simp [WP_U1.sum_pHeight]

theorem pGap_nonneg (G : StripGrid) (a : Fin G.Ng) : 0 ≤ G.pGap a := ENNReal.toReal_nonneg

theorem pHeight_nonneg (G : StripGrid) (b : Fin G.Ny) : 0 ≤ G.pHeight b := ENNReal.toReal_nonneg

theorem wordMean_mono (G : StripGrid) (K : ℕ) {F F' : (ℕ → Fin G.Ng) → (ℕ → Fin G.Ny) → ℝ}
    (h : ∀ gs ys, F gs ys ≤ F' gs ys) : wordMean G K F ≤ wordMean G K F' := by
  unfold wordMean
  refine Finset.sum_le_sum fun gc _ => Finset.sum_le_sum fun hc _ => ?_
  refine mul_le_mul_of_nonneg_left (h _ _) ?_
  exact mul_nonneg (Finset.prod_nonneg fun l _ => pGap_nonneg G _)
    (Finset.prod_nonneg fun k _ => pHeight_nonneg G _)

theorem wordMean_add (G : StripGrid) (K : ℕ) (F F' : (ℕ → Fin G.Ng) → (ℕ → Fin G.Ny) → ℝ) :
    wordMean G K (fun gs ys => F gs ys + F' gs ys) = wordMean G K F + wordMean G K F' := by
  unfold wordMean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun gc _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun hc _ => ?_
  ring

/-- The weights of the class words sum to `1`. -/
theorem wordMean_const (G : StripGrid) (K : ℕ) (c : ℝ) :
    wordMean G K (fun _ _ => c) = c := by
  unfold wordMean
  have h : ∀ gc : Fin K → Fin G.Ng, ∑ hc : Fin (K + 1) → Fin G.Ny,
      ((∏ l, G.pGap (gc l)) * ∏ k, G.pHeight (hc k)) * c = (∏ l, G.pGap (gc l)) * c := by
    intro gc
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_prod_pHeight, mul_one]
  rw [Finset.sum_congr rfl fun gc _ => h gc, ← Finset.sum_mul, sum_prod_pGap, one_mul]

/-- A sum over the words of length `n + 1`, split at the last letter. -/
theorem sum_snoc {α : Type*} [Fintype α] {n : ℕ} (φ : (Fin (n + 1) → α) → ℝ) :
    ∑ f, φ f = ∑ x : α, ∑ f : Fin n → α, φ (Fin.snoc (α := fun _ => α) f x) := by
  rw [← (Fin.snocEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_snoc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (u : α → ℝ) :
    ∏ l, u (Fin.snoc (α := fun _ => α) f x l) = (∏ l, u (f l)) * u x := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- One more gap and one more height: the mean over the longer words is the mean over the shorter
words of the mean over the classes `(a, b)` of the new gap `K` and the new height `K + 1`, which
are independent of the earlier classes with the law `p_a π_b` (paper:3403-3405). -/
theorem wordMean_succ (G : StripGrid) (K : ℕ) (F : (ℕ → Fin G.Ng) → (ℕ → Fin G.Ny) → ℝ) :
    wordMean G (K + 1) F = wordMean G K (fun gs ys => ∑ a, ∑ b, G.pGap a * G.pHeight b *
      F (Function.update gs K a) (Function.update ys (K + 1) b)) := by
  unfold wordMean
  rw [sum_snoc (n := K)]
  simp_rw [sum_snoc (n := K + 1) (α := Fin G.Ny), prod_snoc, ext_snoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gc _ => ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ## The chain bound (Step 3 of the proof of Proposition 9.16) -/

namespace Rule

variable (σ : Rule Q)

/-- **The chain bound from (9.1)** (Step 3 of the proof of Proposition 9.16, paper:3741-3752,
without spurs): if `σ` satisfies (9.1), the mean over the class words of the cost bound of the
first `M` arrivals plus `V` of the state after them is at most the mean of `V` of the first state
plus `M g`. -/
theorem wordMean_runCost_add_le {V : Q.State → ℝ} {g : ℝ} (hσ : σ.Certifies V g) :
    ∀ M : ℕ, wordMean Q.G (Q.w - 1 + M)
        (fun gs ys => σ.runCost gs ys M + V (σ.state gs ys M)) ≤
      wordMean Q.G (Q.w - 1) (fun gs ys => V (σ.state gs ys 0)) + M * g
  | 0 => by simp [runCost]
  | M + 1 => by
    have hw := Q.w_pos
    have IH := wordMean_runCost_add_le hσ M
    have hK : Q.w - 1 + (M + 1) = Q.w - 1 + M + 1 := rfl
    rw [hK, wordMean_succ]
    have hstep : ∀ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny),
        (∑ a, ∑ b, Q.G.pGap a * Q.G.pHeight b *
          (σ.runCost (Function.update gs (Q.w - 1 + M) a)
              (Function.update ys (Q.w - 1 + M + 1) b) (M + 1) +
            V (σ.state (Function.update gs (Q.w - 1 + M) a)
              (Function.update ys (Q.w - 1 + M + 1) b) (M + 1)))) ≤
        σ.runCost gs ys M + V (σ.state gs ys M) + g := by
      intro gs ys
      have hpre : ∀ (a : Fin Q.G.Ng) (b : Fin Q.G.Ny),
          σ.runCost (Function.update gs (Q.w - 1 + M) a)
              (Function.update ys (Q.w - 1 + M + 1) b) (M + 1) +
            V (σ.state (Function.update gs (Q.w - 1 + M) a)
              (Function.update ys (Q.w - 1 + M + 1) b) (M + 1)) =
          σ.runCost gs ys M + (σ.cost (σ.state gs ys M) a b +
            V (σ.next (σ.state gs ys M) a b)) := by
        intro a b
        have hg : ∀ l < Q.w - 1 + M, Function.update gs (Q.w - 1 + M) a l = gs l :=
          fun l hl => Function.update_of_ne (by omega) _ _
        have hy : ∀ k < Q.w + M, Function.update ys (Q.w - 1 + M + 1) b k = ys k :=
          fun k hk => Function.update_of_ne (by omega) _ _
        have hS := σ.state_congr hg hy M le_rfl
        have hR := σ.runCost_congr hg hy
        have ha : Function.update gs (Q.w - 1 + M) a (Q.w - 1 + M) = a := Function.update_self ..
        have hb : Function.update ys (Q.w - 1 + M + 1) b (Q.w + M) = b := by
          rw [show Q.w + M = Q.w - 1 + M + 1 by omega]
          exact Function.update_self ..
        rw [runCost, Finset.sum_range_succ, ← runCost, hR, state_succ, hS, ha, hb]
        ring
      simp_rw [hpre, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ a, ∑ b, Q.G.pGap a * Q.G.pHeight b * σ.runCost gs ys M = σ.runCost gs ys M := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, WP_U1.sum_pHeight, mul_one, WP_U1.sum_pGap,
          one_mul]
      rw [h1]
      have hc := hσ (σ.state gs ys M)
      simp_rw [mul_add, Finset.sum_add_distrib] at hc
      linarith
    calc _ ≤ wordMean Q.G (Q.w - 1 + M)
          (fun gs ys => σ.runCost gs ys M + V (σ.state gs ys M) + g) := wordMean_mono _ _ hstep
      _ = wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M + V (σ.state gs ys M)) +
          g := by rw [wordMean_add, wordMean_const]
      _ ≤ _ := by push_cast; linarith

/-- The chain bound with the values of `V` bounded by `∑ s, |V s|`: the mean cost bound of the
first `M` arrivals is at most `M g + 2 ∑ |V|` (the paper's `(M - n₀) g + max V` for `V ≥ 0`,
paper:3751). -/
theorem wordMean_runCost_le {V : Q.State → ℝ} {g : ℝ} (hσ : σ.Certifies V g) (M : ℕ) :
    wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M) ≤
      M * g + 2 * ∑ s, |V s| := by
  have h := σ.wordMean_runCost_add_le hσ M
  rw [wordMean_add] at h
  have hV : ∀ s, |V s| ≤ ∑ s, |V s| := fun s =>
    Finset.single_le_sum (f := fun s => |V s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s)
  have h1 : -∑ s, |V s| ≤ wordMean Q.G (Q.w - 1 + M) (fun gs ys => V (σ.state gs ys M)) := by
    rw [← wordMean_const Q.G (Q.w - 1 + M) (-∑ s, |V s|)]
    refine wordMean_mono _ _ fun gs ys => ?_
    have h3 := neg_abs_le (V (σ.state gs ys M))
    have h4 := hV (σ.state gs ys M)
    linarith
  have h2 : wordMean Q.G (Q.w - 1) (fun gs ys => V (σ.state gs ys 0)) ≤ ∑ s, |V s| := by
    rw [← wordMean_const Q.G (Q.w - 1) (∑ s, |V s|)]
    exact wordMean_mono _ _ fun gs ys => (le_abs_self _).trans (hV _)
  linarith

end Rule

/-! ## The rule of the minimising choices -/

/-- The minimum `SpurProblem.listMin` of a function over a non-empty list is a value of the
function on the list. -/
theorem exists_mem_listMin_eq {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (hl : l ≠ []), ∃ x ∈ l, f x = SpurProblem.listMin f l hl
  | [], hl => absurd rfl hl
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨x, hx, hfx⟩ := exists_mem_listMin_eq f (b :: rest) (List.cons_ne_nil _ _)
    change ∃ y ∈ a :: b :: rest, f y = min (f a) (SpurProblem.listMin f (b :: rest) _)
    rcases le_total (f a) (SpurProblem.listMin f (b :: rest) (List.cons_ne_nil _ _)) with h | h
    · exact ⟨a, List.mem_cons_self .., (min_eq_left h).symm⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, by rw [min_eq_right h, hfx]⟩

/-- The minimum `SpurProblem.listMin` is at most every value on the list. -/
theorem listMin_le {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (hl : l ≠ []) (x : α), x ∈ l → SpurProblem.listMin f l hl ≤ f x
  | [], hl, _, _ => absurd rfl hl
  | [a], _, x, hx => by
    rw [List.mem_singleton.mp hx]
    exact le_rfl
  | a :: b :: rest, _, x, hx => by
    change min (f a) (SpurProblem.listMin f (b :: rest) _) ≤ f x
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le f (b :: rest) (List.cons_ne_nil _ _) x hx)

variable (Q) in
/-- The rule that takes, for every state and pair of classes, an allowed choice that minimises
`c̄ + V(Φ)`, as the verified pass does (paper:3872). -/
def bestRule (V : Q.State → ℝ) : Rule Q where
  choice s a b := (exists_mem_listMin_eq
    (fun p : List (Edge Q.w) × Q.A.F => Q.choiceCost s.2 a b p.1 + V (p.2, Q.nextConfig s.2 a b))
    (Q.A.trans s.1) (Q.A.trans_ne s.1)).choose
  choice_mem s a b := (exists_mem_listMin_eq
    (fun p : List (Edge Q.w) × Q.A.F => Q.choiceCost s.2 a b p.1 + V (p.2, Q.nextConfig s.2 a b))
    (Q.A.trans s.1) (Q.A.trans_ne s.1)).choose_spec.1

/-- The choice of `bestRule Q V` attains `bestValue`. -/
theorem bestRule_cost_add (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (bestRule Q V).cost s a b + V ((bestRule Q V).next s a b) = Q.bestValue V s.1 s.2 a b :=
  (exists_mem_listMin_eq
    (fun p : List (Edge Q.w) × Q.A.F => Q.choiceCost s.2 a b p.1 + V (p.2, Q.nextConfig s.2 a b))
    (Q.A.trans s.1) (Q.A.trans_ne s.1)).choose_spec.2

/-- The rule of the minimising choices satisfies (9.1) when the minimised form of (9.1), the
hypothesis of `expectedTourLength_div_sqrt_le_of_cert_noSpur`, holds. -/
theorem bestRule_certifies {V : Q.State → ℝ} {g : ℝ}
    (hcert : ∀ s, ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b ≤ V s + g) :
    (bestRule Q V).Certifies V g := by
  intro s
  simp_rw [bestRule_cost_add]
  exact hcert s

/-- The minimised value is at most the value of the choice of any rule. -/
theorem Rule.bestValue_le (σ : Rule Q) (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng)
    (b : Fin Q.G.Ny) : Q.bestValue V s.1 s.2 a b ≤ σ.cost s a b + V (σ.next s a b) :=
  listMin_le _ (Q.A.trans s.1) (Q.A.trans_ne s.1) _ (σ.choice_mem s a b)

/-- The certificate (9.1) of Theorem 9.1(a) for any rule gives the minimised form, the hypothesis
of `expectedTourLength_div_sqrt_le_of_cert_noSpur`. -/
theorem Rule.hcert_of_certifies (σ : Rule Q) {V : Q.State → ℝ} {g : ℝ} (hσ : σ.Certifies V g) :
    ∀ s, ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b ≤ V s + g := by
  intro s
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (hσ s)
  exact mul_le_mul_of_nonneg_left (σ.bestValue_le V s a b)
    (mul_nonneg (pGap_nonneg _ _) (pHeight_nonneg _ _))

/-- Without side classes (`k_e = 0`) no height class has a direction, so `certOp` is the minimised
left side of (9.1) (proof of Theorem 9.1(a), paper:3854-3859). -/
theorem certOp_eq_of_ke_zero (hke : Q.P.ke = 0) (V : Q.State → ℝ) (s : Q.State) :
    Q.certOp V s = ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b := by
  unfold SpurProblem.certOp
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hdir : ∀ y : Fin Q.G.Ny, Q.P.dir y = 0 := by
    intro y
    unfold SpurParams.dir
    rw [hke, ite_eq_right (by omega), ite_eq_right (by have := y.isLt; omega)]
  have hrow : Q.rowOf s.2 a = none := by
    unfold SpurProblem.rowOf
    simp only [hdir, ite_true]
  unfold SpurProblem.term
  rw [hrow]
  cases Q.A.spurTo s.1 <;> rfl

end

end WP_U3

end TSPConstant
