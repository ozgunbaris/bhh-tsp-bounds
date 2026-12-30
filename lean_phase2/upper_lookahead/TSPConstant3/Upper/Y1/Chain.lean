/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 4: the chain bound (Steps 2 and 3 of the proof
of Proposition Y1.11, the revelation analogue of phase 1's `Spur/StripSpur/Chain.lean`).

The decision configurations form a Markov chain with the transition `π(κ | c)` (Lemma Y1.8, the
one-revelation identity) and the spur classes are independent given them with the laws `spurWY`
(Lemma Y1.5). Here both are weights of finite sums:

* `chainE p0 m F`: the mean of `F` over the initial configuration (law `p0`) and the first `m`
  decision configurations, with the weights `p0 c ∏ π(κ_k | c_k)`;
* `jMean κs m F`: the mean of `F` over the first `m` spur classes, with the weights `∏ spurWY`.

`chain_le`: under (Y1) at every decision state, the mean of the cost bounds `estY` of the first `m`
steps of the rule (`Y1/Run.lean`) is at most `m g + 2 ∑ |V|`. The step identity `sum_spurWY_est`
says that the mean over the spur class of the cost bound plus `V` of the next state is the bracket
`termY` of (Y1) (the rule minimises it), and `chainE_succ` is the one-revelation identity.
-/
import TSPConstant3.Upper.Y1.Run

open MeasureTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-! ## Words and their extensions -/

/-- A fixed decision configuration (the value of a word beyond its length). -/
def dflt : Q.R.DConf := (fun i => ⟨0, (Q.R.Gy i).Ny_pos⟩, fun i => ⟨0, (Q.R.Gg i).Ng_pos⟩)

/-- A word of decision configurations as a sequence. -/
def extD {m : ℕ} (ks : Fin m → Q.R.DConf) : ℕ → Q.R.DConf :=
  fun k => if h : k < m then ks ⟨k, h⟩ else dflt Q

/-- A word of spur classes as a sequence. -/
def extJ {m : ℕ} (Jv : Fin m → Fin (Q.P.Nθ + 2)) : ℕ → ℕ :=
  fun k => if h : k < m then (Jv ⟨k, h⟩).val else 0

theorem extD_snoc {m : ℕ} (ks : Fin m → Q.R.DConf) (κ : Q.R.DConf) :
    extD Q (Fin.snoc (α := fun _ => Q.R.DConf) ks κ) = Function.update (extD Q ks) m κ := by
  funext k
  unfold extD
  rcases lt_trichotomy k m with h | rfl | h
  · rw [dif_pos (by omega), Function.update_of_ne (by omega), dif_pos h]
    have : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, h⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · rw [dif_pos (by omega), Function.update_self]
    have : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [this, Fin.snoc_last]
  · rw [dif_neg (by omega), Function.update_of_ne (by omega), dif_neg (by omega)]

theorem extJ_snoc {m : ℕ} (Jv : Fin m → Fin (Q.P.Nθ + 2)) (j : Fin (Q.P.Nθ + 2)) :
    extJ Q (Fin.snoc (α := fun _ => Fin (Q.P.Nθ + 2)) Jv j) =
      Function.update (extJ Q Jv) m j.val := by
  funext k
  unfold extJ
  rcases lt_trichotomy k m with h | rfl | h
  · rw [dif_pos (by omega), Function.update_of_ne (by omega), dif_pos h]
    have : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, h⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · rw [dif_pos (by omega), Function.update_self]
    have : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [this, Fin.snoc_last]
  · rw [dif_neg (by omega), Function.update_of_ne (by omega), dif_neg (by omega)]

/-! ## The mean over the spur classes -/

/-- The mean of `F` over the first `m` spur classes: independent, the class `k` with the law
`spurWY (κs k)`. -/
def jMean (κs : ℕ → Q.R.DConf) (m : ℕ) (F : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ Jv : Fin m → Fin (Q.P.Nθ + 2), (∏ k : Fin m, Q.P.spurWY (κs k) (Jv k).val) * F (extJ Q Jv)

theorem jMean_succ (κs : ℕ → Q.R.DConf) (m : ℕ) (F : (ℕ → ℕ) → ℝ) :
    jMean Q κs (m + 1) F = jMean Q κs m fun Js =>
      ∑ j : Fin (Q.P.Nθ + 2), Q.P.spurWY (κs m) j.val * F (Function.update Js m j.val) := by
  unfold jMean
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin (Q.P.Nθ + 2)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun Jv _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    extJ_snoc]
  simp only [Fin.val_last, Fin.coe_castSucc]
  ring

theorem jMean_add (κs : ℕ → Q.R.DConf) (m : ℕ) (F G : (ℕ → ℕ) → ℝ) :
    jMean Q κs m (fun Js => F Js + G Js) = jMean Q κs m F + jMean Q κs m G := by
  unfold jMean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

theorem jMean_weight_nonneg (κs : ℕ → Q.R.DConf) {m : ℕ} (Jv : Fin m → Fin (Q.P.Nθ + 2)) :
    0 ≤ ∏ k : Fin m, Q.P.spurWY (κs k) (Jv k).val :=
  Finset.prod_nonneg fun k _ => Q.P.spurWY_nonneg _ _

theorem jMean_mono (κs : ℕ → Q.R.DConf) (m : ℕ) {F G : (ℕ → ℕ) → ℝ} (h : ∀ Js, F Js ≤ G Js) :
    jMean Q κs m F ≤ jMean Q κs m G :=
  Finset.sum_le_sum fun Jv _ => mul_le_mul_of_nonneg_left (h _) (jMean_weight_nonneg Q κs Jv)

theorem jMean_const (κs : ℕ → Q.R.DConf) (m : ℕ) (a : ℝ) : jMean Q κs m (fun _ => a) = a := by
  induction m with
  | zero => simp [jMean]
  | succ m ih =>
    rw [jMean_succ]
    simp_rw [← Finset.sum_mul, Q.P.sum_spurWY_fin, one_mul]
    exact ih

theorem jMean_const_add (κs : ℕ → Q.R.DConf) (m : ℕ) (F : (ℕ → ℕ) → ℝ) (a : ℝ) :
    jMean Q κs m (fun Js => F Js + a) = jMean Q κs m F + a := by
  rw [jMean_add, jMean_const]

/-- `jMean` of a function that reads only the first `m` spur classes, over more classes. -/
theorem jMean_of_le (κs : ℕ → Q.R.DConf) {m : ℕ} (F : (ℕ → ℕ) → ℝ)
    (hF : ∀ Js Js', (∀ k < m, Js k = Js' k) → F Js = F Js') :
    ∀ m', m ≤ m' → jMean Q κs m' F = jMean Q κs m F := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => rfl
  | succ m' hm' ih =>
    rw [jMean_succ, ← ih]
    congr 1
    funext Js
    have : ∀ j : Fin (Q.P.Nθ + 2), F (Function.update Js m' j.val) = F Js := fun j =>
      hF _ _ fun k hk => Function.update_of_ne (by omega) _ _
    simp_rw [this, ← Finset.sum_mul, Q.P.sum_spurWY_fin, one_mul]

/-- `jMean` over `m` classes reads only the first `m` configurations. -/
theorem jMean_congr {κs κs' : ℕ → Q.R.DConf} {m : ℕ} (h : ∀ k < m, κs k = κs' k)
    {F G : (ℕ → ℕ) → ℝ} (hFG : ∀ Js, F Js = G Js) : jMean Q κs m F = jMean Q κs' m G := by
  unfold jMean
  refine Finset.sum_congr rfl fun Jv _ => ?_
  rw [hFG]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [h k.val k.isLt]

theorem jMean_sum (κs : ℕ → Q.R.DConf) (m : ℕ) {ι : Type*} (s : Finset ι) (F : ι → (ℕ → ℕ) → ℝ) :
    jMean Q κs m (fun Js => ∑ i ∈ s, F i Js) = ∑ i ∈ s, jMean Q κs m (F i) := by
  unfold jMean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Jv _ => ?_
  rw [Finset.mul_sum]

theorem jMean_mul_left (κs : ℕ → Q.R.DConf) (m : ℕ) (a : ℝ) (F : (ℕ → ℕ) → ℝ) :
    jMean Q κs m (fun Js => a * F Js) = a * jMean Q κs m F := by
  unfold jMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## The mean over the decision configurations -/

/-- The cell configuration of the state before the step `n`. -/
def cfgAt (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) : ℕ → Q.R.Config
  | 0 => c0
  | n + 1 => Q.R.shift (κs n)

theorem runStateY_snd_eq (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) :
    ∀ n, (runStateY Q V c0 κs Js n).2 = cfgAt Q c0 κs n
  | 0 => rfl
  | _ + 1 => rfl

theorem cfgAt_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {n : ℕ}
    (h : ∀ k < n, κs k = κs' k) : cfgAt Q c0 κs n = cfgAt Q c0 κs' n := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg Q.R.shift (h n (by omega))

/-- The mean of `F` over the initial configuration (law `p0`) and the first `m` decision
configurations, with the revelation weights. -/
def chainE (p0 : Q.R.Config → ℝ) (m : ℕ) (F : Q.R.Config → (ℕ → Q.R.DConf) → ℝ) : ℝ :=
  ∑ c : Q.R.Config, ∑ ks : Fin m → Q.R.DConf,
    (p0 c * ∏ k : Fin m, Q.R.revW (cfgAt Q c (extD Q ks) k) (ks k)) * F c (extD Q ks)

/-- **The one-revelation identity** for the weights (Lemma Y1.8): the mean over `m + 1`
configurations is the mean over `m` of the mean of the next one with the weights `π(· | c_m)`. -/
theorem chainE_succ (p0 : Q.R.Config → ℝ) (m : ℕ) (F : Q.R.Config → (ℕ → Q.R.DConf) → ℝ) :
    chainE Q p0 (m + 1) F = chainE Q p0 m fun c κs =>
      ∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q c κs m) κ * F c (Function.update κs m κ) := by
  unfold chainE
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Q.R.DConf).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun ks _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    extD_snoc]
  have hc : ∀ k : Fin m, cfgAt Q c (Function.update (extD Q ks) m κ) (Fin.castSucc k).val =
      cfgAt Q c (extD Q ks) k.val := fun k =>
    cfgAt_congr Q fun i hi => Function.update_of_ne (by have := k.isLt; simp at hi; omega) _ _
  have hm : cfgAt Q c (Function.update (extD Q ks) m κ) (Fin.last m).val = cfgAt Q c (extD Q ks) m :=
    cfgAt_congr Q fun i hi => Function.update_of_ne (by simp at hi; omega) _ _
  simp_rw [hc, hm]
  ring

theorem chainE_add (p0 : Q.R.Config → ℝ) (m : ℕ) (F G : Q.R.Config → (ℕ → Q.R.DConf) → ℝ) :
    chainE Q p0 m (fun c κs => F c κs + G c κs) = chainE Q p0 m F + chainE Q p0 m G := by
  unfold chainE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

theorem chainE_weight_nonneg {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) {m : ℕ} (c : Q.R.Config)
    (ks : Fin m → Q.R.DConf) :
    0 ≤ p0 c * ∏ k : Fin m, Q.R.revW (cfgAt Q c (extD Q ks) k) (ks k) :=
  mul_nonneg (hp0 c) (Finset.prod_nonneg fun k _ => Q.R.revW_nonneg _ _)

theorem chainE_mono {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (m : ℕ)
    {F G : Q.R.Config → (ℕ → Q.R.DConf) → ℝ} (h : ∀ c κs, F c κs ≤ G c κs) :
    chainE Q p0 m F ≤ chainE Q p0 m G :=
  Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ks _ =>
    mul_le_mul_of_nonneg_left (h _ _) (chainE_weight_nonneg Q hp0 c ks)

theorem chainE_const {p0 : Q.R.Config → ℝ} (hp1 : ∑ c, p0 c = 1) (m : ℕ) (a : ℝ) :
    chainE Q p0 m (fun _ _ => a) = a := by
  induction m with
  | zero =>
    unfold chainE
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, mul_one]
    rw [← Finset.sum_mul, hp1, one_mul]
  | succ m ih =>
    rw [chainE_succ]
    simp_rw [← Finset.sum_mul, Q.R.sum_revW, one_mul]
    exact ih

/-- `chainE` of a function that reads only the first `m` configurations, over more. -/
theorem chainE_of_le (p0 : Q.R.Config → ℝ) {m : ℕ} (F : Q.R.Config → (ℕ → Q.R.DConf) → ℝ)
    (hF : ∀ c κs κs', (∀ k < m, κs k = κs' k) → F c κs = F c κs') :
    ∀ m', m ≤ m' → chainE Q p0 m' F = chainE Q p0 m F := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => rfl
  | succ m' hm' ih =>
    rw [chainE_succ, ← ih]
    congr 1
    funext c κs
    have : ∀ κ, F c (Function.update κs m' κ) = F c κs := fun κ =>
      hF _ _ _ fun k hk => Function.update_of_ne (by omega) _ _
    simp_rw [this, ← Finset.sum_mul, Q.R.sum_revW, one_mul]

theorem chainE_sum (p0 : Q.R.Config → ℝ) (m : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → Q.R.Config → (ℕ → Q.R.DConf) → ℝ) :
    chainE Q p0 m (fun c κs => ∑ i ∈ s, F i c κs) = ∑ i ∈ s, chainE Q p0 m (F i) := by
  unfold chainE
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

/-! ## The cost bound of a step and the step identity -/

/-- The cost bound of one step: `c̄(κ, σ)` of the choice, plus `θ_J` with the spur. -/
def estY (s : Q.State) (κ : Q.R.DConf) (J : ℕ) : ℝ :=
  Q.choiceCostY κ (stepChoiceY Q V s κ J).1 + if (spurNowY Q V s κ J).isSome then Q.P.θ J else 0

/-- The cost bound of the step `n` of the run. -/
def runEstY (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf) (Js : ℕ → ℕ) (n : ℕ) : ℝ :=
  estY Q V (runStateY Q V c0 κs Js n) (κs n) (Js n)

/-- **The step identity** (Step 2 of the proof of Proposition Y1.11): the mean over the spur class
(law `spurWY κ`) of the cost bound of the step plus `V` of the next state is the bracket of (Y1),
minimised over the threshold index and the choices. -/
theorem sum_spurWY_est (s : Q.State) (κ : Q.R.DConf) :
    ∑ j : Fin (Q.P.Nθ + 2), Q.P.spurWY κ j.val * (estY Q V s κ j.val + V (stepY Q V s κ j.val)) =
      Q.termY V s κ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Q.P.spurWY κ j * (estY Q V s κ j + V (stepY Q V s κ j)))]
  rcases hf : Q.A.spurTo s.1 with _ | f'
  · have hn : ∀ j, spurNowY Q V s κ j = none := fun j => spurNowY_eq_none Q V j (Or.inl hf)
    have he : ∀ j, estY Q V s κ j + V (stepY Q V s κ j) = Q.bestValueY V s.1 κ := by
      intro j
      unfold estY stepY stepChoiceY
      rw [hn j]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
      exact bestChoiceY_value Q V s.1 κ
    simp_rw [he, ← Finset.sum_mul, Q.P.sum_spurWY, one_mul]
    unfold RevProblem.termY
    rw [hf]
  rcases hρ : Q.P.rowY κ with _ | ρ
  · have hn : ∀ j, spurNowY Q V s κ j = none := fun j => spurNowY_eq_none Q V j (Or.inr hρ)
    have he : ∀ j, estY Q V s κ j + V (stepY Q V s κ j) = Q.bestValueY V s.1 κ := by
      intro j
      unfold estY stepY stepChoiceY
      rw [hn j]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
      exact bestChoiceY_value Q V s.1 κ
    simp_rw [he, ← Finset.sum_mul, Q.P.sum_spurWY, one_mul]
    unfold RevProblem.termY
    rw [hf, hρ]
  have he : ∀ j, estY Q V s κ j + V (stepY Q V s κ j) =
      if 1 ≤ j ∧ j ≤ bestJY Q V s κ f' then Q.P.θ j + Q.bestValueY V f' κ
      else Q.bestValueY V s.1 κ := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ bestJY Q V s κ f'
    · have hs : spurNowY Q V s κ j = some f' := by rw [spurNowY_of_some Q V hf hρ j, if_pos hj]
      unfold estY stepY stepChoiceY
      rw [hs, if_pos hj]
      simp only [Option.isSome_some, ite_true]
      rw [← bestChoiceY_value Q V f' κ]
      ring
    · have hs : spurNowY Q V s κ j = none := by rw [spurNowY_of_some Q V hf hρ j, if_neg hj]
      unfold estY stepY stepChoiceY
      rw [hs, if_neg hj]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
      exact bestChoiceY_value Q V s.1 κ
  simp_rw [he]
  rw [Q.P.sum_spurWY_mul κ (bestJY_le Q V s κ f')]
  have h1 := bracketY_bestJY Q V s κ f'
  unfold bracketY at h1
  unfold RevProblem.termY
  rw [hf, hρ]
  dsimp only
  rw [← h1]

/-! ## Dependence of the run on the first steps -/

theorem runStateY_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {Js Js' : ℕ → ℕ} :
    ∀ n, (∀ k < n, κs k = κs' k) → (∀ k < n, Js k = Js' k) →
      runStateY Q V c0 κs Js n = runStateY Q V c0 κs' Js' n
  | 0, _, _ => rfl
  | n + 1, hκ, hJ => by
    change stepY Q V (runStateY Q V c0 κs Js n) (κs n) (Js n) =
      stepY Q V (runStateY Q V c0 κs' Js' n) (κs' n) (Js' n)
    rw [runStateY_congr n (fun k hk => hκ k (by omega)) (fun k hk => hJ k (by omega)),
      hκ n (by omega), hJ n (by omega)]

theorem runEstY_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {Js Js' : ℕ → ℕ} {n : ℕ}
    (hκ : ∀ k ≤ n, κs k = κs' k) (hJ : ∀ k ≤ n, Js k = Js' k) :
    runEstY Q V c0 κs Js n = runEstY Q V c0 κs' Js' n := by
  unfold runEstY
  rw [runStateY_congr Q V n (fun k hk => hκ k hk.le) (fun k hk => hJ k hk.le), hκ n le_rfl,
    hJ n le_rfl]

/-! ## The chain bound -/

/-- The mean of `V` of the state before the step `n`. -/
def valMean (p0 : Q.R.Config → ℝ) (n : ℕ) : ℝ :=
  chainE Q p0 n fun c κs => jMean Q κs n fun Js => V (runStateY Q V c κs Js n)

/-- The mean of the cost bound of the step `n`. -/
def estMean (p0 : Q.R.Config → ℝ) (n : ℕ) : ℝ :=
  chainE Q p0 (n + 1) fun c κs => jMean Q κs (n + 1) fun Js => runEstY Q V c κs Js n

/-- **One step of the chain** (Steps 2 and 3 of the proof of Proposition Y1.11): under (Y1) at
every decision state, the mean of the cost bound of the step `n` plus the mean of `V` after it is
at most the mean of `V` before it plus `g`. -/
theorem estMean_add_valMean_le {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (hp1 : ∑ c, p0 c = 1)
    {g : ℝ} (hcert : ∀ s, Q.certOpY V s ≤ V s + g) (n : ℕ) :
    estMean Q V p0 n + valMean Q V p0 (n + 1) ≤ valMean Q V p0 n + g := by
  unfold estMean valMean
  rw [← chainE_add]
  simp_rw [← jMean_add]
  -- sum out the spur class of the step `n`
  have h1 : ∀ c κs, jMean Q κs (n + 1) (fun Js => runEstY Q V c κs Js n +
      V (runStateY Q V c κs Js (n + 1))) =
      jMean Q κs n fun Js => Q.termY V (runStateY Q V c κs Js n) (κs n) := by
    intro c κs
    rw [jMean_succ]
    congr 1
    funext Js
    rw [← sum_spurWY_est Q V (runStateY Q V c κs Js n) (κs n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : runStateY Q V c κs (Function.update Js n j.val) n = runStateY Q V c κs Js n :=
      runStateY_congr Q V n (fun _ _ => rfl) fun k hk => Function.update_of_ne (by omega) _ _
    unfold runEstY
    rw [Function.update_self]
    rw [show runStateY Q V c κs (Function.update Js n ↑j) (n + 1) = stepY Q V
      (runStateY Q V c κs (Function.update Js n ↑j) n) (κs n) (Function.update Js n ↑j n) from rfl,
      Function.update_self, hs]
  simp_rw [h1]
  -- the one-revelation identity
  rw [chainE_succ]
  have h2 : ∀ c κs, (∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q c κs n) κ *
      jMean Q (Function.update κs n κ) n fun Js =>
        Q.termY V (runStateY Q V c (Function.update κs n κ) Js n) (Function.update κs n κ n)) =
      jMean Q κs n fun Js => Q.certOpY V (runStateY Q V c κs Js n) := by
    intro c κs
    have h3 : ∀ κ, jMean Q (Function.update κs n κ) n (fun Js =>
        Q.termY V (runStateY Q V c (Function.update κs n κ) Js n) (Function.update κs n κ n)) =
        jMean Q κs n fun Js => Q.termY V (runStateY Q V c κs Js n) κ := by
      intro κ
      refine jMean_congr Q (m := n) (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) κ κs)
        fun Js => ?_
      rw [Function.update_self, runStateY_congr Q V n
        (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) κ κs) fun _ _ => rfl]
    simp_rw [h3, ← jMean_mul_left]
    rw [← jMean_sum]
    refine jMean_congr Q (fun _ _ => rfl) fun Js => ?_
    unfold RevProblem.certOpY
    rw [runStateY_snd_eq]
  simp_rw [h2]
  calc chainE Q p0 n (fun c κs => jMean Q κs n fun Js => Q.certOpY V (runStateY Q V c κs Js n))
      ≤ chainE Q p0 n (fun c κs => jMean Q κs n fun Js => V (runStateY Q V c κs Js n) + g) :=
        chainE_mono Q hp0 n fun c κs => jMean_mono Q κs n fun Js => hcert _
    _ = _ := by
        simp_rw [jMean_const_add]
        rw [chainE_add, chainE_const Q hp1]

theorem chainE_jMean_le {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (hp1 : ∑ c, p0 c = 1)
    (n : ℕ) {F : Q.R.Config → (ℕ → Q.R.DConf) → (ℕ → ℕ) → ℝ} {a : ℝ} (h : ∀ c κs Js, F c κs Js ≤ a) :
    chainE Q p0 n (fun c κs => jMean Q κs n (F c κs)) ≤ a := by
  calc _ ≤ chainE Q p0 n (fun _ _ => a) := chainE_mono Q hp0 n fun c κs => by
          rw [← jMean_const Q κs n a]
          exact jMean_mono Q κs n fun Js => h c κs Js
    _ = a := chainE_const Q hp1 n a

theorem le_chainE_jMean {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (hp1 : ∑ c, p0 c = 1)
    (n : ℕ) {F : Q.R.Config → (ℕ → Q.R.DConf) → (ℕ → ℕ) → ℝ} {a : ℝ} (h : ∀ c κs Js, a ≤ F c κs Js) :
    a ≤ chainE Q p0 n (fun c κs => jMean Q κs n (F c κs)) := by
  calc a = chainE Q p0 n (fun _ _ => a) := (chainE_const Q hp1 n a).symm
    _ ≤ _ := chainE_mono Q hp0 n fun c κs => by
          rw [← jMean_const Q κs n a]
          exact jMean_mono Q κs n fun Js => h c κs Js

theorem abs_valMean_le {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (hp1 : ∑ c, p0 c = 1) (n : ℕ) :
    |valMean Q V p0 n| ≤ ∑ s, |V s| := by
  have hV : ∀ s, |V s| ≤ ∑ s, |V s| := fun s =>
    Finset.single_le_sum (f := fun s => |V s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s)
  unfold valMean
  rw [abs_le]
  constructor
  · refine le_chainE_jMean Q hp0 hp1 n fun c κs Js => ?_
    have h1 := hV (runStateY Q V c κs Js n)
    have h2 := neg_abs_le (V (runStateY Q V c κs Js n))
    linarith
  · exact chainE_jMean_le Q hp0 hp1 n fun c κs Js => (le_abs_self _).trans (hV _)

/-- **The chain bound** (Step 3 of the proof of Proposition Y1.11): under (Y1) at every decision
state, the means of the cost bounds of the first `m` steps sum to at most `m g + 2 ∑ |V|`. -/
theorem sum_estMean_le {p0 : Q.R.Config → ℝ} (hp0 : ∀ c, 0 ≤ p0 c) (hp1 : ∑ c, p0 c = 1)
    {g : ℝ} (hcert : ∀ s, Q.certOpY V s ≤ V s + g) (m : ℕ) :
    ∑ n ∈ range m, estMean Q V p0 n ≤ m * g + 2 * ∑ s, |V s| := by
  have hstep := estMean_add_valMean_le Q V hp0 hp1 hcert
  have htel : ∀ m, ∑ n ∈ range m, estMean Q V p0 n ≤
      m * g + valMean Q V p0 0 - valMean Q V p0 m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hstep m
      push_cast
      linarith
  have h0 := abs_valMean_le Q V hp0 hp1 0
  have hm := abs_valMean_le Q V hp0 hp1 m
  have := htel m
  rw [abs_le] at h0 hm
  linarith [h0.2, hm.1]

/-- The mean of the cost bounds of the first `m` steps over `m` configurations and classes is the
sum of the means `estMean` (each step reads only its own past). -/
theorem chainE_sum_est (p0 : Q.R.Config → ℝ) (m : ℕ) :
    chainE Q p0 m (fun c κs => jMean Q κs m fun Js => ∑ n ∈ range m, runEstY Q V c κs Js n) =
      ∑ n ∈ range m, estMean Q V p0 n := by
  simp_rw [jMean_sum]
  rw [chainE_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  unfold estMean
  have hJ : ∀ c κs, jMean Q κs m (fun Js => runEstY Q V c κs Js n) =
      jMean Q κs (n + 1) (fun Js => runEstY Q V c κs Js n) := fun c κs =>
    jMean_of_le Q κs _ (fun Js Js' h => runEstY_congr Q V (fun _ _ => rfl)
      fun k hk => h k (by omega)) m hn'
  simp_rw [hJ]
  refine chainE_of_le Q p0 _ (fun c κs κs' h => ?_) m hn'
  exact jMean_congr Q (fun k hk => h k hk) fun Js =>
    runEstY_congr Q V (fun k hk => h k (by omega)) fun _ _ => rfl

end Y1

end

end TSPConstant3
