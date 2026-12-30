/-
Lookahead package (task B1, 16 December 2026): the regression lemma `certOpY_trivial`
(`THEOREM_Y1_v2.md` Section 7.1). The trivial schedule of a phase-1 problem `Q` (no lookahead,
`Ly = Lg = 0`, the classes of `Q` at every age, the cost of `Q`, the bands of the `ke` side classes)
is a `RevProblem` whose operator `certOpY` is the phase-1 operator `certOp`; so the phase-1 and U2
certificates are instances of Theorem Y1, and lean2's CI shard gives a certificate of the trivial
schedule through the new statements (`certOpY_trivial_3x4U2`).

Proof of `certOpY_trivial`: every grid of the schedule is `Q.G`, so a decision configuration `κ` is
compatible with the cell configuration of a phase-1 state `s` exactly when it is `kOf s.2 a b`
(heights `η` and gaps `γ` of Definition 9.10 for the outcome `(a, b)`); the revelation weight of
`kOf s.2 a b` is `pGap a * pHeight b` (every ratio of the product is `1`), the row of `kOf s.2 a b`
is the phase-1 row `rowOf s.2 a` (the bands `[0, t_ke)` and `[t_{Ny-ke}, h)` are unions of classes,
and a class meets the band of the designated class exactly when its direction differs), its pieces
are the phase-1 pieces, and the shift of `kOf s.2 a b` is `nextConfig s.2 a b`.
-/
import TSPConstant3.Upper.Statements
import TSPConstant.Upper.EdgeBound.Moments
import TSPMainSmall2.Upper

open MeasureTheory Set Real Filter

namespace TSPConstant3

open TSPConstant

noncomputable section

namespace TrivialSchedule

variable (Q : SpurProblem)

/-- The schedule: the grid `Q.G` at every age, no lookahead (`Ly = Lg = 0`). -/
def grids : RevGrids where
  h := Q.G.h
  h_pos := Q.G.h_pos
  w := Q.w
  w_pos := Q.w_pos
  Ly := 0
  Lg := 0
  Gy := fun _ => Q.G
  Gg := fun _ => Q.G
  hy := fun _ => rfl
  hg := fun _ => rfl
  refY := fun _ b' => ⟨b', subset_rfl⟩
  refG := fun _ _ a' => ⟨a', subset_rfl⟩

theorem ke_le' : Q.P.ke ≤ Q.G.Ny := by have := Q.P.ke_le; omega

/-- The lower band end `t_ke`. -/
def tLo : ℝ := Q.G.t ⟨Q.P.ke, by have := ke_le' Q; omega⟩

/-- The lower end of the upper band, `t_{Ny - ke}`. -/
def tHi : ℝ := Q.G.t ⟨Q.G.Ny - Q.P.ke, by omega⟩

theorem t_nonneg (b : Fin (Q.G.Ny + 1)) : 0 ≤ Q.G.t b := by
  rw [← Q.G.t_first]; exact Q.G.t_strictMono.monotone (Fin.zero_le b)

theorem t_le_h (b : Fin (Q.G.Ny + 1)) : Q.G.t b ≤ Q.G.h := by
  rw [← Q.G.t_last]; exact Q.G.t_strictMono.monotone (Fin.le_last b)

theorem tLo_le_tHi : tLo Q ≤ tHi Q := by
  unfold tLo tHi
  have := Q.P.ke_le
  exact Q.G.t_strictMono.monotone (by simp only [Fin.mk_le_mk]; omega)

/-- The left end of a height class lies in the class. -/
theorem heightSet_left (G : StripGrid) (b : Fin G.Ny) : G.t b.castSucc ∈ G.heightSet b := by
  rw [StripGrid.heightSet, Set.mem_Ico]
  exact ⟨le_rfl, G.t_strictMono Fin.castSucc_lt_succ⟩

/-- A height class inside a height class of the same grid is that class. -/
theorem eq_of_heightSet_subset (G : StripGrid) {x y : Fin G.Ny}
    (h : G.heightSet x ⊆ G.heightSet y) : x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (WP_U1.heightSet_disjoint G hne) (heightSet_left G x)
    (h (heightSet_left G x))

/-- The lower end of a gap class lies in the class. -/
theorem gapSet_left (G : StripGrid) (a : Fin G.Ng) : G.q a ∈ G.gapSet a := by
  by_cases ha : a.val + 1 < G.Ng
  · rw [WP_U1.gapSet_of_lt G ha]
    exact ⟨le_rfl, WP_U1.q_lt_q_succ G ha⟩
  · rw [WP_U1.gapSet_of_not_lt G ha]
    exact Set.mem_Ici.mpr le_rfl

/-- A gap class inside a gap class of the same grid is that class. -/
theorem eq_of_gapSet_subset (G : StripGrid) {x y : Fin G.Ng}
    (h : G.gapSet x ⊆ G.gapSet y) : x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (WP_U1.gapSet_disjoint G hne) (gapSet_left G x)
    (h (gapSet_left G x))

theorem pHeight_pos (G : StripGrid) (b : Fin G.Ny) : 0 < G.pHeight b := by
  rw [WP_U1.pHeight_eq]
  exact div_pos (sub_pos.mpr (G.t_strictMono Fin.castSucc_lt_succ)) G.h_pos

/-! ## The bands of the side classes -/

theorem lo_sub (b : Fin Q.G.Ny) (hb : b.val < Q.P.ke) : Q.G.heightSet b ⊆ Ico 0 (tLo Q) := by
  unfold StripGrid.heightSet tLo
  intro x hx
  refine ⟨le_trans (t_nonneg Q _) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  exact Q.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)

theorem lo_disj (b : Fin Q.G.Ny) (hb : ¬ b.val < Q.P.ke) :
    Disjoint (Q.G.heightSet b) (Ico 0 (tLo Q)) := by
  unfold StripGrid.heightSet tLo
  rw [Set.disjoint_left]
  intro x hx hx'
  have : Q.G.t ⟨Q.P.ke, by have := ke_le' Q; omega⟩ ≤ Q.G.t b.castSucc :=
    Q.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
  exact absurd (lt_of_lt_of_le hx'.2 (le_trans this hx.1)) (lt_irrefl _)

theorem hi_sub (b : Fin Q.G.Ny) (hb : Q.G.Ny ≤ b.val + Q.P.ke) :
    Q.G.heightSet b ⊆ Ico (tHi Q) Q.G.h := by
  unfold StripGrid.heightSet tHi
  intro x hx
  refine ⟨le_trans (Q.G.t_strictMono.monotone
    (by simp only [Fin.le_def, Fin.val_castSucc]; omega)) hx.1, lt_of_lt_of_le hx.2 (t_le_h Q _)⟩

theorem hi_disj (b : Fin Q.G.Ny) (hb : ¬ Q.G.Ny ≤ b.val + Q.P.ke) :
    Disjoint (Q.G.heightSet b) (Ico (tHi Q) Q.G.h) := by
  unfold StripGrid.heightSet tHi
  rw [Set.disjoint_left]
  intro x hx hx'
  have : Q.G.t b.succ ≤ Q.G.t ⟨Q.G.Ny - Q.P.ke, by omega⟩ :=
    Q.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)
  exact absurd (lt_of_lt_of_le hx.2 (le_trans this hx'.1)) (lt_irrefl _)

theorem not_disj_of_sub {b : Fin Q.G.Ny} {S : Set ℝ} (h : Q.G.heightSet b ⊆ S) :
    ¬ Disjoint (Q.G.heightSet b) S := fun hd =>
  Set.disjoint_left.mp hd (heightSet_left Q.G b) (h (heightSet_left Q.G b))

theorem not_sub_of_disj {b : Fin Q.G.Ny} {S : Set ℝ} (h : Disjoint (Q.G.heightSet b) S) :
    ¬ Q.G.heightSet b ⊆ S := fun hs => not_disj_of_sub Q hs h

/-- The spur parameters: `d`, `E`, thresholds of `Q`, the bands `[0, t_ke)` and
`[t_{Ny - ke}, h)` of the `ke` side classes. -/
def params : RevSpurParams (grids Q) where
  d := Q.P.d
  d_pos := Q.P.d_pos
  d_le := Q.P.d_le
  E := Q.P.E
  E_lt := Q.P.E_lt
  bLo := tLo Q
  bHi := Q.G.h - tHi Q
  bLo_nonneg := t_nonneg Q _
  bHi_nonneg := by have := t_le_h Q ⟨Q.G.Ny - Q.P.ke, by omega⟩; unfold tHi; linarith
  b_le := by have := tLo_le_tHi Q; show tLo Q + (Q.G.h - tHi Q) ≤ Q.G.h; linarith
  bands_cells := by
    intro b
    show (Q.G.heightSet b ⊆ Ico 0 (tLo Q) ∨ Disjoint (Q.G.heightSet b) (Ico 0 (tLo Q))) ∧
      (Q.G.heightSet b ⊆ Ico (Q.G.h - (Q.G.h - tHi Q)) Q.G.h ∨
        Disjoint (Q.G.heightSet b) (Ico (Q.G.h - (Q.G.h - tHi Q)) Q.G.h))
    rw [sub_sub_cancel]
    refine ⟨?_, ?_⟩
    · by_cases hb : b.val < Q.P.ke
      · exact Or.inl (lo_sub Q b hb)
      · exact Or.inr (lo_disj Q b hb)
    · by_cases hb : Q.G.Ny ≤ b.val + Q.P.ke
      · exact Or.inl (hi_sub Q b hb)
      · exact Or.inr (hi_disj Q b hb)
  Nθ := Q.P.Nθ
  θ := Q.P.θ
  θ_pos := Q.P.θ_pos
  θ_strictMono := Q.P.θ_strictMono

/-- The cost: `Q.cost (j - i)` at the gap classes of the ages `i, …, j - 1` and the height classes
of the ages `i` and `j`. -/
def cost (e : Edge Q.w) (κ : (grids Q).DConf) : ℝ :=
  Q.cost (e.1.2.val - e.1.1.val)
    (fun l => κ.2 ⟨e.1.1.val + l.val, by
      have h1 := l.isLt
      have h3 := e.1.2.isLt
      show e.1.1.val + l.val < Q.w + 0
      omega⟩)
    (κ.1 e.1.1) (κ.1 e.1.2)

end TrivialSchedule

/-- The trivial schedule of a phase-1 problem with `1 ≤ d ≤ w` (as `RevProblem`). -/
def trivialRev (Q : SpurProblem) : RevProblem where
  R := TrivialSchedule.grids Q
  A := Q.A
  P := TrivialSchedule.params Q
  sound := Q.sound
  cost := TrivialSchedule.cost Q

/-- The state of the trivial schedule that corresponds to a phase-1 state. -/
def trivialState (Q : SpurProblem) (s : Q.State) : (trivialRev Q).State :=
  (s.1, ((fun i => s.2.2 i), (fun i => s.2.1 i)))

/-- The phase-1 state of a state of the trivial schedule (inverse of `trivialState`). -/
def trivialState' (Q : SpurProblem) (s : (trivialRev Q).State) : Q.State :=
  (s.1, ((fun i => s.2.2 i), (fun i => s.2.1 i)))

theorem trivialState'_trivialState (Q : SpurProblem) (s : Q.State) :
    trivialState' Q (trivialState Q s) = s := rfl

theorem trivialState_trivialState' (Q : SpurProblem) (s : (trivialRev Q).State) :
    trivialState Q (trivialState' Q s) = s := rfl

namespace TrivialSchedule

variable (Q : SpurProblem)

/-! ## The decision configuration of an outcome -/

/-- The decision configuration of the outcome `(a, b)` at the phase-1 configuration `c`: heights
`η` and gaps `γ` of Definition 9.10. -/
def kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : (trivialRev Q).R.DConf :=
  (fun i => Q.etaOf c b i, fun i => Q.gammaOf c a i)

theorem etaOf_zero' (c : Q.Config) (b : Fin Q.G.Ny) (k : Fin (Q.w + 1)) (hk : k.val = 0) :
    Q.etaOf c b k = b := by
  unfold SpurProblem.etaOf
  exact dite_eq_left hk

theorem gammaOf_zero' (c : Q.Config) (a : Fin Q.G.Ng) (k : Fin Q.w) (hk : k.val = 0) :
    Q.gammaOf c a k = a := by
  unfold SpurProblem.gammaOf
  exact dite_eq_left hk

theorem etaOf_pos (c : Q.Config) (b : Fin Q.G.Ny) (k : Fin (Q.w + 1)) (j : Fin Q.w)
    (h : k.val = j.val + 1) : Q.etaOf c b k = c.2 j := by
  unfold SpurProblem.etaOf
  rw [dite_eq_right (show ¬ k.val = 0 by omega)]
  exact congrArg c.2 (Fin.ext (by show k.val - 1 = j.val; omega))

theorem gammaOf_pos (c : Q.Config) (a : Fin Q.G.Ng) (k : Fin Q.w) (j : Fin (Q.w - 1))
    (h : k.val = j.val + 1) : Q.gammaOf c a k = c.1 j := by
  unfold SpurProblem.gammaOf
  rw [dite_eq_right (show ¬ k.val = 0 by omega)]
  exact congrArg c.1 (Fin.ext (by show k.val - 1 = j.val; omega))

theorem etaOf_succ (c : Q.Config) (b : Fin Q.G.Ny) (i : Fin Q.w) : Q.etaOf c b i.succ = c.2 i :=
  etaOf_pos Q c b _ i rfl

theorem gammaOf_succ (c : Q.Config) (a : Fin Q.G.Ng) (i : Fin (Q.w - 1)) :
    Q.gammaOf c a ⟨i.val + 1, by have := i.isLt; omega⟩ = c.1 i :=
  gammaOf_pos Q c a _ i rfl

/-- The height cell of `kOf` at an index `k ≥ 1` is the class `y_{k-1}` of `c`. -/
theorem kOf_y (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (k : Fin ((trivialRev Q).R.w + (trivialRev Q).R.Ly + 1)) (j : Fin Q.w)
    (h : k.val = j.val + 1) : ((kOf Q c a b).1 k : Fin Q.G.Ny) = c.2 j :=
  etaOf_pos Q c b k j h

/-- The gap cell of `kOf` at an index is the class `γ` of Definition 9.10 at that index. -/
theorem kOf_g (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (k : Fin ((trivialRev Q).R.w + (trivialRev Q).R.Lg)) (k' : Fin Q.w) (h : k.val = k'.val) :
    ((kOf Q c a b).2 k : Fin Q.G.Ng) = Q.gammaOf c a k' := by
  show Q.gammaOf c a k = Q.gammaOf c a k'
  exact congrArg (Q.gammaOf c a) (Fin.ext h)

/-- The designated class `y_d` of a phase-1 configuration (the class of age `d`). -/
def yD (c : Q.Config) : Fin Q.G.Ny :=
  c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩

theorem kOf_yd (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    ((kOf Q c a b).1 ((trivialRev Q).R.yIdx (trivialRev Q).P.d (trivialRev Q).P.d_le) :
      Fin Q.G.Ny) = yD Q c :=
  kOf_y Q c a b _ _ (by show 0 + Q.P.d = Q.P.d - 1 + 1; have := Q.P.d_pos; omega)

/-! ## Compatibility and the revelation weight -/

theorem compat_kOf (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (trivialRev Q).R.compat (trivialState Q s).2 (kOf Q s.2 a b) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact Eq.subset (congrArg Q.G.heightSet (etaOf_succ Q s.2 b i))
  · exact Eq.subset (congrArg Q.G.gapSet (gammaOf_succ Q s.2 a i))

theorem eq_kOf_of_compat (s : Q.State) (κ : (trivialRev Q).R.DConf)
    (hc : (trivialRev Q).R.compat (trivialState Q s).2 κ) :
    κ = kOf Q s.2 (κ.2 (trivialRev Q).R.g0) (κ.1 0) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact (etaOf_zero' Q s.2 (κ.1 0) 0 rfl).symm
    · have h1 : (κ.1 j.succ : Fin Q.G.Ny) = s.2.2 j := eq_of_heightSet_subset Q.G (hc.1 j)
      exact h1.trans (etaOf_succ Q s.2 (κ.1 0) j).symm
  · by_cases h0 : i.val = 0
    · have hi : i = (trivialRev Q).R.g0 := Fin.ext h0
      subst hi
      exact (gammaOf_zero' Q s.2 _ (trivialRev Q).R.g0 rfl).symm
    · have hiw : i.val < Q.w := i.isLt
      obtain ⟨j, hj⟩ : ∃ j : Fin ((trivialRev Q).R.w - 1 + (trivialRev Q).R.Lg),
          (trivialRev Q).R.gNext j = i :=
        ⟨⟨i.val - 1, by show i.val - 1 < Q.w - 1 + 0; omega⟩,
          Fin.ext (by show i.val - 1 + 1 = i.val; omega)⟩
      subst hj
      have h1 : (κ.2 ((trivialRev Q).R.gNext j) : Fin Q.G.Ng) = s.2.1 j :=
        eq_of_gapSet_subset Q.G (hc.2 j)
      exact h1.trans (gammaOf_succ Q s.2 (κ.2 (trivialRev Q).R.g0) j).symm

theorem kOf_injective (c : Q.Config) :
    Function.Injective (fun p : Fin Q.G.Ng × Fin Q.G.Ny => kOf Q c p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg (fun κ : (trivialRev Q).R.DConf => (κ.2 (trivialRev Q).R.g0 : Fin Q.G.Ng)) h
  have h2 := congrArg (fun κ : (trivialRev Q).R.DConf => (κ.1 0 : Fin Q.G.Ny)) h
  have ea : ∀ a'' b'', ((kOf Q c a'' b'').2 (trivialRev Q).R.g0 : Fin Q.G.Ng) = a'' :=
    fun a'' _ => gammaOf_zero' Q c a'' (trivialRev Q).R.g0 rfl
  have eb : ∀ a'' b'', ((kOf Q c a'' b'').1 0 : Fin Q.G.Ny) = b'' :=
    fun _ b'' => etaOf_zero' Q c b'' 0 rfl
  have ha : a = a' := (ea a b).symm.trans (h1.trans (ea a' b'))
  have hb : b = b' := (eb a b).symm.trans (h2.trans (eb a' b'))
  rw [ha, hb]

theorem revW_kOf (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (trivialRev Q).R.revW (trivialState Q s).2 (kOf Q s.2 a b) = Q.G.pGap a * Q.G.pHeight b := by
  unfold RevGrids.revW
  rw [ite_eq_left (compat_kOf Q s a b)]
  have h1 : ∀ i : Fin ((trivialRev Q).R.w + (trivialRev Q).R.Ly),
      ((trivialRev Q).R.Gy i.succ).pHeight ((kOf Q s.2 a b).1 i.succ) /
        ((trivialRev Q).R.Gy i.castSucc).pHeight ((trivialState Q s).2.1 i) = 1 := fun i => by
    rw [show ((kOf Q s.2 a b).1 i.succ : Fin Q.G.Ny) = s.2.2 i from etaOf_succ Q s.2 b i]
    exact div_self (pHeight_pos Q.G _).ne'
  have h2 : ∀ i : Fin ((trivialRev Q).R.w - 1 + (trivialRev Q).R.Lg),
      ((trivialRev Q).R.Gg ((trivialRev Q).R.gNext i)).pGap
          ((kOf Q s.2 a b).2 ((trivialRev Q).R.gNext i)) /
        ((trivialRev Q).R.Gg (Fin.castLE (trivialRev Q).R.le_gap i)).pGap
          ((trivialState Q s).2.2 i) = 1 := fun i => by
    rw [show ((kOf Q s.2 a b).2 ((trivialRev Q).R.gNext i) : Fin Q.G.Ng) = s.2.1 i from
      gammaOf_succ Q s.2 a i]
    exact div_self (WP_U1.pGap_pos Q.G _).ne'
  simp only [h1, h2, Finset.prod_const_one, mul_one]
  rw [show ((kOf Q s.2 a b).1 0 : Fin Q.G.Ny) = b from etaOf_zero' Q s.2 b 0 rfl,
    show ((kOf Q s.2 a b).2 (trivialRev Q).R.g0 : Fin Q.G.Ng) = a from
      gammaOf_zero' Q s.2 a (trivialRev Q).R.g0 rfl]
  exact mul_comm _ _

theorem revW_not (c : (trivialRev Q).R.Config) (κ : (trivialRev Q).R.DConf)
    (hc : ¬ (trivialRev Q).R.compat c κ) : (trivialRev Q).R.revW c κ = 0 := by
  unfold RevGrids.revW
  rw [ite_eq_right hc]

/-! ## The shift and the costs -/

theorem cost_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (e : Edge Q.w) :
    (trivialRev Q).cost e (kOf Q c a b) = Q.edgeCostAt c a b e := rfl

theorem choiceCostY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (ch : List (Edge Q.w)) :
    (trivialRev Q).choiceCostY (kOf Q c a b) ch = Q.choiceCost c a b ch := rfl

theorem listMin_congr {α : Type*} (f g : α → ℝ) (l : List α) (hl : l ≠ [])
    (h : ∀ x, f x = g x) : SpurProblem.listMin f l hl = SpurProblem.listMin g l hl := by
  have : f = g := funext h
  subst this
  rfl

theorem bestValueY_kOf (V : Q.State → ℝ) (f : (trivialRev Q).A.F) (c : Q.Config)
    (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (trivialRev Q).bestValueY (V ∘ trivialState' Q) f (kOf Q c a b) = Q.bestValue V f c a b := by
  unfold RevProblem.bestValueY SpurProblem.bestValue
  exact listMin_congr _ _ _ _ (fun p => congrArg₂ (· + ·) (choiceCostY_kOf Q c a b p.1) rfl)

/-! ## The row -/

theorem band_lo_eq : Ico 0 (trivialRev Q).P.bLo = Ico 0 (tLo Q) := rfl

theorem band_hi_eq :
    Ico ((trivialRev Q).R.h - (trivialRev Q).P.bHi) (trivialRev Q).R.h = Ico (tHi Q) Q.G.h := by
  show Ico (Q.G.h - (Q.G.h - tHi Q)) Q.G.h = _
  rw [sub_sub_cancel]

theorem dir_cases (y : Fin Q.G.Ny) : Q.P.dir y = -1 ∨ Q.P.dir y = 1 ∨ Q.P.dir y = 0 := by
  unfold SpurParams.dir
  split_ifs <;> simp

theorem dir_eq_neg_one_iff (y : Fin Q.G.Ny) : Q.P.dir y = -1 ↔ y.val < Q.P.ke := by
  unfold SpurParams.dir
  by_cases h1 : y.val < Q.P.ke <;> by_cases h2 : Q.G.Ny ≤ y.val + Q.P.ke <;> simp [h1, h2]

theorem dir_eq_one_iff (y : Fin Q.G.Ny) :
    Q.P.dir y = 1 ↔ ¬ y.val < Q.P.ke ∧ Q.G.Ny ≤ y.val + Q.P.ke := by
  unfold SpurParams.dir
  by_cases h1 : y.val < Q.P.ke <;> by_cases h2 : Q.G.Ny ≤ y.val + Q.P.ke <;> simp [h1, h2]

/-- A class meets the band of the direction of a designated class with a direction exactly when
its own direction differs. -/
theorem disj_band_iff (y' y : Fin Q.G.Ny) (h0 : Q.P.dir y ≠ 0) :
    Disjoint (Q.G.heightSet y') ((trivialRev Q).P.band (Q.P.dir y)) ↔ Q.P.dir y' ≠ Q.P.dir y := by
  have hke := Q.P.ke_le
  unfold RevSpurParams.band
  rcases dir_cases Q y with hm | hp | hz
  · rw [ite_eq_left hm, hm, band_lo_eq, ne_eq, dir_eq_neg_one_iff]
    constructor
    · intro hd h1
      exact not_disj_of_sub Q (lo_sub Q y' h1) hd
    · intro h1
      exact lo_disj Q y' h1
  · rw [ite_eq_right (by rw [hp]; norm_num), hp, band_hi_eq, ne_eq, dir_eq_one_iff]
    constructor
    · intro hd h1
      exact not_disj_of_sub Q (hi_sub Q y' h1.2) hd
    · intro h1
      refine hi_disj Q y' ?_
      intro h2
      by_cases h3 : y'.val < Q.P.ke
      · omega
      · exact h1 ⟨h3, h2⟩
  · exact absurd hz h0

theorem dirY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (trivialRev Q).P.dirY (kOf Q c a b) = Q.P.dir (yD Q c) := by
  have hcell : (trivialRev Q).P.dCell (kOf Q c a b) = Q.G.heightSet (yD Q c) :=
    congrArg Q.G.heightSet (kOf_yd Q c a b)
  unfold RevSpurParams.dirY
  rw [hcell, band_lo_eq, band_hi_eq]
  unfold SpurParams.dir
  by_cases h1 : (yD Q c).val < Q.P.ke
  · rw [ite_eq_left (lo_sub Q _ h1), ite_eq_left h1]
  · rw [ite_eq_right (not_sub_of_disj Q (lo_disj Q _ h1)), ite_eq_right h1]
    by_cases h2 : Q.G.Ny ≤ (yD Q c).val + Q.P.ke
    · rw [ite_eq_left (hi_sub Q _ h2), ite_eq_left h2]
    · rw [ite_eq_right (not_sub_of_disj Q (hi_disj Q _ h2)), ite_eq_right h2]

theorem extY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (h0 : Q.P.dir (yD Q c) ≠ 0) :
    (trivialRev Q).P.extY (kOf Q c a b) = Q.ext c := by
  unfold RevSpurParams.extY SpurProblem.ext
  rw [dirY_kOf]
  refine congrArg (fun t : Finset ℕ => t.sup id) ?_
  ext e
  simp only [Finset.mem_filter]
  refine and_congr_right fun he => ?_
  have he' : e < Q.P.E + 1 := Finset.mem_range.mp he
  have hE := Q.P.E_lt
  have hdw := Q.P.d_le
  refine forall₂_congr fun i hi => ?_
  have hi' := Finset.mem_Icc.mp hi
  have hk : ((kOf Q c a b).1 ((trivialRev Q).R.yIdx ((trivialRev Q).P.d - i)
      (by show Q.P.d - i ≤ Q.w; omega)) : Fin Q.G.Ny) =
      c.2 ⟨Q.P.d - 1 - i, by omega⟩ :=
    kOf_y Q c a b _ _ (by show 0 + (Q.P.d - i) = Q.P.d - 1 - i + 1; omega)
  rw [hk]
  exact disj_band_iff Q _ _ h0

/-- The phase-1 row of `c` and `a` when the designated class has a direction. -/
def rowR (c : Q.Config) (a : Fin Q.G.Ng) : Row Q.G :=
  ⟨min (Q.ext c) Q.P.E, fun p => Q.gammaOf c a ⟨Q.P.d - 1 - p.val, by
    have := Q.P.d_le; have := Q.P.d_pos; omega⟩, yD Q c⟩

theorem rowOf_none (c : Q.Config) (a : Fin Q.G.Ng) (h0 : Q.P.dir (yD Q c) = 0) :
    Q.rowOf c a = none := by
  unfold SpurProblem.rowOf
  exact ite_eq_left h0

theorem rowOf_some (c : Q.Config) (a : Fin Q.G.Ng) (h0 : Q.P.dir (yD Q c) ≠ 0) :
    Q.rowOf c a = some (rowR Q c a) := by
  unfold SpurProblem.rowOf
  exact ite_eq_right h0

theorem rowY_kOf_none (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (h0 : Q.P.dir (yD Q c) = 0) : (trivialRev Q).P.rowY (kOf Q c a b) = none := by
  unfold RevSpurParams.rowY
  rw [dirY_kOf, ite_eq_left h0]

theorem rowY_kOf_some (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (h0 : Q.P.dir (yD Q c) ≠ 0) :
    (trivialRev Q).P.rowY (kOf Q c a b) = some (Q.P.dir (yD Q c), Q.ext c) := by
  unfold RevSpurParams.rowY
  rw [dirY_kOf, extY_kOf Q c a b h0, ite_eq_right h0]

theorem area_congr {H θ lo lo' mp mp' vp vp' o o' v v' : ℝ} (h1 : lo = lo') (h2 : mp = mp')
    (h3 : vp = vp') (h4 : o = o') (h5 : v = v') :
    (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 lo ∧ z.2 ∈ Icc 0 H ∧
        2 * Real.sqrt ((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + v) ≤ θ}).toReal =
      (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 lo' ∧ z.2 ∈ Icc 0 H ∧
        2 * Real.sqrt ((mp' + z.1) ^ 2 + vp' + (o' + z.2) ^ 2 + v') ≤ θ}).toReal := by
  subst h1 h2 h3 h4 h5
  rfl

theorem pieceAreaY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (p : ℕ)
    (hp : p < (trivialRev Q).P.d) (hpe : p < (rowR Q c a).e + 1) (θ : ℝ) :
    (trivialRev Q).P.pieceAreaY (kOf Q c a b) (Q.P.dir (yD Q c)) p hp θ =
      Q.P.pieceArea (rowR Q c a) ⟨p, hpe⟩ θ := by
  have hdw := Q.P.d_le
  unfold RevSpurParams.pieceAreaY SpurParams.pieceArea
  refine area_congr ?_ ?_ ?_ ?_ ?_
  · exact congrArg Q.G.q
      (kOf_g Q c a b _ _ (by show 0 + (Q.P.d - 1 - p) = Q.P.d - 1 - p; omega))
  · exact Finset.sum_congr rfl fun i _ => congrArg Q.G.classMean
      (kOf_g Q c a b _ _ (by show 0 + (Q.P.d - 1 - i.val) = Q.P.d - 1 - i.val; omega))
  · exact Finset.sum_congr rfl fun i _ => congrArg Q.G.classVar
      (kOf_g Q c a b _ _ (by show 0 + (Q.P.d - 1 - i.val) = Q.P.d - 1 - i.val; omega))
  · exact congrArg (fun y => if Q.P.dir (yD Q c) = -1 then Q.G.hMid y else Q.G.h - Q.G.hMid y)
      (kOf_yd Q c a b)
  · exact congrArg Q.G.hClassVar (kOf_yd Q c a b)

theorem RJY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (h0 : Q.P.dir (yD Q c) ≠ 0)
    (J : ℕ) : (trivialRev Q).P.RJY (kOf Q c a b) J = Q.P.RJ (rowR Q c a) J := by
  unfold RevSpurParams.RJY SpurParams.RJ
  rw [rowY_kOf_some Q c a b h0]
  dsimp only
  by_cases hJ : J = 0
  · rw [ite_eq_left hJ, ite_eq_left hJ]
  · rw [ite_eq_right hJ, ite_eq_right hJ]
    congr 3
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp1 : (p : ℕ) < min (Q.ext c) Q.P.E + 1 := p.isLt
    have hE := Q.P.E_lt
    have hp : (p : ℕ) < (trivialRev Q).P.d := by
      show (p : ℕ) < Q.P.d
      omega
    rw [dite_eq_left hp]
    exact pieceAreaY_kOf Q c a b p hp p.isLt (Q.P.θ J)

theorem ThetaJY_kOf (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (h0 : Q.P.dir (yD Q c) ≠ 0)
    (J : ℕ) : (trivialRev Q).P.ThetaJY (kOf Q c a b) J = Q.P.ThetaJ (rowR Q c a) J := by
  unfold RevSpurParams.ThetaJY SpurParams.ThetaJ
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (fun x y : ℝ => (x - y) * Q.P.θ j) (RJY_kOf Q c a b h0 j)
    (RJY_kOf Q c a b h0 (j - 1))

/-! ## The bracket -/

theorem termY_kOf (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    (trivialRev Q).termY (V ∘ trivialState' Q) (trivialState Q s) (kOf Q s.2 a b) =
      Q.term V s a b := by
  have hb : ∀ f : (trivialRev Q).A.F,
      (trivialRev Q).bestValueY (V ∘ trivialState' Q) f (kOf Q s.2 a b) =
        Q.bestValue V f s.2 a b :=
    fun f => bestValueY_kOf Q V f s.2 a b
  have hsp : (trivialRev Q).A.spurTo (trivialState Q s).1 = Q.A.spurTo s.1 := rfl
  unfold RevProblem.termY SpurProblem.term
  rw [hsp]
  by_cases h0 : Q.P.dir (yD Q s.2) = 0
  · rw [rowY_kOf_none Q s.2 a b h0, rowOf_none Q s.2 a h0]
    cases Q.A.spurTo s.1 <;> exact hb _
  · rw [rowY_kOf_some Q s.2 a b h0, rowOf_some Q s.2 a h0]
    cases Q.A.spurTo s.1 with
    | none => exact hb _
    | some f' =>
      dsimp only
      simp only [RJY_kOf Q s.2 a b h0, ThetaJY_kOf Q s.2 a b h0, hb]
      rfl

end TrivialSchedule

open TrivialSchedule in
/-- **`certOpY` of the trivial schedule is `certOp`.** -/
theorem certOpY_trivial (Q : SpurProblem) (V : Q.State → ℝ) (s : Q.State) :
    (trivialRev Q).certOpY (V ∘ trivialState' Q) (trivialState Q s) = Q.certOp V s := by
  unfold RevProblem.certOpY SpurProblem.certOp
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : Fin Q.G.Ng × Fin Q.G.Ny => kOf Q s.2 p.1 p.2)
    (kOf_injective Q s.2) _ _ ?_ ?_
  · intro κ hκ
    have hc : ¬ (trivialRev Q).R.compat (trivialState Q s).2 κ := fun hc =>
      hκ ⟨(κ.2 (trivialRev Q).R.g0, κ.1 0), (eq_kOf_of_compat Q s κ hc).symm⟩
    show (trivialRev Q).R.revW (trivialState Q s).2 κ *
      (trivialRev Q).termY (V ∘ trivialState' Q) (trivialState Q s) κ = 0
    rw [revW_not Q _ κ hc, zero_mul]
  · intro p
    show Q.G.pGap p.1 * Q.G.pHeight p.2 * Q.term V s p.1 p.2 =
      (trivialRev Q).R.revW (trivialState Q s).2 (kOf Q s.2 p.1 p.2) *
        (trivialRev Q).termY (V ∘ trivialState' Q) (trivialState Q s) (kOf Q s.2 p.1 p.2)
    rw [revW_kOf, termY_kOf]

/-- lean2's CI value through the new statements: the U2 check of the CI instance 3 x 4 gives a
table with (Y1) for the trivial schedule of its problem at the bound `0.85296646`. -/
theorem certOpY_trivial_3x4U2 :
    ∃ V : (trivialRev TSPMain2.problem3x4U2).State → ℝ,
      ∀ s, (trivialRev TSPMain2.problem3x4U2).certOpY V s ≤ V s + (85296646 : ℝ) / 10 ^ 8 := by
  obtain ⟨V, hV⟩ := TSPConstant2.certOp_le_of_certifyU2 TSPMain2.problem3x4U2
    TSPCheck2.Upper.inst3x4U2 TSPMain2.represents_3x4U2 TSPCheck2.Upper.lay3x4U2 30 2 85296646
    TSPShardsSmall2.Upper.certifyU2_3x4U2
  have e : ((85296646 : ℕ) : ℝ) / 10 ^ TSPCheck2.Upper.inst3x4U2.scaleExp =
      (85296646 : ℝ) / 10 ^ 8 := by
    norm_num [TSPCheck2.Upper.inst3x4U2, TSPCheck2.Upper.instU2]
  refine ⟨V ∘ trivialState' TSPMain2.problem3x4U2, fun s => ?_⟩
  have h := certOpY_trivial TSPMain2.problem3x4U2 V (trivialState' TSPMain2.problem3x4U2 s)
  rw [trivialState_trivialState'] at h
  rw [h]
  have h2 := hV (trivialState' TSPMain2.problem3x4U2 s)
  rw [e] at h2
  exact h2

end

end TSPConstant3
