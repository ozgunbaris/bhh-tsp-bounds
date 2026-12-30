/-
Lookahead package (task B1, 16 December 2026): facts about the decision configurations of a problem
of the S1 family that the checker soundness needs.

* `RepresentsY Y D`: the integer instance `Y` describes the family data `D` (the phase-1 bridge
  `Represents` for the base instance and the phase-1 problem `Q0`, the counts `nLY` and `r`, and
  `EqSub` of the sub-grid of every span).
* `toP1`: the phase-1 class configuration of a cell configuration (gaps, and the classes of the
  window heights); `aOf`, `bOf`, `l2Of`, `lamOf`: the outcome of a decision configuration (new gap
  class, new height class, lookahead cell of the next height, fine cell of the leaving height in its
  class).
* For `κ ∈ K(c)`: the shift is the phase-1 next configuration (`toP1_shift`), the cells of `κ` at
  the ages `0, …, w - 1` are the phase-1 classes `gammaOf`, `etaOf` (`gap_eq`, `height_eq`), the fine
  cell is `y_w r + lam` (`fine_eq`), the new height class lies in the lookahead cell of `c`
  (`b_div`), the revelation weight is `1 / (r Ng Ny)` (`revW_compat`), and the outcome determines
  `κ` (`outcome_inj`).
-/
import TSPConstant3.Upper.Look
import TSPConstant.Upper.CertSound
import TSPCheck3.Upper.TablesY

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper TSPConstant.WP_U5

/-- **The integer instance `Y` describes the family data `D`.** -/
structure RepresentsY (Y : YInst) (D : LookData) : Prop where
  base : Represents Y.base D.Q0
  nLY_eq : D.nLY = Y.nLY
  r_eq : D.r = Y.r
  sub_eq : ∀ k, 1 ≤ k → k ≤ D.Q0.w → EqSub (Y.spanP k) (D.sub k)

noncomputable section

namespace LookData

variable (D : LookData)

/-- The phase-1 class configuration of a cell configuration: the gap classes, and the classes of
the window heights (state indices `1, …, w`). -/
def toP1 (c : D.grids.Config) : D.Q0.Config :=
  (fun k => c.2 k, fun k => cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (c.1 k.succ))

/-- The gap class of the new point. -/
def aOf (κ : D.grids.DConf) : Fin D.Q0.G.Ng := κ.2 D.grids.g0

/-- The height class of the new point. -/
def bOf (κ : D.grids.DConf) : Fin D.Q0.G.Ny :=
  cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 ⟨1, by have := D.w3; show 1 < D.Q0.w + 1 + 1; omega⟩)

/-- The lookahead cell of the next height. -/
def l2Of (κ : D.grids.DConf) : ℕ := (κ.1 0).val

/-- The fine cell of the leaving height inside its class. -/
def lamOf (κ : D.grids.DConf) : ℕ := (κ.1 (Fin.last _)).val % D.r

/-- The lookahead cell of a cell configuration. -/
def lOf (c : D.grids.Config) : ℕ := (c.1 ⟨0, by have := D.w3; show 0 < D.Q0.w + 1; omega⟩).val

/-! ## Helper lemmas: nested cells, cell counts and left ends of the cells -/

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

/-- Nested height cells of two grids that equal the same grid have the same index. -/
theorem val_eq_of_heightSet_subset {G1 G2 G : StripGrid} (h1 : G1 = G) (h2 : G2 = G)
    {x : Fin G1.Ny} {y : Fin G2.Ny} (h : G1.heightSet x ⊆ G2.heightSet y) : x.val = y.val := by
  subst h1
  subst h2
  rw [eq_of_heightSet_subset _ h]

/-- Integer form of the nesting of two cells of equal grids of the same height `H` with `N1` and
`N2` cells: `y N1 ≤ x N2 < (y + 1) N1`. -/
theorem cell_nat {G1 G2 : StripGrid} {H : ℝ} (hH : 0 < H) {N1 N2 : ℕ} (hN1 : 0 < N1)
    (hN2 : 0 < N2) (h1 : ∀ b : Fin (G1.Ny + 1), G1.t b = ((b : ℕ) : ℝ) * H / N1)
    (h2 : ∀ b : Fin (G2.Ny + 1), G2.t b = ((b : ℕ) : ℝ) * H / N2)
    {x : Fin G1.Ny} {y : Fin G2.Ny} (hsub : G1.heightSet x ⊆ G2.heightSet y) :
    y.val * N1 ≤ x.val * N2 ∧ x.val * N2 < (y.val + 1) * N1 := by
  have hm := hsub (heightSet_left G1 x)
  simp only [StripGrid.heightSet, Set.mem_Ico, h1, h2, Fin.val_castSucc, Fin.val_succ] at hm
  obtain ⟨ha, hb⟩ := hm
  have hN1' : (0 : ℝ) < N1 := by exact_mod_cast hN1
  have hN2' : (0 : ℝ) < N2 := by exact_mod_cast hN2
  rw [div_le_div_iff₀ hN2' hN1'] at ha
  rw [div_lt_div_iff₀ hN1' hN2'] at hb
  push_cast at hb
  constructor
  · have : (y.val : ℝ) * N1 ≤ x.val * N2 := by nlinarith
    exact_mod_cast this
  · have : (x.val : ℝ) * N2 < (y.val + 1) * N1 := by nlinarith
    exact_mod_cast this

/-- The probability of a height cell of an equal grid of `N` cells is `1 / N`. -/
theorem pHeight_eqf {G : StripGrid} {H : ℝ} {N : ℕ} (hN : 0 < N) (hH : G.h = H)
    (ht : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * H / N) (b : Fin G.Ny) :
    G.pHeight b = 1 / (N : ℝ) := by
  have hh : 0 < H := by rw [← hH]; exact G.h_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [WP_U1.pHeight_eq, ht, ht, hH]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  field_simp
  ring

/-- Telescoping product of the ratios `(1 / g (i + 1)) / (1 / g i)`. -/
theorem prod_tele (g : ℕ → ℝ) (hg : ∀ k, g k ≠ 0) :
    ∀ n : ℕ, ∏ i : Fin n, 1 / g (i.val + 1) / (1 / g i.val) = g 0 / g n
  | 0 => by simp [div_self (hg 0)]
  | n + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_tele g hg n]
    field_simp [hg n, hg (n + 1)]

theorem Gy_Ny_zero (i : Fin (D.Q0.w + 1 + 1)) (h : i.val = 0) : (D.Gy i).Ny = D.nLY := by
  rw [D.Gy_zero i h]; rfl

theorem Gy_Ny_mid (i : Fin (D.Q0.w + 1 + 1)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ D.Q0.w) :
    (D.Gy i).Ny = D.Q0.G.Ny := by
  rw [D.Gy_mid i h1 h2]

theorem Gy_Ny_last (i : Fin (D.Q0.w + 1 + 1)) (h : i.val = D.Q0.w + 1) :
    (D.Gy i).Ny = D.r * D.Q0.G.Ny := by
  rw [D.Gy_last i h]; rfl

theorem Gy_h (i : Fin (D.Q0.w + 1 + 1)) : (D.Gy i).h = D.Q0.G.h := D.grids.hy i

/-- Every height grid of the schedule is an equal grid: `t b = b h / Ny`. -/
theorem Gy_t {Y : YInst} (hY : RepresentsY Y D) (i : Fin (D.Q0.w + 1 + 1)) :
    ∀ b : Fin ((D.Gy i).Ny + 1), (D.Gy i).t b = ((b : ℕ) : ℝ) * D.Q0.G.h / ((D.Gy i).Ny : ℝ) := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [D.Gy_zero i h0]; intro b; rfl
  · by_cases hl : i.val = D.Q0.w + 1
    · rw [D.Gy_last i hl]; intro b; rfl
    · rw [D.Gy_mid i (by omega) (by omega)]; exact hY.base.t_eq

theorem Gy_t' {Y : YInst} (hY : RepresentsY Y D) (i : Fin (D.Q0.w + 1 + 1)) {N : ℕ}
    (hN : (D.Gy i).Ny = N) :
    ∀ b : Fin ((D.Gy i).Ny + 1), (D.Gy i).t b = ((b : ℕ) : ℝ) * D.Q0.G.h / (N : ℝ) := by
  subst hN; exact D.Gy_t hY i

/-! ## Decision configurations compatible with a cell configuration -/

variable {D}

theorem kval_congr (κ : D.grids.DConf) {i j : Fin (D.grids.w + D.grids.Ly + 1)}
    (h : i.val = j.val) : (κ.1 i).val = (κ.1 j).val := by
  obtain rfl : i = j := Fin.ext h
  rfl

theorem cval_congr (c : D.grids.Config) {i j : Fin (D.grids.w + D.grids.Ly)}
    (h : i.val = j.val) : (c.1 i).val = (c.1 j).val := by
  obtain rfl : i = j := Fin.ext h
  rfl

theorem kgap_congr (κ : D.grids.DConf) {i j : Fin (D.grids.w + D.grids.Lg)}
    (h : i.val = j.val) : (κ.2 i : Fin D.Q0.G.Ng) = κ.2 j := by
  obtain rfl : i = j := Fin.ext h
  rfl

theorem l_shift (κ : D.grids.DConf) : D.lOf (D.grids.shift κ) = D.l2Of κ := rfl

/-- `gap_eq` (stated before `toP1_shift`, which uses it). -/
theorem gap_eq_aux {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.Q0.w) :
    κ.2 (D.grids.gIdx k hk) = D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨k, hk⟩ := by
  have hw := D.w3
  by_cases h0 : k = 0
  · subst h0
    rfl
  · simp only [SpurProblem.gammaOf, h0, ↓reduceDIte]
    have hi : k - 1 < D.grids.w - 1 + D.grids.Lg := by show k - 1 < D.Q0.w - 1 + 0; omega
    have e := eq_of_gapSet_subset D.Q0.G (hc.2 ⟨k - 1, hi⟩)
    have e2 : (κ.2 (D.grids.gIdx k hk) : Fin D.Q0.G.Ng) = κ.2 (D.grids.gNext ⟨k - 1, hi⟩) :=
      kgap_congr κ (by show 0 + k = k - 1 + 1; omega)
    rw [e2, e]
    rfl

/-- `height_eq` (stated before `toP1_shift`, which uses it). -/
theorem height_eq_aux {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.Q0.w) :
    cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx k hk.le)) =
      D.Q0.etaOf (D.toP1 c) (D.bOf κ) ⟨k, by omega⟩ := by
  have hw := D.w3
  by_cases h0 : k = 0
  · subst h0
    rfl
  · simp only [SpurProblem.etaOf, h0, ↓reduceDIte]
    have hi : k < D.grids.w + D.grids.Ly := by show k < D.Q0.w + 1; omega
    have e := val_eq_of_heightSet_subset
      (D.Gy_mid (⟨k, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ (by simp) (by simp; omega))
      (D.Gy_mid (⟨k, hi⟩ : Fin (D.grids.w + D.grids.Ly)).castSucc (by simp; omega) (by simp; omega))
      (hc.1 ⟨k, hi⟩)
    have h1 : (κ.1 (D.grids.yIdx k hk.le)).val =
        (κ.1 (⟨k, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val :=
      kval_congr κ (by show 1 + k = k + 1; omega)
    have h2 : (c.1 (Fin.succ (⟨k - 1, by omega⟩ : Fin D.Q0.w))).val = (c.1 ⟨k, hi⟩).val :=
      cval_congr c (by show k - 1 + 1 = k; omega)
    apply Fin.ext
    show (κ.1 (D.grids.yIdx k hk.le)).val % D.Q0.G.Ny =
      (c.1 (Fin.succ (⟨k - 1, by omega⟩ : Fin D.Q0.w))).val % D.Q0.G.Ny
    rw [h1, h2, e]

theorem toP1_shift {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.toP1 (D.grids.shift κ) = D.Q0.nextConfig (D.toP1 c) (D.aOf κ) (D.bOf κ) := by
  have hw := D.w3
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have hk : k.val < D.Q0.w := by have := k.isLt; omega
    have e2 : (κ.2 (Fin.castLE D.grids.le_gap k) : Fin D.Q0.G.Ng) = κ.2 (D.grids.gIdx k.val hk) :=
      kgap_congr κ (by show k.val = 0 + k.val; omega)
    exact e2.trans (gap_eq_aux hc k.val hk)
  · have hk : k.val < D.Q0.w := k.isLt
    refine Eq.trans ?_ (height_eq_aux hc k.val hk)
    apply Fin.ext
    show (κ.1 (Fin.castSucc (Fin.succ k))).val % D.Q0.G.Ny =
      (κ.1 (D.grids.yIdx k.val hk.le)).val % D.Q0.G.Ny
    have h1 : (κ.1 (Fin.castSucc (Fin.succ k))).val = (κ.1 (D.grids.yIdx k.val hk.le)).val :=
      kval_congr κ (by show k.val + 1 = 1 + k.val; omega)
    rw [h1]

theorem gap_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.Q0.w) :
    κ.2 (D.grids.gIdx k hk) = D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨k, hk⟩ :=
  gap_eq_aux hc k hk

theorem height_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.Q0.w) :
    cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx k hk.le)) =
      D.Q0.etaOf (D.toP1 c) (D.bOf κ) ⟨k, by omega⟩ :=
  height_eq_aux hc k hk

theorem fine_eq {Y : YInst} (hY : RepresentsY Y D) {c : D.grids.Config} {κ : D.grids.DConf}
    (hc : D.grids.compat c κ) :
    (κ.1 (Fin.last _)).val =
      ((D.toP1 c).2 ⟨D.Q0.w - 1, by have := D.w3; omega⟩).val * D.r + D.lamOf κ := by
  have hw := D.w3
  have hi : D.Q0.w < D.grids.w + D.grids.Ly := by show D.Q0.w < D.Q0.w + 1; omega
  have hm1 : 1 ≤ ((⟨D.Q0.w, hi⟩ : Fin (D.grids.w + D.grids.Ly)).castSucc).val := by
    show 1 ≤ D.Q0.w; omega
  have hm2 : ((⟨D.Q0.w, hi⟩ : Fin (D.grids.w + D.grids.Ly)).castSucc).val ≤ D.Q0.w := le_refl _
  obtain ⟨h1, h2⟩ := cell_nat D.Q0.G.h_pos (Nat.mul_pos D.r_pos D.Q0.G.Ny_pos) D.Q0.G.Ny_pos
    (D.Gy_t' hY _ (D.Gy_Ny_last (⟨D.Q0.w, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ rfl))
    (D.Gy_t' hY _ (D.Gy_Ny_mid _ hm1 hm2)) (hc.1 ⟨D.Q0.w, hi⟩)
  have hlt : (c.1 ⟨D.Q0.w, hi⟩).val < D.Q0.G.Ny :=
    lt_of_lt_of_eq (c.1 _).isLt (D.Gy_Ny_mid _ hm1 hm2)
  have eK : (κ.1 (Fin.last _)).val = (κ.1 (⟨D.Q0.w, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val :=
    kval_congr κ rfl
  have eL : D.lamOf κ = (κ.1 (Fin.last _)).val % D.r := rfl
  have eC : (c.1 (Fin.succ (⟨D.Q0.w - 1, by omega⟩ : Fin D.Q0.w))).val = (c.1 ⟨D.Q0.w, hi⟩).val :=
    cval_congr c (by show D.Q0.w - 1 + 1 = D.Q0.w; omega)
  have eT : ((D.toP1 c).2 ⟨D.Q0.w - 1, by omega⟩).val =
      (c.1 (Fin.succ (⟨D.Q0.w - 1, by omega⟩ : Fin D.Q0.w))).val % D.Q0.G.Ny := rfl
  rw [eL, eT, eC, Nat.mod_eq_of_lt hlt, eK]
  generalize (κ.1 (⟨D.Q0.w, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val = x at h1 h2 ⊢
  generalize (c.1 ⟨D.Q0.w, hi⟩).val = y at h1 h2 ⊢
  rw [← mul_assoc] at h1 h2
  have hq : x / D.r = y := by
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_of_mul_le_mul_right h1 D.Q0.G.Ny_pos
    · exact Nat.lt_of_mul_lt_mul_right h2
  calc x = D.r * (x / D.r) + x % D.r := (Nat.div_add_mod x D.r).symm
    _ = y * D.r + x % D.r := by rw [hq, mul_comm]

theorem b_div {Y : YInst} (hY : RepresentsY Y D) (hdvd : D.nLY ∣ D.Q0.G.Ny) {c : D.grids.Config}
    {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    (D.bOf κ).val / (D.Q0.G.Ny / D.nLY) = D.lOf c := by
  have hw := D.w3
  obtain ⟨M, hM⟩ := hdvd
  have hMd : D.Q0.G.Ny / D.nLY = M := by rw [hM, Nat.mul_div_cancel_left M D.nLY_pos]
  rw [hMd]
  have hi : 0 < D.grids.w + D.grids.Ly := by show 0 < D.Q0.w + 1; omega
  have hm1 : 1 ≤ ((⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val := by show 1 ≤ 0 + 1; omega
  have hm2 : ((⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val ≤ D.Q0.w := by
    show 0 + 1 ≤ D.Q0.w; omega
  obtain ⟨h1, h2⟩ := cell_nat D.Q0.G.h_pos D.Q0.G.Ny_pos D.nLY_pos
    (D.Gy_t' hY _ (D.Gy_Ny_mid _ hm1 hm2))
    (D.Gy_t' hY _ (D.Gy_Ny_zero (⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).castSucc rfl))
    (hc.1 ⟨0, hi⟩)
  have hlt : (κ.1 (⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val < D.Q0.G.Ny :=
    lt_of_lt_of_eq (κ.1 _).isLt (D.Gy_Ny_mid _ hm1 hm2)
  have e1 : (D.bOf κ).val =
      (κ.1 (⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val % D.Q0.G.Ny := rfl
  have e2 : D.lOf c = (c.1 ⟨0, hi⟩).val := rfl
  rw [e1, e2, Nat.mod_eq_of_lt hlt]
  generalize (κ.1 (⟨0, hi⟩ : Fin (D.grids.w + D.grids.Ly)).succ).val = b at h1 h2 ⊢
  generalize (c.1 ⟨0, hi⟩).val = l at h1 h2 ⊢
  rw [hM] at h1 h2
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ D.nLY_pos
    calc l * M * D.nLY = l * (D.nLY * M) := by ring
      _ ≤ b * D.nLY := h1
  · apply Nat.lt_of_mul_lt_mul_right (a := D.nLY)
    calc b * D.nLY < (l + 1) * (D.nLY * M) := h2
      _ = (l + 1) * M * D.nLY := by ring

theorem revW_not {c : D.grids.Config} {κ : D.grids.DConf} (hc : ¬ D.grids.compat c κ) :
    D.grids.revW c κ = 0 := by
  unfold RevGrids.revW
  simp [hc]

theorem revW_compat {Y : YInst} (hY : RepresentsY Y D) (hdvd : D.nLY ∣ D.Q0.G.Ny)
    {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.grids.revW c κ = 1 / ((D.r * D.Q0.G.Ng * D.Q0.G.Ny : ℕ) : ℝ) := by
  have hw := D.w3
  have hnL : (0 : ℝ) < D.nLY := by exact_mod_cast D.nLY_pos
  have hr : (0 : ℝ) < D.r := by exact_mod_cast D.r_pos
  have hNy : (0 : ℝ) < D.Q0.G.Ny := by exact_mod_cast D.Q0.G.Ny_pos
  have hNg : (0 : ℝ) < D.Q0.G.Ng := by exact_mod_cast D.Q0.G.Ng_pos
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = if k = 0 then (D.nLY : ℝ)
      else if k = D.Q0.w + 1 then (D.r : ℝ) * D.Q0.G.Ny else D.Q0.G.Ny := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ k, g k ≠ 0 := by
    intro k
    rw [hg]
    split_ifs
    · exact hnL.ne'
    · exact (mul_pos hr hNy).ne'
    · exact hNy.ne'
  have hP : ∀ (i : Fin (D.grids.w + D.grids.Ly + 1)) (b : Fin (D.grids.Gy i).Ny),
      (D.grids.Gy i).pHeight b = 1 / g i.val := by
    intro i b
    refine (pHeight_eqf (D.Gy i).Ny_pos (D.Gy_h i) (D.Gy_t hY i) b).trans ?_
    have hi : i.val < D.Q0.w + 1 + 1 := i.isLt
    congr 1
    rw [hg]
    split_ifs with h0 hl
    · rw [D.Gy_Ny_zero i h0]
    · rw [D.Gy_Ny_last i hl, Nat.cast_mul]
    · rw [D.Gy_Ny_mid i (by omega) (by omega)]
  have hG : ∀ (i : Fin (D.grids.w + D.grids.Lg)) (a : Fin (D.grids.Gg i).Ng),
      (D.grids.Gg i).pGap a = 1 / (D.Q0.G.Ng : ℝ) := fun i a => pGap_eq_inv (eqGrid_of hY.base) a
  unfold RevGrids.revW
  rw [ite_eq_left hc]
  simp only [hP, hG, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
  rw [prod_tele g hg0, div_self (one_div_pos.mpr hNg).ne', Finset.prod_const_one]
  have e : D.grids.w + D.grids.Ly = D.Q0.w + 1 := rfl
  rw [e, hg, hg]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  push_cast
  field_simp

theorem outcome_inj {Y : YInst} (hY : RepresentsY Y D) (hdvd : D.nLY ∣ D.Q0.G.Ny)
    {c : D.grids.Config} {κ κ' : D.grids.DConf} (hc : D.grids.compat c κ)
    (hc' : D.grids.compat c κ') (ha : D.aOf κ = D.aOf κ') (hb : D.bOf κ = D.bOf κ')
    (hl : D.l2Of κ = D.l2Of κ') (hlam : D.lamOf κ = D.lamOf κ') : κ = κ' := by
  have hw := D.w3
  refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun j => ?_)
  · have hi : i.val < D.Q0.w + 1 + 1 := i.isLt
    by_cases h0 : i.val = 0
    · have e : i = 0 := Fin.ext h0
      subst e
      exact hl
    · by_cases hlast : i.val = D.Q0.w + 1
      · have e : i.val = (Fin.last (D.grids.w + D.grids.Ly)).val := hlast
        rw [kval_congr κ e, kval_congr κ' e, fine_eq hY hc, fine_eq hY hc', hlam]
      · have hk : i.val - 1 < D.Q0.w := by omega
        have e : i.val = (D.grids.yIdx (i.val - 1) hk.le).val := by
          show i.val = 1 + (i.val - 1); omega
        have hm1 : 1 ≤ (D.grids.yIdx (i.val - 1) hk.le).val := by
          show 1 ≤ 1 + (i.val - 1); omega
        have hm2 : (D.grids.yIdx (i.val - 1) hk.le).val ≤ D.Q0.w := by
          show 1 + (i.val - 1) ≤ D.Q0.w; omega
        have lt1 : (κ.1 (D.grids.yIdx (i.val - 1) hk.le)).val < D.Q0.G.Ny :=
          lt_of_lt_of_eq (κ.1 _).isLt (D.Gy_Ny_mid _ hm1 hm2)
        have lt2 : (κ'.1 (D.grids.yIdx (i.val - 1) hk.le)).val < D.Q0.G.Ny :=
          lt_of_lt_of_eq (κ'.1 _).isLt (D.Gy_Ny_mid _ hm1 hm2)
        have e1 := congrArg Fin.val (height_eq hc (i.val - 1) hk)
        have e2 := congrArg Fin.val (height_eq hc' (i.val - 1) hk)
        rw [← hb] at e2
        have h3 : (κ.1 (D.grids.yIdx (i.val - 1) hk.le)).val % D.Q0.G.Ny =
            (κ'.1 (D.grids.yIdx (i.val - 1) hk.le)).val % D.Q0.G.Ny := e1.trans e2.symm
        rw [Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2] at h3
        rw [kval_congr κ e, kval_congr κ' e]
        exact h3
  · have hj : j.val < D.Q0.w := j.isLt
    have e1 := gap_eq hc j.val hj
    have e2 := gap_eq hc' j.val hj
    rw [← ha] at e2
    have f1 : (κ.2 j : Fin D.Q0.G.Ng) = κ.2 (D.grids.gIdx j.val hj) :=
      kgap_congr κ (by show j.val = 0 + j.val; omega)
    have f2 : (κ'.2 j : Fin D.Q0.G.Ng) = κ'.2 (D.grids.gIdx j.val hj) :=
      kgap_congr κ' (by show j.val = 0 + j.val; omega)
    rw [f1, f2, e1, e2]

theorem l2_lt (κ : D.grids.DConf) : D.l2Of κ < D.nLY := (κ.1 0).isLt

theorem lam_lt (κ : D.grids.DConf) : D.lamOf κ < D.r := Nat.mod_lt _ D.r_pos

end LookData

end

end TSPConstant3
