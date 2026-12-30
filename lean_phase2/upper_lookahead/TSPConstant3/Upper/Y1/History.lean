/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 7: the cells read after `s` steps (part of
item B2 of RECORD.md Section 5.2).

After `s` decision configurations (`c0` and `κ_0, …, κ_{s-1}`), the height of the vertex `x` has
been read at most at the age index `yAgeS s x` (if `x ≤ w - 1 + s + Ly`), and the gap `l` at most at
`gAgeS s l` (if `l + 2 ≤ w + s + Lg`). `GyS s x`, `GgS s l` are these grids (the one-cell grid
`trivGrid` for a variable not yet read). `hist_eq_of_box`: two finite strips whose variables lie in
the same cells of these grids have the same initial configuration and the same first `s` decision
configurations.
-/
import TSPConstant3.Upper.Y1.Cells

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open WP_U6c (Samp)

noncomputable section

namespace Y1

/-- The grid with one gap cell `[0, ∞)` and one height cell `[0, h)`. -/
def trivGrid (h : ℝ) (hh : 0 < h) : StripGrid where
  h := h
  h_pos := hh
  Ng := 1
  Ny := 1
  Ng_pos := Nat.one_pos
  Ny_pos := Nat.one_pos
  q := fun _ => 0
  q_first := rfl
  q_strictMono := fun a b hab => absurd hab (by
    have := a.isLt
    have := b.isLt
    rw [Fin.lt_iff_val_lt_val]
    omega)
  t := fun i => if i.val = 0 then 0 else h
  t_first := by simp
  t_last := by simp [Fin.last]
  t_strictMono := by
    intro a b hab
    have hb := b.isLt
    rw [Fin.lt_iff_val_lt_val] at hab
    have ha0 : a.val = 0 := by omega
    have hb1 : b.val ≠ 0 := by omega
    simp only [ha0, hb1, ite_true, ite_false]
    exact hh

theorem cell_transport_y {G G' : StripGrid} (h : G = G') (c : Fin G.Ny) :
    ∃ b : Fin G'.Ny, G.heightSet c = G'.heightSet b := by
  subst h
  exact ⟨c, rfl⟩

theorem cell_transport_g {G G' : StripGrid} (h : G = G') (c : Fin G.Ng) :
    ∃ a : Fin G'.Ng, G.gapSet c = G'.gapSet a := by
  subst h
  exact ⟨c, rfl⟩

variable (Q : RevProblem)

/-- The oldest age index at which the height of the vertex `x` has been read after `s` steps. -/
def yAgeS (s x : ℕ) : Fin (Q.R.w + Q.R.Ly + 1) :=
  ⟨min (Q.R.w - 1 + s + Q.R.Ly - x) (Q.R.w + Q.R.Ly), by omega⟩

/-- The oldest age index at which the gap `l` has been read after `s` steps. -/
def gAgeS (s l : ℕ) : Fin (Q.R.w + Q.R.Lg) :=
  ⟨min (Q.R.w + s + Q.R.Lg - 2 - l) (Q.R.w + Q.R.Lg - 1), by have := Q.R.w_pos; omega⟩

/-- The grid of the height of the vertex `x` after `s` steps. -/
def GyS (s x : ℕ) : StripGrid :=
  if x ≤ Q.R.w - 1 + s + Q.R.Ly then Q.R.Gy (yAgeS Q s x) else trivGrid Q.R.h Q.R.h_pos

/-- The grid of the gap `l` after `s` steps. -/
def GgS (s l : ℕ) : StripGrid :=
  if l + 2 ≤ Q.R.w + s + Q.R.Lg then Q.R.Gg (gAgeS Q s l) else trivGrid Q.R.h Q.R.h_pos

theorem GyS_h (s x : ℕ) : (GyS Q s x).h = Q.R.h := by
  unfold GyS
  split_ifs
  · exact Q.R.hy _
  · rfl

theorem GgS_h (s l : ℕ) : (GgS Q s l).h = Q.R.h := by
  unfold GgS
  split_ifs
  · exact Q.R.hg _
  · rfl

/-- Two heights in one cell of `GyS s x` have the same cell in every grid read for `x` by then. -/
theorem hCell_read_eq {s x i : ℕ} (hx : x ≤ Q.R.w - 1 + s + Q.R.Ly) (hi : i ≤ (yAgeS Q s x).val)
    {c : Fin (GyS Q s x).Ny} {y y' : ℝ} (hy : y ∈ (GyS Q s x).heightSet c)
    (hy' : y' ∈ (GyS Q s x).heightSet c) :
    hCell (Q.R.Gy ⟨i, by have := (yAgeS Q s x).isLt; omega⟩) y =
      hCell (Q.R.Gy ⟨i, by have := (yAgeS Q s x).isLt; omega⟩) y' := by
  have heq : GyS Q s x = Q.R.Gy (yAgeS Q s x) := by
    unfold GyS
    rw [if_pos hx]
  obtain ⟨b, hb⟩ := cell_transport_y heq c
  rw [hb] at hy hy'
  exact Q.R.hCell_eq_of_mem (i' := ⟨i, _⟩) (Fin.mk_le_mk.mpr hi) hy hy'

/-- Two gaps in one cell of `GgS s l` have the same cell in every grid read for `l` by then. -/
theorem gCell_read_eq {s l i : ℕ} (hl : l + 2 ≤ Q.R.w + s + Q.R.Lg) (hi : i ≤ (gAgeS Q s l).val)
    {c : Fin (GgS Q s l).Ng} {x x' : ℝ} (hx : x ∈ (GgS Q s l).gapSet c)
    (hx' : x' ∈ (GgS Q s l).gapSet c) :
    gCell (Q.R.Gg ⟨i, by have := (gAgeS Q s l).isLt; omega⟩) x =
      gCell (Q.R.Gg ⟨i, by have := (gAgeS Q s l).isLt; omega⟩) x' := by
  have heq : GgS Q s l = Q.R.Gg (gAgeS Q s l) := by
    unfold GgS
    rw [if_pos hl]
  obtain ⟨a, ha⟩ := cell_transport_g heq c
  rw [ha] at hx hx'
  exact Q.R.gCell_eq_of_mem (i' := ⟨i, _⟩) (Fin.mk_le_mk.mpr hi) hx hx'

/-- A finite strip lies in the box of the cell word `(gc, hc)` after `s` steps. -/
def InBox {K : ℕ} (s : ℕ) (gc : (l : Fin K) → Fin (GgS Q s l).Ng)
    (hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny) (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : Prop :=
  (∀ l : Fin K, p.1 l ∈ (GgS Q s l).gapSet (gc l)) ∧
    ∀ k : Fin (K + 1), p.2 k ∈ (GyS Q s k).heightSet (hc k)

/-- **The history is constant on a box**: two finite strips in the box of one cell word after `s`
steps have the same decision configuration at every arrival `v ≤ w - 1 + s` that reads only
read variables (`w - 1 ≤ v`, the initial configuration reads `v = w - 1` without the oldest
cells). Here the configuration of `v` is compared on the indices it reads. -/
theorem Ycfg_eq_of_box {K s : ℕ} (hK : Q.R.w + s + Q.R.Ly + Q.R.Lg ≤ K)
    {gc : (l : Fin K) → Fin (GgS Q s l).Ng} {hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny}
    {p p' : (Fin K → ℝ) × (Fin (K + 1) → ℝ)} (hp : InBox Q s gc hc p) (hp' : InBox Q s gc hc p')
    {v : ℕ} (hv1 : Q.R.w - 1 ≤ v) (hv2 : v + 1 ≤ Q.R.w + s - 1 + 1) :
    (∀ i : Fin (Q.R.w + Q.R.Ly + 1), v + Q.R.Ly - i.val ≤ Q.R.w - 1 + s + Q.R.Ly - 0 →
        (i.val < Q.R.w + Q.R.Ly ∨ Q.R.w ≤ v) →
        (Ycfg Q (WP_U6c.ofTrunc p) v).1 i = (Ycfg Q (WP_U6c.ofTrunc p') v).1 i) ∧
      (∀ i : Fin (Q.R.w + Q.R.Lg), (i.val + 1 < Q.R.w + Q.R.Lg ∨ Q.R.w ≤ v) →
        (Ycfg Q (WP_U6c.ofTrunc p) v).2 i = (Ycfg Q (WP_U6c.ofTrunc p') v).2 i) := by
  have hw := Q.R.w_pos
  constructor
  · intro i _ hi
    set x := v + Q.R.Ly - i.val with hxdef
    have hxK : x < K + 1 := by omega
    have hx : x ≤ Q.R.w - 1 + s + Q.R.Ly := by omega
    have hage : i.val ≤ (yAgeS Q s x).val := by
      simp only [yAgeS]
      have := i.isLt
      omega
    have h1 := hp.2 ⟨x, hxK⟩
    have h2 := hp'.2 ⟨x, hxK⟩
    change hCell (Q.R.Gy i) (WP_U3.extR p.2 x) = hCell (Q.R.Gy i) (WP_U3.extR p'.2 x)
    rw [WP_U3.extR_of_lt _ hxK, WP_U3.extR_of_lt _ hxK]
    exact hCell_read_eq Q (c := hc ⟨x, hxK⟩) hx hage h1 h2
  · intro i hi
    set l := v + Q.R.Lg - i.val - 1 with hldef
    have hlK : l < K := by omega
    have hl : l + 2 ≤ Q.R.w + s + Q.R.Lg := by have := i.isLt; omega
    have hage : i.val ≤ (gAgeS Q s l).val := by
      simp only [gAgeS]
      have := i.isLt
      omega
    have h1 := hp.1 ⟨l, hlK⟩
    have h2 := hp'.1 ⟨l, hlK⟩
    change gCell (Q.R.Gg i) (WP_U3.extR p.1 l) = gCell (Q.R.Gg i) (WP_U3.extR p'.1 l)
    rw [WP_U3.extR_of_lt _ hlK, WP_U3.extR_of_lt _ hlK]
    exact gCell_read_eq Q (c := gc ⟨l, hlK⟩) hl hage h1 h2

/-- The initial configuration and the first `s` decision configurations are constant on a box. -/
theorem hist_eq_of_box {K s : ℕ} (hK : Q.R.w + s + Q.R.Ly + Q.R.Lg ≤ K)
    {gc : (l : Fin K) → Fin (GgS Q s l).Ng} {hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny}
    {p p' : (Fin K → ℝ) × (Fin (K + 1) → ℝ)} (hp : InBox Q s gc hc p) (hp' : InBox Q s gc hc p') :
    c0Of Q (WP_U6c.ofTrunc p) = c0Of Q (WP_U6c.ofTrunc p') ∧
      ∀ k < s, κsOf Q (WP_U6c.ofTrunc p) k = κsOf Q (WP_U6c.ofTrunc p') k := by
  have hw := Q.R.w_pos
  constructor
  · obtain ⟨h1, h2⟩ := Ycfg_eq_of_box Q hK hp hp' (v := Q.R.w - 1) le_rfl (by omega)
    unfold c0Of RevGrids.shift
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact h1 i.castSucc (by omega) (Or.inl (by simp))
    · exact h2 (Fin.castLE Q.R.le_gap i) (Or.inl (by simp; omega))
  · intro k hk
    obtain ⟨h1, h2⟩ := Ycfg_eq_of_box Q hK hp hp' (v := Q.R.w + k) (by omega) (by omega)
    unfold κsOf
    exact Prod.ext (funext fun i => h1 i (by omega) (Or.inr (by omega)))
      (funext fun i => h2 i (Or.inr (by omega)))

end Y1

end

end TSPConstant3
