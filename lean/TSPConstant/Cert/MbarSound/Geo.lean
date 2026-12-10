/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union4.Check
import TSPCheck.Lower.Mbar
import TSPConstant.Cert.MbarSound.Grad

/-!
# Soundness of the bounds of a pair of squares

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: items (i) and
(ii) of Proposition 8.32 (`prop:Mcells`, paper:2310-2383). `gradBound_sound` is Lemma 8.31
(`mgrad`) for the enclosures of `Mbar.gradBound`; `geo_sound` shows that the numbers of
`Mbar.geo` bound `|ξ_j|`, `|ξ_i - ξ_j|` and `θ_j` for all points `ξ_j` within `δ_j` of the
sites `a_j` (`GeoBounds`).
-/

open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 TSPCheck.Mbar DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-- An enclosure of some number below `y`. -/
def LowEncl (I : Ival α) (y : ℝ) : Prop := ∃ x, Encl I x ∧ x ≤ y

/-- An enclosure of some number above `y`. -/
def HighEncl (I : Ival α) (y : ℝ) : Prop := ∃ x, Encl I x ∧ y ≤ x

theorem LowEncl.lo {I : Ival α} {y : ℝ} (h : LowEncl I y) (hok : I.ok = true) :
    DirArith.isFin I.lo = true ∧ val I.lo ≤ y := by
  obtain ⟨x, hx, hxy⟩ := h
  exact ⟨hx.fin_lo hok, (hx.lo_le hok).trans hxy⟩

theorem HighEncl.hi {I : Ival α} {y : ℝ} (h : HighEncl I y) (hok : I.ok = true) :
    DirArith.isFin I.hi = true ∧ y ≤ val I.hi := by
  obtain ⟨x, hx, hxy⟩ := h
  exact ⟨hx.fin_hi hok, hxy.trans (hx.le_hi hok)⟩

theorem encl_nrm (x y : α) :
    Encl ((pt x).sqr.add (pt y).sqr).sqrt (nrm (val x, val y)) :=
  ((pt_sound x).sqr.add (pt_sound y).sqr).sqrt

theorem encl_dist (x y x' y' : α) :
    Encl (((pt x).sub (pt x')).sqr.add ((pt y).sub (pt y')).sqr).sqrt
      (nrm ((val x, val y) - (val x', val y'))) :=
  (((pt_sound x).sub (pt_sound x')).sqr.add ((pt_sound y).sub (pt_sound y')).sqr).sqrt

/-- Soundness of `gradBound` by Lemma 8.31 (`mgrad`). -/
theorem gradBound_sound {aix aiy ajx ajy di dj : α} {g : Ival α}
    (h : gradBound aix aiy ajx ajy di dj = some g) (hdj : 0 ≤ val dj) {xi xj : Pt}
    (hxi : nrm (xi - (val aix, val aiy)) ≤ val di) (hxj : nrm (xj - (val ajx, val ajy)) ≤ val dj) :
    LowEncl g (nrm (xi - xj) - nrm xi) := by
  unfold gradBound at h
  dsimp only at h
  set ai : Pt := (val aix, val aiy)
  set aj : Pt := (val ajx, val ajy)
  have hli := encl_nrm (α := α) aix aiy
  have hlij := encl_dist (α := α) aix aiy ajx ajy
  have hex := (pt_sound aix).sub (pt_sound ajx)
  have hey := (pt_sound aiy).sub (pt_sound ajy)
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true] at hc
  have h1 := (((pt_sound di).sub hli).neg).pos_of_certPos hc.1
  have h2 := ((((pt_sound di).add (pt_sound dj)).sub hlij).neg).pos_of_certPos hc.2
  have hlpos : 0 < nrm ai := by linarith [(nrm_nonneg (xi - ai)).trans hxi]
  have hlijpos : 0 < nrm (ai - aj) := by linarith [(nrm_nonneg (xi - ai)).trans hxi]
  have hval := mgrad hdj (by linarith) (by linarith) hxi hxj
  refine ⟨_, ?_, hval⟩
  have hn : Encl _ (nrm (unitV (ai - aj) - unitV ai)) :=
    (((hex.div hlij).sub ((pt_sound aix).div hli)).sqr.add
      ((hey.div hlij).sub ((pt_sound aiy).div hli)).sqr).sqrt
  exact (((hlij.sub hli).sub (pt_sound dj)).sub ((pt_sound di).mul
    ((hn.add ((Encl.ofNat 2).sqrt.mul ((((pt_sound di).add (pt_sound dj)).div hlij).add
      ((pt_sound di).div hli)))).min (Encl.ofNat 2)))).congr (by push_cast; ring)

/-! ## The bounds of a pair of squares -/

section GeoDefs

variable (a1x a1y a2x a2y δ : α)

/-- The parts of `Mbar.geo`, as named there. -/
def dlv (j : ℕ) : α := if j == 2 then DirArith.zeroDn else δ

def nrmIv (j : ℕ) : Ival α :=
  ((pt (siteX a1x a2x j)).sqr.add (pt (siteY a1y a2y j)).sqr).sqrt

def distIv (i j : ℕ) : Ival α :=
  (((pt (siteX a1x a2x i)).sub (pt (siteX a1x a2x j))).sqr.add
    ((pt (siteY a1y a2y i)).sub (pt (siteY a1y a2y j))).sqr).sqrt

def rhIv (j : ℕ) : Ival α := if j == 2 then Ival.one else (nrmIv a1x a1y a2x a2y j).add (pt δ)

def rlIv (j : ℕ) : Ival α :=
  if j == 2 then Ival.one else Ival.max Ival.zero ((nrmIv a1x a1y a2x a2y j).sub (pt δ))

def llIv (i j : ℕ) : Ival α :=
  Ival.max Ival.zero (((distIv a1x a1y a2x a2y i j).sub (pt (dlv δ i))).sub (pt (dlv δ j)))

def lhIv (i j : ℕ) : Ival α :=
  ((distIv a1x a1y a2x a2y i j).add (pt (dlv δ i))).add (pt (dlv δ j))

def thijIv (i j : ℕ) : Ival α :=
  let b := (llIv a1x a1y a2x a2y δ i j).sub (rhIv a1x a1y a2x a2y δ i)
  if i == 2 then b
  else match gradBound (siteX a1x a2x i) (siteY a1y a2y i) (siteX a1x a2x j) (siteY a1y a2y j)
      (dlv δ i) (dlv δ j) with
    | some g => if g.ok && DirArith.le b.lo g.lo then g else b
    | none => b

def thIv (j : ℕ) : Ival α :=
  Ival.min (thijIv a1x a1y a2x a2y δ ((j + 1) % 3) j) (thijIv a1x a1y a2x a2y δ ((j + 2) % 3) j)

omit [DirArithModel α] in
theorem geo_eq : geo a1x a1y a2x a2y δ =
    ⟨dlv δ, fun j => (rhIv a1x a1y a2x a2y δ j).hi, fun j => (rlIv a1x a1y a2x a2y δ j).lo,
      fun i j => (llIv a1x a1y a2x a2y δ i j).lo, fun i j => (lhIv a1x a1y a2x a2y δ i j).hi,
      fun j => (thIv a1x a1y a2x a2y δ j).lo,
      (List.range 3).all (fun j => (rhIv a1x a1y a2x a2y δ j).ok &&
        (rlIv a1x a1y a2x a2y δ j).ok && (thIv a1x a1y a2x a2y δ j).ok) &&
      (List.range 3).all (fun i => (List.range 3).all fun j =>
        i == j || ((llIv a1x a1y a2x a2y δ i j).ok && (lhIv a1x a1y a2x a2y δ i j).ok))⟩ :=
  rfl

end GeoDefs

/-- The real site `j`: `a₁`, `a₂` and `(1, 0)`. -/
def siteR (a1x a1y a2x a2y : α) (j : ℕ) : Pt := (val (siteX a1x a2x j), val (siteY a1y a2y j))

/-- The bounds of items (i), (ii) of Proposition 8.32 at the points `ξ j` of the cell. -/
structure GeoBounds (G : Geo α) (ξ : ℕ → Pt) : Prop where
  rh : ∀ j < 3, DirArith.isFin (G.rh j) = true ∧ nrm (ξ j) ≤ val (G.rh j)
  rl : ∀ j < 3, DirArith.isFin (G.rl j) = true ∧ val (G.rl j) ≤ nrm (ξ j)
  ll : ∀ i < 3, ∀ j < 3, i ≠ j →
    DirArith.isFin (G.ll i j) = true ∧ val (G.ll i j) ≤ nrm (ξ i - ξ j)
  lh : ∀ i < 3, ∀ j < 3, i ≠ j →
    DirArith.isFin (G.lh i j) = true ∧ nrm (ξ i - ξ j) ≤ val (G.lh i j)
  th : ∀ j < 3, DirArith.isFin (G.th j) = true ∧
    val (G.th j) ≤ min (nrm (ξ ((j + 1) % 3) - ξ j) - nrm (ξ ((j + 1) % 3)))
      (nrm (ξ ((j + 2) % 3) - ξ j) - nrm (ξ ((j + 2) % 3)))

theorem nrm_le_add (p q : Pt) : nrm p ≤ nrm q + nrm (p - q) := by
  have := nrm_add_le q (p - q)
  simpa using this

/-- **Soundness of `geo`** (items (i), (ii) of Proposition 8.32, with Lemma 8.31). -/
theorem geo_sound {a1x a1y a2x a2y δ : α} (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1)
    (h0 : val (DirArith.zeroDn : α) = 0) (hδ : 0 ≤ val δ)
    (hok : (geo a1x a1y a2x a2y δ).ok = true) {ξ : ℕ → Pt}
    (hξ : ∀ j < 3, nrm (ξ j - siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)) :
    GeoBounds (geo a1x a1y a2x a2y δ) ξ := by
  rw [geo_eq] at hok ⊢
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hok
  obtain ⟨hok1, hok2⟩ := hok
  set a := siteR a1x a1y a2x a2y with ha
  have hdl : ∀ j, val (dlv δ j) = if j = 2 then 0 else val δ := by
    intro j
    simp only [dlv, beq_iff_eq]
    split_ifs <;> simp [h0]
  have hdl0 : ∀ j, 0 ≤ val (dlv δ j) := by
    intro j
    rw [hdl]
    split_ifs <;> simp [hδ]
  have ha2 : a 2 = (1, 0) := by simp [ha, siteR, siteX, siteY, h1, h0]
  have hξ2 : ξ 2 = (1, 0) := by
    have h := hξ 2 (by norm_num)
    simp only [hdl, ↓reduceIte, ha2] at h
    set q := ξ 2 - (1, 0) with hq
    have h' : nrm q = 0 := le_antisymm h (nrm_nonneg _)
    rw [nrm, Real.sqrt_eq_zero (by positivity)] at h'
    have e1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have e2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    rw [hq] at e1 e2
    simp only [Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at e1 e2
    exact Prod.ext e1 e2
  have hn1 : nrm ((1 : ℝ), (0 : ℝ)) = 1 := by simp [nrm]
  have hnrm : ∀ j, Encl (nrmIv a1x a1y a2x a2y j) (nrm (a j)) := fun j => encl_nrm _ _
  have hdist : ∀ i j, Encl (distIv a1x a1y a2x a2y i j) (nrm (a i - a j)) := fun i j =>
    encl_dist _ _ _ _
  -- `|ξ_j| ≤ |a_j| + δ_j` and the reverse
  have hξa : ∀ j < 3, nrm (ξ j) ≤ nrm (a j) + val (dlv δ j) := fun j hj =>
    (nrm_le_add (ξ j) (a j)).trans (by linarith [hξ j hj])
  have hξb : ∀ j < 3, nrm (a j) ≤ nrm (ξ j) + val (dlv δ j) := fun j hj => by
    have := nrm_le_add (a j) (ξ j)
    rw [nrm_sub_comm] at this
    linarith [hξ j hj]
  have hrh : ∀ j < 3, HighEncl (rhIv a1x a1y a2x a2y δ j) (nrm (ξ j)) := by
    intro j hj
    unfold rhIv
    by_cases h2 : j = 2
    · subst h2
      exact ⟨1, Encl.one, by rw [hξ2, hn1]⟩
    · have h2' : (j == 2) = false := by simpa using h2
      rw [h2']
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, (hnrm j).add (pt_sound δ), ?_⟩
      have := hξa j hj
      simp only [hdl, h2, ↓reduceIte] at this
      exact this
  have hrl : ∀ j < 3, LowEncl (rlIv a1x a1y a2x a2y δ j) (nrm (ξ j)) := by
    intro j hj
    unfold rlIv
    by_cases h2 : j = 2
    · subst h2
      exact ⟨1, Encl.one, by rw [hξ2, hn1]⟩
    · have h2' : (j == 2) = false := by simpa using h2
      rw [h2']
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, Encl.zero.max ((hnrm j).sub (pt_sound δ)), ?_⟩
      have := hξb j hj
      simp only [hdl, h2, ↓reduceIte] at this
      exact max_le (nrm_nonneg _) (by linarith)
  have hll : ∀ i < 3, ∀ j < 3, LowEncl (llIv a1x a1y a2x a2y δ i j) (nrm (ξ i - ξ j)) := by
    intro i hi j hj
    refine ⟨_, Encl.zero.max (((hdist i j).sub (pt_sound _)).sub (pt_sound _)), ?_⟩
    refine max_le (nrm_nonneg _) ?_
    have e : a i - a j = (ξ i - ξ j) + (a i - ξ i) + (ξ j - a j) := by abel
    have h3 := nrm_add_le ((ξ i - ξ j) + (a i - ξ i)) (ξ j - a j)
    have h4 := nrm_add_le (ξ i - ξ j) (a i - ξ i)
    rw [← e] at h3
    rw [nrm_sub_comm (a i)] at h4
    linarith [hξ i hi, hξ j hj]
  have hlh : ∀ i < 3, ∀ j < 3, HighEncl (lhIv a1x a1y a2x a2y δ i j) (nrm (ξ i - ξ j)) := by
    intro i hi j hj
    refine ⟨_, ((hdist i j).add (pt_sound _)).add (pt_sound _), ?_⟩
    have e : ξ i - ξ j = (a i - a j) + (ξ i - a i) + (a j - ξ j) := by abel
    have h3 := nrm_add_le ((a i - a j) + (ξ i - a i)) (a j - ξ j)
    have h4 := nrm_add_le (a i - a j) (ξ i - a i)
    rw [← e, nrm_sub_comm (a j)] at h3
    linarith [hξ i hi, hξ j hj]
  have hthij : ∀ i < 3, ∀ j < 3, LowEncl (thijIv a1x a1y a2x a2y δ i j)
      (nrm (ξ i - ξ j) - nrm (ξ i)) := by
    intro i hi j hj
    have hb : LowEncl ((llIv a1x a1y a2x a2y δ i j).sub (rhIv a1x a1y a2x a2y δ i))
        (nrm (ξ i - ξ j) - nrm (ξ i)) := by
      obtain ⟨x, hx, hxl⟩ := hll i hi j hj
      obtain ⟨y, hy, hyl⟩ := hrh i hi
      exact ⟨x - y, hx.sub hy, by linarith⟩
    unfold thijIv
    dsimp only
    split_ifs with h2
    · exact hb
    · split
      · rename_i g hg
        split_ifs
        · exact gradBound_sound hg (hdl0 j) (hξ i hi) (hξ j hj)
        · exact hb
      · exact hb
  have hth : ∀ j < 3, LowEncl (thIv a1x a1y a2x a2y δ j)
      (min (nrm (ξ ((j + 1) % 3) - ξ j) - nrm (ξ ((j + 1) % 3)))
        (nrm (ξ ((j + 2) % 3) - ξ j) - nrm (ξ ((j + 2) % 3)))) := by
    intro j hj
    obtain ⟨x, hx, hxl⟩ := hthij ((j + 1) % 3) (Nat.mod_lt _ (by norm_num)) j hj
    obtain ⟨y, hy, hyl⟩ := hthij ((j + 2) % 3) (Nat.mod_lt _ (by norm_num)) j hj
    exact ⟨min x y, hx.min hy, min_le_min hxl hyl⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i hi j hj hij => ?_, fun i hi j hj hij => ?_,
    fun j hj => ?_⟩
  · exact (hrh j hj).hi (hok1 j hj).1.1
  · exact (hrl j hj).lo (hok1 j hj).1.2
  · exact (hll i hi j hj).lo (((hok2 i hi j hj).resolve_left hij).1)
  · exact (hlh i hi j hj).hi (((hok2 i hi j hj).resolve_left hij).2)
  · exact (hth j hj).lo (hok1 j hj).2

end

end WP_N8b

end TSPConstant
