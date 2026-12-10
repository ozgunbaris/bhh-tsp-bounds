/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Run
import TSPConstant.Upper.Spur.StripSpur.Compact

/-!
# What the rule with spurs reads from the neighbours

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Proposition 9.16 `ub:prop:spurstrip`,
Section 9.6). The rule with spurs reads from each neighbour the spur classes `J_u` of the
vertices of its direction and their targets. This file describes these data as a `Side` and
gives them in two forms:

* `realSide`: from the vertices of a neighbour strip, through the least qualifying index;
* `setSide`: from a set of points, through the least qualifying level and the least qualifying
  point in the lexicographic order (`lexMin`).

`lenGen` is the cost of one arrival step for two given sides. The results: the real cost `lenR`
is `lenGen` of the real sides (`lenR_eq_lenGen`); for a neighbour with positive gaps the real
side and the side of the set of its vertices agree (`realSide_agree`); the side of a set only
depends on the points in the windows of the pieces (`setSide_inter`, `qual_mem_absW`); the
sides are measurable functions of the points (`measurable_setJ`, `measurable_setZ`,
`measurable_spurClass_r`, `measurable_realZ`, `measurable_lenStep`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)

noncomputable section

variable (Q : SpurProblem) (V : Q.State → ℝ)

/-! ## Sides and the cost of a step -/

/-- What the rule reads from one neighbour: the spur class `J u` of a vertex `u` and its target
`z u`, in the coordinates of the neighbour. -/
structure Side where
  /-- The spur class of a vertex. -/
  J : ℕ → ℕ
  /-- The target of a vertex, in the coordinates of the neighbour. -/
  z : ℕ → Pt

/-- The spur class of a vertex, read in the neighbour of its direction. -/
def combJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (sm sp : Side) (u : ℕ) : ℕ :=
  if upAt Q gs ys u then sp.J u else sm.J u

/-- The target of a vertex in the coordinates of the middle strip: the neighbour above is moved
up by `h`, the neighbour below down by `h`. -/
def combZ (G : StripGrid) (up : Bool) (sm sp : Side) (u : ℕ) : Pt :=
  if up then ((sp.z u).1, G.h + (sp.z u).2) else ((sm.z u).1, (sm.z u).2 - G.h)

/-- The cost of the arrival step `n` of the rule with spurs with the sides `sm` (below) and `sp`
(above). -/
def lenGen (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (sm sp : Side) (n : ℕ) :
    ℝ :=
  lenStep Q V gs ys (combJ Q gs ys sm sp) pt
    (combZ Q.G (upAt Q gs ys (Q.w + n - Q.P.d)) sm sp (Q.w + n - Q.P.d)) n

/-- The side of a neighbour strip `r`: the spur classes and the vertices at the least qualifying
indices. -/
def realSide (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (r : Samp) : Side :=
  ⟨spurClass Q gs ys pt r, fun u => iPoint r (tgtIdx Q gs ys pt r u)⟩

theorem lenR_eq_lenGen (q rm rp : Samp) (n : ℕ) :
    lenR Q V q rm rp n = lenGen Q V (classG Q.G q) (classH Q.G q) (iPoint q)
      (realSide Q (classG Q.G q) (classH Q.G q) (iPoint q) rm)
      (realSide Q (classG Q.G q) (classH Q.G q) (iPoint q) rp) n := by
  have hJ : realJ Q (classG Q.G q) (classH Q.G q) (iPoint q) rm rp =
      combJ Q (classG Q.G q) (classH Q.G q)
        (realSide Q (classG Q.G q) (classH Q.G q) (iPoint q) rm)
        (realSide Q (classG Q.G q) (classH Q.G q) (iPoint q) rp) := by
    funext u
    unfold realJ combJ realSide pick
    cases upAt Q (classG Q.G q) (classH Q.G q) u <;> rfl
  unfold lenR lenGen
  rw [hJ]
  unfold combZ tgtPt realTgt realSide pick
  cases upAt Q (classG Q.G q) (classH Q.G q) (Q.w + n - Q.P.d) <;> rfl

/-- Two sides agree at the vertex `u`: the same spur class, and the same target if the spur
class is at most `N_θ`. -/
def SideAgree (s s' : Side) (u : ℕ) : Prop :=
  s.J u = s'.J u ∧ (s.J u ≤ Q.P.Nθ → s.z u = s'.z u)

theorem SideAgree.symm {s s' : Side} {u : ℕ} (h : SideAgree Q s s' u) : SideAgree Q s' s u :=
  ⟨h.1.symm, fun h' => (h.2 (h.1 ▸ h')).symm⟩

theorem SideAgree.trans {s s' s'' : Side} {u : ℕ} (h : SideAgree Q s s' u)
    (h' : SideAgree Q s' s'' u) : SideAgree Q s s'' u :=
  ⟨h.1.trans h'.1, fun h1 => (h.2 h1).trans (h'.2 (h.1 ▸ h1))⟩

theorem lenStep_z_congr {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {Js : ℕ → ℕ}
    (pt : ℕ → Pt) {z z' : Pt} {n : ℕ} (h : Js (Q.w + n - Q.P.d) ≤ Q.P.Nθ → z = z') :
    lenStep Q V gs ys Js pt z n = lenStep Q V gs ys Js pt z' n := by
  unfold lenStep
  split_ifs with hs
  · obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
    rw [h (runSpur_some Q V hf').2.2.2]
  · rfl

/-- The cost of a step only depends on the sides at the designated vertices of the steps
`m ≤ n`, read in the side of their direction. -/
theorem lenGen_congr {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} (pt : ℕ → Pt)
    {sm sp sm' sp' : Side} {n : ℕ}
    (h : ∀ m ≤ n, if upAt Q gs ys (Q.w + m - Q.P.d) then SideAgree Q sp sp' (Q.w + m - Q.P.d)
      else SideAgree Q sm sm' (Q.w + m - Q.P.d)) :
    lenGen Q V gs ys pt sm sp n = lenGen Q V gs ys pt sm' sp' n := by
  have hJ : ∀ m ≤ n, combJ Q gs ys sm sp (Q.w + m - Q.P.d) =
      combJ Q gs ys sm' sp' (Q.w + m - Q.P.d) := by
    intro m hm
    have h1 := h m hm
    unfold combJ
    split_ifs at h1 ⊢
    · exact h1.1
    · exact h1.1
  unfold lenGen
  rw [lenStep_z_congr Q V pt (z' := combZ Q.G (upAt Q gs ys (Q.w + n - Q.P.d)) sm' sp'
    (Q.w + n - Q.P.d)) ?_]
  · exact lenStep_congr Q V pt _ (fun _ _ => rfl) (fun _ _ => rfl) hJ
  · intro hle
    have h1 := h n le_rfl
    unfold combJ at hle
    unfold combZ
    split_ifs at h1 hle ⊢
    · rw [h1.2 hle]
    · rw [h1.2 hle]

/-! ## The side of a set of points -/

/-- The points of `A` that qualify for the vertex `u` at the level `j`. -/
def qualSet (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (A : Set Pt) (u j : ℕ) :
    Set Pt :=
  {z | z ∈ A ∧ qualAt Q gs ys pt u j z}

/-- The spur class of the vertex `u` read in the set `A`. -/
def setJ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (A : Set Pt) (u : ℕ) : ℕ :=
  natFindD (fun j => (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ (qualSet Q gs ys pt A u j).Nonempty) (Q.P.Nθ + 1)

/-- The least point of a set in the lexicographic order (first coordinate, then second). -/
def lexMin (S : Set Pt) : Pt :=
  (sInf (Prod.fst '' S), sInf (Prod.snd '' (S ∩ {z | z.1 = sInf (Prod.fst '' S)})))

/-- The side of a set of points `A`: the spur classes and the least qualifying points. -/
def setSide (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (A : Set Pt) : Side :=
  ⟨setJ Q gs ys pt A, fun u => lexMin (qualSet Q gs ys pt A u (setJ Q gs ys pt A u))⟩

theorem iPoint_fst_strictMono {r : Samp} (hr : ∀ l, 0 < r.1 l) :
    StrictMono fun i => (iPoint r i).1 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [iPoint_fst_succ]
  linarith [hr i]

/-- **The real side is the side of the set of vertices** of a neighbour with positive gaps: the
least qualifying index gives the least qualifying point. -/
theorem realSide_agree {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt} {r : Samp}
    (hr : ∀ l, 0 < r.1 l) (u : ℕ) :
    SideAgree Q (realSide Q gs ys pt r) (setSide Q gs ys pt (range (iPoint r))) u := by
  have hne : ∀ j, (qualSet Q gs ys pt (range (iPoint r)) u j).Nonempty ↔
      ∃ i, qualAt Q gs ys pt u j (iPoint r i) := fun j =>
    ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  have hJ : spurClass Q gs ys pt r u = setJ Q gs ys pt (range (iPoint r)) u := by
    unfold spurClass setJ
    exact natFindD_congr (fun j => and_congr Iff.rfl (hne j).symm) _
  refine ⟨hJ, fun hle => ?_⟩
  change iPoint r (tgtIdx Q gs ys pt r u) =
    lexMin (qualSet Q gs ys pt (range (iPoint r)) u (setJ Q gs ys pt (range (iPoint r)) u))
  rw [← hJ]
  have hex : ∃ i, qualAt Q gs ys pt u (spurClass Q gs ys pt r u) (iPoint r i) := by
    have hex' : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAt Q gs ys pt u j (iPoint r i) := by
      by_contra hno
      have h1 : spurClass Q gs ys pt r u = Q.P.Nθ + 1 := by
        unfold spurClass
        exact natFindD_of_not hno
      change spurClass Q gs ys pt r u ≤ Q.P.Nθ at hle
      omega
    exact (natFindD_spec hex').2
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = tgtIdx Q gs ys pt r u := ⟨_, rfl⟩
  have hq₀ : qualAt Q gs ys pt u (spurClass Q gs ys pt r u) (iPoint r i₀) := by
    rw [hi₀]
    exact natFindD_spec hex
  have hmin : ∀ i, qualAt Q gs ys pt u (spurClass Q gs ys pt r u) (iPoint r i) → i₀ ≤ i :=
    fun i hi => hi₀ ▸ natFindD_le hi
  have hmono := iPoint_fst_strictMono hr
  rw [← hi₀]
  obtain ⟨S, hS⟩ : ∃ S, S = qualSet Q gs ys pt (range (iPoint r)) u
      (spurClass Q gs ys pt r u) := ⟨_, rfl⟩
  rw [← hS]
  have hmemS : ∀ z, z ∈ S ↔ ∃ i, z = iPoint r i ∧
      qualAt Q gs ys pt u (spurClass Q gs ys pt r u) (iPoint r i) := by
    intro z
    rw [hS]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact ⟨⟨i, rfl⟩, h⟩
  have hx : sInf (Prod.fst '' S) = (iPoint r i₀).1 := by
    refine IsLeast.csInf_eq ⟨⟨iPoint r i₀, (hmemS _).mpr ⟨i₀, rfl, hq₀⟩, rfl⟩, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨i, rfl, hi⟩ := (hmemS z).mp hz
    exact hmono.monotone (hmin i hi)
  have hS1 : S ∩ {z | z.1 = sInf (Prod.fst '' S)} = {iPoint r i₀} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, hx]
    constructor
    · rintro ⟨hz, hz1⟩
      obtain ⟨i, rfl, _⟩ := (hmemS z).mp hz
      rw [hmono.injective hz1]
    · rintro rfl
      exact ⟨(hmemS _).mpr ⟨i₀, rfl, hq₀⟩, rfl⟩
  unfold lexMin
  rw [hS1, hx, Set.image_singleton, csInf_singleton]

/-- The side of a set only depends on the points that can qualify for the vertex. -/
theorem setSide_inter {gs : ℕ → Fin Q.G.Ng} {ys : ℕ → Fin Q.G.Ny} {pt : ℕ → Pt} {A W : Set Pt}
    {u : ℕ} (hW : ∀ j z, qualAt Q gs ys pt u j z → z ∈ W) :
    SideAgree Q (setSide Q gs ys pt (A ∩ W)) (setSide Q gs ys pt A) u := by
  have h : ∀ j, qualSet Q gs ys pt (A ∩ W) u j = qualSet Q gs ys pt A u j := by
    intro j
    ext z
    exact ⟨fun ⟨⟨hA, _⟩, hq⟩ => ⟨hA, hq⟩, fun ⟨hA, hq⟩ => ⟨⟨hA, hW j z hq⟩, hq⟩⟩
  have hJ : setJ Q gs ys pt (A ∩ W) u = setJ Q gs ys pt A u := by
    unfold setJ
    simp_rw [h]
  refine ⟨hJ, fun _ => ?_⟩
  change lexMin (qualSet Q gs ys pt (A ∩ W) u (setJ Q gs ys pt (A ∩ W) u)) =
    lexMin (qualSet Q gs ys pt A u (setJ Q gs ys pt A u))
  rw [hJ, h]

/-! ## The windows of the pieces -/

/-- The gap `v` is a piece of the designated vertex `w + n - d` of a step `n < m` whose
direction is `up`. -/
def Owns (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) (m v : ℕ) : Prop :=
  ∃ n < m, ∃ ρ, rowAt Q gs ys (Q.w + n - Q.P.d) = some ρ ∧ upOf Q ρ = up ∧
    Q.w + n - Q.P.d ≤ v ∧ v ≤ Q.w + n - Q.P.d + ρ.e

open Classical in
/-- The length of the window of the gap `v` in the neighbour of direction `up`: `q_a` for the
class `a` of the gap if the gap is a piece of a vertex of this direction, and `0` otherwise. -/
def winCl (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) (m v : ℕ) : ℝ :=
  if Owns Q gs ys up m v then Q.G.q (gs v) else 0

theorem q_nonneg (G : StripGrid) (a : Fin G.Ng) : 0 ≤ G.q a := by
  rw [← G.q_first]
  exact G.q_strictMono.monotone (show (⟨0, G.Ng_pos⟩ : Fin G.Ng) ≤ a from Nat.zero_le _)

theorem winCl_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) (m v : ℕ) :
    0 ≤ winCl Q gs ys up m v := by
  unfold winCl
  split_ifs
  · exact q_nonneg Q.G _
  · exact le_rfl

theorem winCl_le (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (up : Bool) (m v : ℕ) :
    winCl Q gs ys up m v ≤ Q.G.q (gs v) := by
  unfold winCl
  split_ifs
  · exact le_rfl
  · exact q_nonneg Q.G _

/-- A point that qualifies for the designated vertex of a step `n < m` lies in the window of a
piece of this vertex. -/
theorem qual_mem_absW (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (m : ℕ)
    {n : ℕ} (hn : n < m) {j : ℕ} {z : Pt}
    (h : qualAt Q gs ys pt (Q.w + n - Q.P.d) j z) :
    z ∈ absW (K := Q.w - 1 + m) (fun v => (pt v.val).1)
      (fun v => winCl Q gs ys (upAt Q gs ys (Q.w + n - Q.P.d)) m v.val) := by
  have hw := Q.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  unfold qualAt at h
  rcases hr : rowAt Q gs ys (Q.w + n - Q.P.d) with _ | ρ
  · rw [hr] at h
    exact h.elim
  rw [hr] at h
  obtain ⟨p, hp1, -, -⟩ := h
  obtain ⟨-, hgaps, hE, -, -⟩ := rowAt_spec Q hr
  have hpe : p.val ≤ ρ.e := Nat.lt_succ_iff.mp p.isLt
  have hv : Q.w + n - Q.P.d + p.val < Q.w - 1 + m := by omega
  have hup : upAt Q gs ys (Q.w + n - Q.P.d) = upOf Q ρ := by
    unfold upAt
    rw [hr]
  have hown : Owns Q gs ys (upAt Q gs ys (Q.w + n - Q.P.d)) m (Q.w + n - Q.P.d + p.val) :=
    ⟨n, hn, ρ, hr, hup.symm, by omega, by omega⟩
  have hcl : winCl Q gs ys (upAt Q gs ys (Q.w + n - Q.P.d)) m (Q.w + n - Q.P.d + p.val) =
      Q.G.q (ρ.gaps p) := by
    unfold winCl
    rw [ite_eq_left hown, hgaps p]
  refine Set.mem_iUnion.mpr ⟨⟨Q.w + n - Q.P.d + p.val, hv⟩, ?_⟩
  refine ⟨?_, Set.mem_univ _⟩
  dsimp only
  rw [hcl]
  exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩

/-- On the window event `iWinEvent T k`, the vertices of a strip with positive gaps that lie in a
set of points with first coordinates in `(0, T]` are the vertices `1, ..., k`. -/
theorem range_inter_of_win {r : Samp} (hr : ∀ l, 0 < r.1 l) {T : ℝ} {k : ℕ}
    (hk : r ∈ WP_U6a.iWinEvent T k) {W : Set Pt} (hW : W ⊆ Ioc 0 T ×ˢ univ) :
    range (iPoint r) ∩ W = range (fun i : Fin k => iPoint r (i.val + 1)) ∩ W := by
  have hmono := iPoint_fst_strictMono hr
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨i, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    have h1 := (hW hz).1
    have hi0 : i ≠ 0 := by
      rintro rfl
      have : (iPoint r 0).1 = 0 := iPoint_fst_zero r
      linarith [h1.1]
    have hik : i ≤ k := by
      by_contra hik
      have h2 : (iPoint r (k + 1)).1 ≤ (iPoint r i).1 := hmono.monotone (by omega)
      linarith [hk.2.2, h1.2]
    refine ⟨⟨i - 1, by omega⟩, ?_⟩
    change iPoint r (i - 1 + 1) = iPoint r i
    congr 1
    omega
  · rintro ⟨⟨i, rfl⟩, hz⟩
    exact ⟨⟨_, rfl⟩, hz⟩

/-- The windows lie in `(0, T]`. -/
theorem absW_subset {K : ℕ} {a cl : Fin K → ℝ} {T : ℝ} (ha : ∀ v, 0 ≤ a v)
    (haT : ∀ v, a v + cl v ≤ T) : absW a cl ⊆ Ioc 0 T ×ˢ univ := by
  intro z hz
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
  have h := hv.1
  exact ⟨⟨by linarith [ha v, h.1], by linarith [haT v, h.2]⟩, Set.mem_univ _⟩

/-! ## Measurability -/

theorem measurableSet_qualAt_pt (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (u j : ℕ) : MeasurableSet {z : Pt | qualAt Q gs ys pt u j z} := by
  unfold qualAt
  rcases rowAt Q gs ys u with _ | ρ
  · exact MeasurableSet.empty
  · dsimp only
    unfold QualPt
    have : {z : Pt | ∃ p, (z.1 - (pt (u + p.val)).1, lamOf Q.G (upOf Q ρ) z.2) ∈
        pieceSet Q ρ p (Q.P.θ j)} = ⋃ p : Fin (ρ.e + 1),
          (fun z : Pt => (z.1 - (pt (u + p.val)).1, lamOf Q.G (upOf Q ρ) z.2)) ⁻¹'
            pieceSet Q ρ p (Q.P.θ j) := by
      ext z
      simp
    rw [this]
    refine MeasurableSet.iUnion fun p => measurableSet_preimage ?_ (measurableSet_pieceSet Q ρ p _)
    refine Continuous.measurable ((continuous_fst.sub continuous_const).prodMk ?_)
    unfold lamOf
    split_ifs
    · exact continuous_snd
    · exact continuous_const.sub continuous_snd

theorem measurable_spurClass_r (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (u : ℕ) : Measurable fun r : Samp => spurClass Q gs ys pt r u := by
  unfold spurClass
  refine measurable_natFindD _ (fun j => ?_) _
  have : {r : Samp | (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ i, qualAt Q gs ys pt u j (iPoint r i)} =
      {_r | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, (fun r : Samp => iPoint r i) ⁻¹'
        {z | qualAt Q gs ys pt u j z} := by
    ext r
    simp
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i =>
    measurableSet_preimage (WP_U6a.continuous_iPoint i).measurable
      (measurableSet_qualAt_pt Q gs ys pt u j))

theorem measurable_tgtIdx_r (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (u : ℕ) : Measurable fun r : Samp => tgtIdx Q gs ys pt r u := by
  unfold tgtIdx
  refine measurable_natFindD _ (fun i => ?_) _
  exact measurableSet_of_data (measurable_spurClass_r Q gs ys pt u)
    (P := fun j r => qualAt Q gs ys pt u j (iPoint r i)) fun j =>
      measurableSet_preimage (WP_U6a.continuous_iPoint i).measurable
        (measurableSet_qualAt_pt Q gs ys pt u j)

theorem measurable_realZ (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun r : Samp => (realSide Q gs ys pt r).z u :=
  measurable_of_data (measurable_tgtIdx_r Q gs ys pt u) (F := fun i r => iPoint r i)
    fun i => (WP_U6a.continuous_iPoint i).measurable

theorem measurable_realJ_r (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun r : Samp => (realSide Q gs ys pt r).J u :=
  measurable_spurClass_r Q gs ys pt u

theorem qualSet_range {ι : Type*} (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt)
    (P : ι → Pt) (u j : ℕ) :
    qualSet Q gs ys pt (range P) u j = P '' {i | qualAt Q gs ys pt u j (P i)} := by
  ext z
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

theorem measurable_setJ {ι : Type*} [Countable ι] (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny)
    (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun P : ι → Pt => setJ Q gs ys pt (range P) u := by
  unfold setJ
  refine measurable_natFindD _ (fun j => ?_) _
  have : {P : ι → Pt | (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ (qualSet Q gs ys pt (range P) u j).Nonempty} =
      {_P | 1 ≤ j ∧ j ≤ Q.P.Nθ} ∩ ⋃ i, (fun P : ι → Pt => P i) ⁻¹'
        {z | qualAt Q gs ys pt u j z} := by
    ext P
    simp only [qualSet_range, Set.image_nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_preimage]
    rfl
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i =>
    measurableSet_preimage (measurable_pi_apply i) (measurableSet_qualAt_pt Q gs ys pt u j))

theorem lexMin_image {ι : Type*} (P : ι → Pt) (s : Set ι) :
    lexMin (P '' s) = (sInf ((fun i => (P i).1) '' s),
      sInf ((fun i => (P i).2) '' {i | i ∈ s ∧ (P i).1 = sInf ((fun i => (P i).1) '' s)})) := by
  have h1 : Prod.fst '' (P '' s) = (fun i => (P i).1) '' s := Set.image_image _ _ _
  unfold lexMin
  rw [h1]
  congr 2
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨i, hi, rfl⟩, hz⟩, rfl⟩
    exact ⟨i, ⟨hi, hz⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hz⟩, rfl⟩
    exact ⟨P i, ⟨⟨i, hi, rfl⟩, hz⟩, rfl⟩

theorem measurable_sInf_image_bool {ι : Type*} [Finite ι] {Ω : Type*} [MeasurableSpace Ω]
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (b : ι → Bool) :
    Measurable fun ω => sInf ((fun i => f i ω) '' {i | b i = true}) :=
  Measurable.sInf (Set.toFinite _).countable fun i _ => hf i

theorem measurable_bool_of_set {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    [DecidablePred p] (hp : MeasurableSet {ω | p ω}) : Measurable fun ω => decide (p ω) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun ω => decide (p ω)) ⁻¹' {false} = {ω | p ω}ᶜ := by
      ext ω
      simp
    rw [this]
    exact hp.compl
  · have : (fun ω => decide (p ω)) ⁻¹' {true} = {ω | p ω} := by
      ext ω
      simp
    rw [this]
    exact hp

theorem measurable_setZ {ι : Type*} [Finite ι] (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny)
    (pt : ℕ → Pt) (u : ℕ) :
    Measurable fun P : ι → Pt => (setSide Q gs ys pt (range P)).z u := by
  classical
  have hJm := measurable_setJ (ι := ι) Q gs ys pt u
  obtain ⟨bq, hbq⟩ : ∃ bq : (ι → Pt) → ι → Bool,
      bq = fun (P : ι → Pt) (i : ι) =>
        decide (qualAt Q gs ys pt u (setJ Q gs ys pt (range P) u) (P i)) :=
    ⟨_, rfl⟩
  have hbqm : Measurable bq := by
    rw [hbq]
    refine measurable_pi_iff.mpr fun i => measurable_bool_of_set ?_
    exact measurableSet_of_data hJm (P := fun j P => qualAt Q gs ys pt u j (P i)) fun j =>
      measurableSet_preimage (t := {z | qualAt Q gs ys pt u j z}) (measurable_pi_apply i)
        (measurableSet_qualAt_pt Q gs ys pt u j)
  obtain ⟨xs, hxs⟩ : ∃ xs : (ι → Pt) → ℝ,
      xs = fun (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | bq P i = true}) := ⟨_, rfl⟩
  have hxsm : Measurable xs := by
    rw [hxs]
    exact measurable_of_data hbqm
      (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).1) '' {i | b i = true}))
      fun b => measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).1)
        (fun i => measurable_fst.comp (measurable_pi_apply i)) b
  obtain ⟨by', hby'⟩ : ∃ by' : (ι → Pt) → ι → Bool,
      by' = fun (P : ι → Pt) (i : ι) => decide (bq P i = true ∧ (P i).1 = xs P) := ⟨_, rfl⟩
  have hby'm : Measurable by' := by
    rw [hby']
    refine measurable_pi_iff.mpr fun i => measurable_bool_of_set ?_
    change MeasurableSet ({P | bq P i = true} ∩ {P | (P i).1 = xs P})
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply i |>.comp hbqm) (measurableSet_singleton true)
    · exact measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) hxsm
  have heq : ∀ P : ι → Pt, (setSide Q gs ys pt (range P)).z u =
      (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := by
    intro P
    change lexMin (qualSet Q gs ys pt (range P) u (setJ Q gs ys pt (range P) u)) = _
    rw [qualSet_range, lexMin_image]
    have hs : {i | qualAt Q gs ys pt u (setJ Q gs ys pt (range P) u) (P i)} =
        {i | bq P i = true} := by
      ext i
      rw [hbq]
      simp
    have hx : xs P = sInf ((fun i => (P i).1) '' {i | bq P i = true}) := by rw [hxs]
    rw [hs, ← hx]
    congr 2
    ext i
    rw [hby']
    simp
  have hfun : (fun P : ι → Pt => (setSide Q gs ys pt (range P)).z u) =
      fun P => (xs P, sInf ((fun i => (P i).2) '' {i | by' P i = true})) := funext heq
  rw [hfun]
  refine hxsm.prodMk ?_
  exact measurable_of_data hby'm
    (F := fun (b : ι → Bool) (P : ι → Pt) => sInf ((fun i => (P i).2) '' {i | b i = true}))
    fun b => measurable_sInf_image_bool (fun (i : ι) (P : ι → Pt) => (P i).2)
      (fun i => measurable_snd.comp (measurable_pi_apply i)) b

theorem continuous_choiceLen_pt {w : ℕ} (t : ℕ) (ch : List (Edge w)) :
    Continuous fun pt : ℕ → Pt => WP_U3.choiceLen pt t ch := by
  unfold WP_U3.choiceLen
  refine continuous_list_sum _ fun e _ => ?_
  have h1 := continuous_apply (A := fun _ : ℕ => Pt) (t + 1 - e.1.1.val)
  have h2 := continuous_apply (A := fun _ : ℕ => Pt) (t + 1 - e.1.2.val)
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  fun_prop

/-- **The cost of a step is measurable** in the spur classes, the points of the strip and the
target. -/
theorem measurable_lenStep {Ω : Type*} [MeasurableSpace Ω] (gs : ℕ → Fin Q.G.Ng)
    (ys : ℕ → Fin Q.G.Ny) {Js : Ω → ℕ → ℕ} (hJ : ∀ u, Measurable fun ω => Js ω u)
    {pt : Ω → ℕ → Pt} (hpt : Measurable pt) {z : Ω → Pt} (hz : Measurable z) (n : ℕ) :
    Measurable fun ω => lenStep Q V gs ys (Js ω) (pt ω) (z ω) n := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  obtain ⟨k, hk⟩ : ∃ k, k = Q.w + n + 1 := ⟨_, rfl⟩
  have hDm : Measurable fun ω => truncW (Js ω) k :=
    measurable_pi_iff.mpr fun i => hJ i.val
  have heq : ∀ ω, lenStep Q V gs ys (Js ω) (pt ω) (z ω) n =
      lenStep Q V gs ys (extN (truncW (Js ω) k)) (pt ω) (z ω) n := fun ω =>
    lenStep_congr Q V _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun m hm => (extN_truncW _ (by omega)).symm)
  have hfun : (fun ω => lenStep Q V gs ys (Js ω) (pt ω) (z ω) n) =
      fun ω => lenStep Q V gs ys (extN (truncW (Js ω) k)) (pt ω) (z ω) n := funext heq
  rw [hfun]
  refine measurable_of_data hDm
    (F := fun b ω => lenStep Q V gs ys (extN b) (pt ω) (z ω) n) fun b => ?_
  have hc : Continuous fun x : (ℕ → Pt) × Pt => lenStep Q V gs ys (extN b) x.1 x.2 n := by
    unfold lenStep
    refine ((continuous_choiceLen_pt _ _).comp continuous_fst).add ?_
    split_ifs
    · refine continuous_const.mul ?_
      have h1 := (continuous_apply (A := fun _ : ℕ => Pt) (Q.w + n - Q.P.d)).comp
        (continuous_fst : Continuous fun x : (ℕ → Pt) × Pt => x.1)
      have h2 : Continuous fun x : (ℕ → Pt) × Pt => x.2 := continuous_snd
      simp only [BHHBounds.sqDist]
      exact Real.continuous_sqrt.comp
        (((h1.fst.sub h2.fst).pow 2).add ((h1.snd.sub h2.snd).pow 2))
    · exact continuous_const
  have h2 : Measurable fun ω => (pt ω, z ω) := hpt.prodMk hz
  have h3 : Measurable ((fun x : (ℕ → Pt) × Pt => lenStep Q V gs ys (extN b) x.1 x.2 n) ∘
      fun ω => (pt ω, z ω)) := hc.measurable.comp h2
  exact h3

/-! ## Dependence on finitely many classes and points -/

theorem qualAt_pt_congr (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) {pt pt' : ℕ → Pt} {u : ℕ}
    (h : ∀ j < u + Q.P.d, pt j = pt' j) (J : ℕ) (z : Pt) :
    qualAt Q gs ys pt u J z ↔ qualAt Q gs ys pt' u J z := by
  have hEd := Q.P.E_lt
  unfold qualAt
  rcases hr : rowAt Q gs ys u with _ | ρ
  · exact Iff.rfl
  · obtain ⟨-, -, hE, -, -⟩ := rowAt_spec Q hr
    have hb : (fun p : Fin (ρ.e + 1) => (pt (u + p.val)).1) =
        fun p : Fin (ρ.e + 1) => (pt' (u + p.val)).1 := by
      funext p
      have := p.isLt
      rw [h _ (by omega)]
    dsimp only
    rw [hb]

theorem lenStep_pt_congr (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ)
    {pt pt' : ℕ → Pt} (z : Pt) {n : ℕ} (h : ∀ j ≤ Q.w + n, pt j = pt' j) :
    lenStep Q V gs ys Js pt z n = lenStep Q V gs ys Js pt' z n := by
  have hw := Q.w_pos
  unfold lenStep
  congr 1
  · rw [choiceLen_eq, choiceLen_eq]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [h _ (by omega), h _ (by omega)]
  · rw [h _ (by omega)]

/-- The side of a set at a vertex only depends on the qualification of points for this vertex. -/
theorem setSide_congr {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {pt pt' : ℕ → Pt}
    (A : Set Pt) {u : ℕ} (h : ∀ j z, qualAt Q gs ys pt u j z ↔ qualAt Q gs' ys' pt' u j z) :
    SideAgree Q (setSide Q gs ys pt A) (setSide Q gs' ys' pt' A) u := by
  have hq : ∀ j, qualSet Q gs ys pt A u j = qualSet Q gs' ys' pt' A u j := by
    intro j
    ext z
    exact and_congr Iff.rfl (h j z)
  have hJ : setJ Q gs ys pt A u = setJ Q gs' ys' pt' A u := by
    unfold setJ
    simp_rw [hq]
  refine ⟨hJ, fun _ => ?_⟩
  change lexMin (qualSet Q gs ys pt A u (setJ Q gs ys pt A u)) =
    lexMin (qualSet Q gs' ys' pt' A u (setJ Q gs' ys' pt' A u))
  rw [hJ, hq]

/-- The cost of a step only depends on the classes of the gaps before the vertex `w + n`, the
classes of the heights up to it, the points up to it, and the sides at the designated vertices
of the steps `m ≤ n`. -/
theorem lenGen_congr' {gs gs' : ℕ → Fin Q.G.Ng} {ys ys' : ℕ → Fin Q.G.Ny} {pt pt' : ℕ → Pt}
    {sm sp sm' sp' : Side} {n : ℕ} (hg : ∀ l < Q.w + n, gs l = gs' l)
    (hy : ∀ l < Q.w + n + 1, ys l = ys' l) (hpt : ∀ j ≤ Q.w + n, pt j = pt' j)
    (h : ∀ m ≤ n, if upAt Q gs ys (Q.w + m - Q.P.d) then SideAgree Q sp sp' (Q.w + m - Q.P.d)
      else SideAgree Q sm sm' (Q.w + m - Q.P.d)) :
    lenGen Q V gs ys pt sm sp n = lenGen Q V gs' ys' pt' sm' sp' n := by
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hup : ∀ m ≤ n, upAt Q gs ys (Q.w + m - Q.P.d) = upAt Q gs' ys' (Q.w + m - Q.P.d) :=
    fun m hm => upAt_congr Q (fun l hl => hg l (by omega)) (fun l hl => hy l (by omega))
  rw [lenGen_congr Q V pt h]
  unfold lenGen
  have hJ : ∀ m ≤ n, combJ Q gs ys sm' sp' (Q.w + m - Q.P.d) =
      combJ Q gs' ys' sm' sp' (Q.w + m - Q.P.d) := by
    intro m hm
    unfold combJ
    rw [hup m hm]
  rw [hup n le_rfl, lenStep_congr Q V pt _ hg hy hJ, lenStep_pt_congr Q V _ _ _ _ hpt]

end

end TSPConstant.WP_U6c
