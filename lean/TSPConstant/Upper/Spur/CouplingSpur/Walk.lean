/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

`cycleLen_serpentine_le` is adapted from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d), file
BHHBounds/Upper/PoissonCoupling.lean, Section 2 (`serpentine_cycleLen_le_bound`), through WP-U4's
`WP_U4.serpentine_cycleLen_le` (`Upper/Coupling/Serpentine.lean`). Copyright (c) 2026 Devin
O'Keefe. Released under the MIT license; the license text is in the file LICENSE-OKeefe at the
root of this Lean project. Changes: the strip paths are any nonempty lists of points whose first
point lies on the left side, whose last point deviates by at most `dev s` from the right side and
whose points lie in the horizontal band of their strip; the path lengths are not rescaled inside
the lemma; docstrings and line breaks are new.
-/
import TSPConstant.Upper.Spur.CouplingSpur.Strip
import TSPConstant.Upper.Spur.Forest.Walk

/-!
# The serpentine walk with doubled edges (Section 9.8)

Owned by WP-U6d (item 5 of WP-U6a's remaining work; `lean_work/wp/WP-U6s.md`, Section 5,
items 2 and 3). For `M` strips with all samples good, the paths with spurs of the strips
(Proposition 9.16(i), (ii)), carried to the unit square and traversed in serpentine order, give a
closed walk through the non-spurred vertices; Lemma 9.17 (`cycleLen_with_doubled_edges'`) adds the
spurred vertices by doubled edges, and shortcutting (`tourLength_le_cycleLen'`) bounds the
shortest tour through the arrivals of all strips.

* `uPt`, `aff`: the vertices of a strip and the points of its neighbours in the unit square;
  `euclidDist_aff` and `listPathLen_map_aff` (lengths scale by `1/(M h)`), `aff_nbrPt_up`,
  `aff_nbrPt_down` (a target of WP-U6s's `nbrPt` is a vertex of the neighbouring strip).
* `uPt_inj`: the vertices of good strips are distinct points.
* `cycleLen_serpentine_le`: the serpentine walk through `M` nonempty paths.
* `tourLength_le_walk`: **the closed walk with doubled edges** and its length.
* `listPathLen_range_le`: the path through the vertices of a strip in their order (used for the
  two boundary strips, paper:3843).

All declarations are in the namespace `TSPConstant.WP_U6d`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6d

noncomputable section

open BHHBounds (Pt euclidDist)
open WP_U6a (iStrip iPoint iWinEvent iMulti)
open WP_U6s (StripSample StripGood Tri nbrPt)

/-! ## Points of the strips in the unit square -/

/-- The point `v` of the coordinates of strip `s` (the strip occupies `ℝ × [0, h)`) in the unit
square of `M` strips of height `h`. -/
def aff (G : StripGrid) (M : ℕ) (s : Fin M) (v : Pt) : Pt :=
  (v.1 / (M * G.h), ((s.val : ℝ) + v.2 / G.h) / M)

/-- The vertex `j` of the sample `p` of strip `s` in the unit square (WP-U6a's `iArrPts` without
the shift of the index). -/
def uPt (G : StripGrid) (M : ℕ) (s : Fin M) (p : StripSample) (j : ℕ) : Pt :=
  aff G M s (iPoint p j)

theorem iArrPts_eq_uPt (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ) (p : StripSample)
    (i : Fin k) : WP_U6a.iArrPts G M s k p i = uPt G M s p (i.val + 1) := rfl

theorem uPt_fst (G : StripGrid) (M : ℕ) (s : Fin M) (p : StripSample) (j : ℕ) :
    (uPt G M s p j).1 = (iPoint p j).1 / (M * G.h) := rfl

theorem euclidDist_aff (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) (v v' : Pt) :
    euclidDist (aff G M s v) (aff G M s v') = euclidDist v v' / (M * G.h) := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  have hsq : BHHBounds.sqDist (aff G M s v) (aff G M s v') =
      BHHBounds.sqDist v v' / (M * G.h) ^ 2 := by
    unfold BHHBounds.sqDist aff
    have hh := G.h_pos.ne'
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
    ring
  unfold euclidDist
  rw [hsq, Real.sqrt_div (BHHBounds.sqDist_nonneg _ _), Real.sqrt_sq hT.le]

theorem listPathLen_map_aff (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) (f : ℕ → Pt) :
    ∀ l : List ℕ, BHHBounds.Upper.listPathLen (l.map fun j => aff G M s (f j)) =
      BHHBounds.Upper.listPathLen (l.map f) / (M * G.h)
  | [] => by simp [BHHBounds.Upper.listPathLen]
  | [_] => by simp [BHHBounds.Upper.listPathLen]
  | a :: b :: rest => by
    simp only [List.map_cons, BHHBounds.Upper.listPathLen] at *
    have ih := listPathLen_map_aff G hM s f (b :: rest)
    simp only [List.map_cons] at ih
    rw [ih, euclidDist_aff G hM s, add_div]

/-- A target in the neighbour above (direction `+1`) is a vertex of strip `s + 1`. -/
theorem aff_nbrPt_up (G : StripGrid) {M : ℕ} (s c : Fin M) (hc : c.val = s.val + 1)
    (ω : Tri) (j : ℕ) : aff G M s (nbrPt G ω true j) = uPt G M c ω.2.2 j := by
  have hh := G.h_pos.ne'
  have hc' : (c.val : ℝ) = (s.val : ℝ) + 1 := by exact_mod_cast hc
  have hn : nbrPt G ω true j = ((iPoint ω.2.2 j).1, G.h + (iPoint ω.2.2 j).2) := rfl
  rw [hn]
  refine Prod.ext rfl ?_
  change ((s.val : ℝ) + (G.h + (iPoint ω.2.2 j).2) / G.h) / M =
    ((c.val : ℝ) + (iPoint ω.2.2 j).2 / G.h) / M
  congr 1
  rw [hc', add_div G.h, div_self hh]
  ring

/-- A target in the neighbour below (direction `-1`) is a vertex of strip `s - 1`. -/
theorem aff_nbrPt_down (G : StripGrid) {M : ℕ} (s b : Fin M) (hb : b.val + 1 = s.val)
    (ω : Tri) (j : ℕ) : aff G M s (nbrPt G ω false j) = uPt G M b ω.2.1 j := by
  have hh := G.h_pos.ne'
  have hb' : (s.val : ℝ) = (b.val : ℝ) + 1 := by exact_mod_cast hb.symm
  have hn : nbrPt G ω false j = ((iPoint ω.2.1 j).1, (iPoint ω.2.1 j).2 - G.h) := rfl
  rw [hn]
  refine Prod.ext rfl ?_
  change ((s.val : ℝ) + ((iPoint ω.2.1 j).2 - G.h) / G.h) / M =
    ((b.val : ℝ) + (iPoint ω.2.1 j).2 / G.h) / M
  congr 1
  rw [hb', sub_div _ G.h, div_self hh]
  ring

/-- The heights of the vertices of a good sample of strip `s` lie in `[s/M, (s+1)/M)`. -/
theorem uPt_snd_mem (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) {p : StripSample}
    (hp : StripGood G p) (j : ℕ) :
    (s.val : ℝ) / M ≤ (uPt G M s p j).2 ∧ (uPt G M s p j).2 < ((s.val : ℝ) + 1) / M := by
  have hh := G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hy := hp.2 j
  have h0 : 0 ≤ (iPoint p j).2 / G.h := div_nonneg hy.1 hh.le
  have h1 : (iPoint p j).2 / G.h < 1 := (div_lt_one hh).mpr hy.2
  change (s.val : ℝ) / M ≤ ((s.val : ℝ) + (iPoint p j).2 / G.h) / M ∧
    ((s.val : ℝ) + (iPoint p j).2 / G.h) / M < ((s.val : ℝ) + 1) / M
  exact ⟨div_le_div_of_nonneg_right (by linarith) hMr.le,
    div_lt_div_of_pos_right (by linarith) hMr⟩

/-- The vertices of good samples of the strips are distinct points of the unit square. -/
theorem uPt_inj (G : StripGrid) {M : ℕ} (hM : 0 < M) (ω : Fin M → StripSample)
    (hω : ∀ s, StripGood G (ω s)) {s s' : Fin M} {j j' : ℕ}
    (h : uPt G M s (ω s) j = uPt G M s' (ω s') j') : s = s' ∧ j = j' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hT : (0 : ℝ) < M * G.h := mul_pos hMr G.h_pos
  have hs : s = s' := by
    have h1 := uPt_snd_mem G hM s (hω s) j
    have h2 := uPt_snd_mem G hM s' (hω s') j'
    rw [h] at h1
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (s.val : ℝ) + 1 ≤ s'.val := by exact_mod_cast hlt
      have e : ((s.val : ℝ) + 1) / M ≤ (s'.val : ℝ) / M := div_le_div_of_nonneg_right this hMr.le
      linarith [h1.2, h2.1]
    · have : (s'.val : ℝ) + 1 ≤ s.val := by exact_mod_cast hlt
      have e : ((s'.val : ℝ) + 1) / M ≤ (s.val : ℝ) / M := div_le_div_of_nonneg_right this hMr.le
      linarith [h1.1, h2.2]
  subst hs
  refine ⟨rfl, ?_⟩
  have hx := congrArg Prod.fst h
  rw [uPt_fst, uPt_fst, div_left_inj₀ hT.ne'] at hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hx (iPoint_fst_strictMono (hω s).1 hlt).ne
  · exact absurd hx (iPoint_fst_strictMono (hω s).1 hlt).ne'

/-! ## The serpentine walk -/

theorem mem_serpentineConcat {M : ℕ} (Q : Fin M → List Pt) (x : Pt) :
    x ∈ BHHBounds.Upper.serpentineConcat Q ↔ ∃ s, x ∈ Q s := by
  unfold BHHBounds.Upper.serpentineConcat
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨l, ⟨s, hs⟩, hx⟩
    refine ⟨s, ?_⟩
    rw [← hs] at hx
    split_ifs at hx
    · exact hx
    · exact List.mem_reverse.mp hx
  · rintro ⟨s, hx⟩
    refine ⟨_, ⟨s, rfl⟩, ?_⟩
    split_ifs
    · exact hx
    · exact List.mem_reverse.mpr hx

/-- The serpentine walk through `M` nonempty paths whose first points lie on the left side, whose
last points deviate by at most `dev s` from the right side, and whose points lie in the
horizontal bands of their strips (WP-U4's `serpentine_cycleLen_le` for general paths). -/
theorem cycleLen_serpentine_le {M' : ℕ} (Q : Fin (M' + 1) → List Pt) (hne : ∀ s, Q s ≠ [])
    (dev : Fin (M' + 1) → ℝ) (hdev : ∀ s, 0 ≤ dev s)
    (hhead : ∀ s, ((Q s).head (hne s)).1 = 0)
    (hlast : ∀ s, |((Q s).getLast (hne s)).1 - 1| ≤ dev s)
    (hy : ∀ s, ∀ x ∈ Q s, (s.val : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ x.2 ∧
      x.2 ≤ ((s.val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ)) :
    BHHBounds.Upper.cycleLen (BHHBounds.Upper.serpentineConcat Q) ≤
      ∑ s, BHHBounds.Upper.listPathLen (Q s) + 3 * ∑ s, dev s + 4 := by
  have hMr : (0 : ℝ) < ((M' + 1 : ℕ) : ℝ) := by positivity
  rw [BHHBounds.Upper.cycleLen_serpentine Q hne]
  have hyh := fun s => hy s _ (List.head_mem (hne s))
  have hyl := fun s => hy s _ (List.getLast_mem (hne s))
  have hunit : ∀ (s : Fin (M' + 1)) (x : Pt), (s.val : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ x.2 →
      x.2 ≤ ((s.val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ) → 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    intro s x h1 h2
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hMr.le) h1, le_trans h2 ?_⟩
    rw [div_le_one hMr]
    have := s.isLt
    exact_mod_cast this
  -- the jumps between neighbouring strips
  have hjump_le : ∀ s : Fin M',
      (if s.val % 2 = 0 then
          euclidDist ((Q s.castSucc).getLast (hne _)) ((Q s.succ).getLast (hne _))
        else
          euclidDist ((Q s.castSucc).head (hne _)) ((Q s.succ).head (hne _))) ≤
      dev s.castSucc + dev s.succ + 2 / ((M' + 1 : ℕ) : ℝ) := by
    intro s
    have hsucc_val : ((s.succ : Fin (M' + 1)).val : ℝ) =
        ((s.castSucc : Fin (M' + 1)).val : ℝ) + 1 := by
      simp
    have hydiff : ∀ a b : Pt,
        ((s.castSucc : Fin (M' + 1)).val : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ a.2 →
        a.2 ≤ (((s.castSucc : Fin (M' + 1)).val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ) →
        ((s.succ : Fin (M' + 1)).val : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ b.2 →
        b.2 ≤ (((s.succ : Fin (M' + 1)).val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ) →
        |a.2 - b.2| ≤ 2 / ((M' + 1 : ℕ) : ℝ) := by
      intro a b h1 h2 h3 h4
      rw [hsucc_val] at h3 h4
      have e1 : (((s.castSucc : Fin (M' + 1)).val : ℝ) + 1 + 1) / ((M' + 1 : ℕ) : ℝ) =
          ((s.castSucc : Fin (M' + 1)).val : ℝ) / ((M' + 1 : ℕ) : ℝ) +
            2 / ((M' + 1 : ℕ) : ℝ) := by ring
      have h2pos : 0 ≤ 2 / ((M' + 1 : ℕ) : ℝ) := by positivity
      rw [abs_le]
      constructor <;> linarith
    split_ifs
    · have hl1 := BHHBounds.euclidDist_le_l1 ((Q s.castSucc).getLast (hne _))
        ((Q s.succ).getLast (hne _))
      have hd1 := hlast s.castSucc
      have hd2 := hlast s.succ
      have hdx : |((Q s.castSucc).getLast (hne _)).1 - ((Q s.succ).getLast (hne _)).1| ≤
          dev s.castSucc + dev s.succ := by
        have := abs_sub_le ((Q s.castSucc).getLast (hne _)).1 1 ((Q s.succ).getLast (hne _)).1
        rw [abs_sub_comm 1] at this
        linarith
      have hyd := hydiff _ _ (hyl s.castSucc).1 (hyl s.castSucc).2 (hyl s.succ).1 (hyl s.succ).2
      linarith
    · have hl1 := BHHBounds.euclidDist_le_l1 ((Q s.castSucc).head (hne _))
        ((Q s.succ).head (hne _))
      rw [hhead, hhead, sub_self, abs_zero, zero_add] at hl1
      have hyd := hydiff _ _ (hyh s.castSucc).1 (hyh s.castSucc).2 (hyh s.succ).1 (hyh s.succ).2
      linarith [hdev s.castSucc, hdev s.succ]
  have hsum_jumps : (∑ s : Fin M',
      if s.val % 2 = 0 then
        euclidDist ((Q s.castSucc).getLast (hne _)) ((Q s.succ).getLast (hne _))
      else
        euclidDist ((Q s.castSucc).head (hne _)) ((Q s.succ).head (hne _))) ≤
      2 * (∑ s : Fin (M' + 1), dev s) + 2 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M'))) fun s _ => hjump_le s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have hcs : ∑ s : Fin M', dev s.castSucc ≤ ∑ s : Fin (M' + 1), dev s := by
      rw [Fin.sum_univ_castSucc (f := fun s : Fin (M' + 1) => dev s)]
      linarith [hdev (Fin.last M')]
    have hsc : ∑ s : Fin M', dev s.succ ≤ ∑ s : Fin (M' + 1), dev s := by
      rw [Fin.sum_univ_succ (f := fun s : Fin (M' + 1) => dev s)]
      linarith [hdev 0]
    have h2m : (M' : ℝ) * (2 / ((M' + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hMr]
      have hM_eq : ((M' + 1 : ℕ) : ℝ) = (M' : ℝ) + 1 := by push_cast; ring
      linarith
    linarith
  -- the closing edge
  have hclose : euclidDist (if M' % 2 = 0 then (Q (Fin.last M')).getLast (hne _)
      else (Q (Fin.last M')).head (hne _)) ((Q 0).head (hne 0)) ≤
      (∑ s : Fin (M' + 1), dev s) + 2 := by
    have hlast_term : dev (Fin.last M') ≤ ∑ s : Fin (M' + 1), dev s :=
      Finset.single_le_sum (f := fun s : Fin (M' + 1) => dev s) (fun s _ => hdev s)
        (Finset.mem_univ (Fin.last M'))
    have hsum0 : 0 ≤ ∑ s : Fin (M' + 1), dev s := Finset.sum_nonneg fun s _ => hdev s
    have h0 := hunit 0 _ (hyh 0).1 (hyh 0).2
    split_ifs
    · have hl1 := BHHBounds.euclidDist_le_l1 ((Q (Fin.last M')).getLast (hne _))
        ((Q 0).head (hne 0))
      rw [hhead, sub_zero] at hl1
      have hx := hlast (Fin.last M')
      have hx' : |((Q (Fin.last M')).getLast (hne _)).1| ≤ dev (Fin.last M') + 1 := by
        have := abs_add_le (((Q (Fin.last M')).getLast (hne _)).1 - 1) 1
        simp only [sub_add_cancel, abs_one] at this
        linarith
      have h1 := hunit _ _ (hyl (Fin.last M')).1 (hyl (Fin.last M')).2
      have hyd : |((Q (Fin.last M')).getLast (hne _)).2 - ((Q 0).head (hne 0)).2| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have hl1 := BHHBounds.euclidDist_le_l1 ((Q (Fin.last M')).head (hne _))
        ((Q 0).head (hne 0))
      rw [hhead, hhead, sub_self, abs_zero, zero_add] at hl1
      have h1 := hunit _ _ (hyh (Fin.last M')).1 (hyh (Fin.last M')).2
      have hyd : |((Q (Fin.last M')).head (hne _)).2 - ((Q 0).head (hne 0)).2| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  linarith

/-! ## The closed walk with doubled edges -/

/-- **The closed walk of Section 9.8** (`WP-U6s.md`, Section 5, items 2 and 3). Let `M` good
strip samples have `N s` arrivals in `(0, M h]`; for every strip `s` let the vertices
`0, ..., N s` be split into a path `P s` from the vertex `0` to one of the last `w` vertices and
spurred vertices `Sp s`, each with a target `tg s u` that is a vertex of some strip in the window
and lies to the right of `u`, and let the length of `P s` (in the unit square) plus twice the
doubled edges be at most `c s`. Then the shortest tour through the arrivals of all strips is at
most `∑ c s` plus three times the deviations of the right ends from the right side, plus `4`. -/
theorem tourLength_le_walk (G : StripGrid) {M : ℕ} (hM : 0 < M) {w : ℕ} (hw : 1 ≤ w)
    (ω : Fin M → StripSample) (hgood : ∀ s, StripGood G (ω s))
    (N : Fin M → ℕ) (hN : ∀ s, ω s ∈ iWinEvent (M * G.h) (N s))
    (P Sp : Fin M → List ℕ) (tg : Fin M → ℕ → Pt)
    (hperm : ∀ s, (P s ++ Sp s).Perm (List.range (N s + 1)))
    (hne : ∀ s, P s ≠ []) (hhead : ∀ s, (P s).head (hne s) = 0)
    (hlast : ∀ s, N s + 1 - w ≤ (P s).getLast (hne s))
    (htg : ∀ s, ∀ u ∈ Sp s, ∃ s' j, j ≤ N s' ∧ tg s u = uPt G M s' (ω s') j)
    (htgx : ∀ s, ∀ u ∈ Sp s, (uPt G M s (ω s) u).1 < (tg s u).1)
    (c : Fin M → ℝ)
    (hc : ∀ s, BHHBounds.Upper.listPathLen ((P s).map (iPoint (ω s))) / (M * G.h) +
      2 * ((Sp s).map fun u => euclidDist (uPt G M s (ω s) u) (tg s u)).sum ≤ c s)
    {r : ℕ} (e : (Σ s : Fin M, Fin (N s)) ≃ Fin r) :
    BHHBounds.tourLength (WP_U6a.iMultiPts G M N e ω) ≤
      ∑ s, c s + 3 * ∑ s, ((M * G.h - (iPoint (ω s) (N s + 1 - w)).1) / (M * G.h)) + 4 := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hT : (0 : ℝ) < M * G.h := mul_pos hMr G.h_pos
  have hg : ∀ s l, 0 ≤ (ω s).1 l := fun s l => ((hgood s).1 l).le
  have hinj : ∀ {s s' : Fin M} {j j' : ℕ}, uPt G M s (ω s) j = uPt G M s' (ω s') j' →
      s = s' ∧ j = j' := fun h => uPt_inj G hM ω hgood h
  have hnodup : ∀ s, (P s ++ Sp s).Nodup := fun s =>
    (hperm s).nodup_iff.mpr (List.nodup_range)
  have hmem : ∀ s j, j ∈ P s ++ Sp s ↔ j ≤ N s := fun s j => by
    rw [(hperm s).mem_iff, List.mem_range]
    omega
  have hmemP : ∀ s j, j ∈ P s → j ≤ N s := fun s j hj =>
    (hmem s j).mp (List.mem_append.mpr (Or.inl hj))
  have hmemSp : ∀ s j, j ∈ Sp s → j ≤ N s := fun s j hj =>
    (hmem s j).mp (List.mem_append.mpr (Or.inr hj))
  -- the paths in the unit square and the serpentine walk
  set Ql : Fin M → List Pt := fun s => (P s).map (uPt G M s (ω s)) with hQl
  have hQne : ∀ s, Ql s ≠ [] := fun s => by simpa [hQl] using hne s
  -- the vertices and the spurred vertices
  set X : Finset Pt := Finset.univ.biUnion fun s =>
    (Finset.range (N s + 1)).image (uPt G M s (ω s)) with hXdef
  set SpF : Finset Pt := Finset.univ.biUnion fun s =>
    (Sp s).toFinset.image (uPt G M s (ω s)) with hSpFdef
  have hmemX : ∀ s j, j ≤ N s → uPt G M s (ω s) j ∈ X := fun s j hj =>
    Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hmemX' : ∀ x ∈ X, ∃ s j, j ≤ N s ∧ uPt G M s (ω s) j = x := by
    intro x hx
    obtain ⟨s, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨s, j, by have := Finset.mem_range.mp hj; omega, rfl⟩
  have hmemSpF' : ∀ x ∈ SpF, ∃ s j, j ∈ Sp s ∧ uPt G M s (ω s) j = x := by
    intro x hx
    obtain ⟨s, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨s, j, List.mem_toFinset.mp hj, rfl⟩
  -- the targets as a map of points
  set z : Pt → Pt := fun x =>
    if h : ∃ q : Fin M × ℕ, q.2 ∈ Sp q.1 ∧ uPt G M q.1 (ω q.1) q.2 = x then
      tg h.choose.1 h.choose.2 else x with hzdef
  have hz : ∀ s j, j ∈ Sp s → z (uPt G M s (ω s) j) = tg s j := by
    intro s j hj
    have h : ∃ q : Fin M × ℕ, q.2 ∈ Sp q.1 ∧ uPt G M q.1 (ω q.1) q.2 = uPt G M s (ω s) j :=
      ⟨(s, j), hj, rfl⟩
    rw [hzdef]
    simp only [h, dite_true]
    obtain ⟨e1, e2⟩ := hinj h.choose_spec.2
    exact congrArg₂ tg e1 e2
  -- the hypotheses of Lemma 9.17
  have hSpX : SpF ⊆ X := by
    intro x hx
    obtain ⟨s, j, hj, rfl⟩ := hmemSpF' x hx
    exact hmemX s j (hmemSp s j hj)
  have hzX : ∀ u ∈ SpF, z u ∈ X ∧ u.1 < (z u).1 := by
    intro u hu
    obtain ⟨s, j, hj, rfl⟩ := hmemSpF' u hu
    rw [hz s j hj]
    obtain ⟨s', j', hj', htgeq⟩ := htg s j hj
    exact ⟨htgeq ▸ hmemX s' j' hj', htgx s j hj⟩
  have hW₀ : ∀ x ∈ X \ SpF, x ∈ BHHBounds.Upper.serpentineConcat Ql := by
    intro x hx
    obtain ⟨hxX, hxSp⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨s, j, hj, rfl⟩ := hmemX' x hxX
    rw [mem_serpentineConcat]
    refine ⟨s, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
    rcases List.mem_append.mp ((hmem s j).mpr hj) with h | h
    · exact h
    · exact absurd (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
        Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr h, rfl⟩⟩) hxSp
  have hW₀X : ∀ x ∈ BHHBounds.Upper.serpentineConcat Ql, x ∈ X := by
    intro x hx
    rw [mem_serpentineConcat] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    exact hmemX s j (hmemP s j hj)
  obtain ⟨W, hXW, -, hWlen⟩ :=
    WP_U6d.cycleLen_with_doubled_edges' X SpF hSpX z hzX _ hW₀ hW₀X
  -- the tour through the arrivals
  have hxinj : Function.Injective (WP_U6a.iMultiPts G M N e ω) := by
    intro i i' hii'
    apply e.symm.injective
    have h := hinj (s := (e.symm i).1) (s' := (e.symm i').1) (j := (e.symm i).2.val + 1)
      (j' := (e.symm i').2.val + 1) hii'
    generalize e.symm i = a at h ⊢
    generalize e.symm i' = b at h ⊢
    obtain ⟨s1, j1⟩ := a
    obtain ⟨s2, j2⟩ := b
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    subst h1
    have : j1 = j2 := Fin.ext (by omega)
    subst this
    rfl
  have hxX : ∀ i, WP_U6a.iMultiPts G M N e ω i ∈ W := by
    intro i
    refine hXW _ (hmemX (e.symm i).1 ((e.symm i).2.val + 1) ?_)
    have := (e.symm i).2.isLt
    omega
  have htour := WP_U6d.tourLength_le_cycleLen' _ hxinj W hxX
  -- the sum of the doubled edges
  have hsum : ∑ x ∈ SpF, euclidDist x (z x) =
      ∑ s, ((Sp s).map fun u => euclidDist (uPt G M s (ω s) u) (tg s u)).sum := by
    rw [hSpFdef, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_image (fun j _ j' _ hjj' => (hinj hjj').2)]
      rw [Finset.sum_congr rfl fun j hj => by rw [hz s j (List.mem_toFinset.mp hj)]]
      exact List.sum_toFinset _ (hnodup s).of_append_right
    · intro s _ s' _ hss'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', _, hjj'⟩ := Finset.mem_image.mp hx'
      exact hss' (hinj hjj').1.symm
  -- the serpentine walk
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hXle : ∀ s j, j ≤ N s → (iPoint (ω s) j).1 ≤ ((M' + 1 : ℕ) : ℝ) * G.h :=
    fun s j hj => iPoint_fst_le_of_win (hN s) hj
  have hdev : ∀ s, 0 ≤ (((M' + 1 : ℕ) : ℝ) * G.h - (iPoint (ω s) (N s + 1 - w)).1) /
      (((M' + 1 : ℕ) : ℝ) * G.h) := fun s =>
    div_nonneg (by linarith [hXle s (N s + 1 - w) (by omega)]) hT.le
  have hhead' : ∀ s, ((Ql s).head (hQne s)).1 = 0 := by
    intro s
    simp only [hQl]
    rw [List.head_map, hhead s, uPt_fst, iPoint_fst, Finset.range_zero, Finset.sum_empty,
      zero_div]
  have hlast' : ∀ s, |((Ql s).getLast (hQne s)).1 - 1| ≤
      (((M' + 1 : ℕ) : ℝ) * G.h - (iPoint (ω s) (N s + 1 - w)).1) /
        (((M' + 1 : ℕ) : ℝ) * G.h) := by
    intro s
    simp only [hQl]
    rw [List.getLast_map, uPt_fst]
    set ℓ := (P s).getLast (hne s)
    have hℓ : ℓ ≤ N s := hmemP s ℓ (List.getLast_mem _)
    have h1 := iPoint_fst_mono (hg s) (hlast s)
    have h2 := hXle s ℓ hℓ
    have hle1 : (iPoint (ω s) ℓ).1 / (((M' + 1 : ℕ) : ℝ) * G.h) ≤ 1 :=
      (div_le_one hT).mpr h2
    rw [abs_of_nonpos (by linarith), sub_div, div_self hT.ne']
    have : (iPoint (ω s) (N s + 1 - w)).1 / (((M' + 1 : ℕ) : ℝ) * G.h) ≤
        (iPoint (ω s) ℓ).1 / (((M' + 1 : ℕ) : ℝ) * G.h) :=
      div_le_div_of_nonneg_right h1 hT.le
    linarith
  have hy' : ∀ s, ∀ x ∈ Ql s, (s.val : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ x.2 ∧
      x.2 ≤ ((s.val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ) := by
    intro s x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have := uPt_snd_mem G hM s (hgood s) j
    exact ⟨this.1, this.2.le⟩
  have hserp := cycleLen_serpentine_le Ql hQne (fun s => (((M' + 1 : ℕ) : ℝ) * G.h -
    (iPoint (ω s) (N s + 1 - w)).1) / (((M' + 1 : ℕ) : ℝ) * G.h)) hdev hhead' hlast' hy'
  beta_reduce at hserp
  have hlen : ∀ s, BHHBounds.Upper.listPathLen (Ql s) =
      BHHBounds.Upper.listPathLen ((P s).map (iPoint (ω s))) / (((M' + 1 : ℕ) : ℝ) * G.h) :=
    fun s => listPathLen_map_aff G hM s (iPoint (ω s)) (P s)
  simp_rw [hlen] at hserp
  rw [WP_U6a.cycleLen_eq_okeefe (BHHBounds.Upper.serpentineConcat Ql), hsum] at hWlen
  have hcsum : ∑ s, (BHHBounds.Upper.listPathLen ((P s).map (iPoint (ω s))) /
      (((M' + 1 : ℕ) : ℝ) * G.h) +
      2 * ((Sp s).map fun u => euclidDist (uPt G (M' + 1) s (ω s) u) (tg s u)).sum) ≤
      ∑ s, c s := Finset.sum_le_sum fun s _ => hc s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcsum
  linarith

/-- The path through the vertices `0, ..., N` of a good strip sample in their order has length
at most `X_N + N h` (the path of the two boundary strips, paper:3843). -/
theorem listPathLen_range_le (G : StripGrid) {p : StripSample} (hp : StripGood G p) (N : ℕ) :
    BHHBounds.Upper.listPathLen ((List.range (N + 1)).map (iPoint p)) ≤
      (iPoint p N).1 + N * G.h := by
  induction N with
  | zero => simp [BHHBounds.Upper.listPathLen, iPoint_fst]
  | succ n ih =>
    have hne : (List.range (n + 1)).map (iPoint p) ≠ [] := by simp
    rw [List.range_succ, List.map_append, List.map_singleton,
      BHHBounds.Upper.listPathLen_append_singleton _ hne]
    have hlast : ((List.range (n + 1)).map (iPoint p)).getLast hne = iPoint p n := by
      rw [List.getLast_map, List.getLast_range]
      simp
    rw [hlast]
    have hd := BHHBounds.euclidDist_le_l1 (iPoint p n) (iPoint p (n + 1))
    have hx : (iPoint p (n + 1)).1 = (iPoint p n).1 + p.1 n := Finset.sum_range_succ _ _
    have hgap : 0 < p.1 n := hp.1 n
    have hdx : |(iPoint p n).1 - (iPoint p (n + 1)).1| = p.1 n := by
      rw [hx, sub_add_cancel_left, abs_neg, abs_of_pos hgap]
    have hy1 := hp.2 n
    have hy2 := hp.2 (n + 1)
    have hdy : |(iPoint p n).2 - (iPoint p (n + 1)).2| ≤ G.h := by
      rw [iPoint_snd, iPoint_snd, abs_le]
      constructor <;> linarith [hy1.1, hy1.2, hy2.1, hy2.2]
    push_cast
    linarith

end

end TSPConstant.WP_U6d
