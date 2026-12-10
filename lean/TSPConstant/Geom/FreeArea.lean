/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Triangle
import TSPConstant.Geom.Ring
import TSPCheck.Geom.FreeArea

/-!
# Free areas

Owned by WP-N6 (BLUEPRINT.md Section 4.2): the soundness of `TSPCheck/Geom/FreeArea.lean` for
every model `TSPConstant.DirArithModel`.

* `WP_N6.stripRingLo_shift`: the ring bound of WP-N3b (Lemma 6.6, `lem:ring`) for a ring
  `s < |q - v| ≤ s'` bounds the area of every shifted ring `s + σ < |q - v| ≤ s' + σ`, `σ ≥ 0`,
  outside the two disks, because the half-widths `ψ(ρ; ℓ, b)` do not increase in `ρ` when `b ≥ ℓ`
  (`WP_N6.ringPsi_anti`, proof of Lemma 6.6, paper:949-950) and `Ω` is nondecreasing; this is the
  argument of Lemma 8.16 (`lem:ringshift`, paper:1782-1806).
* `WP_N6.ringLoop_sound`: the ring loop bounds the area of the ring from its start to its cap
  (`WP_N6.area_annulus_split`: rings with a common edge split the area).
* `FreeArea.freeLo_sound`: Lemma 8.10 (`lem:free`, paper:1449-1462).
* `FreeArea.shiftLo_sound`: Lemma 8.16(b).
-/
open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel Elem

namespace WP_N6

/-! ## Real facts -/

theorem measurableSet_annulus (v : Pt) (s s' : ℝ) : MeasurableSet (annulus v s s') := by
  rw [WP_N3b.annulus_eq_sdiff]
  exact (WP_N3a.measurableSet_cdisk v s').diff (WP_N3a.measurableSet_cdisk v s)

theorem area_nonneg (A : Set Pt) : 0 ≤ area A := ENNReal.toReal_nonneg

/-- Splitting a ring `a < |q - v| ≤ c` at `b` splits its area outside a measurable set. -/
theorem area_annulus_split (v : Pt) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {W : Set Pt}
    (hW : MeasurableSet W) :
    area (annulus v a c \ W) = area (annulus v a b \ W) + area (annulus v b c \ W) := by
  have hset : annulus v a c \ W = (annulus v a b \ W) ∪ (annulus v b c \ W) := by
    ext q
    simp only [annulus, mem_sdiff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hq : euclidDist q v ≤ b
      · exact Or.inl ⟨⟨h1, hq⟩, h3⟩
      · exact Or.inr ⟨⟨not_le.mp hq, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, h2.trans hbc⟩, h3⟩
      · exact ⟨⟨lt_of_le_of_lt hab h1, h2⟩, h3⟩
  have hdisj : Disjoint (annulus v a b \ W) (annulus v b c \ W) := by
    refine Set.disjoint_left.mpr fun q h1 h2 => ?_
    simp only [annulus, mem_sdiff, mem_ofPred_eq] at h1 h2
    linarith [h1.1.2, h2.1.1]
  have hm : MeasurableSet (annulus v b c \ W) := (measurableSet_annulus v b c).diff hW
  have hf1 : volume (annulus v a b \ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top v a b) (measure_mono sdiff_subset)
  have hf2 : volume (annulus v b c \ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top v b c) (measure_mono sdiff_subset)
  unfold area
  rw [hset, measure_union hdisj hm, ENNReal.toReal_add hf1 hf2]

theorem measurableSet_disks (v' v'' : Pt) (b' b'' : ℝ) :
    MeasurableSet (cdisk v' b' ∪ cdisk v'' b'') :=
  (WP_N3a.measurableSet_cdisk v' b').union (WP_N3a.measurableSet_cdisk v'' b'')

/-- `ψ(ρ; ℓ, b)` does not increase in `ρ` when `b ≥ ℓ` (proof of Lemma 6.6, paper:949-950). -/
theorem ringPsi_anti {ρ ρ' ℓ b : ℝ} (hρ : 0 < ρ) (hρρ : ρ ≤ ρ') (hℓ : 0 < ℓ) (hb : ℓ ≤ b) :
    ringPsi ρ' ℓ b ≤ ringPsi ρ ℓ b := by
  unfold ringPsi
  apply Real.antitone_arccos
  have hρ' : 0 < ρ' := hρ.trans_le hρρ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ ρ' - ρ := by linarith
  have h2 : ℓ ^ 2 - b ^ 2 - ρ * ρ' ≤ 0 := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2, mul_pos hℓ hρ]

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- **One ring, shifted** (Lemma 6.6 with Lemma 8.16(a)): the ring bound of `prev < |q - v| ≤ nxt`
is a lower bound of the area of every shifted ring `prev + σ < |q - v| ≤ nxt + σ`, `σ ≥ 0`,
outside the two disks. -/
theorem stripRingLo_shift {s s' bj bk : α} {lj lk : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hlj : Encl lj (euclidDist v' v)) (hlk : Encl lk (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hbj : euclidDist v' v ≤ vl bj)
    (hbk : euclidDist v'' v ≤ vl bk) (hss : vl s ≤ vl s') {σ : ℝ} (hσ : 0 ≤ σ)
    (h : (Ring.stripRingLo s s' bj bk lj lk om).2 = true) :
    0 ≤ vl (Ring.stripRingLo s s' bj bk lj lk om).1 ∧
      vl (Ring.stripRingLo s s' bj bk lj lk om).1 ≤
        area (annulus v (vl s + σ) (vl s' + σ) \ (cdisk v' (vl bj) ∪ cdisk v'' (vl bk))) := by
  obtain ⟨hpj, hpj'⟩ := TSPConstant.Ring.psiHi_sound s bj hlj
  obtain ⟨hpk, hpk'⟩ := TSPConstant.Ring.psiHi_sound s bk hlk
  have hth := TSPConstant.Ring.arcThetaLo_sound hpj hpk hom
  have hth2 : (Ring.arcThetaLo (Ring.psiHi s bj lj) (Ring.psiHi s bk lk) om).2 = true := by
    simp only [Ring.stripRingLo, Ring.ringLo, Bool.and_eq_true] at h
    exact h.1.1
  have hflags := hth2
  simp only [Ring.arcThetaLo, Bool.and_eq_true] at hflags
  obtain ⟨hs, hl'⟩ := hpj' hflags.1.1.1
  obtain ⟨_, hl''⟩ := hpk' hflags.1.1.2
  obtain ⟨h0, h1⟩ := TSPConstant.Ring.ringLo_sound s s' hth hs.le hss h
  refine ⟨h0, h1.trans ?_⟩
  have hR := WP_N3b.ring_area_ge (s := vl s + σ) (s' := vl s' + σ) (by linarith) (by linarith)
    hl' hl'' hbj hbk
  refine le_trans ?_ hR
  have hΘ : 2 * Real.pi - arcOmega (ringPsi (vl s) (euclidDist v' v) (vl bj))
      (ringPsi (vl s) (euclidDist v'' v) (vl bk)) (vAngle v v' v'') ≤
      2 * Real.pi - arcOmega (ringPsi (vl s + σ) (euclidDist v' v) (vl bj))
      (ringPsi (vl s + σ) (euclidDist v'' v) (vl bk)) (vAngle v v' v'') :=
    sub_le_sub_left (WP_N3b.arcOmega_mono (ringPsi_anti hs (by linarith) hl' hbj)
      (ringPsi_anti hs (by linarith) hl'' hbk) le_rfl) _
  have hσ' : 0 ≤ 2 * Real.pi - arcOmega (ringPsi (vl s + σ) (euclidDist v' v) (vl bj))
      (ringPsi (vl s + σ) (euclidDist v'' v) (vl bk)) (vAngle v v' v'') := by
    linarith [WP_N3b.arcOmega_le_two_pi (ringPsi (vl s + σ) (euclidDist v' v) (vl bj))
      (ringPsi (vl s + σ) (euclidDist v'' v) (vl bk)) (vAngle v v' v'')]
  have hq1 : 0 ≤ (vl s' ^ 2 - vl s ^ 2) / 2 := by nlinarith
  have hq2 : (vl s' ^ 2 - vl s ^ 2) / 2 ≤ ((vl s' + σ) ^ 2 - (vl s + σ) ^ 2) / 2 := by nlinarith
  rcases le_or_gt (2 * Real.pi - arcOmega (ringPsi (vl s) (euclidDist v' v) (vl bj))
      (ringPsi (vl s) (euclidDist v'' v) (vl bk)) (vAngle v v' v'')) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos hq1 hneg).trans
      (mul_nonneg (hq1.trans hq2) hσ')
  · exact mul_le_mul hq2 hΘ hpos.le (hq1.trans hq2)

theorem addPos_lo {acc r : α × Bool} {x A : ℝ} (hx : Lo acc x)
    (hr : r.2 = true → vl r.1 ≤ A) (hA : 0 ≤ A) : Lo (FreeArea.addPos acc r) (x + A) := by
  unfold FreeArea.addPos
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact lo_add hx fun _ => ⟨(pos_spec h.2).1, hr h.1⟩
  · exact hx.mono (by linarith)

/-- **The ring loop** bounds the area of the shifted ring from `prev + σ` to `cap + σ` outside
the two disks. -/
theorem ringLoop_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) {σ : ℝ} (hσ : 0 ≤ σ) (start step cap : α) :
    ∀ (n m : ℕ) (prev : α) (acc : α × Bool) (x : ℝ), Lo acc x →
      Lo (FreeArea.ringLoop x1 x2 l1 l2 om start step cap n m prev acc)
        (x + area (annulus v (vl prev + σ) (vl cap + σ) \
          (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) := by
  intro n
  induction n with
  | zero =>
    intro m prev acc x hx
    exact hx.mono (le_add_of_nonneg_right (area_nonneg _))
  | succ n ih =>
    intro m prev acc x hx
    simp only [FreeArea.ringLoop]
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      have hpn := (leC_spec hc.1).2.2
      have hnc := (leC_spec hc.2).2.2
      rw [area_annulus_split v (b := vl (FreeArea.nextEdge start step cap n m) + σ)
        (by linarith) (by linarith) (measurableSet_disks _ _ _ _), ← add_assoc]
      refine ih (m + 1) _ _ _ (addPos_lo hx (fun h => ?_) (area_nonneg _))
      exact (stripRingLo_shift hl1 hl2 hom hb1 hb2 hpn hσ h).2
    · exact (ih (m + 1) prev acc x hx)

theorem ringsLo_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) {σ : ℝ} (hσ : 0 ≤ σ) (lo hi : α) (n : ℕ) :
    Lo (FreeArea.ringsLo x1 x2 l1 l2 om lo hi n)
      (area (annulus v (vl lo + σ) (vl hi + σ) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) := by
  unfold FreeArea.ringsLo
  split_ifs
  · exact lo_zLo (area_nonneg _)
  · have h := ringLoop_sound hl1 hl2 hom hb1 hb2 hσ lo
      (Elem.divLo (Elem.subLo (Elem.chk hi) (Elem.chk lo)) (Elem.cUp n 0)).1 hi n 0 lo zLo 0
      (lo_zLo le_rfl)
    simpa using h

end WP_N6

namespace FreeArea

open WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- **Lemma 8.10 (free area)**, soundness of `freeLo`: for a triangle `v, v', v''` with enclosed
sides `|v' - v|`, `|v'' - v|`, an upper bound of the angle at `v` and radii `x₁ ≥ |v' - v|`,
`x₂ ≥ |v'' - v|`, the value of `freeLo` is a lower bound of the area of `B(v, cap)` outside
`B(v', x₁) ∪ B(v'', x₂)`. -/
theorem freeLo_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) (cap : α) (n : ℕ) :
    Lo (TSPCheck.FreeArea.freeLo x1 x2 l1 l2 om cap n)
      (area (cdisk v (vl cap) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) := by
  unfold TSPCheck.FreeArea.freeLo
  refine (ringsLo_sound hl1 hl2 hom hb1 hb2 le_rfl _ cap n).mono ?_
  simp only [add_zero]
  refine WP_N3a.area_mono_of_subset_cdisk (p := v) (r := vl cap) ?_ sdiff_subset
  refine sdiff_subset_sdiff_left fun q hq => ?_
  exact hq.2

/-- **Lemma 8.16(b) (shifted ring)**, soundness of `shiftLo`: the value of `shiftLo` is a lower
bound of the area of every ring `lo + σ < |q - v| ≤ hi + σ`, `σ ≥ 0`, outside
`B(v', x₁) ∪ B(v'', x₂)`. -/
theorem shiftLo_sound {x1 x2 : α} {l1 l2 : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hl1 : Encl l1 (euclidDist v' v)) (hl2 : Encl l2 (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hb1 : euclidDist v' v ≤ vl x1)
    (hb2 : euclidDist v'' v ≤ vl x2) (lo hi : α) (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Lo (TSPCheck.FreeArea.shiftLo x1 x2 l1 l2 om lo hi n)
      (area (annulus v (vl lo + σ) (vl hi + σ) \ (cdisk v' (vl x1) ∪ cdisk v'' (vl x2)))) :=
  ringsLo_sound hl1 hl2 hom hb1 hb2 hσ lo hi n

end FreeArea

end TSPConstant
