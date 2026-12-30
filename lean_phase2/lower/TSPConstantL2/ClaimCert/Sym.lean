/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Cell

/-!
# Exchange and reflection of the cells of the claim term

The claim check sums one pair of squares per class of pairs times the size of the class
(Proposition 5.12 of the proof note, class C8 of `lean_lower2/PLAN.md` Section 3.4), as the
phase-1 check of `M̄` does (paper:2338, :2391). The cells of the other members of a class come from
`ClaimCell.exists_swap` (the two squares exchanged, the sites `0` and `1` of every box exchanged)
and `ClaimCell.exists_reflect` (both squares and all disks reflected in the first axis), the
analogs of phase-1 `MCell.exists_swap` and `MCell.exists_reflect` (`TSPConstant/Geom/MCell.lean`).

Every condition of `ClaimBox.Admissible` is a statement about the distances between `o`, the
three centres and the disks of the box, so it holds for the moved box at the moved points
(`admissible_swapB`, `admissible_reflB`); `Ψ` of a box does not change (phase-1 `Psi_permD`,
`Psi_reflD`), and the class vectors stay pairwise different (`exclusive_swapB`,
`exclusive_reflB`).
-/


open MeasureTheory Set
open TSPConstant
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2
namespace ClaimCert
noncomputable section
open ClaimBox

/-- The exchange of the sites `0` and `1`. -/
abbrev sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem sw_0 : sw 0 = 1 := by decide
theorem sw_1 : sw 1 = 0 := by decide
theorem sw_2 : sw 2 = 2 := by decide

theorem sw_eq_two {j : Fin 3} : sw j = 2 ↔ j = 2 := by
  fin_cases j <;> decide

theorem pos_sw (ξ1 ξ2 : Pt) (j : Fin 3) : pos ξ2 ξ1 (sw j) = pos ξ1 ξ2 j := by
  fin_cases j <;> simp [sw_2]

theorem sw_sw (j : Fin 3) : sw (sw j) = j := Equiv.swap_apply_self _ _ _

theorem rhoC_sw (ξ1 ξ2 : Pt) (j : Fin 3) : rhoC ξ2 ξ1 (sw j) = rhoC ξ1 ξ2 j := by
  simp only [rhoC, pos_sw]

theorem lamC_sw (ξ1 ξ2 : Pt) (i j : Fin 3) : lamC ξ2 ξ1 (sw i) (sw j) = lamC ξ1 ξ2 i j := by
  simp only [lamC, pos_sw]

theorem sw_add1 (j : Fin 3) : sw j + 1 = sw (j + 2) := by fin_cases j <;> decide
theorem sw_add2 (j : Fin 3) : sw j + 2 = sw (j + 1) := by fin_cases j <;> decide

theorem muC_sw (ξ1 ξ2 : Pt) (j : Fin 3) : muC ξ2 ξ1 (sw j) = muC ξ1 ξ2 j := by
  simp only [muC, sw_add1, sw_add2, rhoC_sw, lamC_sw]
  exact min_comm _ _

theorem others_sw (ξ1 ξ2 : Pt) (j : Fin 3) :
    others ξ2 ξ1 (sw j) = ![(0, 0), pos ξ1 ξ2 (j + 2), pos ξ1 ξ2 (j + 1)] := by
  simp only [others, sw_add1, sw_add2, pos_sw]

open Classical in
theorem card_swap3 (p b c y : Pt) (P : ℝ → Prop) :
    (Finset.univ.filter fun i : Fin 3 => P (euclidDist (![p, b, c] i) y)).card =
      (Finset.univ.filter fun i : Fin 3 => P (euclidDist (![p, c, b] i) y)).card := by
  simp only [Finset.card_filter, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ac_rfl

theorem nLe_sw (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) : nLe ξ2 ξ1 (sw j) r = nLe ξ1 ξ2 j r := by
  unfold nLe
  rw [others_sw, pos_sw]
  exact card_swap3 _ _ _ _ (· ≤ r)

theorem nLt_sw (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) : nLt ξ2 ξ1 (sw j) r = nLt ξ1 ξ2 j r := by
  unfold nLt
  rw [others_sw, pos_sw]
  exact card_swap3 _ _ _ _ (· < r)

theorem nearStar_sw (ξ1 ξ2 : Pt) (j i : Fin 3) :
    NearStar ξ2 ξ1 (sw j) (sw i) ↔ NearStar ξ1 ξ2 j i := by
  unfold NearStar
  refine and_congr (by simp) ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · have := h (sw l) (by simpa using hl)
    rwa [lamC_sw, lamC_sw] at this
  · have := h (sw l) (by intro e; exact hl (by rw [← e, sw_sw]))
    rwa [← lamC_sw ξ1 ξ2 i j, ← lamC_sw ξ1 ξ2 (sw l) j, sw_sw] at this

theorem shareOf_sw (j : Fin 3) (c : CClass) : shareOf (sw j) c = shareOf j c := by
  cases c <;> simp [shareOf, sw_eq_two]

/-- The box with the sites `0` and `1` exchanged. -/
def swapB (b : ClaimBox) : ClaimBox := ⟨WP_N8.permD b.D sw, b.cls ∘ sw, b.pairF ∘ sw⟩

theorem sigma_sw (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) :
    sigma κ c (swapB b) ξ1 ξ2 η Dsz j = sigma κ c b ξ2 ξ1 η Dsz (sw j) := by
  simp only [sigma, swapB, Function.comp_apply, shareOf_sw, rhoC_sw]

theorem uPart_sw (κ : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η : ℝ) (i j : Fin 3) :
    uPart κ (swapB b) ξ1 ξ2 η i j = uPart κ b ξ2 ξ1 η (sw i) (sw j) := by
  simp only [uPart, swapB, Function.comp_apply, shareOf_sw, rhoC_sw, lamC_sw]

theorem lowEnd_sw (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) :
    lowEnd κ c (swapB b) ξ1 ξ2 η Dsz j = lowEnd κ c b ξ2 ξ1 η Dsz (sw j) := by
  unfold lowEnd
  rw [sigma_sw, muC_sw, rhoC_sw]
  rfl

theorem isPartner_sw (b : ClaimBox) (i j : Fin 3) :
    (swapB b).IsPartner i j ↔ b.IsPartner (sw i) (sw j) := by
  unfold IsPartner
  simp only [swapB, Function.comp_apply, sw_eq_two, ne_eq, (Equiv.injective sw).eq_iff]

theorem admissible_swapB {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (h : Admissible κ c b ξ2 ξ1 η Dsz) : Admissible κ c (swapB b) ξ1 ξ2 η Dsz := by
  obtain ⟨h3, hn, hs, hp, hl, hu, hB⟩ := h
  refine ⟨?_, fun j => hn (sw j), fun j => ?_, fun j hj h1 h2 => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · simpa [swapB, WP_N8.permD, sw_2] using h3
  · have := hs (sw j); rwa [shareOf_sw] at this
  · have e1 := (nearStar_sw ξ1 ξ2 j 2).2 h1
    have e2 := (nearStar_sw ξ1 ξ2 2 j).2 h2
    rw [sw_2] at e1 e2
    have := hp (sw j) (fun e => hj (sw_eq_two.1 e)) e1 e2
    simpa only [swapB, Function.comp_apply, sw_2] using this
  · have := hl (sw j) hj
    rw [lowEnd_sw, ← pos_sw ξ1 ξ2 j, ← nLe_sw ξ1 ξ2 j]
    exact this
  · obtain ⟨H, hP, hA, hO, hN⟩ := hu (sw j) hj
    refine ⟨H, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [uPart_sw]; exact hP (sw i) ((isPartner_sw b i j).1 hi)
    · rw [← rhoC_sw ξ1 ξ2 j, ← pos_sw ξ1 ξ2 j, ← nLt_sw ξ1 ξ2 j]; exact hA
    · rw [← muC_sw ξ1 ξ2 j]; exact hO
    · rw [← pos_sw ξ1 ξ2 j, ← nLe_sw ξ1 ξ2 j]; exact hN
  · obtain ⟨e2, hr1, hr2, hlam, hk1, hk2, hsg, hpt⟩ := hB (sw j) hj
    have hj2 : j = 2 := sw_eq_two.1 e2
    subst hj2
    refine ⟨rfl, ?_, ?_, fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · simpa [swapB, WP_N8.permD, sw_2] using hr1
    · simpa [swapB, WP_N8.permD, sw_2] using hr2
    · rw [← lamC_sw, sw_2]; exact hlam (sw i) (fun e => hi (sw_eq_two.1 e))
    · rw [← nLt_sw, sw_2]; simpa [swapB, WP_N8.permD, sw_2] using hk1
    · rw [← nLt_sw, sw_2]; simpa [swapB, WP_N8.permD, sw_2] using hk2
    · rw [sigma_sw, sw_2]; exact hsg
    · rw [uPart_sw, sw_2]
      refine hpt (sw i) ?_
      have := (isPartner_sw b i 2).1 hi
      rwa [sw_2] at this

theorem exclusive_swapB {bs : List ClaimBox} (h : Exclusive bs) : Exclusive (bs.map swapB) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun j => ?_⟩
  · have e : (bs.map swapB).map ClaimBox.cls = (bs.map ClaimBox.cls).map (· ∘ sw) := by
      simp only [List.map_map]; rfl
    rw [e]
    refine h1.map fun f g hfg => funext fun x => ?_
    have := congrFun hfg (sw x)
    simpa [sw_sw] using this
  · rcases h2 (sw j) with h | h
    · left
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      exact h b0 hb0
    · right
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      exact h b0 hb0

theorem psi_swapB (b : ClaimBox) (Dlo : ℝ) (Dhi : Option ℝ) :
    (swapB b).D.Psi Dlo Dhi = b.D.Psi Dlo Dhi := WP_N8.Psi_permD b.D sw Dlo Dhi

/-! ## The reflection in the first axis -/

/-- The box with all centres reflected in the first axis. -/
def reflB (b : ClaimBox) : ClaimBox := ⟨WP_N8.reflD b.D, b.cls, b.pairF⟩

theorem pos_refl (ξ1 ξ2 : Pt) (j : Fin 3) :
    pos (WP_N8.refl ξ1) (WP_N8.refl ξ2) j = WP_N8.refl (pos ξ1 ξ2 j) := by
  fin_cases j <;> simp [WP_N8.refl_one]

theorem rhoC_refl (ξ1 ξ2 : Pt) (j : Fin 3) :
    rhoC (WP_N8.refl ξ1) (WP_N8.refl ξ2) j = rhoC ξ1 ξ2 j := by
  simp only [rhoC, pos_refl, WP_N8.dist_refl_l0]

theorem lamC_refl (ξ1 ξ2 : Pt) (i j : Fin 3) :
    lamC (WP_N8.refl ξ1) (WP_N8.refl ξ2) i j = lamC ξ1 ξ2 i j := by
  simp only [lamC, pos_refl, WP_N8.euclidDist_refl]

theorem muC_refl (ξ1 ξ2 : Pt) (j : Fin 3) :
    muC (WP_N8.refl ξ1) (WP_N8.refl ξ2) j = muC ξ1 ξ2 j := by
  simp only [muC, rhoC_refl, lamC_refl]

theorem others_refl (ξ1 ξ2 : Pt) (j i : Fin 3) :
    others (WP_N8.refl ξ1) (WP_N8.refl ξ2) j i = WP_N8.refl (others ξ1 ξ2 j i) := by
  fin_cases i <;> simp [others, pos_refl, WP_N8.refl_origin]

theorem nLe_refl (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) :
    nLe (WP_N8.refl ξ1) (WP_N8.refl ξ2) j r = nLe ξ1 ξ2 j r := by
  simp only [nLe, others_refl, pos_refl, WP_N8.euclidDist_refl]

theorem nLt_refl (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) :
    nLt (WP_N8.refl ξ1) (WP_N8.refl ξ2) j r = nLt ξ1 ξ2 j r := by
  simp only [nLt, others_refl, pos_refl, WP_N8.euclidDist_refl]

theorem nearStar_refl (ξ1 ξ2 : Pt) (j i : Fin 3) :
    NearStar (WP_N8.refl ξ1) (WP_N8.refl ξ2) j i ↔ NearStar ξ1 ξ2 j i := by
  simp only [NearStar, lamC_refl]

theorem sigma_refl (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) :
    sigma κ c (reflB b) ξ1 ξ2 η Dsz j = sigma κ c b (WP_N8.refl ξ1) (WP_N8.refl ξ2) η Dsz j := by
  simp only [sigma, reflB, rhoC_refl]

theorem uPart_refl (κ : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η : ℝ) (i j : Fin 3) :
    uPart κ (reflB b) ξ1 ξ2 η i j = uPart κ b (WP_N8.refl ξ1) (WP_N8.refl ξ2) η i j := by
  simp only [uPart, reflB, rhoC_refl, lamC_refl]

theorem lowEnd_refl (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) :
    lowEnd κ c (reflB b) ξ1 ξ2 η Dsz j = lowEnd κ c b (WP_N8.refl ξ1) (WP_N8.refl ξ2) η Dsz j := by
  unfold lowEnd
  rw [sigma_refl, muC_refl, rhoC_refl]
  rfl

theorem preimage_refl_odisk (p : Pt) (r : ℝ) :
    WP_N8.refl ⁻¹' odisk p r = odisk (WP_N8.refl p) r := by
  ext q
  simp only [mem_preimage, odisk, mem_ofPred_eq]
  rw [← WP_N8.euclidDist_refl q (WP_N8.refl p), WP_N8.refl_refl]

theorem refl_cdisk_subset_odisk_iff (p a : Pt) (s r : ℝ) :
    cdisk (WP_N8.refl a) r ⊆ odisk p s ↔ cdisk a r ⊆ odisk (WP_N8.refl p) s := by
  have hr : cdisk a r ⊆ range WP_N8.refl := by rw [WP_N8.refl_surj.range_eq]; exact subset_univ _
  rw [← WP_N8.preimage_refl_cdisk a, ← WP_N8.refl_refl p, ← preimage_refl_odisk (WP_N8.refl p),
    WP_N8.refl_refl, preimage_subset_preimage_iff hr]

theorem admissible_reflB {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (h : Admissible κ c b (WP_N8.refl ξ1) (WP_N8.refl ξ2) η Dsz) :
    Admissible κ c (reflB b) ξ1 ξ2 η Dsz := by
  obtain ⟨h3, hn, hs, hp, hl, hu, hB⟩ := h
  refine ⟨?_, hn, hs, fun j hj h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [reflB, WP_N8.reflD, Function.comp_apply, h3, WP_N8.refl_one]
  · exact hp j hj ((nearStar_refl ξ1 ξ2 j 2).2 h1) ((nearStar_refl ξ1 ξ2 2 j).2 h2)
  · obtain ⟨hl1, hl2⟩ := hl j hj
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [lowEnd_refl]; exact hl1 hr
    · obtain ⟨hsub, hcnt⟩ := hl2 hr
      rw [lowEnd_refl, ← nLe_refl ξ1 ξ2 j]
      refine ⟨?_, hcnt⟩
      show cdisk (pos ξ1 ξ2 j) _ ⊆ cdisk (WP_N8.refl (b.D.a j)) _
      rw [WP_N8.cdisk_subset_refl_iff, ← pos_refl]
      exact hsub
  · obtain ⟨H, hP, hA, hO, hN⟩ := hu j hj
    refine ⟨H, fun i hi => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
    · rw [uPart_refl]; exact hP i hi
    · obtain ⟨a1, a2, a3⟩ := hA hc
      refine ⟨by rwa [← rhoC_refl ξ1 ξ2 j], ?_, by rwa [← nLt_refl ξ1 ξ2 j]⟩
      show cdisk (WP_N8.refl (b.D.a j)) _ ⊆ odisk (pos ξ1 ξ2 j) H
      rw [refl_cdisk_subset_odisk_iff, ← pos_refl]
      exact a2
    · rw [← muC_refl ξ1 ξ2 j]; exact hO hc
    · obtain ⟨a1, a2⟩ := hN hc
      refine ⟨?_, by rwa [← nLe_refl ξ1 ξ2 j]⟩
      show cdisk (WP_N8.refl (b.D.a j)) _ ⊆ cdisk (pos ξ1 ξ2 j) H
      rw [WP_N8.refl_cdisk_subset_iff, ← pos_refl]
      exact a1
  · obtain ⟨e2, hr1, hr2, hlam, hk1, hk2, hsg, hpt⟩ := hB j hj
    refine ⟨e2, hr1, hr2, fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [← lamC_refl]; exact hlam i hi
    · rw [← nLt_refl]; exact hk1
    · rw [← nLt_refl]; exact hk2
    · rw [sigma_refl]; exact hsg
    · rw [uPart_refl]; exact hpt i hi

theorem exclusive_reflB {bs : List ClaimBox} (h : Exclusive bs) : Exclusive (bs.map reflB) := by
  have e : (bs.map reflB).map ClaimBox.cls = bs.map ClaimBox.cls := by
    simp only [List.map_map]; rfl
  refine ⟨by rw [e]; exact h.1, fun j => ?_⟩
  rcases h.2 j with h | h
  · left
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact h b0 hb0
  · right
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact h b0 hb0

theorem psi_reflB (b : ClaimBox) (Dlo : ℝ) (Dhi : Option ℝ) :
    (reflB b).D.Psi Dlo Dhi = b.D.Psi Dlo Dhi := WP_N8.Psi_reflD b.D Dlo Dhi

/-- `Ψ` of boxes moved by a map that keeps `Ψ` (by induction, so that the kernel does not unfold
`MDisks.Psi`). -/
theorem map_psi {Dlo : ℝ} {Dhi : Option ℝ} (f : ClaimBox → ClaimBox)
    (hf : ∀ b, (f b).D.Psi Dlo Dhi = b.D.Psi Dlo Dhi) :
    ∀ bs : List ClaimBox,
      (bs.map f).map (fun b => b.D.Psi Dlo Dhi) = bs.map (fun b => b.D.Psi Dlo Dhi)
  | [] => rfl
  | b :: bs => by rw [List.map_cons, List.map_cons, List.map_cons, hf, map_psi f hf bs]

/-- The boxes of a point with the two squares exchanged. -/
theorem swap_point {κ c Dlo Ψ η : ℝ} {Dhi : Option ℝ} {ξ1 ξ2 : Pt}
    (H : ∃ bs : List ClaimBox, Exclusive bs ∧
      (∀ b ∈ bs, ∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') → Admissible κ c b ξ2 ξ1 η Dsz) ∧
      Ψ ≤ (bs.map fun b => b.D.Psi Dlo Dhi).sum) :
    ∃ bs : List ClaimBox, Exclusive bs ∧
      (∀ b ∈ bs, ∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') → Admissible κ c b ξ1 ξ2 η Dsz) ∧
      Ψ ≤ (bs.map fun b => b.D.Psi Dlo Dhi).sum := by
  obtain ⟨bs, hex, hadm, hΨ⟩ := H
  refine ⟨bs.map swapB, exclusive_swapB hex, fun b hb Dsz h3 h4 => ?_, ?_⟩
  · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact admissible_swapB (hadm b0 hb0 Dsz h3 h4)
  · rw [map_psi swapB (fun b => psi_swapB b Dlo Dhi)]
    exact hΨ

/-- The boxes of a point with all centres reflected. -/
theorem refl_point {κ c Dlo Ψ η : ℝ} {Dhi : Option ℝ} {ξ1 ξ2 : Pt}
    (H : ∃ bs : List ClaimBox, Exclusive bs ∧
      (∀ b ∈ bs, ∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') →
        Admissible κ c b (WP_N8.refl ξ1) (WP_N8.refl ξ2) η Dsz) ∧
      Ψ ≤ (bs.map fun b => b.D.Psi Dlo Dhi).sum) :
    ∃ bs : List ClaimBox, Exclusive bs ∧
      (∀ b ∈ bs, ∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') → Admissible κ c b ξ1 ξ2 η Dsz) ∧
      Ψ ≤ (bs.map fun b => b.D.Psi Dlo Dhi).sum := by
  obtain ⟨bs, hex, hadm, hΨ⟩ := H
  refine ⟨bs.map reflB, exclusive_reflB hex, fun b hb Dsz h3 h4 => ?_, ?_⟩
  · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact admissible_reflB (hadm b0 hb0 Dsz h3 h4)
  · rw [map_psi reflB (fun b => psi_reflB b Dlo Dhi)]
    exact hΨ

end
end ClaimCert

/-- **Exchange of the two squares** of a cell of the claim term, with the sites `0` and `1` of the
boxes exchanged (the analog of phase-1 `MCell.exists_swap`). -/
theorem ClaimCell.exists_swap {κ c : ℝ} (C : ClaimCell κ c) :
    ∃ C' : ClaimCell κ c, C'.x1 = C.x2 ∧ C'.y1 = C.y2 ∧ C'.x2 = C.x1 ∧ C'.y2 = C.y1 ∧
      C'.h = C.h ∧ C'.μ1 = C.μ2 ∧ C'.μ2 = C.μ1 ∧ C'.ηlo = C.ηlo ∧ C'.ηhi = C.ηhi ∧
      C'.Dlo = C.Dlo ∧ C'.Dhi = C.Dhi ∧ C'.Ψ = C.Ψ := by
  refine ⟨⟨C.x2, C.y2, C.x1, C.y1, C.h, C.μ2, C.μ1, C.ηlo, C.ηhi, C.Dlo, C.Dhi, C.Ψ, C.h_pos,
    C.η_le, C.D_pos, C.μ2_le, C.μ1_le, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 h1 ξ2 h2 η hη
  exact ClaimCert.swap_point (C.adm ξ2 h2 ξ1 h1 η hη)

/-- **Reflection of both squares** of a cell of the claim term and of all disks of its boxes in
the first axis (the analog of phase-1 `MCell.exists_reflect`). -/
theorem ClaimCell.exists_reflect {κ c : ℝ} (C : ClaimCell κ c) :
    ∃ C' : ClaimCell κ c, C'.x1 = C.x1 ∧ C'.y1 = -C.y1 - C.h ∧ C'.x2 = C.x2 ∧
      C'.y2 = -C.y2 - C.h ∧ C'.h = C.h ∧ C'.μ1 = C.μ1 ∧ C'.μ2 = C.μ2 ∧ C'.ηlo = C.ηlo ∧
      C'.ηhi = C.ηhi ∧ C'.Dlo = C.Dlo ∧ C'.Dhi = C.Dhi ∧ C'.Ψ = C.Ψ := by
  refine ⟨⟨C.x1, -C.y1 - C.h, C.x2, -C.y2 - C.h, C.h, C.μ1, C.μ2, C.ηlo, C.ηhi, C.Dlo, C.Dhi,
    C.Ψ, C.h_pos, C.η_le, C.D_pos,
    ⟨C.μ1_le.1, C.μ1_le.2.trans (WP_N8.area_sqr_inter_le_refl _ _ _)⟩,
    ⟨C.μ2_le.1, C.μ2_le.2.trans (WP_N8.area_sqr_inter_le_refl _ _ _)⟩, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 h1 ξ2 h2 η hη
  exact ClaimCert.refl_point (C.adm (WP_N8.refl ξ1) (WP_N8.refl_mem_csqr h1) (WP_N8.refl ξ2)
    (WP_N8.refl_mem_csqr h2) η hη)

namespace ClaimCert
end ClaimCert
end TSPConstantL2
