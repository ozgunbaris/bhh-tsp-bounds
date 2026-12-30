/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Geo

/-!
# Soundness of the claim checker: the conditions of a box at one site

`site_claim` turns the conditions `SiteAdm` of `siteC_sound` (counts `cLe`, `cLt` of the three
known points, lower end `lowR`) into the conditions `low_ok`, `up_ok` and the nesting of
`ClaimBox.Admissible` at the centre `j` of a box `b` (counts `ClaimBox.nLe`, `ClaimBox.nLt`, lower
end `ClaimBox.lowEnd`), when the class of `b` at `j` is the class of the code and the disks of `b`
at `j` are the radii of the site.
-/

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b
open BHHBounds (Pt euclidDist euclidDist_symm)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

open ClaimBox

theorem nLe_eq (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) :
    nLe ξ1 ξ2 j r = cLe (rhoC ξ1 ξ2 j) (lamC ξ1 ξ2 (j + 1) j) (lamC ξ1 ξ2 (j + 2) j) r := by
  unfold nLe cLe
  rw [card_three]
  simp only [others, rhoC, lamC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, euclidDist_symm (0, 0)]
  congr

theorem nLt_eq (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) :
    nLt ξ1 ξ2 j r = cLt (rhoC ξ1 ξ2 j) (lamC ξ1 ξ2 (j + 1) j) (lamC ξ1 ξ2 (j + 2) j) r := by
  unfold nLt cLt
  rw [card_three]
  simp only [others, rhoC, lamC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, euclidDist_symm (0, 0)]
  congr

theorem lowEnd_eq {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η Dsz : ℝ} {j : Fin 3} {cd : ℕ}
    (hc : IsC cd) (hcls : b.cls j = clsOf cd) :
    lowEnd κ c b ξ1 ξ2 η Dsz j =
      lowR cd (sigma κ c b ξ1 ξ2 η Dsz j) (rhoC ξ1 ξ2 j) (muC ξ1 ξ2 j) := by
  unfold lowEnd
  rw [hcls]
  rcases hc with h | h | h | h <;> subst h <;> simp [clsOf, lowR, cA, cB, cO, cCl, cM]

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **The conditions of a box at one site** from a site with `ok`. -/
theorem site_claim {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η Dsz : ℝ} (j : Fin 3)
    {sj : Ival α} {rh dl rl llA llB lhA lhB mub mul : α} {cd : ℕ} (hc : IsC cd)
    {U : Option (Ival α)} {s : ℝ} (hcls : b.cls j = clsOf cd)
    (hS : SiteR (pos ξ1 ξ2 j) (b.D.a j) (rhoC ξ1 ξ2 j) (lamC ξ1 ξ2 (j + 1) j)
      (lamC ξ1 ξ2 (j + 2) j) (muC ξ1 ξ2 j) dl rl rh lhA lhB mub mul)
    (hllA : val llA ≤ lamC ξ1 ξ2 (j + 1) j) (hllB : val llB ≤ lamC ξ1 ξ2 (j + 2) j)
    (hs : Encl sj s) (hσ : sigma κ c b ξ1 ξ2 η Dsz j ≤ s)
    (hU : UOk U (fun H => ∀ i, b.IsPartner i j → H ≤ uPart κ b ξ1 ξ2 η i j))
    (hok : (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).ok = true)
    (hrL : b.D.rLow j = if (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).pres then
      val (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).rlo else -1)
    (hrU : b.D.rUp j = val (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).rup)
    (hkL : b.D.kLow j = (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).kl.toNat)
    (hkU : b.D.kUp j = (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).ku) :
    ((b.D.rLow j ≤ 0 → lowEnd κ c b ξ1 ξ2 η Dsz j ≤ 0 ∧ b.D.kLow j = 2) ∧
      (0 < b.D.rLow j →
        cdisk (pos ξ1 ξ2 j) (lowEnd κ c b ξ1 ξ2 η Dsz j) ⊆ cdisk (b.D.a j) (b.D.rLow j) ∧
          nLe ξ1 ξ2 j (lowEnd κ c b ξ1 ξ2 η Dsz j) + b.D.kLow j ≤ 2)) ∧
    (∃ H : ℝ, (∀ i, b.IsPartner i j → H ≤ uPart κ b ξ1 ξ2 η i j) ∧
      (b.cls j = .A → H ≤ rhoC ξ1 ξ2 j ∧ cdisk (b.D.a j) (b.D.rUp j) ⊆ odisk (pos ξ1 ξ2 j) H ∧
        2 ≤ (nLt ξ1 ξ2 j H : ℤ) + b.D.kUp j) ∧
      (b.cls j = .O → H ≤ muC ξ1 ξ2 j) ∧
      (b.cls j ≠ .A → cdisk (b.D.a j) (b.D.rUp j) ⊆ cdisk (pos ξ1 ξ2 j) H ∧
        2 ≤ (nLe ξ1 ξ2 j H : ℤ) + b.D.kUp j)) ∧
    (b.D.rLow j ≤ b.D.rUp j ∧ -1 ≤ b.D.kUp j ∧ 0 < b.D.rUp j) ∧
    0 ≤ (siteC sj rh dl rl llA llB lhA lhB mub mul cd U).kl := by
  obtain ⟨hkl, ⟨hlow, ⟨H, hQ, hA, hO, hN⟩, hnest⟩⟩ := siteC_sound hc hS hllA hllB hs hσ hU hok
  rw [hrL, hrU, hkL, hkU, lowEnd_eq hc hcls, nLe_eq]
  refine ⟨hlow, ⟨H, hQ, fun h => ?_, fun h => ?_, fun h => ?_⟩, hnest, hkl⟩
  · have hcA : cd = cA := by
      rw [hcls] at h
      rcases hc with e | e | e | e <;> subst e <;> simp_all [clsOf, cA, cB, cO, cCl, cM]
    obtain ⟨h1, h2, h3⟩ := hA hcA
    exact ⟨h1, h2, by rw [nLt_eq]; exact h3⟩
  · have hcO : cd = cO := by
      rw [hcls] at h
      rcases hc with e | e | e | e <;> subst e <;> simp_all [clsOf, cA, cB, cO, cCl, cM]
    exact hO hcO
  · have hcA : cd ≠ cA := by
      rintro rfl
      exact h (by rw [hcls]; simp [clsOf])
    rw [nLe_eq]
    exact hN hcA

/-! ## The bounds of a site from the bounds of the pair of squares -/

theorem pos_eq (ξ1 ξ2 : Pt) (j : Fin 3) : pos ξ1 ξ2 j = xiN ξ1 ξ2 j.val := xiN_fin ξ1 ξ2 j

theorem rhoC_eq (ξ1 ξ2 : Pt) (j : Fin 3) : rhoC ξ1 ξ2 j = nrm (xiN ξ1 ξ2 j.val) := by
  rw [rhoC, pos_eq, euclidDist_eq_nrm]
  congr 1
  ext <;> simp

theorem lamC_eq (ξ1 ξ2 : Pt) (i j : Fin 3) :
    lamC ξ1 ξ2 i j = nrm (xiN ξ1 ξ2 i.val - xiN ξ1 ξ2 j.val) := by
  rw [lamC, pos_eq, pos_eq, euclidDist_eq_nrm]

theorem muC_eq (ξ1 ξ2 : Pt) (j : Fin 3) : muC ξ1 ξ2 j = muN (xiN ξ1 ξ2) j.val := by
  rw [muC, muN, rhoC_eq, lamC_eq, lamC_eq, fin_add1, fin_add2]

theorem two_le_cLe_mu (ρ dA dB : ℝ) : 2 ≤ cLe ρ dA dB (min (max ρ dA) (max ρ dB)) := by
  unfold cLe
  rcases le_total (max ρ dA) (max ρ dB) with h | h
  · rw [min_eq_left h]
    have h1 : ρ ≤ max ρ dA := le_max_left _ _
    have h2 : dA ≤ max ρ dA := le_max_right _ _
    simp only [h1, h2, ↓reduceIte]
    split_ifs <;> omega
  · rw [min_eq_right h]
    have h1 : ρ ≤ max ρ dB := le_max_left _ _
    have h2 : dB ≤ max ρ dB := le_max_right _ _
    simp only [h1, h2, ↓reduceIte]
    split_ifs <;> omega

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The bounds of the site `j` of a box from `GeoBounds` and `CGeoBounds`. -/
theorem siteR_of {a1x a1y a2x a2y δ : α} {C : CGeo α} {ξ1 ξ2 : Pt}
    (hG : GeoBounds (geo a1x a1y a2x a2y δ) (xiN ξ1 ξ2)) (hC : CGeoBounds C (xiN ξ1 ξ2))
    (hdl : ∀ j < 3, nrm (xiN ξ1 ξ2 j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j))
    (j : Fin 3) :
    SiteR (pos ξ1 ξ2 j) (WP_N8b.siteR a1x a1y a2x a2y j) (rhoC ξ1 ξ2 j)
      (lamC ξ1 ξ2 (j + 1) j) (lamC ξ1 ξ2 (j + 2) j) (muC ξ1 ξ2 j)
      ((geo a1x a1y a2x a2y δ).dl j) ((geo a1x a1y a2x a2y δ).rl j)
      ((geo a1x a1y a2x a2y δ).rh j) ((geo a1x a1y a2x a2y δ).lh ((j.val + 1) % 3) j)
      ((geo a1x a1y a2x a2y δ).lh ((j.val + 2) % 3) j) (mubN C j) (mulN C j) ∧
    val ((geo a1x a1y a2x a2y δ).ll ((j.val + 1) % 3) j) ≤ lamC ξ1 ξ2 (j + 1) j ∧
    val ((geo a1x a1y a2x a2y δ).ll ((j.val + 2) % 3) j) ≤ lamC ξ1 ξ2 (j + 2) j := by
  have hj := j.2
  have h1 : (j.val + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : (j.val + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have n1 : (j.val + 1) % 3 ≠ j.val := by omega
  have n2 : (j.val + 2) % 3 ≠ j.val := by omega
  have eA : lamC ξ1 ξ2 (j + 1) j = nrm (xiN ξ1 ξ2 ((j.val + 1) % 3) - xiN ξ1 ξ2 j.val) := by
    rw [lamC_eq, fin_add1]
  have eB : lamC ξ1 ξ2 (j + 2) j = nrm (xiN ξ1 ξ2 ((j.val + 2) % 3) - xiN ξ1 ξ2 j.val) := by
    rw [lamC_eq, fin_add2]
  refine ⟨⟨?_, (hG.rh j hj).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pos_eq, euclidDist_eq_nrm]; exact hdl j hj
  · rw [rhoC_eq]; exact (hG.rl j hj).2
  · rw [rhoC_eq]; exact (hG.rh j hj).2
  · rw [eA]; exact (hG.lh _ h1 j hj n1).2
  · rw [eB]; exact (hG.lh _ h2 j hj n2).2
  · rw [muC_eq]; exact hC.mub j hj
  · rw [muC_eq]; exact hC.mul j hj
  · exact two_le_cLe_mu _ _ _
  · rw [eA]; exact (hG.ll _ h1 j hj n1).2
  · rw [eB]; exact (hG.ll _ h2 j hj n2).2

/-! ## The partner ends -/

/-- The partner end `1 + θ_ij/κ - z` encloses a number below `uPart i j` when `θ_ij` is bounded
below and `z` encloses a number at least `η/s_i`. -/
theorem part_encl {κ : α} {th : α} {z : Ival α} {Z η L R s : ℝ} (hκ : 0 < val κ)
    (hth : val th ≤ L - R) (hz : Encl z Z) (hηZ : η / s ≤ Z) :
    ∃ X, Encl ((Ival.one.add ((pt th).div (pt κ))).sub z) X ∧
      X ≤ 1 + (L - R) / val κ - η / s := by
  refine ⟨_, (Encl.one.add ((pt_sound th).div (pt_sound κ))).sub hz, ?_⟩
  have : val th / val κ ≤ (L - R) / val κ := div_le_div_of_nonneg_right hth hκ.le
  linarith

theorem share_of_IsC {cd : ℕ} (hc : IsC cd) (i : Fin 3) :
    shareOf i (clsOf cd) = if fullShare i.val cd then 1 else 1 / 2 := by
  rcases hc with h | h | h | h <;> subst h <;> fin_cases i <;>
    simp [shareOf, clsOf, fullShare, cA, cB, cO, cCl, cM]

/-- `η/s_i ≤ Z` for the enclosure `z1` (share `1`) or `z2` (share `1/2`) that `fullShare`
selects. -/
theorem eta_share {cd : ℕ} (hc : IsC cd) (i : Fin 3) {η Z1 Z2 : ℝ} (h1 : η ≤ Z1)
    (h2 : 2 * η ≤ Z2) :
    η / shareOf i (clsOf cd) ≤ (if fullShare i.val cd then Z1 else Z2) := by
  rw [share_of_IsC hc]
  split_ifs
  · simpa using h1
  · rw [div_div_eq_mul_div, div_one, mul_comm]; exact h2

/-! ## The box of a code -/

/-- The class vector of the codes `cs`. -/
def clsV (cs : ℕ × ℕ × ℕ) (j : Fin 3) : CClass := clsOf (sel3 cs.1 cs.2.1 cs.2.2 j.val)

/-- The partner flags of the codes `cs` (`pfl`). -/
def pairFV (C : CGeo α) (cs : ℕ × ℕ × ℕ) (j : Fin 3) : Bool :=
  sel3 (pfl C cs.1 cs.2.1 cs.2.2).1 (pfl C cs.1 cs.2.1 cs.2.2).2 false j.val

/-- The radii of a box as the phase-1 `Rad`. -/
def radOf (R : RadV α) : Rad α := ⟨R.pres, R.rlo, R.rup, R.kl, R.ku⟩

/-- The box of the codes `cs` with the radii `R`. -/
def boxOf (a1x a1y a2x a2y : α) (C : CGeo α) (cs : ℕ × ℕ × ℕ) (R : RadV α) : ClaimBox :=
  ⟨toMD a1x a1y a2x a2y (radOf R), clsV cs, pairFV C cs⟩

theorem uok_two {Q : ℝ → Prop} (hmono : ∀ x y, Q x → y ≤ x → Q y) {pf : Bool}
    {uA uB : Ival α} {XA XB : ℝ} (hA : Encl uA XA) (hB : pf = true → Encl uB XB)
    (hQ : ∀ x, x ≤ XA → (pf = true → x ≤ XB) → Q x) :
    UOk (some (if pf then Ival.min uA uB else uA)) Q ∧
      UOk (some (if pf then Ival.min uB uA else uA)) Q := by
  refine ⟨⟨hmono, fun u hu => ?_, fun h => by simp at h⟩,
    ⟨hmono, fun u hu => ?_, fun h => by simp at h⟩⟩
  · cases pf with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact ⟨XA, hA, hQ _ le_rfl (by simp)⟩
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact ⟨min XA XB, hA.min (hB rfl), hQ _ (min_le_left _ _) fun _ => min_le_right _ _⟩
  · cases pf with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact ⟨XA, hA, hQ _ le_rfl (by simp)⟩
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact ⟨min XB XA, (hB rfl).min hA, hQ _ (min_le_right _ _) fun _ => min_le_left _ _⟩

theorem th_le {C : CGeo α} {ξ1 ξ2 : Pt} (hC : CGeoBounds C (xiN ξ1 ξ2)) (i j : Fin 3)
    (hij : i ≠ j) : val (C.th i.val j.val) ≤ lamC ξ1 ξ2 i j - rhoC ξ1 ξ2 i := by
  rw [lamC_eq, rhoC_eq]
  exact (hC.th i.val i.2 j.val j.2 (Fin.val_ne_of_ne hij)).2

theorem isPartner_iff (b : ClaimBox) (i j : Fin 3) :
    b.IsPartner i j ↔ (i ≠ 2 ∧ j ≠ 2 ∧ i ≠ j) ∨ (j = 2 ∧ i ≠ 2 ∧ b.pairF i = true) ∨
      (i = 2 ∧ j ≠ 2 ∧ b.pairF j = true) := Iff.rfl

/-- The enclosure of the partner end of a partner `i` of the share that its code selects. -/
theorem part_sel {κ : α} {C : CGeo α} {ξ1 ξ2 : Pt} {η Z1 Z2 : ℝ} {z1 z2 : Ival α}
    (hκ : 0 < val κ) (hC : CGeoBounds C (xiN ξ1 ξ2)) (hz1 : Encl z1 Z1) (hη1 : η ≤ Z1)
    (hz2 : Encl z2 Z2) (hη2 : 2 * η ≤ Z2) {b : ClaimBox} (i j : Fin 3) (hij : i ≠ j)
    {ci : ℕ} (hci : IsC ci) (hcls : b.cls i = clsOf ci) :
    ∃ X, Encl (if fullShare i.val ci then
        (Ival.one.add ((pt (C.th i.val j.val)).div (pt κ))).sub z1
      else (Ival.one.add ((pt (C.th i.val j.val)).div (pt κ))).sub z2) X ∧
      X ≤ uPart (val κ) b ξ1 ξ2 η i j := by
  have hs := eta_share hci i hη1 hη2
  unfold uPart
  rw [hcls]
  split_ifs at hs ⊢
  · exact part_encl hκ (th_le hC i j hij) hz1 hs
  · exact part_encl hκ (th_le hC i j hij) hz2 hs

theorem fullShare_01 (c : ℕ) (j : ℕ) (hj : j ≠ 2) : fullShare j c = (c == cA) := by
  have : (j == 2) = false := by simpa using hj
  simp [fullShare, this]

theorem cls_Cl {cs : ℕ × ℕ × ℕ} {C : CGeo α} (h : (pfl C cs.1 cs.2.1 cs.2.2).1 = true) :
    cs.1 = cCl ∧ cs.2.2 = cCl ∧ C.pn02 = true ∧ C.pn20 = true := by
  simp only [pfl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem cls_Cl1 {cs : ℕ × ℕ × ℕ} {C : CGeo α} (h : (pfl C cs.1 cs.2.1 cs.2.2).2 = true) :
    cs.2.1 = cCl ∧ cs.2.2 = cCl ∧ C.pn12 = true ∧ C.pn21 = true := by
  simp only [pfl, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem isC_Cl : IsC cCl := Or.inr (Or.inr (Or.inl rfl))

/-- **The partner end of the site `0`.** -/
theorem uok0 {κ : α} {V : GeoV α} {C : CGeo α} {z1 z2 : Ival α} {cs : ℕ × ℕ × ℕ} {cd : ℕ}
    {a1x a1y a2x a2y : α} {R : RadV α} {ξ1 ξ2 : Pt} {η Z1 Z2 : ℝ}
    (hκ : 0 < val κ) (hC : CGeoBounds C (xiN ξ1 ξ2)) (hc1 : IsC cs.2.1)
    (hz1 : Encl z1 Z1) (hη1 : η ≤ Z1) (hz2 : Encl z2 Z2) (hη2 : 2 * η ≤ Z2) (hcd : cd ≠ cP) :
    UOk (uEnd (levU (pairK κ V C) z1 z2) 0 cd (cs.2.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).1)
      (fun H => ∀ i, (boxOf a1x a1y a2x a2y C cs R).IsPartner i 0 →
        H ≤ uPart (val κ) (boxOf a1x a1y a2x a2y C cs R) ξ1 ξ2 η i 0) := by
  set b := boxOf a1x a1y a2x a2y C cs R
  have hcd' : (cd == cP) = false := by simpa using hcd
  obtain ⟨XA, hXA, hXAle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 1 0 (by decide) hc1 rfl
  have hB : (pfl C cs.1 cs.2.1 cs.2.2).1 = true →
      ∃ X, Encl (levU (pairK κ V C) z1 z2).f20 X ∧ X ≤ uPart (val κ) b ξ1 ξ2 η 2 0 := by
    intro hp
    obtain ⟨-, h2, -, -⟩ := cls_Cl hp
    obtain ⟨X, hX, hXle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 2 0 (by decide) isC_Cl
      (by simp [b, boxOf, clsV, sel3, h2])
    refine ⟨X, ?_, hXle⟩
    simp only [show fullShare (2 : Fin 3).val cCl = true from rfl, ↓reduceIte] at hX
    exact hX
  rw [fullShare_01 _ ((1 : Fin 3).val) (by decide)] at hXA
  set W := levU (pairK κ V C) z1 z2
  have hXA' : Encl (if cs.2.1 == cA then W.f10 else W.h10) XA := hXA
  have hu : uEnd W 0 cd (cs.2.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).1 =
      some (if (pfl C cs.1 cs.2.1 cs.2.2).1 then
        Ival.min (if cs.2.1 == cA then W.f10 else W.h10) W.f20
      else (if cs.2.1 == cA then W.f10 else W.h10)) := by
    simp [uEnd, hcd']
  rw [hu]
  have hmono : ∀ x y : ℝ, (∀ i, b.IsPartner i 0 → x ≤ uPart (val κ) b ξ1 ξ2 η i 0) → y ≤ x →
      ∀ i, b.IsPartner i 0 → y ≤ uPart (val κ) b ξ1 ξ2 η i 0 :=
    fun x y hx hyx i hi => hyx.trans (hx i hi)
  by_cases hp : (pfl C cs.1 cs.2.1 cs.2.2).1 = true
  · obtain ⟨XB, hXB, hXBle⟩ := hB hp
    refine (uok_two (Q := fun H => ∀ i, b.IsPartner i 0 → H ≤ uPart (val κ) b ξ1 ξ2 η i 0)
      hmono hXA' (fun _ => hXB) (fun x hxA hxB i hi => ?_)).1
    rcases (isPartner_iff b i 0).1 hi with h | h | h
    · have : i = 1 := by omega
      subst this; exact hxA.trans hXAle
    · exact absurd h.1 (by decide)
    · rw [h.1]; exact (hxB hp).trans hXBle
  · have hp' : (pfl C cs.1 cs.2.1 cs.2.2).1 = false := by simpa using hp
    refine (uok_two (Q := fun H => ∀ i, b.IsPartner i 0 → H ≤ uPart (val κ) b ξ1 ξ2 η i 0)
      hmono (uB := W.f20) (XB := 0) hXA' (fun h => absurd h (by simp [hp']))
      (fun x hxA _ i hi => ?_)).1
    rcases (isPartner_iff b i 0).1 hi with h | h | h
    · have : i = 1 := by omega
      subst this; exact hxA.trans hXAle
    · exact absurd h.1 (by decide)
    · exact absurd h.2.2 (by simp [b, boxOf, pairFV, sel3, hp'])

/-- **The partner end of the site `1`.** -/
theorem uok1 {κ : α} {V : GeoV α} {C : CGeo α} {z1 z2 : Ival α} {cs : ℕ × ℕ × ℕ} {cd : ℕ}
    {a1x a1y a2x a2y : α} {R : RadV α} {ξ1 ξ2 : Pt} {η Z1 Z2 : ℝ}
    (hκ : 0 < val κ) (hC : CGeoBounds C (xiN ξ1 ξ2)) (hc0 : IsC cs.1)
    (hz1 : Encl z1 Z1) (hη1 : η ≤ Z1) (hz2 : Encl z2 Z2) (hη2 : 2 * η ≤ Z2) (hcd : cd ≠ cP) :
    UOk (uEnd (levU (pairK κ V C) z1 z2) 1 cd (cs.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).2)
      (fun H => ∀ i, (boxOf a1x a1y a2x a2y C cs R).IsPartner i 1 →
        H ≤ uPart (val κ) (boxOf a1x a1y a2x a2y C cs R) ξ1 ξ2 η i 1) := by
  set b := boxOf a1x a1y a2x a2y C cs R
  have hcd' : (cd == cP) = false := by simpa using hcd
  obtain ⟨XA, hXA, hXAle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 0 1 (by decide) hc0 rfl
  have hB : (pfl C cs.1 cs.2.1 cs.2.2).2 = true →
      ∃ X, Encl (levU (pairK κ V C) z1 z2).f21 X ∧ X ≤ uPart (val κ) b ξ1 ξ2 η 2 1 := by
    intro hp
    obtain ⟨-, h2, -, -⟩ := cls_Cl1 hp
    obtain ⟨X, hX, hXle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 2 1 (by decide) isC_Cl
      (by simp [b, boxOf, clsV, sel3, h2])
    refine ⟨X, ?_, hXle⟩
    simp only [show fullShare (2 : Fin 3).val cCl = true from rfl, ↓reduceIte] at hX
    exact hX
  rw [fullShare_01 _ ((0 : Fin 3).val) (by decide)] at hXA
  set W := levU (pairK κ V C) z1 z2
  have hXA' : Encl (if cs.1 == cA then W.f01 else W.h01) XA := hXA
  have hu : uEnd W 1 cd (cs.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).2 =
      some (if (pfl C cs.1 cs.2.1 cs.2.2).2 then
        Ival.min W.f21 (if cs.1 == cA then W.f01 else W.h01)
      else (if cs.1 == cA then W.f01 else W.h01)) := by
    simp [uEnd, hcd']
  rw [hu]
  have hmono : ∀ x y : ℝ, (∀ i, b.IsPartner i 1 → x ≤ uPart (val κ) b ξ1 ξ2 η i 1) → y ≤ x →
      ∀ i, b.IsPartner i 1 → y ≤ uPart (val κ) b ξ1 ξ2 η i 1 :=
    fun x y hx hyx i hi => hyx.trans (hx i hi)
  by_cases hp : (pfl C cs.1 cs.2.1 cs.2.2).2 = true
  · obtain ⟨XB, hXB, hXBle⟩ := hB hp
    refine (uok_two (Q := fun H => ∀ i, b.IsPartner i 1 → H ≤ uPart (val κ) b ξ1 ξ2 η i 1)
      hmono hXA' (fun _ => hXB) (fun x hxA hxB i hi => ?_)).2
    rcases (isPartner_iff b i 1).1 hi with h | h | h
    · have : i = 0 := by omega
      subst this; exact hxA.trans hXAle
    · exact absurd h.1 (by decide)
    · rw [h.1]; exact (hxB hp).trans hXBle
  · have hp' : (pfl C cs.1 cs.2.1 cs.2.2).2 = false := by simpa using hp
    refine (uok_two (Q := fun H => ∀ i, b.IsPartner i 1 → H ≤ uPart (val κ) b ξ1 ξ2 η i 1)
      hmono (uB := W.f21) (XB := 0) hXA' (fun h => absurd h (by simp [hp']))
      (fun x hxA _ i hi => ?_)).2
    rcases (isPartner_iff b i 1).1 hi with h | h | h
    · have : i = 0 := by omega
      subst this; exact hxA.trans hXAle
    · exact absurd h.1 (by decide)
    · exact absurd h.2.2 (by simp [b, boxOf, pairFV, sel3, hp'])

/-- **The partner end of the site `2`** (classes other than `B`). -/
theorem uok2 {κ : α} {V : GeoV α} {C : CGeo α} {z1 z2 : Ival α} {cs : ℕ × ℕ × ℕ} {cd : ℕ}
    {a1x a1y a2x a2y : α} {R : RadV α} {ξ1 ξ2 : Pt} {η Z1 Z2 : ℝ}
    (hκ : 0 < val κ) (hC : CGeoBounds C (xiN ξ1 ξ2))
    (hz1 : Encl z1 Z1) (hη1 : η ≤ Z1) (hz2 : Encl z2 Z2) (hη2 : 2 * η ≤ Z2) (hcd : cd ≠ cP) :
    UOk (uEnd (levU (pairK κ V C) z1 z2) 2 cd (pfl C cs.1 cs.2.1 cs.2.2).1
        (pfl C cs.1 cs.2.1 cs.2.2).2)
      (fun H => ∀ i, (boxOf a1x a1y a2x a2y C cs R).IsPartner i 2 →
        H ≤ uPart (val κ) (boxOf a1x a1y a2x a2y C cs R) ξ1 ξ2 η i 2) := by
  set b := boxOf a1x a1y a2x a2y C cs R
  set W := levU (pairK κ V C) z1 z2
  have hcd' : (cd == cP) = false := by simpa using hcd
  have e20 : ((2 : ℕ) == 0) = false := rfl
  have e21 : ((2 : ℕ) == 1) = false := rfl
  have hP : ∀ i, b.IsPartner i 2 → (i = 0 ∧ (pfl C cs.1 cs.2.1 cs.2.2).1 = true) ∨
      (i = 1 ∧ (pfl C cs.1 cs.2.1 cs.2.2).2 = true) := by
    intro i hi
    rcases (isPartner_iff b i 2).1 hi with h | h | h
    · exact absurd rfl h.2.1
    · obtain ⟨-, hi2, hpf⟩ := h
      fin_cases i
      · exact Or.inl ⟨rfl, by simpa [b, boxOf, pairFV, sel3] using hpf⟩
      · exact Or.inr ⟨rfl, by simpa [b, boxOf, pairFV, sel3] using hpf⟩
      · exact absurd rfl hi2
    · exact absurd rfl h.2.1
  have hX0 : (pfl C cs.1 cs.2.1 cs.2.2).1 = true →
      ∃ X, Encl W.h02 X ∧ X ≤ uPart (val κ) b ξ1 ξ2 η 0 2 := by
    intro hp
    obtain ⟨h0, -, -, -⟩ := cls_Cl hp
    obtain ⟨X, hX, hXle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 0 2 (by decide) isC_Cl
      (by simp [b, boxOf, clsV, sel3, h0])
    refine ⟨X, ?_, hXle⟩
    simp only [show fullShare (0 : Fin 3).val cCl = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hX
    exact hX
  have hX1 : (pfl C cs.1 cs.2.1 cs.2.2).2 = true →
      ∃ X, Encl W.h12 X ∧ X ≤ uPart (val κ) b ξ1 ξ2 η 1 2 := by
    intro hp
    obtain ⟨h1, -, -, -⟩ := cls_Cl1 hp
    obtain ⟨X, hX, hXle⟩ := part_sel (b := b) hκ hC hz1 hη1 hz2 hη2 1 2 (by decide) isC_Cl
      (by simp [b, boxOf, clsV, sel3, h1])
    refine ⟨X, ?_, hXle⟩
    simp only [show fullShare (1 : Fin 3).val cCl = false from rfl, Bool.false_eq_true,
      ↓reduceIte] at hX
    exact hX
  refine ⟨fun x y hx hyx i hi => hyx.trans (hx i hi), fun u hu => ?_, fun hu => ?_⟩
  · by_cases p0 : (pfl C cs.1 cs.2.1 cs.2.2).1 = true <;>
      by_cases p1 : (pfl C cs.1 cs.2.1 cs.2.2).2 = true
    · obtain ⟨X0, e0, l0⟩ := hX0 p0
      obtain ⟨X1, e1, l1⟩ := hX1 p1
      simp only [uEnd, hcd', e20, e21, p0, p1, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hu
      subst hu
      refine ⟨min X0 X1, e0.min e1, fun i hi => ?_⟩
      rcases hP i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (min_le_left _ _).trans l0
      · exact (min_le_right _ _).trans l1
    · obtain ⟨X0, e0, l0⟩ := hX0 p0
      simp only [uEnd, hcd', e20, e21, p0, p1, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hu
      subst hu
      refine ⟨X0, e0, fun i hi => ?_⟩
      rcases hP i hi with ⟨rfl, -⟩ | ⟨rfl, h⟩
      · exact l0
      · exact absurd h p1
    · obtain ⟨X1, e1, l1⟩ := hX1 p1
      simp only [uEnd, hcd', e20, e21, p0, p1, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hu
      subst hu
      refine ⟨X1, e1, fun i hi => ?_⟩
      rcases hP i hi with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact absurd h p0
      · exact l1
    · simp [uEnd, hcd', e20, e21, p0, p1] at hu
  · intro y i hi
    rcases hP i hi with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exfalso
      by_cases p1 : (pfl C cs.1 cs.2.1 cs.2.2).2 = true
      · simp [uEnd, hcd', e20, e21, h, p1] at hu
      · simp [uEnd, hcd', e20, e21, h, p1] at hu
    · by_cases p0 : (pfl C cs.1 cs.2.1 cs.2.2).1 = true
      · simp [uEnd, hcd', e20, e21, h, p0] at hu
      · simp [uEnd, hcd', e20, e21, h, p0] at hu

/-! ## One site of a box -/

/-- The real-side hypotheses at a point `(ξ₁, ξ₂, η, D)` of a cell: the bounds of the pair of
squares, `κ > 0`, `z1 ∋ Z1 ≥ η`, `z2 ∋ Z2 ≥ 2η`, and for each site `j` the enclosures `sH j`,
`sF j` of numbers at least `σ_j` for the shares `1/2` and `1`. -/
structure PointOK (κ : α) (cR : ℝ) (a1x a1y a2x a2y δ : α) (z1 z2 : Ival α)
    (sH sF : ℕ → Ival α) (ξ1 ξ2 : Pt) (η Dsz : ℝ) : Prop where
  hgeo : GeoBounds (Mbar.geo a1x a1y a2x a2y δ) (xiN ξ1 ξ2)
  hcgeo : CGeoBounds (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
    (xiN ξ1 ξ2)
  dl : ∀ j < 3, nrm (xiN ξ1 ξ2 j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j)
  κpos : 0 < val κ
  one : val (DirArith.ofDyadicDn 1 0 : α) = 1
  zero : val (DirArith.zeroDn : α) = 0
  z1 : ∃ Z1, Encl z1 Z1 ∧ η ≤ Z1
  z2 : ∃ Z2, Encl z2 Z2 ∧ 2 * η ≤ Z2
  sH : ∀ j : Fin 3, ∃ S, Encl (sH j.val) S ∧
    2 * η + rhoC ξ1 ξ2 j / val κ - 1 - cR / (val κ * Dsz) ≤ S
  sF : ∀ j : Fin 3, ∃ S, Encl (sF j.val) S ∧
    η + rhoC ξ1 ξ2 j / val κ - 1 - cR / (val κ * Dsz) ≤ S

/-- The enclosure of the site `j` (`sF` for the full share, else `sH`) bounds `σ_j`. -/
theorem sig_encl {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz) {b : ClaimBox} (j : Fin 3)
    {cd : ℕ} (hc : IsC cd) (hcls : b.cls j = clsOf cd) :
    ∃ S, Encl (if fullShare j.val cd then sF j.val else sH j.val) S ∧
      sigma (val κ) cR b ξ1 ξ2 η Dsz j ≤ S := by
  unfold sigma
  rw [hcls, share_of_IsC hc]
  split_ifs
  · obtain ⟨S, hS, hle⟩ := hP.sF j
    exact ⟨S, hS, by simpa using hle⟩
  · obtain ⟨S, hS, hle⟩ := hP.sH j
    refine ⟨S, hS, ?_⟩
    rw [div_div_eq_mul_div, div_one, mul_comm η 2]
    exact hle

/-- The conditions `low_ok`, `up_ok` and the nesting (without `kUp ≤ kLow`) of
`ClaimBox.Admissible` at the centre `j`. -/
def SiteOK (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) : Prop :=
  ((b.D.rLow j ≤ 0 → lowEnd κ c b ξ1 ξ2 η Dsz j ≤ 0 ∧ b.D.kLow j = 2) ∧
    (0 < b.D.rLow j →
      cdisk (pos ξ1 ξ2 j) (lowEnd κ c b ξ1 ξ2 η Dsz j) ⊆ cdisk (b.D.a j) (b.D.rLow j) ∧
        nLe ξ1 ξ2 j (lowEnd κ c b ξ1 ξ2 η Dsz j) + b.D.kLow j ≤ 2)) ∧
  (∃ H : ℝ, (∀ i, b.IsPartner i j → H ≤ uPart κ b ξ1 ξ2 η i j) ∧
    (b.cls j = .A → H ≤ rhoC ξ1 ξ2 j ∧ cdisk (b.D.a j) (b.D.rUp j) ⊆ odisk (pos ξ1 ξ2 j) H ∧
      2 ≤ (nLt ξ1 ξ2 j H : ℤ) + b.D.kUp j) ∧
    (b.cls j = .O → H ≤ muC ξ1 ξ2 j) ∧
    (b.cls j ≠ .A → cdisk (b.D.a j) (b.D.rUp j) ⊆ cdisk (pos ξ1 ξ2 j) H ∧
      2 ≤ (nLe ξ1 ξ2 j H : ℤ) + b.D.kUp j)) ∧
  (b.D.rLow j ≤ b.D.rUp j ∧ -1 ≤ b.D.kUp j ∧ 0 < b.D.rUp j)

theorem isC_ne_cP {cd : ℕ} (hc : IsC cd) : cd ≠ cP := by
  rcases hc with h | h | h | h <;> subst h <;> decide

theorem box_D (a1x a1y a2x a2y : α) (C : CGeo α) (cs : ℕ × ℕ × ℕ) (R : RadV α) :
    ((boxOf a1x a1y a2x a2y C cs R).D.rLow 0 = if R.s0.pres then val R.s0.rlo else -1) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.rUp 0 = val R.s0.rup) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kLow 0 = R.s0.kl.toNat) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kUp 0 = R.s0.ku) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.rLow 1 = if R.s1.pres then val R.s1.rlo else -1) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.rUp 1 = val R.s1.rup) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kLow 1 = R.s1.kl.toNat) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kUp 1 = R.s1.ku) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.rLow 2 = if R.s2.pres then val R.s2.rlo else -1) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.rUp 2 = val R.s2.rup) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kLow 2 = R.s2.kl.toNat) ∧
    ((boxOf a1x a1y a2x a2y C cs R).D.kUp 2 = R.s2.ku) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The site `0` of a box.** -/
theorem site0_adm {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz)
    {cs : ℕ × ℕ × ℕ} (hc0 : IsC cs.1) (hc1 : IsC cs.2.1) {R : RadV α}
    (hR : R.s0 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 0) (sF 0) 0 cs.1 (cs.2.1 == cA)
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).1)
    (hok : R.s0.ok = true) :
    SiteOK (val κ) cR (boxOf a1x a1y a2x a2y
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R)
      ξ1 ξ2 η Dsz 0 ∧ 0 ≤ R.s0.kl := by
  obtain ⟨Z1, hz1, hη1⟩ := hP.z1
  obtain ⟨Z2, hz2, hη2⟩ := hP.z2
  have hU := uok0 (R := R) (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y)
    (V := geoV (Mbar.geo a1x a1y a2x a2y δ)) hP.κpos hP.hcgeo hc1 hz1 hη1 hz2 hη2
    (isC_ne_cP hc0)
  obtain ⟨S, hS, hσ⟩ := sig_encl hP (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 0 hc0 rfl
  obtain ⟨hS0, hllA, hllB⟩ := siteR_of hP.hgeo hP.hcgeo hP.dl 0
  rw [hR] at hok ⊢
  have := site_claim (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 0 hc0 rfl
    hS0 hllA hllB hS hσ hU hok (by rw [(box_D _ _ _ _ _ _ R).1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.1, hR]; try rfl)
  exact ⟨⟨this.1, this.2.1, this.2.2.1⟩, this.2.2.2⟩

/-- **The site `1` of a box.** -/
theorem site1_adm {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz)
    {cs : ℕ × ℕ × ℕ} (hc0 : IsC cs.1) (hc1 : IsC cs.2.1) {R : RadV α}
    (hR : R.s1 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 1) (sF 1) 1 cs.2.1 (cs.1 == cA)
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).2)
    (hok : R.s1.ok = true) :
    SiteOK (val κ) cR (boxOf a1x a1y a2x a2y
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R)
      ξ1 ξ2 η Dsz 1 ∧ 0 ≤ R.s1.kl := by
  obtain ⟨Z1, hz1, hη1⟩ := hP.z1
  obtain ⟨Z2, hz2, hη2⟩ := hP.z2
  have hU := uok1 (R := R) (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y)
    (V := geoV (Mbar.geo a1x a1y a2x a2y δ)) hP.κpos hP.hcgeo hc0 hz1 hη1 hz2 hη2
    (isC_ne_cP hc1)
  obtain ⟨S, hS, hσ⟩ := sig_encl hP (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 1 hc1 rfl
  obtain ⟨hS0, hllA, hllB⟩ := siteR_of hP.hgeo hP.hcgeo hP.dl 1
  rw [hR] at hok ⊢
  have := site_claim (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 1 hc1 rfl
    hS0 hllA hllB hS hσ hU hok (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.1, hR]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.2.1, hR]; try rfl)
  exact ⟨⟨this.1, this.2.1, this.2.2.1⟩, this.2.2.2⟩

/-- **The site `2` of a box** (classes other than `B`). -/
theorem site2_adm {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz)
    {cs : ℕ × ℕ × ℕ} (hc2 : IsC cs.2.2) {R : RadV α}
    (hR : R.s2 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 2) (sF 2) 2 cs.2.2
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).1
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).2)
    (hok : R.s2.ok = true) :
    SiteOK (val κ) cR (boxOf a1x a1y a2x a2y
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R)
      ξ1 ξ2 η Dsz 2 ∧ 0 ≤ R.s2.kl := by
  obtain ⟨Z1, hz1, hη1⟩ := hP.z1
  obtain ⟨Z2, hz2, hη2⟩ := hP.z2
  have hU := uok2 (R := R) (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y)
    (V := geoV (Mbar.geo a1x a1y a2x a2y δ)) hP.κpos hP.hcgeo hz1 hη1 hz2 hη2
    (isC_ne_cP hc2) (cs := cs)
  obtain ⟨S, hS, hσ⟩ := sig_encl hP (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 2 hc2 rfl
  obtain ⟨hS0, hllA, hllB⟩ := siteR_of hP.hgeo hP.hcgeo hP.dl 2
  have hB : (cs.2.2 == cB) = false := by
    rcases hc2 with h | h | h | h <;> rw [h] <;> rfl
  have hR2 := hR
  simp only [siteOf, hB, Bool.false_eq_true, ↓reduceIte, show ((2 : ℕ) == 0) = false from rfl,
    show ((2 : ℕ) == 1) = false from rfl] at hR2
  rw [hR2] at hok ⊢
  have := site_claim (b := boxOf a1x a1y a2x a2y
    (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R) 2 hc2 rfl
    hS0 hllA hllB hS hσ hU hok (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.2.2.1, hR2]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.2.2.2.1, hR2]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.2.2.2.2.1, hR2]; try rfl)
    (by rw [(box_D _ _ _ _ _ _ R).2.2.2.2.2.2.2.2.2.2.2, hR2]; try rfl)
  exact ⟨⟨this.1, this.2.1, this.2.2.1⟩, this.2.2.2⟩

/-! ## The box -/

omit [DirArithModel α] in
theorem mem_classList {C : CGeo α} {j c : ℕ} (h : c ∈ classList 1 C j) :
    c = cA ∨ (j = 2 ∧ c = cB) ∨ (rel C j = true ∧ (c = cO ∨ c = cCl)) ∨
      (rel C j = false ∧ c = cM) := by
  unfold classList at h
  simp only [show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.mem_append, List.mem_singleton] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · split_ifs at h with hj
    · simp only [List.mem_singleton] at h
      exact Or.inr (Or.inl ⟨by simpa using hj, h⟩)
    · simp at h
  · cases hr : rel C j
    · rw [hr] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · rw [hr] at h
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

theorem isC_of_mem {C : CGeo α} {j c : ℕ} (h : c ∈ classList 1 C j) (hj : j ≠ 2) : IsC c := by
  rcases mem_classList h with h | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact absurd h hj
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem isC_or_B {C : CGeo α} {c : ℕ} (h : c ∈ classList 1 C 2) : IsC c ∨ c = cB := by
  rcases mem_classList h with h | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

theorem ne_cM_of_rel {C : CGeo α} {j c : ℕ} (h : c ∈ classList 1 C j) (hr : rel C j = true) :
    c ≠ cM := by
  rcases mem_classList h with h | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨h', -⟩ <;> try (subst h; decide)
  rw [hr] at h'; exact absurd h' (by decide)

theorem clsOf_inj {c d : ℕ} (hc : IsC c ∨ c = cB) (hd : IsC d ∨ d = cB) (h : clsOf c = clsOf d) :
    c = d := by
  rcases hc with (e | e | e | e) | e <;> rcases hd with (f | f | f | f) | f <;> subst e <;>
    subst f <;> simp_all [clsOf, cA, cB, cO, cCl, cM]

theorem shareOf_pos {c : ℕ} (hc : IsC c ∨ c = cB) (j : Fin 3) (hB : c = cB → j = 2) :
    0 < shareOf j (clsOf c) := by
  rcases hc with hc | hc
  · rw [share_of_IsC hc]; split_ifs <;> norm_num
  · have := hB hc
    subst hc this
    simp [shareOf, clsOf, cA, cB]

/-- **The site `2` of a box in class `B`.** -/
theorem siteB_adm {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz)
    {cs : ℕ × ℕ × ℕ} (hc2 : cs.2.2 = cB) {R : RadV α}
    (hR : R.s2 = siteB (sH 2) (geoV (Mbar.geo a1x a1y a2x a2y δ)).rl2
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))).k3ok
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))).K3)
    (hok : R.s2.ok = true) :
    let b := boxOf a1x a1y a2x a2y
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R
    b.D.rLow 2 = 1 ∧ b.D.rUp 2 = 1 ∧ (∀ i : Fin 3, i ≠ 2 → lamC ξ1 ξ2 i 2 ≠ 1) ∧
      (b.D.kLow 2 : ℤ) = 2 - (nLt ξ1 ξ2 2 1 : ℤ) ∧ b.D.kUp 2 = 1 - (nLt ξ1 ξ2 2 1 : ℤ) ∧
      sigma (val κ) cR b ξ1 ξ2 η Dsz 2 < 1 ∧ b.D.kUp 2 ≤ (b.D.kLow 2 : ℤ) ∧ -1 ≤ b.D.kUp 2 := by
  intro b
  set C := TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))
  have hD := box_D a1x a1y a2x a2y C cs R
  rw [hR] at hok
  simp only [siteB, Bool.and_eq_true] at hok
  obtain ⟨hk3, hpos⟩ := hok
  obtain ⟨n0, n1, hK⟩ := hP.hcgeo.k3 hk3
  have hxi2 : xiN ξ1 ξ2 2 = (1, 0) := rfl
  have hl0 : lamC ξ1 ξ2 0 2 = nrm (xiN ξ1 ξ2 0 - xiN ξ1 ξ2 2) := lamC_eq ξ1 ξ2 0 2
  have hl1 : lamC ξ1 ξ2 1 2 = nrm (xiN ξ1 ξ2 1 - xiN ξ1 ξ2 2) := lamC_eq ξ1 ξ2 1 2
  have hrho : rhoC ξ1 ξ2 2 = 1 := by rw [rhoC_eq]; simp [xiN, nrm]
  have hnLt : (nLt ξ1 ξ2 2 1 : ℤ) = C.K3 := by
    rw [nLt_eq, hK]
    simp only [cLt, hrho, lt_irrefl, ↓reduceIte, zero_add,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hl0, hl1]
    push_cast
    rfl
  have hK2 : (C.K3 : ℤ) ≤ 2 := by rw [hK]; split_ifs <;> norm_num
  have hrl2 : val (geoV (Mbar.geo a1x a1y a2x a2y δ)).rl2 ≤ 1 := by
    have := (hP.hgeo.rl 2 (by norm_num)).2
    rwa [show nrm (xiN ξ1 ξ2 2) = 1 by simp [xiN, nrm]] at this
  obtain ⟨S, hS, hσS⟩ := hP.sH 2
  have hlt := ((pt_sound _).sub hS).pos_of_certPos hpos
  refine ⟨?_, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD.2.2.2.2.2.2.2.2.1, hR]; simp [siteB, hP.one]
  · rw [hD.2.2.2.2.2.2.2.2.2.1, hR]; simp [siteB, hP.one]
  · fin_cases i
    · simpa [hl0] using n0
    · simpa [hl1] using n1
    · exact absurd rfl hi
  · rw [hD.2.2.2.2.2.2.2.2.2.2.1, hR, hnLt]
    simp only [siteB]
    rw [Int.toNat_of_nonneg (by linarith)]
  · rw [hD.2.2.2.2.2.2.2.2.2.2.2, hR, hnLt]; rfl
  · unfold sigma
    have hcl : b.cls 2 = .B := by simp [b, boxOf, clsV, sel3, hc2, clsOf, cA, cB]
    rw [hcl]
    simp only [shareOf, ↓reduceIte, one_div, div_inv_eq_mul]
    linarith
  · rw [hD.2.2.2.2.2.2.2.2.2.2.2, hD.2.2.2.2.2.2.2.2.2.2.1, hR]
    simp only [siteB]
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith
  · rw [hD.2.2.2.2.2.2.2.2.2.2.2, hR]
    simp only [siteB]
    linarith

theorem clsOf_ne_M {c : ℕ} (hc : IsC c ∨ c = cB) (h : c ≠ cM) : clsOf c ≠ .M := by
  rcases hc with (e | e | e | e) | e <;> subst e <;> simp_all [clsOf, cA, cB, cO, cCl, cM]

theorem eq_cCl {c : ℕ} (hc : IsC c ∨ c = cB) (h : clsOf c = .Cl) : c = cCl :=
  clsOf_inj hc (Or.inl isC_Cl) (by rw [h]; simp [clsOf, cA, cB, cO, cCl])

theorem ne_B {c : ℕ} (hc : IsC c) : clsOf c ≠ .B := by
  rcases hc with e | e | e | e <;> subst e <;> simp [clsOf, cA, cB, cO, cCl, cM]

/-- **The conditions of Proposition 5.12 for a box of status `2`** (`ClaimBox.Admissible`), at
every point of the cell that satisfies `PointOK`. -/
theorem box_adm {κ : α} {cR : ℝ} {a1x a1y a2x a2y δ : α} {z1 z2 : Ival α}
    {sH sF : ℕ → Ival α} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (hP : PointOK κ cR a1x a1y a2x a2y δ z1 z2 sH sF ξ1 ξ2 η Dsz) {cs : ℕ × ℕ × ℕ}
    (hcs : cs ∈ boxList 1
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
    {R : RadV α}
    (hR0 : R.s0 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 0) (sF 0) 0 cs.1 (cs.2.1 == cA)
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).1)
    (hR1 : R.s1 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 1) (sF 1) 1 cs.2.1 (cs.1 == cA)
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).2)
    (hR2 : R.s2 = siteOf (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))) z1 z2)
      (sH 2) (sF 2) 2 cs.2.2
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).1
      (pfl (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
        cs.1 cs.2.1 cs.2.2).2)
    (hok : R.s0.ok = true ∧ R.s1.ok = true ∧ R.s2.ok = true)
    (hk : R.s0.ku ≤ R.s0.kl ∧ R.s1.ku ≤ R.s1.kl ∧ R.s2.ku ≤ R.s2.kl) :
    (boxOf a1x a1y a2x a2y
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))) cs R).Admissible
      (val κ) cR ξ1 ξ2 η Dsz := by
  set C := TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)) with hCdef
  set b := boxOf a1x a1y a2x a2y C cs R with hb
  have hD := box_D a1x a1y a2x a2y C cs R
  simp only [boxList, List.mem_flatMap, List.mem_map] at hcs
  obtain ⟨d0, h0, d1, h1, d2, h2, rfl⟩ := hcs
  have hc0 : IsC d0 := isC_of_mem h0 (by decide)
  have hc1 : IsC d1 := isC_of_mem h1 (by decide)
  have hc2' : IsC d2 ∨ d2 = cB := isC_or_B h2
  obtain ⟨s0, k0⟩ := site0_adm hP (cs := (d0, d1, d2)) hc0 hc1 hR0 hok.1
  obtain ⟨s1, k1⟩ := site1_adm hP (cs := (d0, d1, d2)) hc0 hc1 hR1 hok.2.1
  have hcls0 : b.cls 0 = clsOf d0 := rfl
  have hcls1 : b.cls 1 = clsOf d1 := rfl
  have hcls2 : b.cls 2 = clsOf d2 := rfl
  have hpf0 : b.pairF 0 = (pfl C d0 d1 d2).1 := rfl
  have hpf1 : b.pairF 1 = (pfl C d0 d1 d2).2 := rfl
  -- the site `2`
  have S2 : (IsC d2 ∧ SiteOK (val κ) cR b ξ1 ξ2 η Dsz 2 ∧ 0 ≤ R.s2.kl) ∨
      (d2 = cB ∧ b.D.rLow 2 = 1 ∧ b.D.rUp 2 = 1 ∧ (∀ i : Fin 3, i ≠ 2 → lamC ξ1 ξ2 i 2 ≠ 1) ∧
        (b.D.kLow 2 : ℤ) = 2 - (nLt ξ1 ξ2 2 1 : ℤ) ∧ b.D.kUp 2 = 1 - (nLt ξ1 ξ2 2 1 : ℤ) ∧
        sigma (val κ) cR b ξ1 ξ2 η Dsz 2 < 1 ∧ b.D.kUp 2 ≤ (b.D.kLow 2 : ℤ) ∧
        -1 ≤ b.D.kUp 2) := by
    rcases hc2' with hc2 | hc2
    · exact Or.inl ⟨hc2, site2_adm hP (cs := (d0, d1, d2)) hc2 hR2 hok.2.2⟩
    · refine Or.inr ⟨hc2, siteB_adm hP (cs := (d0, d1, d2)) hc2 ?_ hok.2.2⟩
      rw [hR2]
      simp only [siteOf, show ((2 : ℕ) == 0) = false from rfl,
        show ((2 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      simp [hc2]
      rfl
  have kle : ∀ (S : WP_N8c.SiteR α), S.ku ≤ S.kl → 0 ≤ S.kl → S.ku ≤ (S.kl.toNat : ℤ) :=
    fun S h h0 => by rw [Int.toNat_of_nonneg h0]; exact h
  refine ⟨?_, fun j => ?_, fun j => ?_, fun j hj hn1 hn2 => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · -- centre3
    simp [b, boxOf, toMD, WP_N8b.siteR, siteX, siteY, hP.one, hP.zero]
  · -- nested
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · obtain ⟨a1, a2, a3⟩ := s0.2.2
      exact ⟨a1, by rw [hD.2.2.2.1, hD.2.2.1]; exact kle _ hk.1 k0, a2, a3⟩
    · obtain ⟨a1, a2, a3⟩ := s1.2.2
      exact ⟨a1, by rw [hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.1]; exact kle _ hk.2.1 k1, a2, a3⟩
    · rcases S2 with ⟨-, s2, k2⟩ | ⟨-, e1, e2, -, -, -, -, e3, e4⟩
      · obtain ⟨a1, a2, a3⟩ := s2.2.2
        refine ⟨a1, ?_, a2, a3⟩
        rw [hD.2.2.2.2.2.2.2.2.2.2.2, hD.2.2.2.2.2.2.2.2.2.2.1]
        exact kle _ hk.2.2 k2
      · exact ⟨by rw [e1, e2], e3, e4, by rw [e2]; norm_num⟩
  · -- share_pos
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · exact shareOf_pos (Or.inl hc0) 0 (fun h => absurd h (by rcases hc0 with e|e|e|e <;> subst e <;> decide))
    · exact shareOf_pos (Or.inl hc1) 1 (fun h => absurd h (by rcases hc1 with e|e|e|e <;> subst e <;> decide))
    · exact shareOf_pos hc2' 2 (fun _ => rfl)
  · -- partner_ok
    obtain ⟨-, hn1⟩ := hn1
    obtain ⟨-, hn2⟩ := hn2
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · have p02 : C.pn02 = true := hP.hcgeo.pn02 (by
        have := hn1 1 (by decide); rwa [lamC_eq, lamC_eq] at this)
      have p20 : C.pn20 = true := hP.hcgeo.pn20 (by
        have := hn2 1 (by decide); rwa [lamC_eq, lamC_eq] at this)
      have r0 : rel C 0 = true := by simp [rel, p02, p20]
      have r2 : rel C 2 = true := by simp [rel, p02, p20]
      refine ⟨clsOf_ne_M (Or.inl hc0) (ne_cM_of_rel h0 r0),
        clsOf_ne_M hc2' (ne_cM_of_rel h2 r2), fun e0 e2 => ?_⟩
      have f0 := eq_cCl (Or.inl hc0) e0
      have f2 := eq_cCl hc2' e2
      simp [b, boxOf, pairFV, sel3, pfl, p02, p20, f0, f2]
    · have p12 : C.pn12 = true := hP.hcgeo.pn12 (by
        have := hn1 0 (by decide); rwa [lamC_eq, lamC_eq] at this)
      have p21 : C.pn21 = true := hP.hcgeo.pn21 (by
        have := hn2 0 (by decide); rwa [lamC_eq, lamC_eq] at this)
      have r1 : rel C 1 = true := by simp [rel, p12, p21]
      have r2 : rel C 2 = true := by simp [rel, p12, p21]
      refine ⟨clsOf_ne_M (Or.inl hc1) (ne_cM_of_rel h1 r1),
        clsOf_ne_M hc2' (ne_cM_of_rel h2 r2), fun e1 e2 => ?_⟩
      have f1 := eq_cCl (Or.inl hc1) e1
      have f2 := eq_cCl hc2' e2
      simp [b, boxOf, pairFV, sel3, pfl, p12, p21, f1, f2]
    · exact absurd rfl hj
  · -- low_ok
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · exact s0.1
    · exact s1.1
    · rcases S2 with ⟨-, s2, -⟩ | ⟨e, -⟩
      · exact s2.1
      · exact absurd (by rw [hcls2, e]; rfl) hj
  · -- up_ok
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · exact s0.2.1
    · exact s1.2.1
    · rcases S2 with ⟨-, s2, -⟩ | ⟨e, -⟩
      · exact s2.2.1
      · exact absurd (by rw [hcls2, e]; rfl) hj
  · -- classB_ok
    fin_cases j <;> (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hj) <;>
      (try simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk])
    · exact absurd hj (ne_B hc0)
    · exact absurd hj (ne_B hc1)
    · rcases S2 with ⟨hc2, -⟩ | ⟨e, e1, e2, e3, e4, e5, e6, -, -⟩
      · exact absurd hj (ne_B hc2)
      · refine ⟨trivial, e1, e2, e3, e4, e5, e6, fun i hi => ?_⟩
        exfalso
        rcases (isPartner_iff b i 2).1 hi with h | h | h
        · exact h.2.1 rfl
        · obtain ⟨-, hi2, hpf⟩ := h
          fin_cases i
          · simp [b, boxOf, pairFV, sel3, pfl, e, cB, cCl] at hpf
          · simp [b, boxOf, pairFV, sel3, pfl, e, cB, cCl] at hpf
          · exact hi2 rfl
        · exact h.2.1 rfl

end

end ClaimCert

end TSPConstantL2
