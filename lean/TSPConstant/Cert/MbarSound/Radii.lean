/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Geo

/-!
# Soundness of the radii of a cell

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: items (iii) to (v)
of Proposition 8.32 (`prop:Mcells`, paper:2310-2383). For a cell of status `2` of `Mbar.radii`,
`radii_sound` shows that the disks `toMD` (centres at the sites, the lower radius `-1` for an
absent lower disk, the limits `k_j`, `k̄_j`) satisfy `MDisks.Admissible` at every point
`(ξ₁, ξ₂, η, D)` of the cell, from the bounds of `geo_sound`, `s2 ≥ 2η - c/(κD)` and
`z2 ≥ 2η`.
-/

open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 TSPCheck.Mbar DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-! ## The radii of a cell -/

section RadDefs

variable (κ : α) (G : Geo α) (s2 z2 : Ival α)

/-- The parts of `Mbar.radii`, as named there. -/
def sjIv (j : ℕ) : Ival α := (s2.add ((pt (G.rh j)).div (pt κ))).sub Ival.one

def presB (j : ℕ) : Bool := !(DirArith.isNonpos (sjIv κ G s2 j).hi)

def rloIv (j : ℕ) : Ival α := (sjIv κ G s2 j).add (pt (G.dl j))

def rloV (j : ℕ) : α :=
  if presB κ G s2 j then (rloIv κ G s2 j).hi else DirArith.ofDyadicDn (-1) 0

def rupIv (j : ℕ) : Ival α :=
  ((Ival.one.add ((pt (G.th j)).div (pt κ))).sub z2).sub (pt (G.dl j))

def rupV (j : ℕ) : α := (rupIv κ G z2 j).lo

def farB (b r : α) : Bool := ((pt b).sub (pt r)).certPos

def cntLN (j : ℕ) : ℤ :=
  if presB κ G s2 j then
    (if farB (G.rl j) (rloV κ G s2 j) then 0 else 1) +
      (if farB (G.ll ((j + 1) % 3) j) (rloV κ G s2 j) then 0 else 1) +
      (if farB (G.ll ((j + 2) % 3) j) (rloV κ G s2 j) then 0 else 1)
  else 0

def cntUN (j : ℕ) : ℤ :=
  (if DirArith.leFin (G.rh j) (rupV κ G z2 j) then 1 else 0) +
    (if DirArith.leFin (G.lh ((j + 1) % 3) j) (rupV κ G z2 j) then 1 else 0) +
    (if DirArith.leFin (G.lh ((j + 2) % 3) j) (rupV κ G z2 j) then 1 else 0)

def radR : Rad α :=
  ⟨presB κ G s2, rloV κ G s2, rupV κ G z2, fun j => 2 - cntLN κ G s2 j,
    fun j => 2 - cntUN κ G z2 j⟩

def okjB (j : ℕ) : Bool :=
  (sjIv κ G s2 j).ok && (rupIv κ G z2 j).ok && DirArith.isPos (rupV κ G z2 j) &&
    (!(presB κ G s2 j) || ((rloIv κ G s2 j).ok && DirArith.isPos (rloV κ G s2 j) &&
      DirArith.leFin (rloV κ G s2 j) (rupV κ G z2 j))) &&
    decide (0 ≤ 2 - cntLN κ G s2 j)

omit [DirArithModel α] in
theorem radii_eq : radii κ G s2 z2 =
    if (List.range 3).all (okjB κ G s2 z2) then
      (if (List.range 3).all (fun j => decide (2 - cntUN κ G z2 j ≤
          2 - cntLN κ G s2 j)) then 2 else 1, radR κ G s2 z2)
    else (0, radR κ G s2 z2) :=
  rfl

omit [DirArithModel α] in
theorem radii_snd : (radii κ G s2 z2).2 = radR κ G s2 z2 := by
  rw [radii_eq]
  split_ifs <;> rfl

end RadDefs

/-- The disks of a cell (Proposition 8.32 (iii), (iv)): the centres are the sites, a lower disk
that is absent has the radius `-1`. -/
def toMD (a1x a1y a2x a2y : α) (R : Rad α) : MDisks :=
  ⟨fun j => siteR a1x a1y a2x a2y j.val, fun j => if R.pres j.val then val (R.rlo j.val) else -1,
    fun j => val (R.rup j.val), fun j => (R.kl j.val).toNat, fun j => R.ku j.val⟩

/-- The points `ξ₁`, `ξ₂`, `(1, 0)` indexed by `ℕ`. -/
def xiN (ξ1 ξ2 : Pt) (n : ℕ) : Pt := if n = 0 then ξ1 else if n = 1 then ξ2 else (1, 0)

theorem xiN_fin (ξ1 ξ2 : Pt) (j : Fin 3) :
    (![ξ1, ξ2, (1, 0)] : Fin 3 → Pt) j = xiN ξ1 ξ2 j.val := by
  fin_cases j <;> rfl

theorem fin_add1 (j : Fin 3) : ((j + 1 : Fin 3) : ℕ) = (j.val + 1) % 3 := by
  fin_cases j <;> rfl

theorem fin_add2 (j : Fin 3) : ((j + 2 : Fin 3) : ℕ) = (j.val + 2) % 3 := by
  fin_cases j <;> rfl

theorem cdisk_subset_of {p q : Pt} {s r : ℝ} (h : nrm (p - q) + s ≤ r) :
    cdisk p s ⊆ cdisk q r := by
  intro z hz
  simp only [cdisk, Set.mem_ofPred_eq] at hz ⊢
  rw [euclidDist_eq_nrm] at hz ⊢
  have := nrm_add_le (z - p) (p - q)
  simp only [sub_add_sub_cancel] at this
  linarith

theorem euclidDist_zero_left (p : Pt) : euclidDist (0, 0) p = nrm p := by
  simp [euclidDist, sqDist, nrm]

theorem card_three (P : Fin 3 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- `σ_j` of (8.19) at the point `ξ_j`. -/
def sigR (κ c η Dsz : ℝ) (ξ : ℕ → Pt) (j : ℕ) : ℝ :=
  2 * η + nrm (ξ j) / κ - 1 - c / (κ * Dsz)

/-- `θ_j` at the points `ξ`. -/
def thR (ξ : ℕ → Pt) (j : ℕ) : ℝ :=
  min (nrm (ξ ((j + 1) % 3) - ξ j) - nrm (ξ ((j + 1) % 3)))
    (nrm (ξ ((j + 2) % 3) - ξ j) - nrm (ξ ((j + 2) % 3)))

/-- `σ̄_j` of (8.19) at the points `ξ`. -/
def sbarR (κ η : ℝ) (ξ : ℕ → Pt) (j : ℕ) : ℝ := 1 + thR ξ j / κ - 2 * η

theorem ind_le_of {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℤ) else 0) ≤ if Q then 1 else 0 := by
  split_ifs <;> simp_all

section RadSound

variable {κ : α} {G : Geo α} {s2 z2 : Ival α} {a ξ : ℕ → Pt} {c η Dsz S2 Z2 : ℝ}

/-- The lower disk and the lower limit of site `j` (Proposition 8.32 (iii), (iv)). -/
theorem low_N (hκ : 0 < val κ) (hG : GeoBounds G ξ)
    (hdl : ∀ j < 3, 0 ≤ val (G.dl j) ∧ nrm (ξ j - a j) ≤ val (G.dl j))
    (hs2 : Encl s2 S2) (hS : 2 * η - c / (val κ * Dsz) ≤ S2) {j : ℕ} (hj : j < 3)
    (hok : okjB κ G s2 z2 j = true) :
    (presB κ G s2 j = false → sigR (val κ) c η Dsz ξ j ≤ 0 ∧ cntLN κ G s2 j = 0) ∧
    (presB κ G s2 j = true → 0 < val (rloV κ G s2 j) ∧
      nrm (ξ j - a j) + sigR (val κ) c η Dsz ξ j ≤ val (rloV κ G s2 j) ∧
      (if nrm (ξ j) ≤ sigR (val κ) c η Dsz ξ j then (1 : ℤ) else 0) +
        (if nrm (ξ ((j + 1) % 3) - ξ j) ≤ sigR (val κ) c η Dsz ξ j then 1 else 0) +
        (if nrm (ξ ((j + 2) % 3) - ξ j) ≤ sigR (val κ) c η Dsz ξ j then 1 else 0) ≤
          cntLN κ G s2 j) := by
  simp only [okjB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsok, -⟩, -⟩, hpres⟩, -⟩ := hok
  have hsj : Encl (sjIv κ G s2 j) (S2 + val (G.rh j) / val κ - 1) :=
    (hs2.add ((pt_sound _).div (pt_sound κ))).sub Encl.one
  have hsig : sigR (val κ) c η Dsz ξ j ≤ S2 + val (G.rh j) / val κ - 1 := by
    have h1 : nrm (ξ j) / val κ ≤ val (G.rh j) / val κ :=
      div_le_div_of_nonneg_right (hG.rh j hj).2 hκ.le
    simp only [sigR]
    linarith
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · simp only [presB, Bool.not_eq_eq_eq_not, Bool.not_false] at hp
    have h1 := (isNonpos_sound hp).2
    exact ⟨(hsig.trans (hsj.le_hi hsok)).trans h1, by simp [cntLN, presB, hp]⟩
  · have hp' : presB κ G s2 j ≠ false := by simp [hp]
    obtain ⟨⟨hrok, hrpos⟩, -⟩ := hpres.resolve_left (by simpa using hp')
    have hrv : rloV κ G s2 j = (rloIv κ G s2 j).hi := by simp [rloV, hp]
    have hr : Encl (rloIv κ G s2 j) (S2 + val (G.rh j) / val κ - 1 + val (G.dl j)) :=
      hsj.add (pt_sound _)
    have hge : sigR (val κ) c η Dsz ξ j + val (G.dl j) ≤ val (rloV κ G s2 j) := by
      rw [hrv]
      linarith [hr.le_hi hrok]
    have hfar : ∀ {b : α} {y : ℝ}, val b ≤ y → farB b (rloV κ G s2 j) = true →
        ¬ y ≤ sigR (val κ) c η Dsz ξ j := by
      intro b y hby hf hy
      have := ((pt_sound b).sub (pt_sound (rloV κ G s2 j))).pos_of_certPos hf
      linarith [(hdl j hj).1]
    refine ⟨(isPos_sound hrpos).2, by linarith [(hdl j hj).2], ?_⟩
    have hi1 : (j + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hi2 : (j + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne1 : (j + 1) % 3 ≠ j := by omega
    have hne2 : (j + 2) % 3 ≠ j := by omega
    simp only [cntLN, hp, ↓reduceIte]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · by_cases hf : farB (G.rl j) (rloV κ G s2 j) = true
      · simp only [hf, ↓reduceIte, hfar (hG.rl j hj).2 hf, le_refl]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    · by_cases hf : farB (G.ll ((j + 1) % 3) j) (rloV κ G s2 j) = true
      · simp only [hf, ↓reduceIte, hfar (hG.ll _ hi1 j hj hne1).2 hf, le_refl]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    · by_cases hf : farB (G.ll ((j + 2) % 3) j) (rloV κ G s2 j) = true
      · simp only [hf, ↓reduceIte, hfar (hG.ll _ hi2 j hj hne2).2 hf, le_refl]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num

/-- The upper disk and the upper limit of site `j` (Proposition 8.32 (iii), (iv)). -/
theorem up_N (hκ : 0 < val κ) (hG : GeoBounds G ξ)
    (hdl : ∀ j < 3, 0 ≤ val (G.dl j) ∧ nrm (ξ j - a j) ≤ val (G.dl j))
    (hz2 : Encl z2 Z2) (hZ : 2 * η ≤ Z2) {j : ℕ} (hj : j < 3)
    (hok : okjB κ G s2 z2 j = true) :
    0 < val (rupV κ G z2 j) ∧ nrm (a j - ξ j) + val (rupV κ G z2 j) ≤ sbarR (val κ) η ξ j ∧
      cntUN κ G z2 j ≤ (if nrm (ξ j) ≤ sbarR (val κ) η ξ j then (1 : ℤ) else 0) +
        (if nrm (ξ ((j + 1) % 3) - ξ j) ≤ sbarR (val κ) η ξ j then 1 else 0) +
        (if nrm (ξ ((j + 2) % 3) - ξ j) ≤ sbarR (val κ) η ξ j then 1 else 0) := by
  simp only [okjB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨-, hrok⟩, hrpos⟩, -⟩, -⟩ := hok
  have hr : Encl (rupIv κ G z2 j) (1 + val (G.th j) / val κ - Z2 - val (G.dl j)) :=
    ((Encl.one.add ((pt_sound _).div (pt_sound κ))).sub hz2).sub (pt_sound _)
  have hth : val (G.th j) / val κ ≤ thR ξ j / val κ :=
    div_le_div_of_nonneg_right (hG.th j hj).2 hκ.le
  have hle : val (rupV κ G z2 j) + val (G.dl j) ≤ sbarR (val κ) η ξ j := by
    have := hr.lo_le hrok
    simp only [rupV, sbarR] at this ⊢
    linarith
  have hd := hdl j hj
  rw [nrm_sub_comm] at hd
  refine ⟨(isPos_sound hrpos).2, by linarith [hd.2], ?_⟩
  have hin : ∀ {b : α} {y : ℝ}, y ≤ val b → DirArith.leFin b (rupV κ G z2 j) = true →
      y ≤ sbarR (val κ) η ξ j := by
    intro b y hyb hf
    have := (leFin_sound hf).2.2
    linarith [hd.1]
  have hi1 : (j + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hi2 : (j + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hne1 : (j + 1) % 3 ≠ j := by omega
  have hne2 : (j + 2) % 3 ≠ j := by omega
  simp only [cntUN]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact ind_le_of (hin (hG.rh j hj).2)
  · exact ind_le_of (hin (hG.lh _ hi1 j hj hne1).2)
  · exact ind_le_of (hin (hG.lh _ hi2 j hj hne2).2)

end RadSound

omit [DirArithModel α] in
theorem cntUN_le (κ : α) (G : Geo α) (z2 : Ival α) (j : ℕ) : cntUN κ G z2 j ≤ 3 := by
  simp only [cntUN]
  split_ifs <;> norm_num

theorem euclidDist_zero_right (p : Pt) : euclidDist p (0, 0) = nrm p := by
  simp [euclidDist, sqDist, nrm]

theorem card_cast_three (P : Fin 3 → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℤ) =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [card_three]
  push_cast
  split_ifs <;> norm_num

/-- **The radii give admissible disks** (Proposition 8.32 (iii)-(v), `MDisks.Admissible`): a cell
of status `2` has, at every point `(ξ₁, ξ₂, η, D)` of the cell, the disks `toMD` of its radii. -/
theorem radii_sound {κ c : α} {G : Geo α} {s2 z2 : Ival α} {a1x a1y a2x a2y : α} {ξ1 ξ2 : Pt}
    {η Dsz S2 Z2 : ℝ} (hκ : 0 < val κ) (ha2 : siteR a1x a1y a2x a2y 2 = (1, 0))
    (hG : GeoBounds G (xiN ξ1 ξ2))
    (hdl : ∀ j < 3, 0 ≤ val (G.dl j) ∧
      nrm (xiN ξ1 ξ2 j - siteR a1x a1y a2x a2y j) ≤ val (G.dl j))
    (hs2 : Encl s2 S2) (hS : 2 * η - val c / (val κ * Dsz) ≤ S2)
    (hz2 : Encl z2 Z2) (hZ : 2 * η ≤ Z2) (h2 : (radii κ G s2 z2).1 = 2) :
    (toMD a1x a1y a2x a2y (radii κ G s2 z2).2).Admissible (val κ) (val c) ξ1 ξ2 η Dsz := by
  have hA : (List.range 3).all (okjB κ G s2 z2) = true := by
    cases ha : (List.range 3).all (okjB κ G s2 z2) with
    | true => rfl
    | false =>
      simp only [radii_eq, ha, Bool.false_eq_true, ↓reduceIte] at h2
      exact absurd h2 (by norm_num)
  have hB : (List.range 3).all (fun j => decide (2 - cntUN κ G z2 j ≤ 2 - cntLN κ G s2 j)) =
      true := by
    cases hb : (List.range 3).all (fun j => decide (2 - cntUN κ G z2 j ≤ 2 - cntLN κ G s2 j)) with
    | true => rfl
    | false =>
      simp only [radii_eq, hA, hb, Bool.false_eq_true, ↓reduceIte] at h2
      exact absurd h2 (by norm_num)
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hA hB
  rw [radii_snd]
  have hkl : ∀ j < 3, 0 ≤ 2 - cntLN κ G s2 j := fun j hj => by
    have := hA j hj
    simp only [okjB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hlow := fun j (hj : j < 3) => low_N (z2 := z2) hκ hG hdl hs2 hS hj (hA j hj)
  have hup := fun j (hj : j < 3) => up_N (s2 := s2) hκ hG hdl hz2 hZ hj (hA j hj)
  have hx : ∀ k : Fin 3, (![ξ1, ξ2, (1, 0)] : Fin 3 → Pt) k = xiN ξ1 ξ2 k.val := xiN_fin ξ1 ξ2
  refine ⟨?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simpa [toMD] using ha2
  · have hj := j.2
    obtain ⟨hu0, -, -⟩ := hup j.val hj
    simp only [toMD, radR]
    refine ⟨?_, ?_, ?_, hu0⟩
    · by_cases hp : presB κ G s2 j.val = true
      · have := hA j.val hj
        simp only [okjB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
        have h' := this.1.2.resolve_left (by simp [hp])
        simp only [hp, ↓reduceIte]
        exact (leFin_sound h'.2).2.2
      · simp only [hp, ↓reduceIte, Bool.false_eq_true]
        exact le_trans (by norm_num) hu0.le
    · rw [Int.toNat_of_nonneg (hkl j.val hj)]
      exact hB j.val hj
    · linarith [cntUN_le κ G z2 j.val]
  · have hj := j.2
    obtain ⟨hl1, hl2⟩ := hlow j.val hj
    dsimp only
    simp only [hx, euclidDist_zero_right, euclidDist_zero_left, card_three, toMD, radR,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, fin_add1, fin_add2]
    have e1 : ∀ k : ℕ, euclidDist (xiN ξ1 ξ2 k) (xiN ξ1 ξ2 j) =
        nrm (xiN ξ1 ξ2 k - xiN ξ1 ξ2 j) := fun k => euclidDist_eq_nrm _ _
    simp only [e1]
    change ((_ ≤ 0 → sigR (val κ) (val c) η Dsz (xiN ξ1 ξ2) j ≤ 0 ∧ _) ∧ (_ → cdisk _
      (sigR (val κ) (val c) η Dsz (xiN ξ1 ξ2) j) ⊆ _ ∧
      (if nrm (xiN ξ1 ξ2 j) ≤ sigR (val κ) (val c) η Dsz (xiN ξ1 ξ2) j then 1 else 0) +
        (if nrm (xiN ξ1 ξ2 ((j + 1) % 3) - xiN ξ1 ξ2 j) ≤
          sigR (val κ) (val c) η Dsz (xiN ξ1 ξ2) j then 1 else 0) +
        (if nrm (xiN ξ1 ξ2 ((j + 2) % 3) - xiN ξ1 ξ2 j) ≤
          sigR (val κ) (val c) η Dsz (xiN ξ1 ξ2) j then 1 else 0) + _ ≤ 2))
    have hk := hkl j.val hj
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 - cntLN κ G s2 j.val).toNat = m := ⟨_, rfl⟩
    have hm' : (m : ℤ) = 2 - cntLN κ G s2 j.val := by rw [← hm, Int.toNat_of_nonneg hk]
    rw [hm]
    by_cases hp : presB κ G s2 j.val = true
    · obtain ⟨hr0, hr1, hr2⟩ := hl2 hp
      simp only [hp, ↓reduceIte]
      refine ⟨fun h => absurd h (not_le.2 hr0), fun _ => ⟨cdisk_subset_of (by linarith), ?_⟩⟩
      split_ifs at hr2 ⊢ <;> omega
    · have hp' : presB κ G s2 j.val = false := by simpa using hp
      obtain ⟨hs0, hc0⟩ := hl1 hp'
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ => ⟨hs0, by omega⟩, fun h => absurd h (by norm_num)⟩
  · have hj := j.2
    obtain ⟨hu0, hu1, hu2⟩ := hup j.val hj
    dsimp only
    simp only [hx, euclidDist_zero_right, euclidDist_zero_left, card_cast_three, toMD, radR,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, fin_add1, fin_add2]
    have e1 : ∀ k : ℕ, euclidDist (xiN ξ1 ξ2 k) (xiN ξ1 ξ2 j) =
        nrm (xiN ξ1 ξ2 k - xiN ξ1 ξ2 j) := fun k => euclidDist_eq_nrm _ _
    simp only [e1]
    change cdisk _ _ ⊆ cdisk _ (sbarR (val κ) η (xiN ξ1 ξ2) j) ∧
      2 ≤ (if nrm (xiN ξ1 ξ2 j) ≤ sbarR (val κ) η (xiN ξ1 ξ2) j then 1 else 0) +
        (if nrm (xiN ξ1 ξ2 ((j + 1) % 3) - xiN ξ1 ξ2 j) ≤ sbarR (val κ) η (xiN ξ1 ξ2) j
          then 1 else 0) +
        (if nrm (xiN ξ1 ξ2 ((j + 2) % 3) - xiN ξ1 ξ2 j) ≤ sbarR (val κ) η (xiN ξ1 ξ2) j
          then 1 else 0) + _
    exact ⟨cdisk_subset_of hu1, by linarith⟩

end

end WP_N8b

end TSPConstant
