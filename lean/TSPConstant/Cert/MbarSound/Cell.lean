/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Phi


/-!
# Soundness of the value of a cell

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: `cellVal_sound`
shows that `Mbar.cellVal` is a lower bound of `Ψ` (paper:2330-2333) of the disks `toMD` of a cell
of Proposition 8.32 (`prop:Mcells`, paper:2310-2383). The Venn atoms of Lemma 8.28 are the
differences of the areas `N(J)` (`alpha_atom`), `U(ε)` is `π` plus the area of the union of the
three sets (`ueps_eq`), each term of an even sign pattern is bounded from below and each term of
an odd one from above (`termM_lo`, `termM_hi`), and the signed sum over the eight patterns is the
sum over `ε : Fin 3 → Bool` of `MDisks.Psi` (`sum_signs`).
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 TSPCheck.Mbar DirArithModel

noncomputable section

section Venn

/-- The areas `N(J)` of the intersections of the sets `S j`. -/
def nR (S : Fin 3 → Set Pt) : Fin 7 → ℝ :=
  ![area (S 0), area (S 1), area (S 2), area (S 0 ∩ S 1), area (S 0 ∩ S 2), area (S 1 ∩ S 2),
    area (S 0 ∩ S 1 ∩ S 2)]

/-- The Venn atoms from the `N(J)` in the order of `Mbar.atomMasks`, as `Mbar.cellVal`
computes them. -/
def alR (S : Fin 3 → Set Pt) : Fin 7 → ℝ :=
  ![nR S 0 - nR S 3 - nR S 4 + nR S 6, nR S 1 - nR S 3 - nR S 5 + nR S 6,
    nR S 2 - nR S 4 - nR S 5 + nR S 6, nR S 3 - nR S 6, nR S 4 - nR S 6, nR S 5 - nR S 6, nR S 6]

theorem alpha_atom (S : Fin 3 → Set Pt) (hm : ∀ j, MeasurableSet (S j))
    (hf : ∀ j, volume (S j) ≠ ⊤) (i : Fin 7) :
    area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1} = alR S i := by
  rw [atom_eq]
  have f01 : volume (S 0 ∩ S 1) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (hf 0)
  have f02 : volume (S 0 ∩ S 2) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (hf 0)
  have f12 : volume (S 1 ∩ S 2) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (hf 1)
  have se : ∀ T : Set Pt, ∀ i : Fin 7,
      {p | (p ∈ S 0 ↔ (0 : Fin 3) ∈ (atomSet i).1) ∧ (p ∈ S 1 ↔ (1 : Fin 3) ∈ (atomSet i).1) ∧
        (p ∈ S 2 ↔ (2 : Fin 3) ∈ (atomSet i).1)} = T →
      area {p | (p ∈ S 0 ↔ (0 : Fin 3) ∈ (atomSet i).1) ∧
        (p ∈ S 1 ↔ (1 : Fin 3) ∈ (atomSet i).1) ∧
        (p ∈ S 2 ↔ (2 : Fin 3) ∈ (atomSet i).1)} = area T := fun T i h => by rw [h]
  fin_cases i
  · rw [se (S 0 \ (S 1 ∪ S 2)) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff_union (hm 0) (hm 1) (hm 2) (hf 0)]
    simp [alR, nR]
  · rw [se (S 1 \ (S 0 ∪ S 2)) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff_union (hm 1) (hm 0) (hm 2) (hf 1), inter_comm (S 1) (S 0)]
    simp [alR, nR]
  · rw [se (S 2 \ (S 0 ∪ S 1)) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff_union (hm 2) (hm 0) (hm 1) (hf 2), inter_comm (S 2) (S 0),
      inter_comm (S 2) (S 1), inter_right_comm (S 0) (S 2) (S 1)]
    simp [alR, nR]
  · rw [se ((S 0 ∩ S 1) \ S 2) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff (hm 2) f01]
    simp [alR, nR]
  · rw [se ((S 0 ∩ S 2) \ S 1) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff (hm 1) f02, inter_right_comm (S 0) (S 2) (S 1)]
    simp [alR, nR]
  · rw [se ((S 1 ∩ S 2) \ S 0) _ (by ext p; simp [atomSet, atomSetF]; tauto),
      area_diff (hm 0) f12, inter_comm (S 1 ∩ S 2) (S 0), ← inter_assoc]
    simp [alR, nR]
  · rw [se (S 0 ∩ S 1 ∩ S 2) _ (by ext p; simp [atomSet, atomSetF]; tauto)]
    simp [alR, nR]

theorem iUnion_three (S : Fin 3 → Set Pt) : ⋃ j, S j = S 0 ∪ S 1 ∪ S 2 := by
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    exacts [Or.inl (Or.inl hj), Or.inl (Or.inr hj), Or.inr hj]
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- **The area `U(ε)`** of `B(o, 1)` with the three sets outside it, by inclusion and
exclusion. -/
theorem ueps_eq (S : Fin 3 → Set Pt) (hm : ∀ j, MeasurableSet (S j))
    (hf : ∀ j, volume (S j) ≠ ⊤) (hB : ∀ j, S j ⊆ (cdisk (0, 0) 1)ᶜ) :
    area (cdisk (0, 0) 1 ∪ ⋃ j, S j) = Real.pi + area (S 0 ∪ S 1 ∪ S 2) ∧
    area (cdisk (0, 0) 1 ∪ ⋃ j, S j) = Real.pi + nR S 0 + nR S 1 + nR S 2 - nR S 3 - nR S 4 -
      nR S 5 + nR S 6 := by
  have hT : MeasurableSet (S 0 ∪ S 1 ∪ S 2) := ((hm 0).union (hm 1)).union (hm 2)
  have hTf : volume (S 0 ∪ S 1 ∪ S 2) ≠ ⊤ :=
    measure_union_ne_top (measure_union_ne_top (hf 0) (hf 1)) (hf 2)
  have h0 : cdisk (0, 0) 1 ∩ (S 0 ∪ S 1 ∪ S 2) = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_union, mem_empty_iff_false, iff_false, not_and]
    intro hp h
    rcases h with (h | h) | h
    exacts [hB 0 h hp, hB 1 h hp, hB 2 h hp]
  have e1 : area (cdisk (0, 0) 1 ∪ ⋃ j, S j) = Real.pi + area (S 0 ∪ S 1 ∪ S 2) := by
    rw [iUnion_three, WP_N8.area_union2 hT (WP_N3a.volume_cdisk_ne_top _ _) hTf, h0,
      WP_N3a.area_cdisk_eq _ zero_le_one]
    simp [area]
  refine ⟨e1, ?_⟩
  rw [e1, WP_N8.area_union3 (hm 1) (hm 2) (hf 0) (hf 1) (hf 2)]
  simp only [nR, Matrix.cons_val]
  ring

end Venn

/-! ## The sets of a cell -/

section CellSets

variable {α : Type} [DirArith α] [DirArithModel α]

theorem set_meas (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) (j : Fin 3) :
    MeasurableSet ((toMD a1x a1y a2x a2y R).set (eF e) j) := by
  unfold MDisks.set
  split_ifs <;> exact (WP_N3a.measurableSet_cdisk _ _).diff (WP_N3a.measurableSet_cdisk _ _)

theorem set_fin (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) (j : Fin 3) :
    volume ((toMD a1x a1y a2x a2y R).set (eF e) j) ≠ ⊤ := by
  unfold MDisks.set
  split_ifs <;> exact measure_ne_top_of_subset sdiff_subset (WP_N3a.volume_cdisk_ne_top _ _)

theorem set_out (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) (j : Fin 3) :
    (toMD a1x a1y a2x a2y R).set (eF e) j ⊆ (cdisk (0, 0) 1)ᶜ := by
  unfold MDisks.set
  exact fun p hp => hp.2

/-- The term of the sign pattern `e` in `Mbar.cellVal`, as written there. -/
def termM (a1x a1y a2x a2y : α) (R : Rad α) (dlo : Ival α) (dhi : Option (Ival α)) (e : ℕ) :
    α × Bool :=
  let L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α)
  let U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)
  let T := interTables L U R.pres
  let lim := fun j => if (e >>> j) % 2 == 1 then R.ku j else R.kl j
  let lower := (e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0
  if decide (lim 0 < 0) || decide (lim 1 < 0) || decide (lim 2 < 0) then
    ((DirArith.zeroDn : α), true)
  else
    let n1 := nIv T e [0]
    let n2 := nIv T e [1]
    let n3 := nIv T e [2]
    let n12 := nIv T e [0, 1]
    let n13 := nIv T e [0, 2]
    let n23 := nIv T e [1, 2]
    let n123 := nIv T e [0, 1, 2]
    let al : List (Ival α) := [((n1.sub n12).sub n13).add n123, ((n2.sub n12).sub n23).add n123,
      ((n3.sub n13).sub n23).add n123, n12.sub n123, n13.sub n123, n23.sub n123, n123]
    let Uv := ((((((Lens.piIv.add n1).add n2).add n3).sub n12).sub n13).sub n23).add n123
    let bnd := fun (I : Ival α) => if lower then Elem.maxLo (I.lo, I.ok) Elem.zLo
      else (I.hi, I.ok)
    let atoms := List.zip atomMasks (al.map bnd)
    let Gs := if lower then
        Gamma.ipBinSeqOptLo 7 6 (Uv.hi, Uv.ok) (dlo.hi, dlo.ok) (dhi.map fun D => (D.lo, D.ok))
      else Gamma.ipBinSeqOptHi 7 6 (Uv.lo, Uv.ok) (dlo.lo, dlo.ok) (dhi.map fun D => (D.hi, D.ok))
    phiRec lower Gs atoms (lim 0) (lim 1) (lim 2) 0
      (if lower then Elem.cDn 1 0 else Elem.cUp 1 0)

omit [DirArithModel α] in
/-- `Mbar.cellVal` as the difference of the sums of the terms of the even and the odd sign
patterns. -/
theorem cellVal_eq (a1x a1y a2x a2y : α) (R : Rad α) (dlo : Ival α) (dhi : Option (Ival α)) :
    cellVal a1x a1y a2x a2y R dlo dhi = Elem.subLo
      (Elem.addLo (Elem.addLo (Elem.addLo (Elem.addLo Elem.zLo
        (termM a1x a1y a2x a2y R dlo dhi 0)) (termM a1x a1y a2x a2y R dlo dhi 3))
        (termM a1x a1y a2x a2y R dlo dhi 5)) (termM a1x a1y a2x a2y R dlo dhi 6))
      (Elem.addHi (Elem.addHi (Elem.addHi (Elem.addHi Elem.zHi
        (termM a1x a1y a2x a2y R dlo dhi 1)) (termM a1x a1y a2x a2y R dlo dhi 2))
        (termM a1x a1y a2x a2y R dlo dhi 4)) (termM a1x a1y a2x a2y R dlo dhi 7)) := rfl

theorem ofFn7 {β : Type} (f : Fin 7 → β) : List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6] :=
  rfl

/-- The atoms of the lower case of `Mbar.cellVal` bound the Venn atoms from below. -/
theorem atoms_lo (S : Fin 3 → Set Pt) (hm : ∀ j, MeasurableSet (S j))
    (hf : ∀ j, volume (S j) ≠ ⊤) {n1 n2 n3 n12 n13 n23 n123 : Ival α}
    (E1 : Encl n1 (nR S 0)) (E2 : Encl n2 (nR S 1)) (E3 : Encl n3 (nR S 2))
    (E12 : Encl n12 (nR S 3)) (E13 : Encl n13 (nR S 4)) (E23 : Encl n23 (nR S 5))
    (E123 : Encl n123 (nR S 6)) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ Elem.Lo p.2 q.2 ∧ 0 ≤ q.2)
      (List.zip atomMasks (List.map (fun I : Ival α => Elem.maxLo (I.lo, I.ok) Elem.zLo)
        [((n1.sub n12).sub n13).add n123, ((n2.sub n12).sub n23).add n123,
          ((n3.sub n13).sub n23).add n123, n12.sub n123, n13.sub n123, n23.sub n123, n123]))
      (List.ofFn fun i => (amask i, area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1})) := by
  have hb : ∀ (I : Ival α) (i : Fin 7), Encl I (alR S i) →
      Elem.Lo (Elem.maxLo (I.lo, I.ok) Elem.zLo) (area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1}) ∧
        0 ≤ area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1} := by
    intro I i h
    rw [alpha_atom S hm hf i]
    have h0 : 0 ≤ alR S i := by
      rw [← alpha_atom S hm hf i]
      exact ENNReal.toReal_nonneg
    exact ⟨Elem.lo_max (Elem.lo_hi_of_encl h).1 (Elem.lo_zLo h0), h0⟩
  rw [ofFn7, atomMasks_eq, ofFn7]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨⟨trivial, hb _ 0 ?_⟩, ⟨trivial, hb _ 1 ?_⟩, ⟨trivial, hb _ 2 ?_⟩, ⟨trivial, hb _ 3 ?_⟩,
    ⟨trivial, hb _ 4 ?_⟩, ⟨trivial, hb _ 5 ?_⟩, ⟨trivial, hb _ 6 ?_⟩⟩
  · exact ((E1.sub E12).sub E13).add E123
  · exact ((E2.sub E12).sub E23).add E123
  · exact ((E3.sub E13).sub E23).add E123
  · exact E12.sub E123
  · exact E13.sub E123
  · exact E23.sub E123
  · exact E123

/-- The atoms of the upper case of `Mbar.cellVal` bound the Venn atoms from above. -/
theorem atoms_hi (S : Fin 3 → Set Pt) (hm : ∀ j, MeasurableSet (S j))
    (hf : ∀ j, volume (S j) ≠ ⊤) {n1 n2 n3 n12 n13 n23 n123 : Ival α}
    (E1 : Encl n1 (nR S 0)) (E2 : Encl n2 (nR S 1)) (E3 : Encl n3 (nR S 2))
    (E12 : Encl n12 (nR S 3)) (E13 : Encl n13 (nR S 4)) (E23 : Encl n23 (nR S 5))
    (E123 : Encl n123 (nR S 6)) :
    List.Forall₂ (fun p q => p.1 = q.1 ∧ Elem.Hi p.2 q.2 ∧ 0 ≤ q.2)
      (List.zip atomMasks (List.map (fun I : Ival α => (I.hi, I.ok))
        [((n1.sub n12).sub n13).add n123, ((n2.sub n12).sub n23).add n123,
          ((n3.sub n13).sub n23).add n123, n12.sub n123, n13.sub n123, n23.sub n123, n123]))
      (List.ofFn fun i => (amask i, area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1})) := by
  have hb : ∀ (I : Ival α) (i : Fin 7), Encl I (alR S i) →
      Elem.Hi (I.hi, I.ok) (area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1}) ∧
        0 ≤ area {p | ∀ j, p ∈ S j ↔ j ∈ (atomSet i).1} := by
    intro I i h
    refine ⟨?_, ENNReal.toReal_nonneg⟩
    rw [alpha_atom S hm hf i]
    exact (Elem.lo_hi_of_encl h).2
  rw [ofFn7, atomMasks_eq, ofFn7]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨⟨trivial, hb _ 0 ?_⟩, ⟨trivial, hb _ 1 ?_⟩, ⟨trivial, hb _ 2 ?_⟩, ⟨trivial, hb _ 3 ?_⟩,
    ⟨trivial, hb _ 4 ?_⟩, ⟨trivial, hb _ 5 ?_⟩, ⟨trivial, hb _ 6 ?_⟩⟩
  · exact ((E1.sub E12).sub E13).add E123
  · exact ((E2.sub E12).sub E23).add E123
  · exact ((E3.sub E13).sub E23).add E123
  · exact E12.sub E123
  · exact E13.sub E123
  · exact E23.sub E123
  · exact E123

theorem nset_one (X : ℕ → Set Pt) (a : ℕ) :
    {z | ∀ j ∈ [a], z ∈ X j} \ cdisk (0, 0) 1 = X a \ cdisk (0, 0) 1 := by
  ext z
  simp

theorem nset_two (X : ℕ → Set Pt) (a b : ℕ) :
    {z | ∀ j ∈ [a, b], z ∈ X j} \ cdisk (0, 0) 1 =
      (X a \ cdisk (0, 0) 1) ∩ (X b \ cdisk (0, 0) 1) := by
  ext z
  simp only [mem_sdiff, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, mem_inter_iff]
  tauto

theorem nset_three (X : ℕ → Set Pt) (a b c : ℕ) :
    {z | ∀ j ∈ [a, b, c], z ∈ X j} \ cdisk (0, 0) 1 =
      (X a \ cdisk (0, 0) 1) ∩ (X b \ cdisk (0, 0) 1) ∩ (X c \ cdisk (0, 0) 1) := by
  ext z
  simp only [mem_sdiff, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, mem_inter_iff]
  tauto

/-- The sets `A^ε_j` of the disks `toMD` for the sign pattern of `e`. -/
def cellS (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) : Fin 3 → Set Pt :=
  fun j => (toMD a1x a1y a2x a2y R).set (eF e) j

/-- The seven enclosures `N(J)` of a cell. -/
theorem cell_encl (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ)
    (hL : ∀ j < 3, R.pres j = true → 0 ≤ val (R.rlo j)) (hU : ∀ j < 3, 0 ≤ val (R.rup j))
    (h0 : val (DirArith.zeroDn : α) = 0) (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) :
    let T := interTables (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α))
      (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)) R.pres
    let S := cellS a1x a1y a2x a2y R e
    Encl (nIv T e [0]) (nR S 0) ∧ Encl (nIv T e [1]) (nR S 1) ∧ Encl (nIv T e [2]) (nR S 2) ∧
    Encl (nIv T e [0, 1]) (nR S 3) ∧ Encl (nIv T e [0, 2]) (nR S 4) ∧
    Encl (nIv T e [1, 2]) (nR S 5) ∧ Encl (nIv T e [0, 1, 2]) (nR S 6) := by
  intro T S
  have hS : ∀ j : Fin 3, S j = Xe (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α))
      (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)) R.pres e j \
        cdisk (0, 0) 1 := fun j => set_toMD a1x a1y a2x a2y R e j
  have k := fun (J : List ℕ) (hJ : J ∈ [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]) =>
    nIv_sound (L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α))
      (U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)) (pres := R.pres) hJ e
      hL hU h0 h1
  refine ⟨(k [0] (by simp)).congr ?_, (k [1] (by simp)).congr ?_, (k [2] (by simp)).congr ?_,
    (k [0, 1] (by simp)).congr ?_, (k [0, 2] (by simp)).congr ?_, (k [1, 2] (by simp)).congr ?_,
    (k [0, 1, 2] (by simp)).congr ?_⟩
  · rw [nset_one]; exact congrArg area (hS 0).symm
  · rw [nset_one]; exact congrArg area (hS 1).symm
  · rw [nset_one]; exact congrArg area (hS 2).symm
  · rw [nset_two]; exact congrArg area (by rw [hS 0, hS 1]; rfl)
  · rw [nset_two]; exact congrArg area (by rw [hS 0, hS 2]; rfl)
  · rw [nset_two]; exact congrArg area (by rw [hS 1, hS 2]; rfl)
  · rw [nset_three]; exact congrArg area (by rw [hS 0, hS 1, hS 2]; rfl)

theorem cellS_facts (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) :
    (∀ j, MeasurableSet (cellS a1x a1y a2x a2y R e j)) ∧
    (∀ j, volume (cellS a1x a1y a2x a2y R e j) ≠ ⊤) ∧
    (∀ j, cellS a1x a1y a2x a2y R e j ⊆ (cdisk (0, 0) 1)ᶜ) :=
  ⟨set_meas a1x a1y a2x a2y R e, set_fin a1x a1y a2x a2y R e, set_out a1x a1y a2x a2y R e⟩

theorem lim_toMD (a1x a1y a2x a2y : α) (R : Rad α) (e : ℕ) (hk : ∀ j < 3, 0 ≤ R.kl j)
    (j : Fin 3) : (toMD a1x a1y a2x a2y R).lim (eF e) j =
      if (e >>> j.val) % 2 == 1 then R.ku j.val else R.kl j.val := by
  simp only [MDisks.lim, toMD, eF]
  by_cases h : ((e >>> j.val) % 2 == 1) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Int.toNat_of_nonneg (hk j j.isLt)

/-- A sign pattern with a negative count limit has the inner sum `0`. -/
theorem inner_zero_of_neg (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) (ε : Fin 3 → Bool)
    (h : ∃ j, D.lim ε j < 0) : WP_N8.inner D Dlo Dhi ε = 0 := by
  classical
  unfold WP_N8.inner
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain ⟨j, hj⟩ := h
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun hc => ?_)]
  have := hc j
  have h0 : (0 : ℤ) ≤ ((∑ I ∈ Finset.univ.filter
      (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ) : ℕ) : ℤ) :=
    Nat.cast_nonneg _
  omega

/-- The hypotheses on the radii and limits of a cell that the value uses. -/
structure RadOK (R : Rad α) : Prop where
  lo : ∀ j < 3, R.pres j = true → 0 ≤ val (R.rlo j)
  up : ∀ j < 3, 0 ≤ val (R.rup j)
  kl : ∀ j < 3, 0 ≤ R.kl j

theorem lo_dite {c : Prop} [Decidable c] {a b : α × Bool} {Y : ℝ} (ha : c → Elem.Lo a Y)
    (hb : ¬c → Elem.Lo b Y) : Elem.Lo (if c then a else b) Y := by
  split_ifs with h
  exacts [ha h, hb h]

theorem hi_dite {c : Prop} [Decidable c] {a b : α × Bool} {Y : ℝ} (ha : c → Elem.Hi a Y)
    (hb : ¬c → Elem.Hi b Y) : Elem.Hi (if c then a else b) Y := by
  split_ifs with h
  exacts [ha h, hb h]

/-- The lower bounds of the bins `I_{7+2n}(U, D_b) - I_{7+2n}(U, D_{b-1})`. -/
theorem gs_lo {u dlo : Ival α} {dhi : Option (Ival α)} {U Dlo : ℝ} {Dhi : Option ℝ}
    (hu : Encl u U) (hU : 0 < U) (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi)
    (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) (n : ℕ) :
    Elem.Lo ((Gamma.ipBinSeqOptLo 7 6 (u.hi, u.ok) (dlo.hi, dlo.ok)
      (dhi.map fun D => (D.lo, D.ok))).getD n (DirArith.zeroDn, false))
      (IpBin (2 * n + 7) U Dlo Dhi) := by
  have hhi : Option.Rel Elem.Lo (dhi.map fun D => (D.lo, D.ok)) Dhi := by
    cases hdhi with
    | none => exact Option.Rel.none
    | some h => exact Option.Rel.some (Elem.lo_hi_of_encl h).1
  rw [List.getD_eq_getElem?_getD]
  cases hb : (Gamma.ipBinSeqOptLo 7 6 (u.hi, u.ok) (dlo.hi, dlo.ok)
      (dhi.map fun D => (D.lo, D.ok)))[n]? with
  | none => exact fun h => absurd h (by simp)
  | some b =>
    have := Gamma.ipBinSeqOptLo_sound (p := 7) (by norm_num) 6 (Elem.lo_hi_of_encl hu).2
      (Elem.lo_hi_of_encl hdlo).2 hhi hU hD hDD n b hb
    rwa [Option.getD_some, show 2 * n + 7 = 7 + 2 * n by ring]

/-- The upper bounds of the bins. -/
theorem gs_hi {u dlo : Ival α} {dhi : Option (Ival α)} {U Dlo : ℝ} {Dhi : Option ℝ}
    (hu : Encl u U) (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi)
    (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) (n : ℕ) :
    Elem.Hi ((Gamma.ipBinSeqOptHi 7 6 (u.lo, u.ok) (dlo.lo, dlo.ok)
      (dhi.map fun D => (D.hi, D.ok))).getD n (DirArith.zeroDn, false))
      (IpBin (2 * n + 7) U Dlo Dhi) := by
  have hhi : Option.Rel Elem.Hi (dhi.map fun D => (D.hi, D.ok)) Dhi := by
    cases hdhi with
    | none => exact Option.Rel.none
    | some h => exact Option.Rel.some (Elem.lo_hi_of_encl h).2
  rw [List.getD_eq_getElem?_getD]
  cases hb : (Gamma.ipBinSeqOptHi 7 6 (u.lo, u.ok) (dlo.lo, dlo.ok)
      (dhi.map fun D => (D.hi, D.ok)))[n]? with
  | none => exact fun h => absurd h (by simp)
  | some b =>
    have := Gamma.ipBinSeqOptHi_sound (p := 7) (by norm_num) 6 (Elem.lo_hi_of_encl hu).1
      (Elem.lo_hi_of_encl hdlo).1 hhi hD hDD n b hb
    rwa [Option.getD_some, show 2 * n + 7 = 7 + 2 * n by ring]

/-- **Lower bound of the term of an even sign pattern** of `Mbar.cellVal`. -/
theorem termM_lo {a1x a1y a2x a2y : α} {R : Rad α} {dlo : Ival α} {dhi : Option (Ival α)}
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hR : RadOK R) {Dlo : ℝ} {Dhi : Option ℝ}
    (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi) (hD : 0 ≤ Dlo)
    (hDD : ∀ D ∈ Dhi, Dlo ≤ D) {e : ℕ}
    (he : ((e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0) = true) :
    Elem.Lo (termM a1x a1y a2x a2y R dlo dhi e)
      (WP_N8.inner (toMD a1x a1y a2x a2y R) Dlo Dhi (eF e)) := by
  obtain ⟨E1, E2, E3, E12, E13, E23, E123⟩ :=
    cell_encl a1x a1y a2x a2y R e hR.lo hR.up hz.2 h1
  obtain ⟨hm, hf, hout⟩ := cellS_facts a1x a1y a2x a2y R e
  have hlim := lim_toMD a1x a1y a2x a2y R e hR.kl
  have hU := ueps_eq _ hm hf hout
  have hUpos : 0 < area (cdisk (0, 0) 1 ∪ ⋃ j, cellS a1x a1y a2x a2y R e j) := by
    rw [hU.1]
    exact add_pos_of_pos_of_nonneg Real.pi_pos ENNReal.toReal_nonneg
  have EU := ((((((Lens.piIv_sound.add E1).add E2).add E3).sub E12).sub E13).sub E23).add E123
  rw [← hU.2] at EU
  unfold termM
  dsimp only
  simp only [he, ↓reduceIte]
  refine lo_dite (fun h => ?_) (fun h => ?_)
  · rw [inner_zero_of_neg]
    · exact lo_zero hz
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact ⟨0, by rw [hlim 0]; exact h⟩
      · exact ⟨1, by rw [hlim 1]; exact h⟩
      · exact ⟨2, by rw [hlim 2]; exact h⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    obtain ⟨⟨g0, g1⟩, g2⟩ := h
    refine (phiRec_lo hz (gs_lo EU hUpos hdlo hdhi hD hDD)
      (fun n => Gamma.IpBin_nonneg _ hUpos hD hDD) _ _ (atoms_lo _ hm hf E1 E2 E3 E12 E13 E23 E123)
      _ _ _ 0 _ 1 ((Elem.lo_cDn 1 0).mono (by norm_num)) zero_le_one).mono (le_of_eq ?_)
    rw [phiR_eq _ 7 amask _ _ _ _ 0 1 g0 g1 g2]
    have := sumF_inner (toMD a1x a1y a2x a2y R) Dlo Dhi (eF e)
    rw [hlim 0, hlim 1, hlim 2] at this
    exact this

/-- **Upper bound of the term of an odd sign pattern** of `Mbar.cellVal`. -/
theorem termM_hi {a1x a1y a2x a2y : α} {R : Rad α} {dlo : Ival α} {dhi : Option (Ival α)}
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hR : RadOK R) {Dlo : ℝ} {Dhi : Option ℝ}
    (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi) (hD : 0 ≤ Dlo)
    (hDD : ∀ D ∈ Dhi, Dlo ≤ D) {e : ℕ}
    (he : ((e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0) = false) :
    Elem.Hi (termM a1x a1y a2x a2y R dlo dhi e)
      (WP_N8.inner (toMD a1x a1y a2x a2y R) Dlo Dhi (eF e)) := by
  obtain ⟨E1, E2, E3, E12, E13, E23, E123⟩ :=
    cell_encl a1x a1y a2x a2y R e hR.lo hR.up hz.2 h1
  obtain ⟨hm, hf, hout⟩ := cellS_facts a1x a1y a2x a2y R e
  have hlim := lim_toMD a1x a1y a2x a2y R e hR.kl
  have hU := ueps_eq _ hm hf hout
  have hUpos : 0 < area (cdisk (0, 0) 1 ∪ ⋃ j, cellS a1x a1y a2x a2y R e j) := by
    rw [hU.1]
    exact add_pos_of_pos_of_nonneg Real.pi_pos ENNReal.toReal_nonneg
  have EU := ((((((Lens.piIv_sound.add E1).add E2).add E3).sub E12).sub E13).sub E23).add E123
  rw [← hU.2] at EU
  unfold termM
  dsimp only
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  refine hi_dite (fun h => ?_) (fun h => ?_)
  · rw [inner_zero_of_neg]
    · exact hi_zero hz
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact ⟨0, by rw [hlim 0]; exact h⟩
      · exact ⟨1, by rw [hlim 1]; exact h⟩
      · exact ⟨2, by rw [hlim 2]; exact h⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    obtain ⟨⟨g0, g1⟩, g2⟩ := h
    refine (phiRec_hi hz (gs_hi EU hdlo hdhi hD hDD)
      (fun n => Gamma.IpBin_nonneg _ hUpos hD hDD) _ _ (atoms_hi _ hm hf E1 E2 E3 E12 E13 E23 E123)
      _ _ _ 0 _ 1 ((Elem.hi_cUp 1 0).mono (by norm_num)) zero_le_one).mono (le_of_eq ?_)
    rw [phiR_eq _ 7 amask _ _ _ _ 0 1 g0 g1 g2]
    have := sumF_inner (toMD a1x a1y a2x a2y R) Dlo Dhi (eF e)
    rw [hlim 0, hlim 1, hlim 2] at this
    exact this.symm

/-- The signed sum over the sign patterns `ε : Fin 3 → Bool` as the sum over `e < 8`. -/
theorem sum_signs (g : (Fin 3 → Bool) → ℝ) :
    ∑ ε : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => ε i = true).card * g ε =
      g (eF 0) - g (eF 1) - g (eF 2) + g (eF 3) - g (eF 4) + g (eF 5) + g (eF 6) - g (eF 7) := by
  have huniv : (Finset.univ : Finset (Fin 3 → Bool)) = (Finset.range 8).image eF := by decide
  have hinj : ∀ x ∈ Finset.range 8, ∀ y ∈ Finset.range 8, eF x = eF y → x = y := by decide
  rw [huniv, Finset.sum_image hinj]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have c0 : (Finset.univ.filter fun i => eF 0 i = true).card = 0 := by decide
  have c1 : (Finset.univ.filter fun i => eF 1 i = true).card = 1 := by decide
  have c2 : (Finset.univ.filter fun i => eF 2 i = true).card = 1 := by decide
  have c3 : (Finset.univ.filter fun i => eF 3 i = true).card = 2 := by decide
  have c4 : (Finset.univ.filter fun i => eF 4 i = true).card = 1 := by decide
  have c5 : (Finset.univ.filter fun i => eF 5 i = true).card = 2 := by decide
  have c6 : (Finset.univ.filter fun i => eF 6 i = true).card = 2 := by decide
  have c7 : (Finset.univ.filter fun i => eF 7 i = true).card = 3 := by decide
  rw [c0, c1, c2, c3, c4, c5, c6, c7]
  ring

/-- **Soundness of the value of a cell**: `Mbar.cellVal` is a lower bound of `Ψ` of the disks
`toMD` (Proposition 8.32, paper:2330-2333). -/
theorem cellVal_sound {a1x a1y a2x a2y : α} {R : Rad α} {dlo : Ival α} {dhi : Option (Ival α)}
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hR : RadOK R) {Dlo : ℝ} {Dhi : Option ℝ}
    (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi) (hD : 0 ≤ Dlo)
    (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    Elem.Lo (cellVal a1x a1y a2x a2y R dlo dhi) ((toMD a1x a1y a2x a2y R).Psi Dlo Dhi) := by
  rw [cellVal_eq]
  have L := fun (e : ℕ) he => termM_lo (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y)
    hz h1 hR hdlo hdhi hD hDD (e := e) he
  have H := fun (e : ℕ) he => termM_hi (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y)
    hz h1 hR hdlo hdhi hD hDD (e := e) he
  refine (Elem.lo_sub (Elem.lo_add (Elem.lo_add (Elem.lo_add (Elem.lo_add (Elem.lo_zLo le_rfl)
    (L 0 rfl)) (L 3 rfl)) (L 5 rfl)) (L 6 rfl)) (Elem.hi_add (Elem.hi_add (Elem.hi_add
    (Elem.hi_add (Elem.hi_zHi le_rfl) (H 1 rfl)) (H 2 rfl)) (H 4 rfl)) (H 7 rfl))).mono ?_
  rw [WP_N8.Psi_eq_inner, sum_signs]
  refine le_of_eq_of_le ?_ (le_max_right _ _)
  ring

end CellSets

end

end WP_N8b

end TSPConstant
