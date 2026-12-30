/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainStateSem

/-!
# G12 (iv): the count states of a cell

`countStates L B` lists the count states `(k₂, k₃)` that the membership enclosures
`singRanges L B 0 … 3` allow. On a cell with `GeomBox`, positive widths and `Good` at every point,
and for `1/2 ≤ κ ≤ 1`, the true counts `(k2c, k3c)` at every point of the cell are in the list
(`count_mem`):

* `memR0`, `memR1` (`memRanges` rows `0`, `1`: `r₂ - w₂` and `r₃ - w₃` increase in `r₃` and `s`
  for `1/2 ≤ κ ≤ 1`), `memR2`, `memR3` (`d₂₃ - w₂`, `d₂₃ - w₃`);
* `sing_tighten` (rows `0` to `3` of `singJets`, mean-value form about the centre box);
* `bitF_mem_bitsOf` (statuses), `countStatesOf_mem` (the loops and the removal of repetitions).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Base geomJets baseJets Box centreBox hwOf jSub jTighten
  singJets singRanges memRanges status bitsOf countStatesOf countStates w2Pt w3Pt w2Range w3Range
  d23sqRange posI)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## `memRanges` -/

theorem memR0 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ)
    (hκ1 : κ ≤ 1) {B : Box α} {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (memRanges L B 0) (r2F q - w2F κ c t q) := by
  have hκ : 0 < κ := by linarith
  obtain ⟨hik, -, hct, -⟩ := hL
  have k1 : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
  have k2 : 1 / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
  have g : ∀ a b : α, Encl (((Ival.point a).sub (Ival.point b)).sub (w2Pt L a b))
      ((val a - val b) - (((val a - val b) + (-c - t)) * (1 / κ) - val a)) := fun a b =>
    ((Encl.point a).sub (Encl.point b)).sub
      (((((Encl.point a).sub (Encl.point b)).add hct).mul hik).sub (Encl.point a))
  rw [mem_cbox_iff] at hq
  have a0 : val B.r3lo ≤ crd q 0 := (hq 0).1
  have a1 : crd q 0 ≤ val B.r3hi := (hq 0).2
  have b0 : val B.slo ≤ crd q 1 := (hq 1).1
  have b1 : crd q 1 ≤ val B.shi := (hq 1).2
  have e : r2F q - w2F κ c t q =
      (crd q 0 - crd q 1) - (((crd q 0 - crd q 1) + (-c - t)) * (1 / κ) - crd q 0) := by
    unfold r2F w2F; ring
  rw [e]
  show Encl (Ival.mkChk _ _ _) _
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, -, l, -⟩ := g B.r3lo B.slo hok.1
  obtain ⟨-, -, -, u⟩ := g B.r3hi B.shi hok.2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 a0),
      mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 b0)]
  · nlinarith [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 a1),
      mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 b1)]

theorem memR1 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ)
    (hκ1 : κ ≤ 1) {B : Box α} {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (memRanges L B 1) (crd q 0 - w3F κ c t q) := by
  have hκ : 0 < κ := by linarith
  obtain ⟨-, hk1, -, hw0⟩ := hL
  have k2 : 1 / κ ≤ 2 := by rw [div_le_iff₀ hκ]; linarith
  have g : ∀ a : α, Encl ((Ival.point a).sub (w3Pt L a))
      (val a - ((1 / κ - 1) * val a + (-c - t) / κ)) := fun a =>
    (Encl.point a).sub ((hk1.mul (Encl.point a)).add hw0)
  rw [mem_cbox_iff] at hq
  have a0 : val B.r3lo ≤ crd q 0 := (hq 0).1
  have a1 : crd q 0 ≤ val B.r3hi := (hq 0).2
  have e : crd q 0 - w3F κ c t q = crd q 0 - ((1 / κ - 1) * crd q 0 + (-c - t) / κ) := by
    unfold w3F; ring
  rw [e]
  show Encl (Ival.mkChk _ _ _) _
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨-, -, l, -⟩ := g B.r3lo hok.1
  obtain ⟨-, -, -, u⟩ := g B.r3hi hok.2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 a0)]
  · nlinarith [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 a1)]

theorem memR2 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {B : Box α} (hB : GeomBox B) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (memRanges L B 2) (d23F q - w2F κ c t q) := by
  have m2 : memRanges L B 2 = (d23sqRange B).sqrt.sub (w2Range L B) := rfl
  rw [m2]
  exact (d23sqRangeP_sound hB (sc2_lo _ _) (sc2_hi _ _) hq).sqrt.sub ((w2J_sem2 hL hκ hκ1 B).1 q hq)

theorem memR3 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {B : Box α} (hB : GeomBox B) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (memRanges L B 3) (d23F q - w3F κ c t q) := by
  have m3 : memRanges L B 3 = (d23sqRange B).sqrt.sub (w3Range L B) := rfl
  rw [m3]
  exact (d23sqRangeP_sound hB (sc2_lo _ _) (sc2_hi _ _) hq).sqrt.sub ((w3J_sem2 hL hκ hκ1 B).1 q hq)

/-! ## `singRanges` rows `0` to `3` -/

omit [DirArithModel α] in
theorem singRanges_lt4 (L : LevelC α) (B : Box α) (k : Fin 4) :
    singRanges L B ⟨k.val, by omega⟩ =
      if (jTighten ((singJets (baseJets L B)).1 ⟨k.val, by omega⟩)
            ((singJets (baseJets L (centreBox B))).1 ⟨k.val, by omega⟩).v (hwOf B)).v.ok &&
          (memRanges L B k).ok then
        (jTighten ((singJets (baseJets L B)).1 ⟨k.val, by omega⟩)
          ((singJets (baseJets L (centreBox B))).1 ⟨k.val, by omega⟩).v (hwOf B)).v.meet
          (memRanges L B k)
      else if (memRanges L B k).ok then memRanges L B k
      else (jTighten ((singJets (baseJets L B)).1 ⟨k.val, by omega⟩)
          ((singJets (baseJets L (centreBox B))).1 ⟨k.val, by omega⟩).v (hwOf B)).v := by
  fin_cases k <;> rfl

theorem sel_encl {F g : Ival α} {x : ℝ} (hF : Encl F x) (hg : Encl g x) :
    Encl (if F.ok && g.ok then F.meet g else if g.ok then g else F) x := by
  split_ifs
  · exact hF.meet hg
  · exact hg
  · exact hF

/-- Rows of `singJets` built from base jets: the mean-value form about the centre box. -/
theorem sing_tighten {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (hlt : ∀ i, boxLo B i < boxHi B i)
    {J : Base α → Jet α} {F : P3 → ℝ}
    (hJ : ∀ b : Base α, ∀ R : Box α, BaseS2 b κ c t (boxLo R) (boxHi R) →
      JSem2 (J b) F (boxLo R) (boxHi R)) :
    ∀ q ∈ cbox (boxLo B) (boxHi B),
      Encl (jTighten (J (baseJets L B)) (J (baseJets L (centreBox B))).v (hwOf B)).v (F q) := by
  intro q hq
  obtain ⟨okP, -, hsub⟩ := centreBox_ok hB.ok
  have hP := hB.sub okP hsub
  obtain ⟨m, hm, hcv, hd⟩ := centreOK_of hB.ok
    (fun x hx => (hJ _ _ (base_sem2 hL hκ hκ1 hP)).1 x hx) _ rfl
  exact (jTighten_sem ((hJ _ _ (base_sem2 hL hκ hκ1 hB)).sem1 hlt) hm hcv hd).1 q hq

/-! ## Statuses and the list of count states -/

theorem bitF_mem_bitsOf {I : Ival α} {x : ℝ} (h : Encl I x) : bitF x ∈ bitsOf (status I) := by
  unfold status
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨-, -, -, hx⟩ := h h1.1
    have := (isNonpos_sound h1.2).2
    have e : bitF x = 1 := by unfold bitF; rw [if_pos (by linarith)]
    rw [e]; decide
  · unfold posI at h2
    simp only [Bool.and_eq_true] at h2
    obtain ⟨-, -, hx, -⟩ := h h2.1
    have := (isPos_sound h2.2).2
    have e : bitF x = 0 := by unfold bitF; rw [if_neg (by linarith)]
    rw [e]; decide
  · have := bitF_le_one x
    have e : bitsOf (-1 : Int) = [0, 1] := rfl
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem foldl_dedup_mem {k : ℕ × ℕ} : ∀ (l acc : List (ℕ × ℕ)), (k ∈ acc ∨ k ∈ l) →
    k ∈ l.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) acc
  | [], acc, h => by simpa using h
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    apply foldl_dedup_mem l
    rcases h with h | h
    · left
      split_ifs <;> simp [h]
    · rcases List.mem_cons.1 h with rfl | h
      · left
        split_ifs with hc
        · simpa using hc
        · simp
      · right; exact h

theorem countStatesOf_mem {f : Fin 4 → Ival α} {b0 b1 b2 b3 : ℕ}
    (h0 : b0 ∈ bitsOf (status (f 0))) (h1 : b1 ∈ bitsOf (status (f 1)))
    (h2 : b2 ∈ bitsOf (status (f 2))) (h3 : b3 ∈ bitsOf (status (f 3))) (h01 : b0 ≤ b1)
    (h23 : b2 ≤ b3) : (b0 + b2, b1 + b3) ∈ countStatesOf f := by
  unfold countStatesOf
  dsimp only
  apply foldl_dedup_mem _ [] (Or.inr _)
  simp only [List.mem_flatMap]
  refine ⟨b0, h0, b1, h1, ?_⟩
  rw [if_neg (by omega)]
  simp only [List.mem_flatMap]
  refine ⟨b2, h2, b3, h3, ?_⟩
  rw [if_neg (by omega)]
  simp

/-- **The true counts are among the count states of the cell.** -/
theorem count_mem {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (hlt : ∀ i, boxLo B i < boxHi B i)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) {q : P3}
    (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) ∈ countStates L B := by
  have hκ : 0 < κ := by linarith
  have bs := fun (b : Base α) (R : Box α) (h : BaseS2 b κ c t (boxLo R) (boxHi R)) => h
  have e0 : Encl (singRanges L B ⟨(0 : Fin 4).val, by omega⟩) (r2F q - w2F κ c t q) := by
    rw [singRanges_lt4]
    exact sel_encl (sing_tighten hL hκ hκ1 hB hlt (J := fun b => jSub b.r2 b.w2)
      (fun b R h => jSub_sem2 (bs b R h).r2 h.w2) q hq) (memR0 hL hκh hκ1 hq)
  have e1 : Encl (singRanges L B ⟨(1 : Fin 4).val, by omega⟩) (crd q 0 - w3F κ c t q) := by
    rw [singRanges_lt4]
    exact sel_encl (sing_tighten hL hκ hκ1 hB hlt (J := fun b => jSub b.r3 b.w3)
      (fun b R h => jSub_sem2 h.r3 h.w3) q hq) (memR1 hL hκh hκ1 hq)
  have e2 : Encl (singRanges L B ⟨(2 : Fin 4).val, by omega⟩) (d23F q - w2F κ c t q) := by
    rw [singRanges_lt4]
    exact sel_encl (sing_tighten hL hκ hκ1 hB hlt (J := fun b => jSub b.d23 b.w2)
      (fun b R h => jSub_sem2 h.d23 h.w2) q hq) (memR2 hL hκ hκ1 hB hq)
  have e3 : Encl (singRanges L B ⟨(3 : Fin 4).val, by omega⟩) (d23F q - w3F κ c t q) := by
    rw [singRanges_lt4]
    exact sel_encl (sing_tighten hL hκ hκ1 hB hlt (J := fun b => jSub b.d23 b.w3)
      (fun b R h => jSub_sem2 h.d23 h.w3) q hq) (memR3 hL hκ hκ1 hB hq)
  have hs : 0 ≤ crd q 1 := hB.s0.trans ((mem_cbox_iff.1 hq) 1).1
  rw [k2c_eq (hG q hq), k3c_eq (hG q hq)]
  exact countStatesOf_mem (f := fun k : Fin 4 => singRanges L B ⟨k.val, by omega⟩)
    (bitF_mem_bitsOf e0) (bitF_mem_bitsOf e1) (bitF_mem_bitsOf e2) (bitF_mem_bitsOf e3)
    (bit_ord1 hκ hκ1 hs) (bit_ord2 hκ hs)

/-- The counts are at most `2`. -/
theorem k2c_le {κ c t : ℝ} {q : P3} (G : Good κ c t q) : k2c κ c t (cfg q).1 (cfg q).2 ≤ 2 := by
  rw [k2c_eq G]; have := bitF_le_one (r2F q - w2F κ c t q)
  have := bitF_le_one (d23F q - w2F κ c t q); omega

theorem k3c_le {κ c t : ℝ} {q : P3} (G : Good κ c t q) : k3c κ c t (cfg q).1 (cfg q).2 ≤ 2 := by
  rw [k3c_eq G]; have := bitF_le_one (crd q 0 - w3F κ c t q)
  have := bitF_le_one (d23F q - w3F κ c t q); omega

end MainCell

end

end Gap2

end TSPConstantL2
