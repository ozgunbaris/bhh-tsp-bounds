/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsBndU

/-!
# G12 (v): the last branch of `uboxBounds`

`Ctx.finalOK`: the statement `FinalOK` holds on every `u`-box `U` whose regions are `u`-boxes inside
`U` (`RegOK`). Region `k` with a centre run that is not `ok` gets the row `rowCore … []`, which is
`row0` of its pair `D` (`rowCore_nil`); the other regions are `rowCore_one_ok` (one count state)
or `rowCore_two_ok` (two count states) with the integrand bounds `bnd_semU`, the identification
`ident_oneU` / `ident_twoU`, the counts `boxStates_mem` and the pair `D` (`dU_ok`).
`Ctx.ubox_sound`: the rows of `uboxBounds` without the hypothesis `FinalOK`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox boxLo boxHi SubBox cbox_mono HiB LoB RowOK row0_ok
  rowCore rowCore_one_ok rowCore_two_ok getD5 obox_subset_cbox centreOK_of centreBox_ok jSub_sem
  jTighten_sem BaseS1U BaseValU BaseDHU TriAGHyp TriHessHyp centreIntB_one centreIntB_three
  boxJetsB_one boxJetsB_three mem_obox_iff d23F w2F w3F Good)
open TSPCheckL2.Gap2.MainCell (Box Base Jet MRow posI hwOf row0 clampLo clampV widths)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP St regionsC noD cellConsts uboxBounds boxStates zeroRowsU
  centreBase baseJetsU tighten4 centreIntegrandsB boxJetsB)

variable {α : Type} [DirArith α] [DirArithModel α]

omit [DirArithModel α] in
/-- A region row with no centre integrands is `row0` of its pair `D`. -/
theorem rowCore_nil (ns : Nat) (D : (α × Bool) × (α × Bool))
    (W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)) (FJ : List (Fin 9 → Jet α)) (pe : Bool) :
    rowCore ns D W [] FJ pe = row0 D := by
  unfold rowCore row0
  dsimp only
  have e1 : TSPConstantL2.Gap2.MainCell.bndOf W pe [] FJ = #[] := rfl
  by_cases h : ns = 1
  · rw [if_pos h, e1]
    simp [TSPConstantL2.Gap2.MainCell.lbOf, TSPConstantL2.Gap2.MainCell.ubOf, clampLo, clampV,
      Array.getD]
  · rw [if_neg h, e1]
    simp [TSPConstantL2.Gap2.MainCell.lbOf, TSPConstantL2.Gap2.MainCell.ubOf, clampLo, clampV,
      Array.getD]

omit [DirArithModel α] in
theorem fcU_ok (L : LevelC α) (P : CellP α) (K : TSPCheckL2.Gap2.Cells.CK α) (U : Box α)
    (nreg : Nat) (kk : List (ℕ × ℕ)) {k : Fin 5} (hk : k.val < nreg)
    (h : (xpU L P K U nreg k).2 = St.ok) :
    fcU L P K U nreg kk (centreIntegrandsB (xpU L P K U nreg 0).1.b kk).2.2 k =
      some (centreIntegrandsB (xpU L P K U nreg k).1.b kk).2.2 := by
  unfold fcU
  rw [getD5]
  split_ifs with h0 h1
  · have e : k = 0 := Fin.ext h0
    subst e
    rfl
  · rfl
  · simp [hk, h] at h1

omit [DirArithModel α] in
theorem fcU_none (L : LevelC α) (P : CellP α) (K : TSPCheckL2.Gap2.Cells.CK α) (U : Box α)
    (nreg : Nat) (kk : List (ℕ × ℕ)) (c0 : List (Fin 9 → Ival α)) {k : Fin 5} (hk0 : k.val ≠ 0)
    (h : ¬ (xpU L P K U nreg k).2 = St.ok) :
    fcU L P K U nreg kk c0 k = none := by
  unfold fcU
  rw [getD5, if_neg hk0, if_neg (by simp [h])]

theorem obox_mono {a b a' b' : Fin 3 → ℝ} (h : SubBox a b a' b') : obox a' b' ⊆ obox a b := by
  intro u hu
  rw [mem_obox_iff] at hu ⊢
  exact fun i => ⟨lt_of_le_of_lt (h i).1 (hu i).1, lt_of_lt_of_le (hu i).2 (h i).2⟩

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- A `row0` row of region `k`. -/
theorem row0_regOK (hz : isFin (zeroDn : α) = true) {U : Box α} {nreg : Nat} (hreg : RegOK U nreg)
    (D : (α × Bool) × (α × Bool)) {k : Fin 5} (hk : k.val < nreg)
    (hlo : LoB D.1 (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
      (boxHi (regionsC U k))).2.2.2)
    (hhi : HiB D.2 (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
      (boxHi (regionsC U k))).2.2.2) :
    RowOK (row0 D) (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
      (boxHi (regionsC U k))) :=
  have IR := (hreg k hk).1.inUnit
  row0_ok hz (C.colIU_G_nonneg IR) (C.colIU_D_nonneg IR) (C.colIU_E_le_R IR) (C.colIU_R_nonneg IR)
    hlo hhi

/-- **The last branch of `uboxBounds`.** -/
theorem finalOK (hz : isFin (zeroDn : α) = true) (hAG : TriAGHyp α) (hH : TriHessHyp α)
    {U : Box α} (hU : UOK U) {nreg : Nat} (hreg : RegOK U nreg) : FinalOK L P κ c t X U nreg := by
  intro st h0 hbx hw2 hw3 hp2 hp3 hr2 hbs hl
  have hκ : 0 < κ := by linarith [C.hk.lo]
  have zN : ∀ k : Fin 5, k.val < nreg → RowOK (row0 noD) (colIU κ c t (alignedMap κ c t X)
      (boxLo (regionsC U k)) (boxHi (regionsC U k))) := fun k hk =>
    C.row0_regOK hz hreg noD hk (fun h => by simp [noD] at h) (fun h => by simp [noD] at h)
  have main : ∀ k : Fin 5, k.val < nreg → ∀ (order : Nat) (pe : Bool),
      RowOK (rowO st.length (dU L P (cellConsts L P) U nreg k) (widths (regionsC U k))
        (fcU L P (cellConsts L P) U nreg (MainCell.kkOf st)
          (centreIntegrandsB (xpU L P (cellConsts L P) U nreg 0).1.b (MainCell.kkOf st)).2.2 k)
        ((boxJetsB (xU L P (cellConsts L P) U nreg) order
          (centreIntegrandsB (xpU L P (cellConsts L P) U nreg 0).1.b (MainCell.kkOf st)).1
          (centreIntegrandsB (xpU L P (cellConsts L P) U nreg 0).1.b (MainCell.kkOf st)).2.1
          (MainCell.kkOf st) (hwOf U)).2.map (·.f)) pe)
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))) := by
    intro k hk order pe
    obtain ⟨hR, hs⟩ := hreg k hk
    have hD := C.dU_ok hz hU hreg h0 hbx hk
    have hk0 : (0 : Fin 5).val < nreg := lt_of_le_of_lt (Nat.zero_le _) hk
    have e0 : xpU L P (cellConsts L P) U nreg 0 = centreBase L P (cellConsts L P) U :=
      xpU_eq L P (cellConsts L P) U hk0
    rw [rowO_eq]
    by_cases hck : (xpU L P (cellConsts L P) U nreg k).2 = St.ok
    swap
    · have hk0' : k.val ≠ 0 := by
        intro e
        have : k = 0 := Fin.ext e
        subst this
        exact hck h0
      rw [fcU_none L P (cellConsts L P) U nreg _ _ hk0' hck]
      show RowOK (rowCore _ _ _ [] _ _) _
      rw [rowCore_nil]
      exact C.row0_regOK hz hreg _ hk hD.1 hD.2
    rw [fcU_ok L P (cellConsts L P) U nreg _ hk hck, Option.getD_some]
    -- the semantics of the base jets
    have hc0 : (centreBase L P (cellConsts L P) U).2 = St.ok := by rw [← e0]; exact h0
    obtain ⟨Fc0, bc0⟩ := C.centre_run hU hc0
    have F := C.front_sem hU (cen := some (xpU L P (cellConsts L P) U nreg 0).1.bc) (hw := hwOf U)
      (fun bc h => by cases h; rw [e0]; exact bc0) hbx
    have r2pos : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 < r2U κ c t X u := by
      intro u hu
      have hp := hr2
      unfold posI at hp
      simp only [Bool.and_eq_true] at hp
      obtain ⟨-, -, hl, -⟩ := F.r2.1.1 u hu hp.1
      exact lt_of_lt_of_le (isPos_sound hp.2).2 hl
    have hbx' : (baseJetsU L P (cellConsts L P) U (some (centreBase L P (cellConsts L P) U).1.bc)
        (hwOf U)).2 = St.ok := by
      have e : bxU L P (cellConsts L P) U nreg = baseJetsU L P (cellConsts L P) U
          (some (centreBase L P (cellConsts L P) U).1.bc) (hwOf U) := by
        unfold bxU; rw [e0]
      rw [← e]; exact hbx
    have exU : xU L P (cellConsts L P) U nreg = tighten4 (baseJetsU L P (cellConsts L P) U
        (some (centreBase L P (cellConsts L P) U).1.bc) (hwOf U)).1.b
        (centreBase L P (cellConsts L P) U).1.b (hwOf U) := by
      unfold xU bxU; rw [e0]
    have B := C.base_semU hU hc0 hbx' fun u hu => (r2pos u hu).le
    rw [← exU, ← e0] at B
    obtain ⟨hb, hbd, hc⟩ := B
    have hbV : BaseValU (xU L P (cellConsts L P) U nreg) κ c t (alignedMap κ c t X).map
        (rhoU κ c t X) (boxLo U) (boxHi U) :=
      ⟨hb.r3.1, hb.r2.1, hb.w2.1, hb.w3.1, hb.p2x.1, hb.p2y.1, hb.d23.1, hb.rho.1⟩
    have hG := C.good_of hU hbV hw2 hw3 hp2 hp3 r2pos
    have hR0 : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 ≤ rhoU κ c t X u := fun u hu =>
      C.rhoU_nonneg (hU.inUnit.cbox_sub hu) (hG u hu)
    -- the centre run of region `k`
    have ek := xpU_eq L P (cellConsts L P) U hk
    have hkv := C.centre_valU hR (by rw [← ek]; exact hck) fun u hu =>
      (r2pos u (cbox_mono hs (cbox_mono (centreBox_ok hR.ok).2.2 hu))).le
    rw [← ek] at hkv
    -- the counts
    obtain ⟨m2, hm2, hcm2, hd2⟩ := centreOK_of hU.ok
      (F := fun u => d23F ((alignedMap κ c t X).map u) - w2F κ c t ((alignedMap κ c t X).map u))
      (fun q hq => (hc.d23 q hq).sub (hc.w2 q hq)) _ rfl
    obtain ⟨m3, hm3, hcm3, hd3⟩ := centreOK_of hU.ok
      (F := fun u => d23F ((alignedMap κ c t X).map u) - w3F κ c t ((alignedMap κ c t X).map u))
      (fun q hq => (hc.d23 q hq).sub (hc.w3 q hq)) _ rfl
    have T2 := jTighten_sem (jSub_sem hb.d23 hb.w2) hm2 hcm2 hd2
    have T3 := jTighten_sem (jSub_sem hb.d23 hb.w3) hm3 hcm3 hd3
    have cm : ∀ u ∈ obox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
        (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2,
          k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) ∈
          st := by
      intro u hu
      have huU : u ∈ cbox (boxLo U) (boxHi U) := cbox_mono hs (obox_subset_cbox _ _ hu)
      exact C.boxStates_mem hκ hbs (hR.inUnit.obox_sub hu) (hG u huU).r2 (hG u huU)
        (T2.1 u huU) (T3.1 u huU)
    have hrk : ∀ u ∈ cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)), 0 < r2U κ c t X u :=
      fun u hu => r2pos u (cbox_mono hs hu)
    have hGk : ∀ u ∈ cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
        Good κ c t ((alignedMap κ c t X).map u) := fun u hu => hG u (cbox_mono hs hu)
    have BS := fun (kq : ℕ × ℕ) (q : Fin 9) =>
      bnd_semU hAG hH hU hR hs hb hbd hc hkv hG hR0 order kq q pe
    have IR := hR.inUnit
    rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
    · simp at hl
    · -- one count state
      have I1 := C.ident_oneU IR hrk hGk (k := a) fun u hu => List.mem_singleton.1 (cm u hu)
      exact rowCore_one_ok hz (centreIntB_one _ a) (boxJetsB_one _ _ order (hwOf U) a)
        (X := fun j => ∫ u in cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
          MainCell.intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) a.1 a.2 j u)
        (fun q _ => (BS a q).1) (fun q _ => (BS a q).2.1) I1.1 I1.2.1 I1.2.2
        (C.colIU_G_nonneg IR) (C.colIU_D_nonneg IR) (C.colIU_E_le_R IR) (C.colIU_R_nonneg IR)
        hD.1 hD.2
    · -- two count states
      have hk2 : ∀ u ∈ obox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
          (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2,
            k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) =
            a ∨
          (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2,
            k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) =
            b := fun u hu => by simpa using cm u hu
      have I2 := C.ident_twoU IR hrk hGk hk2
      exact rowCore_two_ok hz (centreIntB_three _ _ a b) (boxJetsB_three _ _ order (hwOf U) _ a b)
        (X0 := fun j => ∫ u in cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
          MainCell.intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) (min a.1 b.1) (min a.2 b.2)
            j u)
        (X1 := fun j => ∫ u in cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
          MainCell.intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) a.1 a.2 j u)
        (X2 := fun j => ∫ u in cbox (boxLo (regionsC U k)) (boxHi (regionsC U k)),
          MainCell.intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) b.1 b.2 j u)
        (fun q _ => (BS (min a.1 b.1, min a.2 b.2) q).1) (fun q _ => (BS a q).2.1)
        (fun q _ => (BS b q).2.1) I2.1 I2.2.1
        (fun v h1 h2 => I2.2.2 v ((BS a _).2.2 h1) ((BS b _).2.2 h2))
        (C.colIU_G_nonneg IR) (C.colIU_D_nonneg IR) (C.colIU_E_le_R IR) (C.colIU_R_nonneg IR)
        hD.1 hD.2
    · simp at hl
  unfold finalU
  dsimp only
  split_ifs
  all_goals first
    | exact ⟨_, rfl, zN⟩
    | exact ⟨_, rfl, fun k hk => main k hk _ _⟩

/-- **The rows of `uboxBounds`** on a `u`-box whose regions are `u`-boxes inside it. -/
theorem ubox_sound (hz : isFin (zeroDn : α) = true) (hAG : TriAGHyp α) (hH : TriHessHyp α)
    {U : Box α} (hU : UOK U) {nreg : Nat} (hreg : RegOK U nreg) :
    ∃ f : Fin 5 → MRow α,
      (uboxBounds L P (cellConsts L P) U nreg).rows =
        ((List.finRange 5).filter (·.val < nreg)).map f ∧
      ∀ k : Fin 5, k.val < nreg → RowOK (f k)
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))) :=
  C.uboxBounds_sound_of hz hU hreg (C.finalOK hz hAG hH hU hreg)

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
