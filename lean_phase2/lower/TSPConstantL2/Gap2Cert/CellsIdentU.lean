/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsBaseU

/-!
# G12 (v): identification of the `u`-integrands with `colIU`

`MainCell.ident_one` and `ident_two` in `u`-space: where `r₂ > 0` and the counts of `x(u)` are
one state `a` (or one of `a`, `b`), the entries of `colIU` are the integrals of
`intFU … (rhoU) a.1 a.2 j` (`ρ_U · hF(x u)`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd Good int_obox_congr obox_subset_cbox
  setIntegral_obox_eq_cbox measurableSet_obox GmQ_eq DltQ_eq EvQ_eq k2c_le k3c_le hF hF_mem
  hF1_mono hF2_mono counts_eq rhoF rhoF_nonneg gaussF intFU hFU_eq)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP)

variable {α : Type} [DirArith α] [DirArithModel α]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem rho_mul {u : MainCell.P3} (hu : u ∈ obox (subLo 0) (subHi 0))
    (hr : 0 < r2U κ c t X u) (Q : ℝ) :
    (alignedMap κ c t X).jac u * (rho ((alignedMap κ c t X).map u).1
      ((alignedMap κ c t X).map u).2.1 ((alignedMap κ c t X).map u).2.2 * Q) =
      rhoU κ c t X u * Q := by
  obtain ⟨hv, hw', -⟩ := unit_obox hu
  have hs : 0 < sU κ c t X u := C.S_pos hv hw'.1
  obtain ⟨p1, p2⟩ := C.phi_between hu
  have f1 := (C.face_range C.hR.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)).1
  have f2 := (C.face_range C.hR.hi (Rf X u.1, Sf κ c t X u.1 u.2.1)).2
  have hsr : sU κ c t X u < r3U X u := by unfold r2U at hr; linarith
  rw [rhoU_eq]
  show _ = 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 * gaussF (r3U X u) *
      (alignedMap κ c t X).jac u * Q
  show (alignedMap κ c t X).jac u * ((if 0 < sU κ c t X u ∧ sU κ c t X u < r3U X u ∧
      0 < ((alignedMap κ c t X).map u).2.2 ∧ ((alignedMap κ c t X).map u).2.2 < Real.pi
    then 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
      Real.exp (-(Real.pi * r3U X u ^ 2)) else 0) * Q) = _
  rw [if_pos ⟨hs, hsr, by linarith, by linarith⟩]
  unfold gaussF
  ring

theorem jac_nonneg {u : MainCell.P3} (hu : u ∈ cbox (subLo 0) (subHi 0)) :
    0 ≤ (alignedMap κ c t X).jac u := by
  obtain ⟨m1, m2, -⟩ := unit_cbox hu
  have := C.h_pos'
  have := C.df_pos
  have := C.sw_unit m1
  have := sub_nonneg.2 (C.pw_nonneg m1 m2)
  show 0 ≤ (X.r3b - X.r3a) * swF κ c t X (Rf X u.1) * (((X.fhn / X.fhd : ℝ) - X.fln / X.fld) *
    (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)))
  positivity

/-- Pointwise facts on the open box. -/
theorem pt_facts {a b : Fin 3 → ℝ} (hab : InUnit a b)
    (hr : ∀ u ∈ cbox a b, 0 < r2U κ c t X u)
    (hG : ∀ u ∈ cbox a b, Good κ c t ((alignedMap κ c t X).map u)) {u : MainCell.P3}
    (hu : u ∈ obox a b) :
    Good κ c t ((alignedMap κ c t X).map u) ∧ (∀ Q, (alignedMap κ c t X).jac u *
      (rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
        ((alignedMap κ c t X).map u).2.2 * Q) = rhoU κ c t X u * Q) ∧
      0 ≤ rhoU κ c t X u := by
  have huc := obox_subset_cbox _ _ hu
  have G := hG u huc
  have h1 : crd ((alignedMap κ c t X).map u) 1 ≤ crd ((alignedMap κ c t X).map u) 0 := by
    have := hr u huc; unfold r2U at this; show sU κ c t X u ≤ r3U X u; linarith
  exact ⟨G, C.rho_mul (hab.obox_sub hu) (hr u huc),
    mul_nonneg (rhoF_nonneg G.r3 h1) (C.jac_nonneg (hab.cbox_sub huc))⟩

/-- **One count state** in `u`-space. -/
theorem ident_oneU {a b : Fin 3 → ℝ} (hab : InUnit a b)
    (hr : ∀ u ∈ cbox a b, 0 < r2U κ c t X u)
    (hG : ∀ u ∈ cbox a b, Good κ c t ((alignedMap κ c t X).map u)) {k : ℕ × ℕ}
    (hk : ∀ u ∈ obox a b, (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1
      (cfg ((alignedMap κ c t X).map u)).2,
      k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) = k) :
    (colIU κ c t (alignedMap κ c t X) a b).1 =
        ∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 1 u ∧
      (∀ i : Fin 4, (colIU κ c t (alignedMap κ c t X) a b).2.1 i =
        ∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2
          ⟨2 + i.val, by omega⟩ u) ∧
      (∀ v : Fin 3, (colIU κ c t (alignedMap κ c t X) a b).2.2.1 v =
        ∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2
          ⟨6 + v.val, by omega⟩ u) := by
  unfold colIU
  dsimp only
  refine ⟨int_obox_congr fun u hu => ?_, fun i => int_obox_congr fun u hu => ?_,
    fun v => int_obox_congr fun u hu => ?_⟩
  all_goals
    obtain ⟨G, er, -⟩ := C.pt_facts hab hr hG hu
    obtain ⟨e2, e3⟩ := counts_eq (hk u hu)
    rw [er]
    unfold intFU
    rw [hFU_eq]
  · rw [GmQ_eq G, e2, e3]
  · rw [DltQ_eq G (k2c_le G) (k3c_le G) i, e2, e3]
  · rw [EvQ_eq G (k2c_le G) (k3c_le G) v, e2, e3]

/-- **Two count states** in `u`-space. -/
theorem ident_twoU {a b : Fin 3 → ℝ} (hab : InUnit a b)
    (hr : ∀ u ∈ cbox a b, 0 < r2U κ c t X u)
    (hG : ∀ u ∈ cbox a b, Good κ c t ((alignedMap κ c t X).map u)) {k l : ℕ × ℕ}
    (hk : ∀ u ∈ obox a b, (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1
      (cfg ((alignedMap κ c t X).map u)).2,
      k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) = k ∨
      (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2,
      k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) = l) :
    (∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) (min k.1 l.1)
        (min k.2 l.2) 1 u) ≤ (colIU κ c t (alignedMap κ c t X) a b).1 ∧
      (∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) (min k.1 l.1)
        (min k.2 l.2) 2 u) ≤ (colIU κ c t (alignedMap κ c t X) a b).2.1 0 ∧
      ∀ v : Fin 3,
        IntegrableOn (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2
          ⟨6 + v.val, by omega⟩) (cbox a b) →
        IntegrableOn (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) l.1 l.2
          ⟨6 + v.val, by omega⟩) (cbox a b) →
        (colIU κ c t (alignedMap κ c t X) a b).2.2.1 v ≤
          (∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2
            ⟨6 + v.val, by omega⟩ u) +
          ∫ u in cbox a b, intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) l.1 l.2
            ⟨6 + v.val, by omega⟩ u := by
  unfold colIU
  dsimp only
  have pt := fun u (hu : u ∈ obox a b) => C.pt_facts hab hr hG hu
  have hc : ∀ u ∈ obox a b,
      (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 = k.1 ∧
        k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 =
          k.2) ∨
      (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 = l.1 ∧
        k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 =
          l.2) := fun u hu => (hk u hu).imp counts_eq counts_eq
  have mins : ∀ u ∈ obox a b, min k.1 l.1 ≤
      k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 ∧
      min k.2 l.2 ≤
        k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2 := by
    intro u hu
    rcases hc u hu with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · rw [e2, e3]; exact ⟨min_le_left _ _, min_le_left _ _⟩
    · rw [e2, e3]; exact ⟨min_le_right _ _, min_le_right _ _⟩
  have nn : ∀ j : Fin 9, 0 ≤ᵐ[volume.restrict (obox a b)]
      intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) (min k.1 l.1) (min k.2 l.2) j :=
    fun j => (ae_restrict_iff' (measurableSet_obox _ _)).2
      (Filter.Eventually.of_forall fun u hu => by
        unfold intFU; rw [hFU_eq]
        exact mul_nonneg (pt u hu).2.2 (hF_mem (pt u hu).1 _ _ j).1)
  have IU := fun {g : MainCell.P3 → ℝ} (hg : Integrable g) =>
    ((C.integrableOn_u hg).mono_set hab.cbox_sub).mono_set (obox_subset_cbox a b)
  refine ⟨?_, ?_, fun v ha hb => ?_⟩
  · rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
    refine integral_mono_of_nonneg (nn 1) (IU (integrable_rho_GmQ κ c t))
      ((ae_restrict_iff' (measurableSet_obox _ _)).2 (Filter.Eventually.of_forall fun u hu => ?_))
    obtain ⟨G, er, r0⟩ := pt u hu
    dsimp only
    rw [er, GmQ_eq G]
    unfold intFU; rw [hFU_eq]
    exact mul_le_mul_of_nonneg_left (hF1_mono G (mins u hu).1 (mins u hu).2) r0
  · rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
    refine integral_mono_of_nonneg (nn 2) (IU (integrable_rho_DltQ κ c t _ _))
      ((ae_restrict_iff' (measurableSet_obox _ _)).2 (Filter.Eventually.of_forall fun u hu => ?_))
    obtain ⟨G, er, r0⟩ := pt u hu
    dsimp only
    rw [er, DltQ_eq G (k2c_le G) (k3c_le G) 0]
    unfold intFU; rw [hFU_eq]
    exact mul_le_mul_of_nonneg_left (hF2_mono G (mins u hu).1 (mins u hu).2) r0
  · have ha' := ha.mono_set (obox_subset_cbox _ _)
    have hb' := hb.mono_set (obox_subset_cbox _ _)
    rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox,
      ← integral_add ha' hb']
    refine setIntegral_mono_on (IU (integrable_rho_EvQ κ c t _ _)) (ha'.add hb')
      (measurableSet_obox _ _) fun u hu => ?_
    obtain ⟨G, er, r0⟩ := pt u hu
    rw [er, EvQ_eq G (k2c_le G) (k3c_le G) v]
    unfold intFU
    rw [hFU_eq, hFU_eq]
    have pa := (hF_mem G k.1 k.2 ⟨6 + v.val, by omega⟩).1
    have pb := (hF_mem G l.1 l.2 ⟨6 + v.val, by omega⟩).1
    show rhoU κ c t X u * hF κ c t _ _ _ _ ≤
      rhoU κ c t X u * hF κ c t k.1 k.2 _ _ + rhoU κ c t X u * hF κ c t l.1 l.2 _ _
    rcases hc u hu with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · rw [e2, e3]; nlinarith [mul_nonneg r0 pb]
    · rw [e2, e3]; nlinarith [mul_nonneg r0 pa]

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
