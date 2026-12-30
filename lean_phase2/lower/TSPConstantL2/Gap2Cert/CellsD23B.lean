/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsD23J

/-!
# G12 (v): the `d₂₃` field of `baseJetsU`

* `bjU_fields`: in a certified `baseJetsU`, the `r₃, s, r₂` jets are the leaf jets of `CellsJet`,
  `φ` is a jet met with `[0, π_hi]` (so its lower end is at least `0`) and `d₂₃` is
  `(d23U r₃ s φ r₂).1` with flag `true`.
* **`Ctx.d23_sem`**: on a `u`-box of the unit cube with `r₂ ≥ 0`, the `d₂₃` jet of a certified
  `baseJetsU` has `USem` for `d₂₃(r₃(u), s(u), φ(u))`. With `Ctx.front_sem` this completes the
  semantics of all fields of `baseJetsU`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd d23F boxLo boxHi)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box Jet)
open TSPCheckL2.Gap2.Cells (CellP CK cellConsts isectV zeroPi St BC baseJetsU d23U)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The lower end of a value row met with `[0, π_hi]` is at least `0`. -/
theorem isectV_zeroPi_lo (hu : UnitOK α) (o : Jet α) (hok : (isectV o zeroPi).v.ok = true) :
    0 ≤ val (isectV o zeroPi).v.lo := by
  obtain ⟨-, vz, -⟩ := unitOK_spec hu
  show 0 ≤ val (if o.v.ok then o.v.meet zeroPi else zeroPi).lo
  change (if o.v.ok then o.v.meet zeroPi else zeroPi).ok = true at hok
  split_ifs at hok ⊢
  · unfold Ival.meet Ival.mkChk at hok ⊢
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, -, hm⟩ := maxChk_spec hok.1.1.1.2
    rw [hm]
    exact le_max_of_le_right (by show 0 ≤ val (zeroDn : α); rw [vz])
  · show 0 ≤ val (zeroDn : α); rw [vz]

/-- The fields of a `BaseU` used by `d₂₃`. -/
def D23Fields (K : CK α) (U : Box α) (B : TSPCheckL2.Gap2.Cells.BaseU α) (o : Jet α) : Prop :=
  B.b.r3 = r3J K U ∧ B.b.s = sJ K U ∧ B.b.r2 = r2J K U ∧ B.b.ph = isectV o zeroPi ∧
    (d23U (r3J K U) (sJ K U) B.b.ph (r2J K U)).2 = true ∧
    B.b.d23 = (d23U (r3J K U) (sJ K U) B.b.ph (r2J K U)).1

/-- The fields of a certified `baseJetsU` used by `d₂₃`. -/
theorem bjU_fields {L : LevelC α} {P : CellP α} {K : CK α} {U : Box α} {cen : Option (BC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α} (hok : (baseJetsU L P K U cen hw).2 = St.ok) :
    ∃ o, D23Fields K U (baseJetsU L P K U cen hw).1 o := by
  rw [baseJetsU_eq] at hok ⊢
  unfold bjU at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with e0 e1 e2 e3 e4 e5 e6 e7
  all_goals try (simp only at hok; first
    | exact absurd hok (by decide)
    | exact absurd hok (by simpa using e1)
    | exact absurd hok (by simpa using e2))
  exact ⟨_, rfl, rfl, rfl, rfl, by simpa using e6, rfl⟩

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- **The `d₂₃` field of `baseJetsU`.** -/
theorem d23_sem {U : Box α} (hU : UOK U) {cen : Option (BC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hcen : ∀ bc, cen = some bc → BCOK bc κ c t X (boxLo U) (boxHi U) hw)
    (hok : (baseJetsU L P (cellConsts L P) U cen hw).2 = St.ok)
    (hr2 : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 ≤ r2U κ c t X u) :
    USem (baseJetsU L P (cellConsts L P) U cen hw).1.b.d23
      (fun u => d23F (r3U X u, sU κ c t X u, phU κ c t X u)) (boxLo U) (boxHi U) := by
  have F := C.front_sem hU hcen hok
  obtain ⟨o, e3, es, e2, eph, hd, ed⟩ := bjU_fields hok
  have hph := F.ph
  rw [ed]
  have h3 : USem (r3J (cellConsts L P) U) (r3U X) (boxLo U) (boxHi U) := by rw [← e3]; exact F.r3
  have hs : USem (sJ (cellConsts L P) U) (sU κ c t X) (boxLo U) (boxHi U) := by
    rw [← es]; exact F.s
  have h2 : USem (r2J (cellConsts L P) U) (r2U κ c t X) (boxLo U) (boxHi U) := by
    rw [← e2]; exact F.r2
  refine d23U_sem C.hu h3 hs hph h2.1.1 (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => C.phU_range hU hu) (fun h => by rw [eph] at h ⊢; exact isectV_zeroPi_lo C.hu o h) hd
  · obtain ⟨-, -, -, m1, m2, -⟩ := hU.mem hu
    exact C.S_nonneg m1 m2.1
  · have := hr2 u hu
    unfold r2U at this
    linarith

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
