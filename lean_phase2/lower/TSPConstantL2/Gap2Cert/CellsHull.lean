/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsD23B
import TSPCheckL2.Gap2.CellsBox
import TSPConstantL2.Gap2Cert.MainRowSem

/-!
# G12 (v): the hull boxes of the sub-cells (`subcellHulls`)

* `HalfOK` (flag `halfOK`, a `Bool` the band checker evaluates once, like `zeroOK`): the checker
  split point `splitC zeroDn oneUp` of `[0, 1]` (`CellsBox.regionsC`) is exactly `1/2`; then the
  regions of `unitBox` are the
  parameter boxes `[subLo k, subHi k]` (`region_lo_hi`).
* `hullOne`, `subcellHulls_eq`: `subcellHulls` with its per-region function named.
* `Ctx.hullOne_sound`: every image point of the closed parameter box of region `k` lies in the hull
  box (`r₃, s` from the value rows of the base jets; `φ` from the value row of `φ`, from the face
  values `φ_lo + F(u₃⁰)(φ_hi - φ_lo)` at the two `u₃` ends, since `φ` is increasing in `u₃`, and from
  `[0, π]`).
* **`alignedHull_sound`**, **`alignedHullHyp_holds`**: `AlignedHullHyp`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd boxLo boxHi BoxOK SubBox cbox_mono regions_ok
  centreBox_ok centreOK_of jTighten_sem JSem1 JVal obox_subset_cbox boxOK_mk mem_cbox_iff)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box Jet jSub jAdd jScale jTighten midIn regions centreBox hwOf)
open TSPCheckL2.Gap2.Cells (CellP CK cellConsts fAt unitBox regionsC splitC isZ isOne St BC BaseU baseJetsU centreBase
  subcellHulls hw0 isectV zeroPi emptyI checkStructure cellBoundsC uboxBounds)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The midpoint of `[0, 1]` -/

/-- The split point of the unit interval is exactly `1/2`: `splitC zeroDn oneUp` takes the branch
`ofDyadicDn 1 1` (`isZ zeroDn`, `isOne oneUp`) and `ofDyadicUp 1 1 ≤ ofDyadicDn 1 1` (both are `0.5`
for `Float`). -/
def HalfOK (α : Type) [DirArith α] : Prop :=
  isZ (zeroDn : α) = true ∧ isOne (oneUp : α) = true ∧
    leFin (ofDyadicUp 1 1 : α) (ofDyadicDn 1 1 : α) = true

/-- The flag of `HalfOK` (evaluated once by the band checker; `true` for `FloatDir.instFast`). -/
def halfOK (α : Type) [DirArith α] : Bool :=
  isZ (zeroDn : α) && isOne (oneUp : α) && leFin (ofDyadicUp 1 1 : α) (ofDyadicDn 1 1 : α)

omit [DirArithModel α] in
theorem halfOK_spec (h : halfOK α = true) : HalfOK α := by
  simp only [halfOK, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit [DirArithModel α] in
theorem splitC_unit (hH : HalfOK α) :
    splitC (zeroDn : α) oneUp = ofDyadicDn 1 1 := by
  unfold splitC; rw [hH.1, hH.2.1]; rfl

theorem HalfOK.val_eq (h : HalfOK α) :
    isFin (splitC (zeroDn : α) oneUp) = true ∧ val (splitC (zeroDn : α) oneUp) = 1 / 2 := by
  rw [splitC_unit h]
  obtain ⟨f1, f2, l⟩ := leFin_sound h.2.2
  have a := le_ofDyadicUp (α := α) 1 1 f1
  have b := ofDyadicDn_le (α := α) 1 1 f2
  norm_num at a b
  exact ⟨f2, le_antisymm b (a.trans l)⟩

theorem region_lo_hi (hu : UnitOK α) (hH : HalfOK α) (k : Fin 5) :
    boxLo (regionsC (unitBox : Box α) k) = subLo k ∧
      boxHi (regionsC (unitBox : Box α) k) = subHi k := by
  obtain ⟨-, vz, -, -, -, -, -, v1⟩ := unitOK_spec hu
  obtain ⟨-, vm⟩ := hH.val_eq
  constructor <;> funext i <;> fin_cases k <;> fin_cases i <;>
    simp [regionsC, unitBox, boxLo, boxHi, subLo, subHi, vz, v1, vm]

/-- The regions of the unit box are `u`-boxes. -/
theorem region_uok (hu : UnitOK α) (hH : HalfOK α) (k : Fin 5) :
    UOK (regionsC (unitBox : Box α) k) := by
  obtain ⟨fz, vz, -, -, -, -, f1, v1⟩ := unitOK_spec hu
  obtain ⟨fm, vm⟩ := hH.val_eq
  have a : val (zeroDn : α) ≤ val (oneUp : α) := by rw [vz, v1]; norm_num
  have b : val (zeroDn : α) ≤ val (splitC (zeroDn : α) oneUp) := by rw [vz, vm]; norm_num
  have c : val (splitC (zeroDn : α) oneUp) ≤ val (oneUp : α) := by rw [v1, vm]; norm_num
  have z0 : 0 ≤ val (zeroDn : α) := by rw [vz]
  have o1 : val (oneUp : α) ≤ 1 := by rw [v1]
  have m0 : 0 ≤ val (splitC (zeroDn : α) oneUp) := by rw [vm]; norm_num
  have m1 : val (splitC (zeroDn : α) oneUp) ≤ 1 := by rw [vm]; norm_num
  fin_cases k
  · exact ⟨boxOK_mk fz f1 fz f1 fz f1 a a a, ⟨fz, f1, fz, f1, z0, o1, z0, o1⟩, z0, o1⟩
  · exact ⟨boxOK_mk fz fm fz fm fz f1 b b a, ⟨fz, fm, fz, fm, z0, m1, z0, m1⟩, z0, o1⟩
  · exact ⟨boxOK_mk fm f1 fz fm fz f1 c b a, ⟨fm, f1, fz, fm, m0, o1, z0, m1⟩, z0, o1⟩
  · exact ⟨boxOK_mk fz fm fm f1 fz f1 b c a, ⟨fz, fm, fm, f1, z0, m1, m0, o1⟩, z0, o1⟩
  · exact ⟨boxOK_mk fm f1 fm f1 fz f1 c c a, ⟨fm, f1, fm, f1, m0, o1, m0, o1⟩, z0, o1⟩

theorem unitBox_boxOK (hu : UnitOK α) : BoxOK (unitBox : Box α) := by
  obtain ⟨fz, vz, -, -, -, -, f1, v1⟩ := unitOK_spec hu
  have h : val (zeroDn : α) ≤ val (oneUp : α) := by rw [vz, v1]; norm_num
  exact boxOK_mk fz f1 fz f1 fz f1 h h h

theorem UOK.of_sub {U B : Box α} (hU : UOK U) (hB : BoxOK B)
    (hs : SubBox (boxLo U) (boxHi U) (boxLo B) (boxHi B)) : UOK B :=
  ⟨hB, ⟨hB.f0, hB.f1, hB.f2, hB.f3, hU.ub.l0.trans (hs 0).1, (hs 0).2.trans hU.ub.h0,
    hU.ub.l1.trans (hs 1).1, (hs 1).2.trans hU.ub.h1⟩, hU.l2.trans (hs 2).1, (hs 2).2.trans hU.h2⟩

/-! ## `subcellHulls` with named parts -/

/-- The `φ` ends of a hull box. -/
def hullPh (L0 L1 ph : Ival α) : α × α :=
  let v0 := if le ph.lo L0.lo then L0.lo else ph.lo
  let v1 := if le L1.hi ph.hi then L1.hi else ph.hi
  (if isPos v0 then v0 else zeroDn, if le v1 (piHi : α × Bool).1 then v1 else (piHi : α × Bool).1)

/-- The face value `φ_lo + F(u)(φ_hi - φ_lo)` of `subcellHulls`. -/
def faceV (K : CK α) (b c : BaseU α) (hw : TSPCheckL2.Gap2.MainCell.T3 α) (u : α) : Ival α :=
  (jTighten (jAdd b.fl (jScale (fAt K u) (jSub b.fh b.fl)))
    (((fAt K u).mul (jSub c.fh c.fl).v).add c.fl.v) hw).v

/-- The hull box of region `k` (the function `one` of `subcellHulls`). -/
def hullOne (L : LevelC α) (P : CellP α) (k : Fin 5) : Option (Box α) :=
  let K := cellConsts L P
  let R := regionsC (unitBox : Box α) k
  let c := centreBase L P K R
  if c.2 != St.ok then none else
  let hw := hwOf R
  let b := baseJetsU L P K R (some c.1.bc) hw
  if b.2 != St.ok then none else
  let L0 := faceV K b.1 c.1 hw R.phlo
  let L1 := faceV K b.1 c.1 hw R.phhi
  if emptyI L0 || emptyI L1 then none else
  let ph := b.1.b.ph.v
  let pp := hullPh L0 L1 ph
  let r3 := b.1.b.r3.v
  let s := b.1.b.s.v
  if !(L0.ok && L1.ok && ph.ok && r3.ok && s.ok && leFin r3.lo r3.hi && leFin s.lo s.hi &&
    leFin pp.1 pp.2) then none else
  some ⟨r3.lo, r3.hi, s.lo, s.hi, pp.1, pp.2⟩

/-- The fold of `subcellHulls`. -/
def hullFold (g : Fin 5 → Option (Box α)) (l : List (Fin 5)) : Option (List (Box α)) :=
  l.foldr (fun k acc =>
    match g k, acc with
    | some B, some l => some (B :: l)
    | _, _ => none) (some [])

omit [DirArithModel α] in
theorem subcellHulls_eq (L : LevelC α) (P : CellP α) :
    subcellHulls L P = hullFold (hullOne L P) [0, 1, 2, 3, 4] := rfl

omit [DirArithModel α] in
theorem hullFold_get {g : Fin 5 → Option (Box α)} :
    ∀ {l : List (Fin 5)} {H : List (Box α)}, hullFold g l = some H →
      ∀ (i : Nat) (B : Box α), H[i]? = some B → ∃ k, l[i]? = some k ∧ g k = some B
  | [], H, h, i, B, hB => by
    simp only [hullFold, List.foldr_nil, Option.some.injEq] at h
    subst h; simp at hB
  | a :: l, H, h, i, B, hB => by
    simp only [hullFold, List.foldr_cons] at h
    have h' : hullFold g l = l.foldr (fun k acc =>
        match g k, acc with
        | some B, some l => some (B :: l)
        | _, _ => none) (some []) := rfl
    rw [← h'] at h
    rcases e1 : g a with _ | B0
    · rw [e1] at h; simp at h
    rcases e2 : hullFold g l with _ | H0
    · rw [e1, e2] at h; simp at h
    rw [e1, e2] at h
    simp only [Option.some.injEq] at h
    subst h
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hB
      subst hB
      exact ⟨a, rfl, e1⟩
    · simp only [List.getElem?_cons_succ] at hB ⊢
      exact hullFold_get e2 i B hB

/-! ## The `φ` ends -/

theorem notb_true {x : Bool} (h : ¬((!x) = true)) : x = true := by cases x <;> simp_all

theorem hullPh_lo (hu : UnitOK α) {L0 L1 ph : Ival α} {y x : ℝ} (h0 : Encl L0 y) (hyx : y ≤ x)
    (hph : Encl ph x) (o0 : L0.ok = true) (oph : ph.ok = true) (hx : 0 ≤ x) :
    val (hullPh L0 L1 ph).1 ≤ x := by
  obtain ⟨fz, -⟩ := unitOK_spec hu
  have a := (h0 o0).2.2.1
  have b := (hph oph).2.2.1
  unfold hullPh
  dsimp only
  split_ifs <;> first | linarith | exact b | exact (val_zeroDn_le fz).trans hx

theorem hullPh_hi {L0 L1 ph : Ival α} {y x : ℝ} (h1 : Encl L1 y) (hxy : x ≤ y)
    (hph : Encl ph x) (o1 : L1.ok = true) (oph : ph.ok = true) (hx : x ≤ Real.pi)
    (hpi : (piHi : α × Bool).2 = true) :
    x ≤ val (hullPh L0 L1 ph).2 := by
  have a := (h1 o1).2.2.2
  have b := (hph oph).2.2.2
  unfold hullPh
  dsimp only
  split_ifs <;> first | linarith | exact b | exact hx.trans (Elem.piHi_sound hpi).2

theorem zeroPi_ok_of {o : Jet α} (h : (isectV o zeroPi).v.ok = true) :
    (piHi : α × Bool).2 = true := by
  have hz : (zeroPi : Ival α).ok = true := by
    change (if o.v.ok then o.v.meet zeroPi else zeroPi).ok = true at h
    split_ifs at h
    · unfold Ival.meet Ival.mkChk at h
      simp only [Bool.and_eq_true] at h
      exact h.1.1.1.1.2
    · exact h
  unfold zeroPi Ival.mkChk at hz
  simp only [Bool.and_eq_true] at hz
  exact hz.1.1

/-! ## One region -/

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem unitUOK : UOK (unitBox : Box α) := by
  obtain ⟨-, vz, -, -, -, -, -, v1⟩ := unitOK_spec C.hu
  exact ⟨unitBox_boxOK C.hu, C.unitBox_ok, by show 0 ≤ val (zeroDn : α); rw [vz],
    by show val (oneUp : α) ≤ 1; rw [v1]⟩

/-- **The hull box of one region.** -/
theorem hullOne_sound (hH : HalfOK α) {k : Fin 5} {B : Box α} (hB : hullOne L P k = some B)
    {u : MainCell.P3} (hu : u ∈ cbox (subLo k) (subHi k)) :
    val B.r3lo ≤ ((alignedMap κ c t X).map u).1 ∧ ((alignedMap κ c t X).map u).1 ≤ val B.r3hi ∧
      val B.slo ≤ ((alignedMap κ c t X).map u).2.1 ∧
      ((alignedMap κ c t X).map u).2.1 ≤ val B.shi ∧
      val B.phlo ≤ ((alignedMap κ c t X).map u).2.2 ∧
      ((alignedMap κ c t X).map u).2.2 ≤ val B.phhi := by
  obtain ⟨hlo, hhi⟩ := region_lo_hi C.hu hH k
  have hR : UOK (regionsC (unitBox : Box α) k) := region_uok C.hu hH k
  have huR : u ∈ cbox (boxLo (regionsC (unitBox : Box α) k)) (boxHi (regionsC (unitBox : Box α) k)) := by
    rw [hlo, hhi]; exact hu
  unfold hullOne at hB
  dsimp only at hB
  split_ifs at hB with h1 h2 h3 h4
  all_goals try (simp only [reduceCtorEq] at hB)
  obtain rfl := (Option.some.inj hB).symm
  set R := regionsC (unitBox : Box α) k with hRdef
  have hc' : (centreBase L P (cellConsts L P) R).2 = St.ok := by simpa using h1
  have hc : (baseJetsU L P (cellConsts L P) (centreBox R) none hw0).2 = St.ok := hc'
  have hb : (baseJetsU L P (cellConsts L P) R
      (some (centreBase L P (cellConsts L P) R).1.bc) (hwOf R)).2 = St.ok := by simpa using h2
  obtain ⟨⟨⟨⟨⟨⟨⟨oL0, oL1⟩, oph⟩, or3⟩, os⟩, -⟩, -⟩, -⟩ := by
    simpa only [Bool.and_eq_true] using notb_true h4
  -- the centre run and the centre data
  have hcR : UOK (centreBox R) := hR.of_sub (centreBox_ok hR.ok).1 (centreBox_ok hR.ok).2.2
  have Fc := C.front_sem hcR (cen := none) (hw := hw0) (fun bc h => by cases h) hc
  have hbc : BCOK (centreBase L P (cellConsts L P) R).1.bc κ c t X (boxLo R) (boxHi R) (hwOf R) :=
    ⟨centreOK_of hR.ok fun q hq => (Fc.bc q hq).1,
      centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.1,
      centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.1,
      centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.1,
      centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.2.1,
      centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.2.2⟩
  have F := C.front_sem hR (cen := some _) (hw := hwOf R) (fun bc h => by cases h; exact hbc) hb
  -- the face values at the two `u₃` ends
  have face : ∀ e : α, Encl (faceV (cellConsts L P)
      (baseJetsU L P (cellConsts L P) R (some (centreBase L P (cellConsts L P) R).1.bc) (hwOf R)).1
      (centreBase L P (cellConsts L P) R).1 (hwOf R) e)
      (faceU κ c t X X.lo u + ((X.fln / X.fld : ℝ) + val e * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
        pwU κ c t X u) := by
    intro e
    have hfe := fAt_encl C.ck e
    have S := (USem.add F.fl (USem.scale hfe (USem.sub F.fh F.fl))).1
    obtain ⟨m, hm, hcm, hd⟩ := centreOK_of (F := fun u => faceU κ c t X X.lo u +
        ((X.fln / X.fld : ℝ) + val e * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
          (faceU κ c t X X.hi u - faceU κ c t X X.lo u)) hR.ok (fun q hq =>
        ((hfe.mul ((USem.sub Fc.fh Fc.fl).1.1 q hq)).add (Fc.fl.1.1 q hq)).congr (by ring)) _ rfl
    exact (jTighten_sem S hm hcm hd).1 u huR
  have hpw := C.pwU_nonneg hR huR
  have hdf := C.df_pos
  have hu3 := (mem_cbox_iff.1 huR) 2
  have hF0 : ((X.fln / X.fld : ℝ) + val R.phlo * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) * pwU κ c t X u ≤
      fU X u * pwU κ c t X u := by
    apply mul_le_mul_of_nonneg_right _ hpw
    unfold fU
    have : val R.phlo ≤ u.2.2 := hu3.1
    nlinarith
  have hF1 : fU X u * pwU κ c t X u ≤
      ((X.fln / X.fld : ℝ) + val R.phhi * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) * pwU κ c t X u := by
    apply mul_le_mul_of_nonneg_right _ hpw
    unfold fU
    have : u.2.2 ≤ val R.phhi := hu3.2
    nlinarith
  obtain ⟨p0, pπ⟩ := C.phU_range hR huR
  have eph := F.ph.1.1 u huR
  obtain ⟨o, -, -, -, ephd, -⟩ := bjU_fields hb
  have hpi : (piHi : α × Bool).2 = true := by
    have := oph; rw [ephd] at this; exact zeroPi_ok_of this
  obtain ⟨-, -, l3, u3⟩ := F.r3.1.1 u huR or3
  obtain ⟨-, -, ls, us⟩ := F.s.1.1 u huR os
  refine ⟨l3, u3, ls, us, ?_, ?_⟩
  · exact hullPh_lo (L1 := Ival.zero) C.hu (face R.phlo) (by rw [← phU_eq]; unfold phU; linarith) eph oL0 oph p0
  · exact hullPh_hi (L0 := Ival.zero) (face R.phhi) (by rw [← phU_eq]; unfold phU; linarith) eph oL1 oph pπ hpi

end Ctx

/-! ## `AlignedHullHyp` -/

theorem checkStructure_of_ubox {L : LevelC α} {P : CellP α} {U : Box α} {n : Nat}
    (h : (uboxBounds L P (cellConsts L P) U n).badp = 0) :
    checkStructure L P (cellConsts L P) = true := by
  by_contra hc
  unfold uboxBounds at h
  simp only [Bool.eq_false_iff.2 hc, Bool.not_false, ↓reduceIte] at h
  exact absurd h (by decide)

theorem checkStructure_of_badp {L : LevelC α} {P : CellP α} (h : (cellBoundsC L P).badp = false) :
    checkStructure L P (cellConsts L P) = true := by
  apply checkStructure_of_ubox (U := unitBox) (n := 5)
  by_contra hne
  unfold cellBoundsC at h
  simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte] at h
  exact absurd h (by decide)

/-- **The hull boxes of the sub-cells.** -/
theorem alignedHull_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    (hu : UnitOK α) (hH : HalfOK α) {P : CellP α} {X : CellR} (hR : CellRel κ c t P X)
    (hS : checkStructure L P (cellConsts L P) = true) {H : List (Box α)}
    (hh : subcellHulls L P = some H) (k : Fin 5) :
    ∀ q ∈ subCellSet κ c t X k, ∀ B ∈ H[k.val]?, val B.r3lo ≤ q.1 ∧ q.1 ≤ val B.r3hi ∧
      val B.slo ≤ q.2.1 ∧ q.2.1 ≤ val B.shi ∧ val B.phlo ≤ q.2.2 ∧ q.2.2 ≤ val B.phhi := by
  have C : Ctx L κ c t P X := ⟨hL, hk, hu, hR, hS⟩
  rintro _ ⟨u, huo, rfl⟩ B hB
  rw [subcellHulls_eq] at hh
  obtain ⟨k', hk', hg⟩ := hullFold_get hh k.val B hB
  have : k' = k := by
    fin_cases k <;> simp at hk' <;> exact hk'.symm
  subst this
  exact C.hullOne_sound hH hg (obox_subset_cbox _ _ huo)

/-- **`AlignedHullHyp` holds.** -/
theorem alignedHullHyp_holds {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    (hu : UnitOK α) (hH : HalfOK α) : AlignedHullHyp L κ c t :=
  fun _ _ _ hR hb hh k => alignedHull_sound hL hk hu hH hR (checkStructure_of_badp hb) hh k

end Cells

end

end Gap2

end TSPConstantL2
