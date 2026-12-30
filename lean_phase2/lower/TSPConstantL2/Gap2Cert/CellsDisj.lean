/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsStatus
import TSPConstantL2.Gap2Cert.BandGeom

/-!
# G12 (v): disjointness of aligned cells

* `Ctx.mem_cell`: a point of an aligned cell satisfies `r₃a < r₃ < r₃b`,
  `sl(r₃) < s < sl(r₃) + sw(r₃)` and `φlo(r₃, s) < φ < φhi(r₃, s)`, where
  `φlo = pl + fl · pw`, `φhi = pl + fh · pw` (`phiLo`, `phiHi`); `Ctx.sub_subset`: the sub-cell sets
  lie in the cell set.
* `Ctx.sub_disjoint`: the sets of the four sub-cells of one cell are pairwise disjoint.
* `chain_disjoint`: sets that lie in bands `lo(q) < key(q) < hi(q)` of a region `D`, with
  `hi ≤ lo` of the next set and `lo ≤ hi` on `D`, are pairwise disjoint. With `key = r₃` (columns),
  `key = s` (rows of a column, faces `sl`, `sl + sw`) and `key = φ` (pieces of a row, bands `phiLo`,
  `phiHi`), and `List.pairwise_flatten` for the nesting, it gives the pairwise disjointness of the
  cells of one level whose neighbours share their faces exactly.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd mem_cbox_iff mem_obox_iff)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The lower end `pl + fl · pw` of the `φ` band of a cell. -/
def phiLo (κ c t : ℝ) (X : CellR) (q : MainCell.P3) : ℝ :=
  faceFn κ c t X.lo (q.1, q.2.1) +
    (X.fln / X.fld : ℝ) * (faceFn κ c t X.hi (q.1, q.2.1) - faceFn κ c t X.lo (q.1, q.2.1))

/-- The upper end `pl + fh · pw` of the `φ` band of a cell. -/
def phiHi (κ c t : ℝ) (X : CellR) (q : MainCell.P3) : ℝ :=
  faceFn κ c t X.lo (q.1, q.2.1) +
    (X.fhn / X.fhd : ℝ) * (faceFn κ c t X.hi (q.1, q.2.1) - faceFn κ c t X.lo (q.1, q.2.1))

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem sub_subset (k : Fin 5) : subCellSet κ c t X k ⊆ subCellSet κ c t X 0 :=
  image_mono fun _ hu => obox_sub_unit hu

/-- **The bands of a cell.** -/
theorem mem_cell {q : MainCell.P3} (hq : q ∈ subCellSet κ c t X 0) :
    X.r3a < q.1 ∧ q.1 < X.r3b ∧ slF κ c t X q.1 < q.2.1 ∧
      q.2.1 < slF κ c t X q.1 + swF κ c t X q.1 ∧ phiLo κ c t X q < q.2.2 ∧
      q.2.2 < phiHi κ c t X q := by
  obtain ⟨u, hu, rfl⟩ := hq
  obtain ⟨h1, h2, h3⟩ := unit_obox hu
  have hr := C.Rf_mem' h1
  have hsw := C.sw_pos hr
  have hp := C.side.pw u hu
  have hd := C.df_pos
  refine ⟨hr.1, hr.2, ?_, ?_, ?_, ?_⟩
  · show slF κ c t X (Rf X u.1) < Sf κ c t X u.1 u.2.1
    unfold Sf; nlinarith [h2.1]
  · show Sf κ c t X u.1 u.2.1 < slF κ c t X (Rf X u.1) + swF κ c t X (Rf X u.1)
    unfold Sf; nlinarith [h2.2]
  · change 0 < faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) at hp
    show faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) + (X.fln / X.fld : ℝ) *
      (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
        faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)) <
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) +
        (X.fln / X.fld + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
        (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
          faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1))
    have := mul_pos (mul_pos h3.1 hd) hp
    nlinarith
  · change 0 < faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) at hp
    show faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) +
        (X.fln / X.fld + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
        (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
          faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)) <
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) + (X.fhn / X.fhd : ℝ) *
      (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
        faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1))
    have := mul_pos (mul_pos (sub_pos.2 h3.2) hd) hp
    nlinarith

/-- **The four sub-cells of a cell are pairwise disjoint.** -/
theorem sub_disjoint {k k' : Fin 5} (hk : k ≠ 0) (hk' : k' ≠ 0) (hne : k ≠ k') :
    Disjoint (subCellSet κ c t X k) (subCellSet κ c t X k') := by
  have hi := C.injOn
  have s1 : obox (subLo k) (subHi k) ⊆ obox (subLo 0) (subHi 0) := fun _ h => obox_sub_unit h
  have s2 : obox (subLo k') (subHi k') ⊆ obox (subLo 0) (subHi 0) := fun _ h => obox_sub_unit h
  have D := fun (i : Fin 3) (h : subHi k i ≤ subLo k' i) => disjoint_image_obox hi s1 s2 i h
  have D' := fun (i : Fin 3) (h : subHi k' i ≤ subLo k i) => (disjoint_image_obox hi s2 s1 i h).symm
  fin_cases k <;> fin_cases k' <;> (try simp at hk hk' hne) <;>
    first
    | (refine D 0 ?_; norm_num [subLo, subHi]; done)
    | (refine D 1 ?_; norm_num [subLo, subHi]; done)
    | (refine D' 0 ?_; norm_num [subLo, subHi]; done)
    | (refine D' 1 ?_; norm_num [subLo, subHi]; done)

end Ctx

/-! ## Chains of bands -/

/-- Transitivity of a chain of bands. -/
theorem chain_head {β : Type*} (lo hi : β → MainCell.P3 → ℝ) (D : Set MainCell.P3)
    (hle : ∀ b, ∀ q ∈ D, lo b q ≤ hi b q) :
    ∀ (l : List β) (a : β), Band.Consec (fun x y => ∀ q ∈ D, hi x q ≤ lo y q) (a :: l) →
      ∀ y ∈ l, ∀ q ∈ D, hi a q ≤ lo y q
  | [], _, _, y, hy, _, _ => by simp at hy
  | b :: l, a, h, y, hy, q, hq => by
    obtain ⟨hab, hrest⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hab q hq
    · exact (hab q hq).trans ((hle b q hq).trans (chain_head lo hi D hle l b hrest y hy q hq))

/-- **Sets in consecutive bands are pairwise disjoint.** -/
theorem chain_disjoint {β : Type*} (A : β → Set MainCell.P3) (key : MainCell.P3 → ℝ)
    (lo hi : β → MainCell.P3 → ℝ) (D : Set MainCell.P3)
    (hA : ∀ b, ∀ q ∈ A b, q ∈ D ∧ lo b q < key q ∧ key q < hi b q)
    (hle : ∀ b, ∀ q ∈ D, lo b q ≤ hi b q) :
    ∀ l : List β, Band.Consec (fun x y => ∀ q ∈ D, hi x q ≤ lo y q) l →
      l.Pairwise fun x y => Disjoint (A x) (A y)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, chain_disjoint A key lo hi D hA hle l ?_⟩
    · rw [Set.disjoint_left]
      intro q hqa hqy
      obtain ⟨hD, -, h1⟩ := hA a q hqa
      obtain ⟨-, h2, -⟩ := hA y q hqy
      have := chain_head lo hi D hle l a h y hy q hD
      linarith
    · cases l with
      | nil => trivial
      | cons b l => exact h.2

end Cells

end

end Gap2

end TSPConstantL2
