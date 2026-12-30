/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsUSound

/-!
# G12 (v): the count states of `boxStates`

`Ctx.boxStates_mem`: at a point `u` of the open unit cube with `r₂(x(u)) > 0` and `Good`, the true
counts `(k₂', k₃')` of `x(u)` are among the states of `boxStates`, given enclosures of
`d₂₃ - w₂` and `d₂₃ - w₃` at `u` by the fallback intervals of `pstatus`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (obox crd Good bitF k2c_eq k3c_eq bitF_le_one bit_ord2
  bitF_mem_bitsOf r2F w2F w3F d23F)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Base Jet jSub jTighten bitsOf status)
open TSPCheckL2.Gap2.Cells (CellP boxStates pstatus emptyI)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem bits_spec {s : Int} {b : ℕ} (h : b ∈ bitsOf s) : (s = 1 → b = 1) ∧ (s = 0 → b = 0) := by
  unfold bitsOf at h
  split_ifs at h with h1 h2
  · simp only [List.mem_singleton] at h; exact ⟨fun _ => h, fun e => by omega⟩
  · simp only [List.mem_singleton] at h; exact ⟨fun e => by omega, fun _ => h⟩
  · exact ⟨fun e => absurd e h1, fun e => absurd e h2⟩

theorem mem_states {o2 o3 : ℕ} {s32 s23 : Int} {p q : ℕ} (hp : p ≤ 1) (hq : q ≤ 1) (hpq : p ≤ q)
    (h1 : s32 = 1 → p = 1) (h0 : s32 = 0 → p = 0) (h1' : s23 = 1 → q = 1)
    (h0' : s23 = 0 → q = 0) :
    (o2 + p, o3 + q) ∈ ([0, 1].flatMap fun p32 => [0, 1].flatMap fun p23 =>
      if (!((decide (s32 = 1) && decide (p32 = 0)) || (decide (s32 = 0) && decide (p32 = 1)))) &&
          (!((decide (s23 = 1) && decide (p23 = 0)) || (decide (s23 = 0) && decide (p23 = 1)))) &&
          decide (p32 ≤ p23)
        then [(o2 + p32, o3 + p23)] else []) := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp <;> omega

/-- The status of `pstatus` and the bit. -/
theorem pstatus_spec {st : Int} {d w dc wc : Jet α} {hw : TSPCheckL2.Gap2.MainCell.T3 α} {x : ℝ}
    (hT : Encl (jTighten (jSub d w) (dc.v.sub wc.v) hw).v x)
    (h0 : st = 0 → bitF x = 0) (h2 : st = 2 → bitF x = 1) :
    (pstatus st d w dc wc hw = 1 → bitF x = 1) ∧ (pstatus st d w dc wc hw = 0 → bitF x = 0) := by
  unfold pstatus
  by_cases a : st = 0
  · rw [if_pos a]; exact ⟨fun h => by omega, fun _ => h0 a⟩
  rw [if_neg a]
  by_cases b : st = 2
  · rw [if_pos b]; exact ⟨fun _ => h2 b, fun h => by omega⟩
  rw [if_neg b]
  dsimp only
  split_ifs with e
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp at h
  · exact bits_spec (bitF_mem_bitsOf hT)

theorem ite_none_some {c : Prop} [Decidable c] {β : Type} {L st : β}
    (h : (if c then none else some L) = some st) : L = st := by
  split_ifs at h
  exact Option.some.inj h

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem boxStates_mem (hκ : 0 < κ) {Xb Xc : Base α} {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    {st : List (ℕ × ℕ)} (hst : boxStates P Xb Xc hw = some st) {u : MainCell.P3}
    (hu : u ∈ obox (subLo 0) (subHi 0)) (hr : 0 < r2F ((alignedMap κ c t X).map u))
    (hG : Good κ c t ((alignedMap κ c t X).map u))
    (e2 : Encl (jTighten (jSub Xb.d23 Xb.w2) (Xc.d23.v.sub Xc.w2.v) hw).v
      (d23F ((alignedMap κ c t X).map u) - w2F κ c t ((alignedMap κ c t X).map u)))
    (e3 : Encl (jTighten (jSub Xb.d23 Xb.w3) (Xc.d23.v.sub Xc.w3.v) hw).v
      (d23F ((alignedMap κ c t X).map u) - w3F κ c t ((alignedMap κ c t X).map u))) :
    (k2c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2,
      k3c κ c t (cfg ((alignedMap κ c t X).map u)).1 (cfg ((alignedMap κ c t X).map u)).2) ∈ st := by
  have S := C.status
  have hs : 0 ≤ crd ((alignedMap κ c t X).map u) 1 := by
    obtain ⟨hv, hw', -⟩ := unit_obox hu
    exact C.S_nonneg ⟨hv.1.le, hv.2.le⟩ hw'.1.le
  rw [k2c_eq hG, k3c_eq hG, S.o2 u hu hr, S.o3 u hu hr]
  unfold boxStates at hst
  dsimp only at hst
  obtain rfl := ite_none_some hst
  refine mem_states (bitF_le_one _) (bitF_le_one _) (bit_ord2 hκ hs) ?_ ?_ ?_ ?_
  · split_ifs with ha hp
    · intro _; rw [S.p32 u hu hr ha, if_pos hp]
    · intro h; omega
    · exact (pstatus_spec e2 (S.f32 u hu hr (by simpa using ha)).1
        (S.f32 u hu hr (by simpa using ha)).2).1
  · split_ifs with ha hp
    · intro h; omega
    · intro _; rw [S.p32 u hu hr ha, if_neg hp]
    · exact (pstatus_spec e2 (S.f32 u hu hr (by simpa using ha)).1
        (S.f32 u hu hr (by simpa using ha)).2).2
  · split_ifs with ha hp
    · intro _; rw [S.p23 u hu hr ha, if_pos hp]
    · intro h; omega
    · exact (pstatus_spec e3 (S.f23 u hu hr (by simpa using ha)).1
        (S.f23 u hu hr (by simpa using ha)).2).1
  · split_ifs with ha hp
    · intro h; omega
    · intro _; rw [S.p23 u hu hr ha, if_neg hp]
    · exact (pstatus_spec e3 (S.f23 u hu hr (by simpa using ha)).1
        (S.f23 u hu hr (by simpa using ha)).2).2

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
