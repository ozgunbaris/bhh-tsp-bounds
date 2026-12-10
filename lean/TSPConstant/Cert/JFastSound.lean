/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Cert.JSound
import TSPCheck.Lower.JFast

/-!
# Soundness of the fast `Float` check of `J`

Package WP-N11b. Every function of `TSPCheck/Lower/JFast/Code.lean` equals the function of WP-N1,
WP-N2a, WP-N3a or WP-N4 that it restructures, for every instance of `DirArith`, so
`WP_N11b.rowsU κ c = J.rows κ c` (`WP_N11b.rowsU_eq`). With `WP_N11b.instFast_eq`, the fast check
`J.rowsFast` (`TSPCheck/Lower/JFast.lean`) is `J.rows kappa0Fast c0Fast` with WP-N11's instance
`instDirArithFloat` on every input (`J_rowsFast_eq`), so checked row ranges that cover all rows
bound `J_def kappa0 c0` as in Proposition 5.3 with Lemma 5.2 (paper:644-702):
`J_def_le_of_rowsFast` has the conclusion of `J_def_le_of_rows` (WP-N4) at `α := Float`. The
module does not import WP-N11's `TSPCheck/Arith/FloatDir/Lower.lean`.
-/

namespace TSPConstant
namespace WP_N11b

open TSPCheck TSPCheck.WP_N11b TSPCheck.Elem DirArith

variable {α : Type} [DirArith α]

theorem mulI_eq (I J : Ival α) : mulI I J = I.mul J := rfl
theorem sqrI_eq (I : Ival α) : sqrI I = I.sqr := rfl
theorem divI_eq (I J : Ival α) : divI I J = I.div J := rfl
theorem sqrtI_eq (I : Ival α) : sqrtI I = I.sqrt := rfl
theorem absI_eq (I : Ival α) : absI I = I.abs := rfl

theorem dblLoU_eq : ∀ (k : ℕ) (v : α) (ok : Bool), dblLoU k v ok = dblLo k (v, ok)
  | 0, _, _ => rfl
  | k + 1, v, ok => by simp only [dblLoU, dblLo, dblLoU_eq k]

theorem dblHiU_eq : ∀ (k : ℕ) (v : α) (ok : Bool), dblHiU k v ok = dblHi k (v, ok)
  | 0, _, _ => rfl
  | k + 1, v, ok => by simp only [dblHiU, dblHi, dblHiU_eq k]

theorem expHalveU_eq : ∀ (f m : ℕ) (v : α) (ok : Bool),
    expHalveU f m v ok = expHalve f m (v, ok)
  | 0, _, _, _ => rfl
  | f + 1, m, v, ok => by simp only [expHalveU, expHalve, expHalveU_eq f]

theorem expHornerU_eq (yl yh : α × Bool) : ∀ (j : ℕ) (lower : Bool) (v : α) (ok : Bool),
    expHornerU yl yh j lower v ok = expHorner yl yh j lower (v, ok)
  | 0, _, _, _ => rfl
  | j + 1, true, v, ok => by simp only [expHornerU, expHorner, expHornerU_eq yl yh j]; rfl
  | j + 1, false, v, ok => by simp only [expHornerU, expHorner, expHornerU_eq yl yh j]; rfl

theorem expSqHiU_eq : ∀ (i : ℕ) (v : α) (ok : Bool) (k : ℕ),
    expSqHiU i v ok k = expSqHi i (v, ok) k
  | 0, _, _, _ => rfl
  | i + 1, v, ok, k => by simp only [expSqHiU, expSqHi, expSqHiU_eq i]

theorem expScHiAtU_eq (p : α) : expScHiAtU p = expScHiAt p := by
  simp only [expScHiAtU, expScHiAt, expHalveU_eq, expHornerU_eq, expSqHiU_eq]

theorem expNegScHiU_eq (x : α × Bool) : expNegScHiU x = expNegScHi x := by
  simp only [expNegScHiU, expNegScHi, expScHiAtU_eq]

theorem atanHornerU_eq (wl wh : α × Bool) : ∀ (j : ℕ) (lower : Bool) (v : α) (ok : Bool),
    atanHornerU wl wh j lower v ok = atanHorner wl wh j lower (v, ok)
  | 0, _, _, _ => rfl
  | j + 1, true, v, ok => by simp only [atanHornerU, atanHorner, atanHornerU_eq wl wh j]; rfl
  | j + 1, false, v, ok => by simp only [atanHornerU, atanHorner, atanHornerU_eq wl wh j]; rfl

theorem atanSerLoU_eq (q : α) : atanSerLoU q = atanSerLo q := by
  simp only [atanSerLoU, atanSerLo, atanHornerU_eq]

theorem atanSerHiU_eq (q : α) : atanSerHiU q = atanSerHi q := by
  simp only [atanSerHiU, atanSerHi, atanHornerU_eq]

theorem atanRedLoU_eq : ∀ (f : ℕ) (v : α) (ok : Bool) (k : ℕ),
    atanRedLoU f v ok k = atanRedLo f (v, ok) k
  | 0, _, _, _ => rfl
  | f + 1, v, ok, k => by simp only [atanRedLoU, atanRedLo, atanRedLoU_eq f]

theorem atanRedHiU_eq : ∀ (f : ℕ) (v : α) (ok : Bool) (k : ℕ),
    atanRedHiU f v ok k = atanRedHi f (v, ok) k
  | 0, _, _, _ => rfl
  | f + 1, v, ok, k => by simp only [atanRedHiU, atanRedHi, atanRedHiU_eq f]

theorem atanLoU_eq (z : α × Bool) : atanLoU z = atanLo z := by
  simp only [atanLoU, atanLo, atanRedLoU_eq, atanSerLoU_eq, dblLoU_eq]

theorem atanHiU_eq (z : α × Bool) : atanHiU z = atanHi z := by
  simp only [atanHiU, atanHi, atanRedHiU_eq, atanSerHiU_eq, dblHiU_eq]

theorem acosLoU_eq (x : α × Bool) : acosLoU x = acosLo x := by
  simp only [acosLoU, acosLo, atanLoU_eq]

theorem acosHiU_eq (x : α × Bool) : acosHiU x = acosHi x := by
  simp only [acosHiU, acosHi, atanHiU_eq]

theorem acosIvU_eq (k : Lens.Side) (c : Ival α) : acosIvU k c = Lens.acosIv k c := by
  cases k <;> simp only [acosIvU, Lens.acosIv, acosLoU_eq, acosHiU_eq]

theorem capIvU_eq (s t : Ival α) : capIvU s t = Lens.capIv s t := rfl

theorem formIvU_eq (k : Lens.Side) (s t r : Ival α) : formIvU k s t r = Lens.formIv k s t r := by
  simp only [formIvU, Lens.formIv, acosIvU_eq, mulI_eq, sqrI_eq, divI_eq, sqrtI_eq]

theorem lensSideU_eq (k : Lens.Side) (s t ρ : Ival α) :
    lensSideU k s t ρ = Lens.lensSide k s t ρ := by
  simp only [lensSideU, Lens.lensSide, formIvU_eq, capIvU_eq, absI_eq, mulI_eq, sqrI_eq]

theorem lensLoU_eq (s t ρ : α × Bool) : lensLoU s t ρ = Lens.lensLo s t ρ := by
  simp only [lensLoU, Lens.lensLo, lensSideU_eq]

theorem diffLoU_eq (s t ρ : α × Bool) : diffLoU s t ρ = Lens.diffLo s t ρ := by
  simp only [diffLoU, Lens.diffLo, lensSideU_eq, mulI_eq, sqrI_eq]

theorem pow2Dn_eq (e : ℕ) : pow2Dn (α := α) e = cDn ((2 ^ e : Nat) : Int) 0 := by
  unfold pow2Dn
  split
  · next x hx =>
    simp only [pow2DnTab, List.getElem?_toArray, List.getElem?_map] at hx
    by_cases h : e < 1100
    · rw [List.getElem?_range h, Option.map_some, Option.some.injEq] at hx
      subst hx
      rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), Option.map_none] at hx
      cases hx
  · rfl

theorem gHiU_eq (z x y : α × Bool) (o1 o2 : Bool) : gHiU z x y o1 o2 = J.gHi z x y o1 o2 := by
  simp only [gHiU, J.gHi, expNegScHiU_eq, pow2Dn_eq]

theorem cellHiU_eq (a0 a1 r0 r1 : α × Bool) (K jj : ℕ) :
    cellHiU a0 a1 r0 r1 K jj = J.cellHi a0 a1 r0 r1 K jj := by
  simp only [cellHiU, J.cellHi, gHiU_eq, lensLoU_eq, diffLoU_eq]

theorem rowHiU_eq (κ c : α) (g : JGrid) : rowHiU κ c g = J.rowHi κ c g := by
  funext ii
  simp only [rowHiU, J.rowHi, cellHiU_eq]

theorem rowsValU_eq (κ c : α) (g : JGrid) (i₀ i₁ : ℕ) :
    rowsValU κ c g i₀ i₁ = J.rowsVal κ c g i₀ i₁ := by
  simp only [rowsValU, J.rowsVal, rowHiU_eq]

/-- **The restructured J check is the J check of WP-N4.** -/
theorem rowsU_eq (κ c : α) (g : JGrid) (i₀ i₁ : ℕ) (b : α) :
    rowsU κ c g i₀ i₁ b = J.rows κ c g i₀ i₁ b := by
  simp only [rowsU, J.rows, rowsValU_eq]

end WP_N11b

open TSPCheck WP_N11

/-- The fast check is WP-N4's check at `κ₀`, `c₀` with WP-N11's instance. -/
theorem J_rowsFast_eq (g : JGrid) (i₀ i₁ : ℕ) (b : Float) :
    J.rowsFast g i₀ i₁ b = J.rows FloatDir.kappa0Fast FloatDir.c0Fast g i₀ i₁ b := by
  unfold J.rowsFast
  rw [@WP_N11b.rowsU_eq Float FloatDir.instFast, WP_N11b.instFast_eq]

/-- The bound of the fast check is WP-N4's bound at `κ₀`, `c₀` with WP-N11's instance. -/
theorem J_rowsValFast_eq (g : JGrid) (i₀ i₁ : ℕ) :
    J.rowsValFast g i₀ i₁ = J.rowsVal FloatDir.kappa0Fast FloatDir.c0Fast g i₀ i₁ := by
  unfold J.rowsValFast
  rw [@WP_N11b.rowsValU_eq Float FloatDir.instFast, WP_N11b.instFast_eq]

/-- **Proposition 5.3 with Lemma 5.2 for the fast `Float` shards**: checked row ranges that cover
all rows bound `J`. -/
theorem J_def_le_of_rowsFast (g : JGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hM : 0 < g.M) (h0 : cut 0 = 0) (hK : cut K = g.M) (hmono : Monotone cut)
    (hchk : ∀ k < K, J.rowsFast g (cut k) (cut (k + 1)) (b k) = true) :
    J_def kappa0 c0 ≤ ∑ k ∈ Finset.range K, fval (b k) + 1 / 10 ^ 20 :=
  J_def_le_of_rows (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hM h0 hK
    hmono fun k hk => by rw [← J_rowsFast_eq]; exact hchk k hk

end TSPConstant
