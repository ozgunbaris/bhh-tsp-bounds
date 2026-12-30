/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.AtanFast

/-!
# The arctangent with constants computed once equals the phase-1 arctangent

Every function of `TSPCheckL2/Gap2/AtanFast.lean` equals the phase-1 function that it copies, on
every input and for every instance of `DirArith`: `atanHornerF_eq` (the Horner chain with the
tabled constants `1/(2j + 1)` against `TSPCheck.Elem.atanHorner`), `atanLoF_eq`, `atanHiF_eq`,
`acosLoF_eq`, `acosHiF_eq`, `acosIvF_eq`, `lensSideF_eq`, `lensLoF_eq`, `lensHiF_eq`,
`diffLoF_eq`, `diffHiF_eq`, and the same as equalities of functions (`…_fun`). A soundness proof
about a phase-1 function applies to the fast function after `rw [… _eq]`.
-/

namespace TSPConstantL2

namespace Gap2

namespace AF

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPCheckL2.Gap2.AF

variable {α : Type} [DirArith α]

theorem coefLo_eq (j : Nat) : coefLo (invLoTab (α := α)) j = invOddLo j := by
  unfold coefLo
  split
  · next h => simp [invLoTab]
  · rfl

theorem coefHi_eq (j : Nat) : coefHi (invHiTab (α := α)) j = invOddHi j := by
  unfold coefHi
  split
  · next h => simp [invHiTab]
  · rfl

theorem hornerT_eq (wl wh : α × Bool) : ∀ (j : Nat) (lower : Bool) (v : α) (ok : Bool),
    hornerT invLoTab invHiTab wl wh j lower v ok = atanHorner wl wh j lower (v, ok)
  | 0, _, _, _ => rfl
  | j + 1, true, v, ok => by
    simp only [hornerT, atanHorner, coefLo_eq, hornerT_eq wl wh j]; rfl
  | j + 1, false, v, ok => by
    simp only [hornerT, atanHorner, coefHi_eq, hornerT_eq wl wh j]; rfl

/-- **The Horner chain with the constants computed once equals `Elem.atanHorner`.** -/
theorem atanHornerF_eq (wl wh : α × Bool) (j : Nat) (lower : Bool) (b : α × Bool) :
    atanHornerF wl wh j lower b = atanHorner wl wh j lower b := by
  unfold atanHornerF
  rw [hornerT_eq]

theorem atanHornerF_fun : @atanHornerF α _ = @atanHorner α _ := by
  funext wl wh j lower b
  exact atanHornerF_eq wl wh j lower b

theorem atanSerLoF_eq (q : α) : atanSerLoF q = atanSerLo q := by
  simp only [atanSerLoF, atanSerLo, atanHornerF_eq]

theorem atanSerHiF_eq (q : α) : atanSerHiF q = atanSerHi q := by
  simp only [atanSerHiF, atanSerHi, atanHornerF_eq]

theorem atanRedLoF_eq : ∀ (f : Nat) (v : α) (ok : Bool) (k : Nat),
    atanRedLoF f v ok k = atanRedLo f (v, ok) k
  | 0, _, _, _ => rfl
  | f + 1, v, ok, k => by simp only [atanRedLoF, atanRedLo, atanRedLoF_eq f]

theorem atanRedHiF_eq : ∀ (f : Nat) (v : α) (ok : Bool) (k : Nat),
    atanRedHiF f v ok k = atanRedHi f (v, ok) k
  | 0, _, _, _ => rfl
  | f + 1, v, ok, k => by simp only [atanRedHiF, atanRedHi, atanRedHiF_eq f]

theorem dblLoF_eq : ∀ (k : Nat) (v : α) (ok : Bool), dblLoF k v ok = dblLo k (v, ok)
  | 0, _, _ => rfl
  | k + 1, v, ok => by simp only [dblLoF, dblLo, dblLoF_eq k]

theorem dblHiF_eq : ∀ (k : Nat) (v : α) (ok : Bool), dblHiF k v ok = dblHi k (v, ok)
  | 0, _, _ => rfl
  | k + 1, v, ok => by simp only [dblHiF, dblHi, dblHiF_eq k]

/-- **`atanLoF` equals `Elem.atanLo`.** -/
theorem atanLoF_eq (z : α × Bool) : atanLoF z = atanLo z := by
  simp only [atanLoF, atanLo, atanRedLoF_eq, atanSerLoF_eq, dblLoF_eq, chk]
  rfl

/-- **`atanHiF` equals `Elem.atanHi`.** -/
theorem atanHiF_eq (z : α × Bool) : atanHiF z = atanHi z := by
  simp only [atanHiF, atanHi, atanRedHiF_eq, atanSerHiF_eq, dblHiF_eq, chk]
  rfl

/-- **`acosLoF` equals `Elem.acosLo`.** -/
theorem acosLoF_eq (x : α × Bool) : acosLoF x = acosLo x := by
  simp only [acosLoF, acosLo, atanLoF_eq]

/-- **`acosHiF` equals `Elem.acosHi`.** -/
theorem acosHiF_eq (x : α × Bool) : acosHiF x = acosHi x := by
  simp only [acosHiF, acosHi, atanHiF_eq]

/-- **`acosIvF` equals `Lens.acosIv`.** -/
theorem acosIvF_eq (k : Lens.Side) (c : Ival α) : acosIvF k c = Lens.acosIv k c := by
  cases k <;> simp only [acosIvF, Lens.acosIv, acosLoF_eq, acosHiF_eq]

theorem mulI_eq (I J : Ival α) : mulI I J = I.mul J := rfl
theorem sqrI_eq (I : Ival α) : sqrI I = I.sqr := rfl
theorem divI_eq (I J : Ival α) : divI I J = I.div J := rfl
theorem sqrtI_eq (I : Ival α) : sqrtI I = I.sqrt := rfl
theorem absI_eq (I : Ival α) : absI I = I.abs := rfl
theorem capIvF_eq (s t : Ival α) : capIvF s t = Lens.capIv s t := rfl

theorem formIvF_eq (k : Lens.Side) (s t r : Ival α) : formIvF k s t r = Lens.formIv k s t r := by
  simp only [formIvF, Lens.formIv, acosIvF_eq, mulI_eq, sqrI_eq, divI_eq, sqrtI_eq]

/-- **`lensSideF` equals `Lens.lensSide`.** -/
theorem lensSideF_eq (k : Lens.Side) (s t ρ : Ival α) :
    lensSideF k s t ρ = Lens.lensSide k s t ρ := by
  simp only [lensSideF, Lens.lensSide, formIvF_eq, capIvF_eq, absI_eq, mulI_eq, sqrI_eq]

/-- **`lensLoF` equals `Lens.lensLo`.** -/
theorem lensLoF_eq (s t ρ : α × Bool) : lensLoF s t ρ = Lens.lensLo s t ρ := by
  simp only [lensLoF, Lens.lensLo, lensSideF_eq]

/-- **`lensHiF` equals `Lens.lensHi`.** -/
theorem lensHiF_eq (s t ρ : α × Bool) : lensHiF s t ρ = Lens.lensHi s t ρ := by
  simp only [lensHiF, Lens.lensHi, lensSideF_eq]

/-- **`diffLoF` equals `Lens.diffLo`.** -/
theorem diffLoF_eq (s t ρ : α × Bool) : diffLoF s t ρ = Lens.diffLo s t ρ := by
  simp only [diffLoF, Lens.diffLo, lensSideF_eq, mulI_eq, sqrI_eq]

/-- **`diffHiF` equals `Lens.diffHi`.** -/
theorem diffHiF_eq (s t ρ : α × Bool) : diffHiF s t ρ = Lens.diffHi s t ρ := by
  simp only [diffHiF, Lens.diffHi, lensSideF_eq, mulI_eq, sqrI_eq]

/-! ## The same as equalities of functions -/

theorem atanLoF_fun : @atanLoF α _ = @atanLo α _ := funext atanLoF_eq
theorem atanHiF_fun : @atanHiF α _ = @atanHi α _ := funext atanHiF_eq
theorem acosLoF_fun : @acosLoF α _ = @acosLo α _ := funext acosLoF_eq
theorem acosHiF_fun : @acosHiF α _ = @acosHi α _ := funext acosHiF_eq
theorem acosIvF_fun : @acosIvF α _ = @Lens.acosIv α _ := funext fun k => funext (acosIvF_eq k)
theorem lensSideF_fun : @lensSideF α _ = @Lens.lensSide α _ := by
  funext k s t ρ; exact lensSideF_eq k s t ρ
theorem lensLoF_fun : @lensLoF α _ = @Lens.lensLo α _ := by
  funext s t ρ; exact lensLoF_eq s t ρ
theorem lensHiF_fun : @lensHiF α _ = @Lens.lensHi α _ := by
  funext s t ρ; exact lensHiF_eq s t ρ
theorem diffLoF_fun : @diffLoF α _ = @Lens.diffLo α _ := by
  funext s t ρ; exact diffLoF_eq s t ρ
theorem diffHiF_fun : @diffHiF α _ = @Lens.diffHi α _ := by
  funext s t ρ; exact diffHiF_eq s t ρ

end AF

end Gap2

end TSPConstantL2
