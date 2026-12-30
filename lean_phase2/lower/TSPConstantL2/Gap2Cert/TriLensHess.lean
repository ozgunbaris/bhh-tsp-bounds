/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriCodeLens
import TSPConstantL2.Gap2Cert.TriHessCert
import TSPConstantL2.Gap2Cert.LensHessLeaf
import TSPConstantL2.Gap2.LensHess

/-!
# G12 (iii): the Hessian of a lens box (code 3)

On a code-3 box the area is `lens rᵢ rⱼ ρ` with `ρ = |cᵢ - cⱼ|`. Along a curve `cfg` in the box,
S1's `hasDerivAt_lens_comp_two` gives the first and second derivatives through `ρ' = ρ1` and
`ρ'' = ρ2` (`hasDerivAt_cdist_comp`, `hasDerivAt_rho1`). The real Hessian `HrL` in the nine
coordinates has the layout of the checker's `lensH9`; its entries lie in `lensH9` (`lensH9_encl`,
from the lens agent's `lensHessIv_sound`), it is symmetric (`HrL_symm`), and
`lensHq + lensD1 = quad HrL v + Σ gL a` (`lens_second_eq`).

* **`lensH9_sound`**: the form of `hessCertSym_sound` for `lensH9` with the gradient `gL`.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG relCross lensH9 lensG hOf uOf two Pairs lensUc lensE
  lensSg lensEnt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The distance along a curve -/

/-- `ρ' = (Δc · Δv)/ρ`. -/
def rho1 (x v : V9 ℝ) (i j : Fin 3) : ℝ :=
  ((x.cx j - x.cx i) * (v.cx j - v.cx i) + (x.cy j - x.cy i) * (v.cy j - v.cy i)) / cdist x i j

/-- `ρ'' = ((|Δv|² + Δc · Δa) ρ - (Δc · Δv) ρ')/ρ²`. -/
def rho2 (x v a : V9 ℝ) (i j : Fin 3) : ℝ :=
  (((v.cx j - v.cx i) ^ 2 + (v.cy j - v.cy i) ^ 2 + (x.cx j - x.cx i) * (a.cx j - a.cx i) +
      (x.cy j - x.cy i) * (a.cy j - a.cy i)) * cdist x i j -
    ((x.cx j - x.cx i) * (v.cx j - v.cx i) + (x.cy j - x.cy i) * (v.cy j - v.cy i)) * rho1 x v i j) /
    cdist x i j ^ 2

theorem hasDerivAt_cdist_comp {cfg vf : ℝ → V9 ℝ} {y : ℝ} (i j : Fin 3)
    (hv : ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y)
    (hd : 0 < cdist (cfg y) i j) :
    HasDerivAt (fun s => cdist (cfg s) i j) (rho1 (cfg y) (vf y) i j) y := by
  have hQ : HasDerivAt (fun s => ((cfg s).ent j 0 - (cfg s).ent i 0) ^ 2 +
      ((cfg s).ent j 1 - (cfg s).ent i 1) ^ 2)
      (2 * ((cfg y).ent j 0 - (cfg y).ent i 0) * ((vf y).ent j 0 - (vf y).ent i 0) +
        2 * ((cfg y).ent j 1 - (cfg y).ent i 1) * ((vf y).ent j 1 - (vf y).ent i 1)) y := by
    have h1 := ((hv j 0).sub (hv i 0)).pow 2
    have h2 := ((hv j 1).sub (hv i 1)).pow 2
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.sub_apply]
    norm_num
    try ring
  have hpos : 0 < ((cfg y).cx j - (cfg y).cx i) ^ 2 + ((cfg y).cy j - (cfg y).cy i) ^ 2 :=
    Real.sqrt_pos.mp hd
  have hq := hQ.sqrt hpos.ne'
  have hs : cdist (cfg y) i j ≠ 0 := hd.ne'
  unfold rho1
  unfold cdist at hs ⊢
  refine hq.congr_deriv ?_
  unfold V9.cx V9.cy at hs ⊢
  field_simp
  try ring

theorem hasDerivAt_rho1 {cfg vf : ℝ → V9 ℝ} {a : V9 ℝ} {τ : ℝ} (i j : Fin 3)
    (hv : ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf τ).ent i c) τ)
    (ha : ∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ)
    (hd : 0 < cdist (cfg τ) i j) :
    HasDerivAt (fun y => rho1 (cfg y) (vf y) i j) (rho2 (cfg τ) (vf τ) a i j) τ := by
  have hN := (((hv j 0).sub (hv i 0)).mul ((ha j 0).sub (ha i 0))).add
    (((hv j 1).sub (hv i 1)).mul ((ha j 1).sub (ha i 1)))
  have hρ := hasDerivAt_cdist_comp (cfg := cfg) (vf := vf) i j hv hd
  have h := hN.div hρ hd.ne'
  unfold rho1 rho2
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  unfold rho1 V9.cx V9.cy
  ring

/-! ## The real Hessian -/

/-- The unit vector from `cᵢ` to `cⱼ`, entry `c` (`0`: `x`, otherwise `y`). -/
def uR (x : V9 ℝ) (i j c : Fin 3) : ℝ :=
  if c.val = 0 then (x.cx j - x.cx i) / cdist x i j else (x.cy j - x.cy i) / cdist x i j

/-- The centre block of the Hessian: `A_dd u uᵀ + (∂A/∂d)(I - u uᵀ)/d`. -/
def ER (x : V9 ℝ) (i j c c' : Fin 3) : ℝ :=
  Lens.hDD (x.rr i) (x.rr j) (cdist x i j) * (uR x i j c * uR x i j c') +
    -(2 * trH (cdist x i j) (x.rr i) (x.rr j)) *
      (((if c = c' then 1 else 0) - uR x i j c * uR x i j c') / cdist x i j)

/-- The sign `-1` for the disc `i`. -/
def sgR (i a : Fin 3) (r : ℝ) : ℝ := if a = i then -r else r

/-- The Hessian of `lens rᵢ rⱼ |cᵢ - cⱼ|` in the nine coordinates, in the layout of `lensH9`. -/
def HrL (x : V9 ℝ) (i j : Fin 3) : V9 (V9 ℝ) :=
  V9.ofFn fun a b => V9.ofFn fun a' b' =>
    if (a = i ∨ a = j) ∧ (a' = i ∨ a' = j) then
      if b.val = 2 ∧ b'.val = 2 then
        (if a = i ∧ a' = i then Lens.hAA (x.rr i) (x.rr j) (cdist x i j)
          else if a = j ∧ a' = j then Lens.hBB (x.rr i) (x.rr j) (cdist x i j)
          else Lens.hAB (x.rr i) (x.rr j) (cdist x i j))
      else if b.val = 2 then sgR i a' ((if a = i then Lens.hAD (x.rr i) (x.rr j) (cdist x i j)
          else Lens.hBD (x.rr i) (x.rr j) (cdist x i j)) * uR x i j b')
      else if b'.val = 2 then sgR i a ((if a' = i then Lens.hAD (x.rr i) (x.rr j) (cdist x i j)
          else Lens.hBD (x.rr i) (x.rr j) (cdist x i j)) * uR x i j b)
      else sgR i a (sgR i a' (ER x i j b b'))
    else 0

theorem HrL_symm (x : V9 ℝ) {i j : Fin 3} (hij : i ≠ j) (a b a' b' : Fin 3) :
    ((HrL x i j).ent a b).ent a' b' = ((HrL x i j).ent a' b').ent a b := by
  unfold HrL
  simp only [ent_ofFn9]
  have hE : ER x i j b b' = ER x i j b' b := by
    unfold ER
    by_cases h : b = b'
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  by_cases hb : b.val = 2 <;> by_cases hb' : b'.val = 2 <;>
    by_cases ha : a = i <;> by_cases ha' : a' = i <;> by_cases hja : a = j <;> by_cases hja' : a' = j <;>
    simp_all [sgR] <;> ring

/-! ## The entries of `lensH9` enclose `HrL` -/

theorem lensUc_encl {u : Ival α × Ival α} {x : V9 ℝ} {i j : Fin 3}
    (h1 : Encl u.1 ((x.cx j - x.cx i) / cdist x i j)) (h2 : Encl u.2 ((x.cy j - x.cy i) / cdist x i j))
    (c : Fin 3) : Encl (lensUc u c) (uR x i j c) := by
  unfold lensUc uR; split_ifs
  · exact h1
  · exact h2

theorem lensSg_encl {I : Ival α} {r : ℝ} (h : Encl I r) (i a : Fin 3) :
    Encl (lensSg i a I) (sgR i a r) := by
  unfold lensSg sgR; split_ifs
  · exact h.neg
  · exact h

theorem lensEnt_encl {H : TSPCheckL2.Gap2.LensJ.LHess α} {u : Ival α × Ival α} {Lr dI : Ival α}
    {x : V9 ℝ} {i j : Fin 3} (hH : Lens.HessEncl H (x.rr i) (x.rr j) (cdist x i j))
    (h1 : Encl u.1 ((x.cx j - x.cx i) / cdist x i j)) (h2 : Encl u.2 ((x.cy j - x.cy i) / cdist x i j))
    (hL : Encl Lr (-(2 * trH (cdist x i j) (x.rr i) (x.rr j)))) (hd : Encl dI (cdist x i j))
    (a b a' b' : Fin 3) :
    Encl (lensEnt H u Lr dI i j a b a' b') (((HrL x i j).ent a b).ent a' b') := by
  obtain ⟨hdd, hda, hdb, haa, hab, hbb⟩ := hH
  have hu := lensUc_encl h1 h2
  have hE : ∀ c c', Encl (lensE H.dd Lr dI u c c') (ER x i j c c') := by
    intro c c'
    unfold lensE ER
    have hp := (hu c).mul (hu c')
    have hdl : Encl (if c = c' then Ival.one else Ival.zero : Ival α) (if c = c' then 1 else 0) := by
      split_ifs
      · exact Encl.one
      · exact Encl.zero
    exact (hdd.mul hp).add (hL.mul ((hdl.sub hp).div hd))
  unfold lensEnt HrL
  rw [ent_ofFn9, ent_ofFn9]
  split_ifs
  all_goals first
    | exact haa | exact hbb | exact hab | exact Encl.zero
    | exact lensSg_encl (hda.mul (hu _)) _ _ | exact lensSg_encl (hdb.mul (hu _)) _ _
    | exact lensSg_encl (lensSg_encl (hE _ _) _ _) _ _

/-- **The entries of `lensH9` enclose the lens Hessian** at every point of a box whose pair `(i, j)`
crosses. -/
theorem lensH9_encl {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (hPB : (allPairB B).get i j = pairB B i j) (hO : OrEncl B x i j)
    (hok : (lensH9 B i j).2 = true) (a b a' b' : Fin 3) :
    Encl (((lensH9 B i j).1.ent a b).ent a' b') (((HrL x i j).ent a b).ent a' b') := by
  unfold lensH9 at hok ⊢
  simp only [hPB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok ⊢
  obtain ⟨⟨⟨⟨hfl, hreg⟩, hdok⟩, hiok⟩, hjok⟩ := hok
  rw [ent_ofFn9, ent_ofFn9]
  obtain ⟨-, -, u1, u2, -, hh, -⟩ := hO
  have hd := (pairB_sound hx i j).2.2
  have hri : Encl (B.rr i) (x.rr i) := hx i 2
  have hrj : Encl (B.rr j) (x.rr j) := hx j 2
  have hH := Lens.lensHessIv_sound (hri.fin_lo hiok) (hri.fin_hi hiok) (hrj.fin_lo hjok)
    (hrj.fin_hi hjok) hfl (Real.sqrt_nonneg _) (fun _ => hd.lo_le hdok) (hd.le_hi hdok)
    ⟨hri.lo_le hiok, hri.le_hi hiok⟩ ⟨hrj.lo_le hjok, hrj.le_hi hjok⟩
  have hE : Lens.HessEncl (TSPCheckL2.Gap2.LensJ.lensHessIv (pairB B i j).d.lo (pairB B i j).d.hi
      (B.rr i).lo (B.rr i).hi (B.rr j).lo (B.rr j).hi).2 (x.rr i) (x.rr j) (cdist x i j) := by
    rcases hH with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [hreg] at h; exact absurd h (by decide)
    · rw [hreg] at h; exact absurd h (by decide)
    · rw [hreg] at h; exact absurd h (by decide)
    · exact h
  exact lensEnt_encl hE u1 u2 (encl_two.mul hh).neg hd a b a' b'

/-! ## The derivatives along a curve -/

theorem lens_first_eq (x v : V9 ℝ) {i j : Fin 3} (hij : i < j)
    (hc : Cross (cdist x i j) (x.rr i) (x.rr j)) :
    lensD1 (x.rr i) (x.rr j) (cdist x i j) (v.rr i) (v.rr j) (rho1 x v i j) =
      ∑ i', ∑ c, (gL x i j).ent i' c * v.ent i' c := by
  have hd : cdist x i j ≠ 0 := hc.1.ne'
  have hK : trK (cdist x i j) (x.rr i) (x.rr j) = lensP (x.rr i) (x.rr j) (cdist x i j) :=
    trK_eq_lensP hc
  have hA1 : lensAng (x.rr i) (x.rr j) (cdist x i j) =
      Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j)) := rfl
  have hA2 : lensAng (x.rr j) (x.rr i) (cdist x i j) =
      Real.arccos (trGam (cdist x i j) (x.rr j) (x.rr i)) := rfl
  simp only [lensD1, rho1, gL, trH]
  rw [hK, hA1, hA2]
  generalize Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j)) = A1
  generalize Real.arccos (trGam (cdist x i j) (x.rr j) (x.rr i)) = A2
  generalize √(lensP (x.rr i) (x.rr j) (cdist x i j)) = Q
  generalize cdist x i j = d at hd ⊢
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.sum_univ_three, ent_ofFn9, V9.rr, V9.cx, V9.cy] <;> field_simp <;> ring

theorem ER_one_zero (x : V9 ℝ) (i j : Fin 3) : ER x i j 1 0 = ER x i j 0 1 := by
  unfold ER; simp; ring

/-- The quadratic form of `HrL` through its blocks. -/
theorem quad_HrL (x v : V9 ℝ) {i j : Fin 3} (hij : i < j) :
    quad (HrL x i j) v =
      Lens.hAA (x.rr i) (x.rr j) (cdist x i j) * v.rr i ^ 2 +
      Lens.hBB (x.rr i) (x.rr j) (cdist x i j) * v.rr j ^ 2 +
      2 * Lens.hAB (x.rr i) (x.rr j) (cdist x i j) * v.rr i * v.rr j +
      2 * Lens.hAD (x.rr i) (x.rr j) (cdist x i j) * v.rr i *
        (uR x i j 0 * (v.cx j - v.cx i) + uR x i j 1 * (v.cy j - v.cy i)) +
      2 * Lens.hBD (x.rr i) (x.rr j) (cdist x i j) * v.rr j *
        (uR x i j 0 * (v.cx j - v.cx i) + uR x i j 1 * (v.cy j - v.cy i)) +
      (ER x i j 0 0 * (v.cx j - v.cx i) ^ 2 + 2 * ER x i j 0 1 * (v.cx j - v.cx i) * (v.cy j - v.cy i) +
        ER x i j 1 1 * (v.cy j - v.cy i) ^ 2) := by
  unfold quad HrL sgR
  generalize Lens.hAA (x.rr i) (x.rr j) (cdist x i j) = hAA
  generalize Lens.hBB (x.rr i) (x.rr j) (cdist x i j) = hBB
  generalize Lens.hAB (x.rr i) (x.rr j) (cdist x i j) = hAB
  generalize Lens.hAD (x.rr i) (x.rr j) (cdist x i j) = hAD
  generalize Lens.hBD (x.rr i) (x.rr j) (cdist x i j) = hBD
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.sum_univ_three, ent_ofFn9, V9.rr, V9.cx, V9.cy, ER_one_zero] <;> ring

/-- The centre block summed against `Δv`. -/
theorem sum_ER (x v : V9 ℝ) (i j : Fin 3) :
    ER x i j 0 0 * (v.cx j - v.cx i) ^ 2 + 2 * ER x i j 0 1 * (v.cx j - v.cx i) * (v.cy j - v.cy i) +
        ER x i j 1 1 * (v.cy j - v.cy i) ^ 2 =
      Lens.hDD (x.rr i) (x.rr j) (cdist x i j) *
          (uR x i j 0 * (v.cx j - v.cx i) + uR x i j 1 * (v.cy j - v.cy i)) ^ 2 +
        -(2 * trH (cdist x i j) (x.rr i) (x.rr j)) *
          (((v.cx j - v.cx i) ^ 2 + (v.cy j - v.cy i) ^ 2 -
            (uR x i j 0 * (v.cx j - v.cx i) + uR x i j 1 * (v.cy j - v.cy i)) ^ 2) / cdist x i j) := by
  unfold ER
  simp only [Fin.isValue, if_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  norm_num
  ring

theorem lens_second_eq (x v a : V9 ℝ) {i j : Fin 3} (hij : i < j)
    (hc : Cross (cdist x i j) (x.rr i) (x.rr j)) :
    lensHq (x.rr i) (x.rr j) (cdist x i j) (v.rr i) (v.rr j) (rho1 x v i j) +
        lensD1 (x.rr i) (x.rr j) (cdist x i j) (a.rr i) (a.rr j) (rho2 x v a i j) =
      quad (HrL x i j) v + ∑ i', ∑ c, (gL x i j).ent i' c * a.ent i' c := by
  have hd : cdist x i j ≠ 0 := hc.1.ne'
  have hK : trK (cdist x i j) (x.rr i) (x.rr j) = lensP (x.rr i) (x.rr j) (cdist x i j) :=
    trK_eq_lensP hc
  have hg := lens_first_eq x a hij hc
  rw [quad_HrL x v hij, sum_ER, ← hg, Lens.lensHq_eq]
  simp only [lensD1, rho2, rho1, uR, trH, Fin.isValue]
  norm_num
  rw [hK]
  generalize lensAng (x.rr i) (x.rr j) (cdist x i j) = A1
  generalize lensAng (x.rr j) (x.rr i) (cdist x i j) = A2
  generalize √(lensP (x.rr i) (x.rr j) (cdist x i j)) = Q
  generalize cdist x i j = d at hd ⊢
  field_simp
  ring

/-- **First and second derivatives of the area along a curve in a lens box.** -/
theorem lensD2 {B : V9 (Ival α)} {i j : Fin 3} (hij : i < j) (hrel : (pairB B i j).rel = relCross)
    (hA : ∀ y, InBox B y → triArea y = lens (y.rr i) (y.rr j) (cdist y i j))
    {cfg vf : ℝ → V9 ℝ} {a : V9 ℝ} {τ : ℝ}
    (hbox : ∀ᶠ y in 𝓝 τ, InBox B (cfg y))
    (hv : ∀ᶠ y in 𝓝 τ, ∀ i c, HasDerivAt (fun s => (cfg s).ent i c) ((vf y).ent i c) y)
    (ha : ∀ i c, HasDerivAt (fun y => (vf y).ent i c) (a.ent i c) τ) :
    HasDerivAt (fun y => triArea (cfg y))
        (∑ i', ∑ c, (gL (cfg τ) i j).ent i' c * (vf τ).ent i' c) τ ∧
      HasDerivAt (fun y => deriv (fun s => triArea (cfg s)) y)
        (quad (HrL (cfg τ) i j) (vf τ) + ∑ i', ∑ c, (gL (cfg τ) i j).ent i' c * a.ent i' c) τ := by
  have hcr : ∀ᶠ y in 𝓝 τ, Cross (cdist (cfg y) i j) ((cfg y).rr i) ((cfg y).rr j) :=
    hbox.mono fun y hy => cross_of_rel hy hrel
  have hs : ∀ᶠ y in 𝓝 τ, HasDerivAt (fun z => (cfg z).rr i) ((vf y).rr i) y :=
    hv.mono fun y h => h i 2
  have ht : ∀ᶠ y in 𝓝 τ, HasDerivAt (fun z => (cfg z).rr j) ((vf y).rr j) y :=
    hv.mono fun y h => h j 2
  have hρ : ∀ᶠ y in 𝓝 τ, HasDerivAt (fun z => cdist (cfg z) i j) (rho1 (cfg y) (vf y) i j) y :=
    (hv.and hcr).mono fun y h => hasDerivAt_cdist_comp i j h.1 h.2.1
  have hρ1 := hasDerivAt_rho1 (a := a) i j hv.self_of_nhds ha hcr.self_of_nhds.1
  obtain ⟨h1, h2⟩ := hasDerivAt_lens_comp_two (s1 := fun y => (vf y).rr i)
    (t1 := fun y => (vf y).rr j) (ρ1 := fun y => rho1 (cfg y) (vf y) i j) hs ht hρ (ha i 2)
    (ha j 2) hρ1 (lensCross_of_cross hcr.self_of_nhds)
  have heq : ∀ᶠ y in 𝓝 τ,
      triArea (cfg y) = lens ((cfg y).rr i) ((cfg y).rr j) (cdist (cfg y) i j) :=
    hbox.mono fun y hy => hA _ hy
  constructor
  · refine (h1.self_of_nhds.congr_of_eventuallyEq heq).congr_deriv ?_
    exact lens_first_eq _ _ hij hcr.self_of_nhds
  · have hdd : (fun y => deriv (fun s => triArea (cfg s)) y) =ᶠ[𝓝 τ]
        fun y => lensD1 ((cfg y).rr i) ((cfg y).rr j) (cdist (cfg y) i j) ((vf y).rr i)
          ((vf y).rr j) (rho1 (cfg y) (vf y) i j) := by
      filter_upwards [heq.eventually_nhds, h1] with y hy hy1
      exact (hy1.congr_of_eventuallyEq hy).deriv
    refine (h2.congr_of_eventuallyEq hdd).congr_deriv ?_
    exact lens_second_eq _ _ _ hij hcr.self_of_nhds

end T3

end Gap2

end

end TSPConstantL2
