/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3Sound.Family
import TSPConstant.Geom.Union3Lo
import TSPConstant.Geom.FreeExact
import TSPCheck.Lower.T3B

/-!
# The free areas of choice (B) in the check of `T₃`

Helper module of WP-N12b for Proposition 8.18 (vii) (`prop:cells3`, paper:1868-1965): the numbers
`L̲`, `R̲` of `TSPCheck.T3B.freeB` (choice (B), Lemma 8.17) are lower bounds of the free areas
`Λ(lo)` and `Λ(hi) - Λ(lo)` of every point `z` of the cell (`freeB_sound`), and so are those of
`TSPCheck.T3B.lrK`, which falls back to WP-N6's choice (A) (`lrKB_sound`, the form of WP-N6's
`lrK_sound`).

* `vdk_dsk`: with the exactness test, the disk records of `T3B.vdk` are the disks of the triangle
  with the vertex `ẑ`;
* `lamHat_sound`: `T3B.lamHat` encloses `Λ̂(ρ) = Lam3 ẑ k ρ x⁺ y⁺`;
* `side_hat_near`, `side_hat_far`: the sides at `v_k` of the triangle with the vertex `ẑ` exceed
  those of the triangle with the vertex `z` by at most `δ` (by `0` for the far side when `k ≠ 2`);
* `freeB_sound`, `lrKB_sound`.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12b

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The disk records of the triangle `(0,0), (1,0), ẑ` are its disks. -/
theorem vdk_dsk (cd : TriCell.Cell α) (h : Union3Lo.exactOK α = true) (i : Fin 3) (r : α) :
    WP_N8b.dsk (T3B.vdk cd i r) = cdisk (triV (vl cd.zx, vl cd.zy) i) (vl r) := by
  obtain ⟨e0, e1⟩ := exactOK_spec h
  fin_cases i <;> simp [T3B.vdk, T.sel3, WP_N8b.dsk, WP_N8b.ctr, triV, e0, e1]

/-- **`Λ̂(ρ)`**: `T3B.lamHat side cd k xp yp ρ` encloses the area of `B(v̂_k, ρ)` outside
`B(v̂_e, x⁺) ∪ B(v̂_f, y⁺)` for the triangle with the vertex `ẑ` of the cell. -/
theorem lamHat_sound (side : Lens.Side) (cd : TriCell.Cell α) (h : Union3Lo.exactOK α = true)
    (k : Fin 3) (xp yp ρ : α) :
    Encl (T3B.lamHat side cd k xp yp ρ).1
      (Lam3 (vl cd.zx, vl cd.zy) k (vl ρ) (vl xp) (vl yp)) := by
  unfold T3B.lamHat
  rw [WP_N6.nearI_eq, WP_N6.farI_eq]
  have h1 := sdiff2S_sound side (T3B.vdk cd k ρ) (T3B.vdk cd (nearV k) xp)
    (T3B.vdk cd (farV k) yp)
  rw [vdk_dsk cd h, vdk_dsk cd h, vdk_dsk cd h] at h1
  exact h1

/-- The near side at `v_k` grows by at most `δ` when `z` moves to `ẑ`. -/
theorem side_hat_near {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3) :
    side zh (nearV k) k ≤ side z (nearV k) k + δ := by
  have hzh : euclidDist zh z ≤ δ := by rw [BHHBounds.euclidDist_symm]; exact hz
  fin_cases k
  · have := BHHBounds.euclidDist_triangle zh z ((0 : ℝ), (0 : ℝ))
    simp only [side, nearV, triV, Fin.zero_eta, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero]
    linarith
  · have := BHHBounds.euclidDist_triangle zh z ((1 : ℝ), (0 : ℝ))
    simp only [side, nearV, triV, Fin.mk_one, Fin.isValue, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    linarith
  · have := BHHBounds.euclidDist_triangle ((0 : ℝ), (0 : ℝ)) z zh
    simp only [side, nearV, triV, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero]
    linarith

/-- The far side at `v_k` grows by at most `δ` (`k = 2`) and does not change (`k = 0, 1`). -/
theorem side_hat_far {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3) :
    side zh (farV k) k ≤ side z (farV k) k + (if k = 2 then δ else 0) := by
  fin_cases k
  · simp [side, farV, triV]
  · simp [side, farV, triV]
  · have := BHHBounds.euclidDist_triangle ((1 : ℝ), (0 : ℝ)) z zh
    simp only [side, farV, triV, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    linarith

/-- The enlarged radii of choice (B). -/
theorem plus_spec {cd : TriCell.Cell α} {k : Fin 3} {xe xf : α}
    (he : (T3B.plusE cd xe).2 = true) (hf : (T3B.plusF cd k xf).2 = true) :
    vl xe + vl cd.delta ≤ vl (T3B.plusE cd xe).1 ∧
      vl xf + (if k = 2 then vl cd.delta else 0) ≤ vl (T3B.plusF cd k xf).1 := by
  refine ⟨((Elem.hi_add (Elem.hi_chk xe) (Elem.hi_chk cd.delta)) he).2, ?_⟩
  unfold T3B.plusF at hf ⊢
  by_cases hk : k = 2
  · subst hk
    simp only [Fin.isValue, Fin.val_two, ↓reduceIte] at hf ⊢
    exact ((Elem.hi_add (Elem.hi_chk xf) (Elem.hi_chk cd.delta)) hf).2
  · have hk' : k.val ≠ 2 := fun h => hk (Fin.ext h)
    simp only [hk', ↓reduceIte, hk, add_zero, Elem.chk] at hf ⊢
    exact le_rfl

/-- **Choice (B) of Proposition 8.18 (vii)** (Lemma 8.17): when certified, the numbers of
`T3B.freeB` are lower bounds of `Λ(lo)` and `Λ(hi) - Λ(lo)` at every point `z` of the cell, for
a bin whose edges at `z` are `lo`, `hi` (`WP_N6.BinGeo`). -/
theorem freeB_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (B : T3.Bin α) {lo hi : ℝ} (hb : WP_N6.BinGeo B lo hi) (xe xf : α)
    (hxe : side z (nearV k) k ≤ vl xe) (hxf : side z (farV k) k ≤ vl xf)
    (hok : (T3B.freeB cd k B.zero B.dIn B.dOut xe xf).2.2 = true) :
    Elem.Lo (T3B.freeB cd k B.zero B.dIn B.dOut xe xf).1 (Lam3 z k lo (vl xe) (vl xf)) ∧
      Elem.Lo (T3B.freeB cd k B.zero B.dIn B.dOut xe xf).2.1
        (Lam3 z k hi (vl xe) (vl xf) - Lam3 z k lo (vl xe) (vl xf)) := by
  set zh : Pt := (vl cd.zx, vl cd.zy)
  have hz := hg.hz
  set xp := T3B.plusE cd xe with hxp
  set yp := T3B.plusF cd k xf with hyp
  have hke0 := side_hat_near hz k
  have hkf0 := side_hat_far hz k
  have hdel : 0 ≤ vl cd.delta := (BHHBounds.euclidDist_nonneg _ _).trans hz
  rcases hb with ⟨hz0, hlo, hhi⟩ | ⟨hz0, hio, σ, hσ, hlo, hhi⟩
  · -- bin `0`
    unfold T3B.freeB at hok ⊢
    simp only [hz0, ↓reduceIte, Bool.and_eq_true] at hok ⊢
    rw [← hxp, ← hyp] at hok ⊢
    obtain ⟨⟨⟨⟨hxp2, hyp2⟩, hex⟩, hook⟩, -⟩ := hok
    obtain ⟨he, hf⟩ := plus_spec (k := k) hxp2 hyp2
    have hO := lamHat_sound .hi cd hex k xp.1 yp.1 B.dOut
    have hA := freeexact_a hz k he hf (vl B.dOut)
    have hmono := WP_N6.Lam3_mono z k hhi (vl xe) (vl xf)
    rw [hlo, WP_N6.Lam3_zero, sub_zero]
    refine ⟨Elem.lo_zLo le_rfl, Elem.lo_max ?_ (Elem.lo_zLo (WP_N6.area_nonneg _))⟩
    intro h
    exact ⟨hO.fin_lo h, (hO.lo_le h).trans (hA.trans hmono)⟩
  · -- a bin `i ≥ 1` (or a low bin)
    unfold T3B.freeB at hok ⊢
    simp only [hz0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok ⊢
    rw [← hxp, ← hyp] at hok ⊢
    obtain ⟨⟨⟨⟨⟨⟨hxp2, hyp2⟩, hex⟩, hook⟩, -⟩, hiok⟩, -⟩ := hok
    obtain ⟨he, hf⟩ := plus_spec (k := k) hxp2 hyp2
    have hO := lamHat_sound .hi cd hex k xp.1 yp.1 B.dOut
    have hI := lamHat_sound .both cd hex k xp.1 yp.1 B.dIn
    have hA := freeexact_a hz k he hf (vl B.dIn)
    have hke : side zh (nearV k) k ≤ vl xp.1 := by linarith
    have hkf : side zh (farV k) k ≤ vl yp.1 := by
      have : (if k = 2 then vl cd.delta else 0) ≤ vl cd.delta := by split_ifs <;> linarith
      by_cases hk : k = 2
      · simp only [hk, ↓reduceIte] at hkf0 hf
        subst hk
        linarith
      · simp only [hk, ↓reduceIte, add_zero] at hkf0 hf
        linarith
    have hB := freeexact_b hz k he hf hke hkf hio hσ
    have hmono := WP_N6.Lam3_mono z k (show lo ≤ hi by rw [hlo, hhi]; linarith) (vl xe) (vl xf)
    have hmono2 := WP_N6.Lam3_mono z k (show vl B.dIn ≤ lo by rw [hlo]; linarith) (vl xe) (vl xf)
    refine ⟨Elem.lo_max ?_ (Elem.lo_zLo (WP_N6.area_nonneg _)),
      Elem.lo_max ?_ (Elem.lo_zLo (by linarith))⟩
    · intro h
      exact ⟨hI.fin_lo h, (hI.lo_le h).trans (hA.trans hmono2)⟩
    · have hlo' : Elem.Lo ((T3B.lamHat .hi cd k xp.1 yp.1 B.dOut).1.lo,
          (T3B.lamHat .hi cd k xp.1 yp.1 B.dOut).1.ok)
          (Lam3 zh k (vl B.dOut) (vl xp.1) (vl yp.1)) :=
        fun h => ⟨hO.fin_lo h, hO.lo_le h⟩
      have hhi' : Elem.Hi ((T3B.lamHat .both cd k xp.1 yp.1 B.dIn).1.hi,
          (T3B.lamHat .both cd k xp.1 yp.1 B.dIn).1.ok)
          (Lam3 zh k (vl B.dIn) (vl xp.1) (vl yp.1)) :=
        fun h => ⟨hI.fin_hi h, hI.le_hi h⟩
      refine (Elem.lo_sub hlo' hhi').mono ?_
      rw [hlo, hhi]
      exact hB

/-- **The free areas of `T3B.lrK`** (Proposition 8.18 (vii), choice (B) where certified and
choice (A) otherwise): the form of WP-N6's `lrK_sound` for the cell `cd` instead of its geometry. -/
theorem lrKB_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (B : T3.Bin α) {lo hi : ℝ} (hb : WP_N6.BinGeo B lo hi) (xe xf : α) (nR : ℕ)
    (hxe : side z (nearV k) k ≤ vl xe) (hxf : side z (farV k) k ≤ vl xf)
    (h1 : (T3B.lrK cd k B xe xf nR).1.2 = true)
    (h2 : (T3B.lrK cd k B xe xf nR).2.2 = true) :
    vl (T3B.lrK cd k B xe xf nR).1.1 ≤ Lam3 z k lo (vl xe) (vl xf) ∧
      vl (T3B.lrK cd k B xe xf nR).2.1 ≤
        Lam3 z k hi (vl xe) (vl xf) - Lam3 z k lo (vl xe) (vl xf) := by
  unfold T3B.lrK at h1 h2 ⊢
  by_cases hB : (T3B.freeB cd k B.zero B.dIn B.dOut xe xf).2.2 = true
  · simp only [hB, ↓reduceIte] at h1 h2 ⊢
    obtain ⟨hL, hR⟩ := freeB_sound hg k B hb xe xf hxe hxf hB
    exact ⟨(hL h1).2, (hR h2).2⟩
  · have hB' : (T3B.freeB cd k B.zero B.dIn B.dOut xe xf).2.2 = false := by simpa using hB
    simp only [hB', Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    exact WP_N6.lrK_sound hg k B hb xe xf nR hxe hxf h1 h2

end WP_N12b

end TSPConstant
