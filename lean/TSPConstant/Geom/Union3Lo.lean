/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union4
import TSPConstant.Geom.Union4.Check
import TSPCheck.Geom.Union3Lo

/-!
# Lower bounds of the areas of unions of three disks

Owned by WP-N12b: the soundness of `TSPCheck/Geom/Union3Lo.lean` for every model
`TSPConstant.DirArithModel` of a `TSPCheck.DirArith` instance (Lemma A.2, `lem:union`,
paper:4122-4192, in the cases that WP-N8b's certificates prove, and the free areas of Lemma 8.17,
`lem:freeexact`).

* `interC_sound`: the first component of `Union3Lo.interC ds` encloses the area of the
  intersection of the disks `ds` (WP-N8b's `prune_sound`, `generalIv_sound`, `fallbackIv_sound`);
* `sdiff2C_sound`: `Union3Lo.sdiff2C dk da db` encloses `|B_k \ (B_a ∪ B_b)|` (inclusion and
  exclusion, `WP_N8b.area_diff_union`); `lens2S_sound`, `sdiff2S_sound`: the same with the lens
  ends that a `Lens.Side` asks for;
* `union3C_sound`: `Union3Lo.union3C d1 d2 d3` encloses `|B₁ ∪ B₂ ∪ B₃|` (`WP_N8.area_union3`);
* `exactOK_spec`: the exactness test gives `val zeroDn = 0` and `val oneDn = 1`;
* `union3LoHi_sound`, `union3Lo_sound`: the union of `B((0,0), r1)`, `B((1,0), r2)`,
  `B((cx,cy), r3)`, both ends and the lower bound.

All declarations are in the namespace `TSPConstant.WP_N12b`.
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N12b

open BHHBounds (Pt)
open TSPCheck TSPCheck.Union4 TSPCheck.Union3Lo DirArithModel WP_N8b

variable {α : Type} [DirArith α] [DirArithModel α]

theorem interS_three (d1 d2 d3 : Dk α) : interS [d1, d2, d3] = dsk d1 ∩ dsk d2 ∩ dsk d3 := by
  ext z
  simp only [interS, mem_ofPred_eq, mem_inter_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  tauto

/-- **The triple intersection with its exactness flag**: the first component of `interC ds`
encloses the area of the intersection of the disks `ds` (radii nonnegative). -/
theorem interC_sound {ds : List (Dk α)} (hr : ∀ d ∈ ds, 0 ≤ val d.r) :
    Encl (interC ds).1 (area (interS ds)) := by
  unfold interC
  obtain ⟨hP, hPm⟩ := prune_sound ds.length ds
  split
  · exact Encl.of_not_ok rfl
  · rename_i d hd
    rw [← hP, hd, interS_one]
    exact diskIv_sound _ (hr _ (hPm _ (by rw [hd]; exact List.mem_cons_self)))
  · rename_i d e hd
    rw [← hP, hd, interS_two]
    exact lens2_sound _ _
  · dsimp only
    split_ifs
    · rw [← hP]
      exact generalIv_sound fun d hd => hr d (hPm d hd)
    · exact fallbackIv_sound ds

theorem radOK_spec {d1 d2 d3 : Dk α} (h : radOK d1 d2 d3 = true) :
    0 ≤ val d1.r ∧ 0 ≤ val d2.r ∧ 0 ≤ val d3.r := by
  simp only [radOK, Bool.and_eq_true] at h
  exact ⟨(isNonneg_sound h.1.1).2, (isNonneg_sound h.1.2).2, (isNonneg_sound h.2).2⟩

/-- **The area of a disk outside two other disks**: `sdiff2C dk da db` encloses
`|B_k \ (B_a ∪ B_b)| = π r_k² - |B_k ∩ B_a| - |B_k ∩ B_b| + |B_k ∩ B_a ∩ B_b|`. -/
theorem sdiff2C_sound (dk da db : Dk α) :
    Encl (sdiff2C dk da db).1 (area (dsk dk \ (dsk da ∪ dsk db))) := by
  unfold sdiff2C
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3⟩ := radOK_spec hok.2
  have hI := interC_sound (ds := [dk, da, db]) (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [h1, h2, h3])
  rw [interS_three] at hI
  have hv := (((diskIv_sound dk h1).sub (lens2_sound dk da)).sub (lens2_sound dk db)).add hI
  have e := area_diff_union (WP_N3a.measurableSet_cdisk (ctr dk) (val dk.r))
    (WP_N3a.measurableSet_cdisk (ctr da) (val da.r))
    (WP_N3a.measurableSet_cdisk (ctr db) (val db.r)) (WP_N3a.volume_cdisk_ne_top _ _)
  have hv' := hv.congr (show area (dsk dk) - area (dsk dk ∩ dsk da) - area (dsk dk ∩ dsk db) +
      area (dsk dk ∩ dsk da ∩ dsk db) = area (dsk dk \ (dsk da ∪ dsk db)) by
    simp only [dsk] at e ⊢
    rw [e])
  exact ⟨hv'.lo_le hok.1, hv'.le_hi hok.1⟩

/-- WP-N3a's lens enclosure with the ends that `side` asks for encloses the lens area. -/
theorem lens2S_sound (side : Lens.Side) (d e : Dk α) :
    Encl (lens2S side d e) (area (dsk d ∩ dsk e)) := by
  refine (Lens.lensSide_sound side (pt_sound d.r) (pt_sound e.r) (d2Iv_sound d e).sqrt).congr ?_
  rw [dsk, dsk, area_cdisk_inter, BHHBounds.euclidDist_symm]
  rfl

/-- **The area of a disk outside two other disks with the lens ends of `side`**:
`sdiff2S side dk da db` encloses `|B_k \ (B_a ∪ B_b)|`. -/
theorem sdiff2S_sound (side : Lens.Side) (dk da db : Dk α) :
    Encl (sdiff2S side dk da db).1 (area (dsk dk \ (dsk da ∪ dsk db))) := by
  unfold sdiff2S
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3⟩ := radOK_spec hok.2
  have hI := interC_sound (ds := [dk, da, db]) (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [h1, h2, h3])
  rw [interS_three] at hI
  have hv := (((diskIv_sound dk h1).sub (lens2S_sound side dk da)).sub
    (lens2S_sound side dk db)).add hI
  have e := area_diff_union (WP_N3a.measurableSet_cdisk (ctr dk) (val dk.r))
    (WP_N3a.measurableSet_cdisk (ctr da) (val da.r))
    (WP_N3a.measurableSet_cdisk (ctr db) (val db.r)) (WP_N3a.volume_cdisk_ne_top _ _)
  have hv' := hv.congr (show area (dsk dk) - area (dsk dk ∩ dsk da) - area (dsk dk ∩ dsk db) +
      area (dsk dk ∩ dsk da ∩ dsk db) = area (dsk dk \ (dsk da ∪ dsk db)) by
    simp only [dsk] at e ⊢
    rw [e])
  exact ⟨hv'.lo_le hok.1, hv'.le_hi hok.1⟩

/-- **The area of a union of three disks**: `union3C d1 d2 d3` encloses `|B₁ ∪ B₂ ∪ B₃|`. -/
theorem union3C_sound (d1 d2 d3 : Dk α) :
    Encl (union3C d1 d2 d3).1 (area (dsk d1 ∪ dsk d2 ∪ dsk d3)) := by
  unfold union3C
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3⟩ := radOK_spec hok.2
  have hI := interC_sound (ds := [d1, d2, d3]) (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [h1, h2, h3])
  rw [interS_three] at hI
  have hv := ((((((diskIv_sound d1 h1).add (diskIv_sound d2 h2)).add (diskIv_sound d3 h3)).sub
    (lens2_sound d1 d2)).sub (lens2_sound d1 d3)).sub (lens2_sound d2 d3)).add hI
  have e := WP_N8.area_union3 (A := cdisk (ctr d1) (val d1.r))
    (WP_N3a.measurableSet_cdisk (ctr d2) (val d2.r))
    (WP_N3a.measurableSet_cdisk (ctr d3) (val d3.r)) (WP_N3a.volume_cdisk_ne_top _ _)
    (WP_N3a.volume_cdisk_ne_top _ _) (WP_N3a.volume_cdisk_ne_top _ _)
  have hv' := hv.congr (show area (dsk d1) + area (dsk d2) + area (dsk d3) -
      area (dsk d1 ∩ dsk d2) - area (dsk d1 ∩ dsk d3) - area (dsk d2 ∩ dsk d3) +
      area (dsk d1 ∩ dsk d2 ∩ dsk d3) = area (dsk d1 ∪ dsk d2 ∪ dsk d3) by
    simp only [dsk] at e ⊢
    rw [e])
  exact ⟨hv'.lo_le hok.1, hv'.le_hi hok.1⟩

/-- **The exactness test**: `exactOK` gives `val zeroDn = 0` and `val oneDn = 1`. -/
theorem exactOK_spec (h : exactOK α = true) :
    val (DirArith.zeroDn : α) = 0 ∧ val (DirArith.oneDn : α) = 1 := by
  simp only [exactOK, Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨f0u, f0d, l0⟩ := leFin_sound h0
  obtain ⟨f1u, f1d, l1⟩ := leFin_sound h1
  have a := val_zeroDn_le (α := α) f0d
  have b := zero_le_val_zeroUp (α := α) f0u
  have c := val_oneDn_le (α := α) f1d
  have d := one_le_val_oneUp (α := α) f1u
  constructor <;> linarith

/-- **The union of three disks of a triangle `(0,0), (1,0), (cx,cy)`**: `union3LoHi` encloses
the area of `B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)`. -/
theorem union3LoHi_sound (cx cy r1 r2 r3 : α) :
    Encl (union3LoHi cx cy r1 r2 r3).1 (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪ cdisk (val cx, val cy) (val r3))) := by
  unfold union3LoHi
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨e0, e1⟩ := exactOK_spec hok.2
  have h := union3C_sound (⟨DirArith.zeroDn, DirArith.zeroDn, r1⟩ : Dk α)
    ⟨DirArith.oneDn, DirArith.zeroDn, r2⟩ ⟨cx, cy, r3⟩
  simp only [dsk, ctr, e0, e1] at h
  exact ⟨h.lo_le hok.1, h.le_hi hok.1⟩

/-- **Lower bound of the area of a union of three disks** (Lemma A.2 in the certified cases):
`union3Lo cx cy r1 r2 r3` is a lower bound of `|B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)|`. -/
theorem union3Lo_sound (cx cy r1 r2 r3 : α) :
    Elem.Lo (union3Lo cx cy r1 r2 r3) (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪ cdisk (val cx, val cy) (val r3))) := by
  have h := union3LoHi_sound cx cy r1 r2 r3
  intro hok
  exact ⟨h.fin_lo hok, h.lo_le hok⟩

end WP_N12b

end TSPConstant
