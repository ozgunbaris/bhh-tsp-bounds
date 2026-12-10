/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.FreeArea
import TSPConstant.Cert.TSound.Cell
import TSPConstant.Num.GammaSound
import TSPCheck.Lower.T2

/-!
# One open vertex of the check of `T₂`

Helper module of WP-N6 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 8.12 (`prop:cells2`,
paper:1488-1531) with Proposition 8.9 (`prop:scale2`, paper:1414-1442): the numbers of the open
vertex `k` of a cell (`kNum_ok`, `rbarOf_ok`), the union bound (`unionK_sound'`, Proposition 8.12
(iv)), the free areas of Lemma 8.10 at `v_k` (`freeK_sound'`, (v)), the ring bound of Lemma 6.6 at
`v_e` (`ringK_sound'`, (vi)), and the strips (`stripLoop_sound`, (iii)). The primed forms take any
radius at `v_k` and serve Proposition 8.18 as well.
-/
open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

/-! ## Indices and sides -/

theorem nearI_eq (k : Fin 3) : T2.nearI k = nearV k := by fin_cases k <;> rfl

theorem farI_eq (k : Fin 3) : T2.farI k = farV k := by fin_cases k <;> rfl

theorem side_ef (z : Pt) (k : Fin 3) : side z (nearV k) (farV k) = side z (k + 1) (k + 2) := by
  fin_cases k
  · exact TriCell.side_comm z 2 1
  · rfl
  · rfl

theorem side_ek_le_long_e (z : Pt) (k : Fin 3) : side z (nearV k) k ≤ longSide z (nearV k) := by
  fin_cases k
  · exact le_max_left (side z 2 0) (side z 2 1)
  · exact le_max_right (side z 2 0) (side z 2 1)
  · exact le_max_right (side z 0 1) (side z 0 2)

theorem side_fk_le_long_f (z : Pt) (k : Fin 3) : side z (farV k) k ≤ longSide z (farV k) := by
  fin_cases k
  · exact le_max_right (side z 1 2) (side z 1 0)
  · exact le_max_left (side z 0 1) (side z 0 2)
  · exact le_max_left (side z 1 2) (side z 1 0)

theorem side_ef_le_long_f (z : Pt) (k : Fin 3) :
    side z (nearV k) (farV k) ≤ longSide z (farV k) := by
  fin_cases k
  · change side z 2 1 ≤ max (side z 1 2) (side z 1 0)
    rw [TriCell.side_comm z 2 1]
    exact le_max_left _ _
  · change side z 2 0 ≤ max (side z 0 1) (side z 0 2)
    rw [TriCell.side_comm z 2 0]
    exact le_max_right _ _
  · change side z 0 1 ≤ max (side z 1 2) (side z 1 0)
    rw [TriCell.side_comm z 0 1]
    exact le_max_right _ _

theorem side_ek_le_long_k (z : Pt) (k : Fin 3) : side z (nearV k) k ≤ longSide z k := by
  fin_cases k
  · change side z 2 0 ≤ max (side z 0 1) (side z 0 2)
    rw [TriCell.side_comm z 2 0]
    exact le_max_right _ _
  · change side z 2 1 ≤ max (side z 1 2) (side z 1 0)
    rw [TriCell.side_comm z 2 1]
    exact le_max_left _ _
  · change side z 0 2 ≤ max (side z 2 0) (side z 2 1)
    rw [TriCell.side_comm z 0 2]
    exact le_max_left _ _

theorem longSide_nonneg (z : Pt) (v : Fin 3) : 0 ≤ longSide z v :=
  le_max_of_le_left (BHHBounds.euclidDist_nonneg _ _)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

theorem sideEK_encl {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3) :
    Encl (T2.sideEK cd.geo k) (side z (nearV k) k) := by
  fin_cases k
  · exact hg.l02.congr (TriCell.side_comm z 0 2)
  · exact hg.l12.congr (TriCell.side_comm z 1 2)
  · exact hg.l02

theorem maxIv_hi (a b : α) (h : (T2.maxIv a b).ok = true) :
    max (vl a) (vl b) ≤ vl (T2.maxIv a b).hi :=
  (Encl.max (Encl.point a) (Encl.point b)).le_hi h

/-! ## The numbers of an open vertex -/

/-- The facts about the numbers of the open vertex `k` at the point `(z, ζ)` of a cell that the
conditions of Proposition 8.9 need (Proposition 8.12 (i)-(iii), proof, paper:1515-1518). -/
structure KOK (z : Pt) (ζ : ℝ) (k : Fin 3) (N : T2.KNum α) (rb : α) : Prop where
  abar : 2 * ζ + side z (nearV k) (farV k) / kappa0 ≤ vl N.abar
  Ae : max (longSide z (nearV k)) (2 * ζ + side z (nearV k) k / kappa0 - longSide z k) ≤ vl N.Ae
  Af : max (longSide z (farV k)) (2 * ζ + (1 - kappa0) * longSide z k / kappa0) ≤ vl N.Af
  s0 : max (vl N.Ae) (vl N.abar - vl N.Af) ≤ vl N.s0
  muk : longSide z k ≤ vl N.muk
  mlo : vl N.mlo ≤ longSide z k
  rbge : -c0 / (2 * kappa0 * ζ) ≤ vl rb
  rbpos : 0 < vl rb

theorem kNum_ok {κ : α} (hκ : vl κ = kappa0) {zhi : α × Bool} {ζ ζ1 : ℝ}
    (hzhi : Elem.Hi zhi ζ1) (hζ : 0 ≤ ζ) (hζζ : ζ ≤ ζ1) {cd : TriCell.Cell α} {z : Pt}
    (hg : WP_N5.GeoOK cd z) (k : Fin 3) (h : (T2.kNum κ zhi cd.geo k).ok = true) :
    2 * ζ + side z (nearV k) (farV k) / kappa0 ≤ vl (T2.kNum κ zhi cd.geo k).abar ∧
    max (longSide z (nearV k)) (2 * ζ + side z (nearV k) k / kappa0 - longSide z k) ≤
      vl (T2.kNum κ zhi cd.geo k).Ae ∧
    max (longSide z (farV k)) (2 * ζ + (1 - kappa0) * longSide z k / kappa0) ≤
      vl (T2.kNum κ zhi cd.geo k).Af ∧
    max (vl (T2.kNum κ zhi cd.geo k).Ae)
      (vl (T2.kNum κ zhi cd.geo k).abar - vl (T2.kNum κ zhi cd.geo k).Af) ≤
      vl (T2.kNum κ zhi cd.geo k).s0 ∧
    longSide z k ≤ vl (T2.kNum κ zhi cd.geo k).muk ∧
      vl (T2.kNum κ zhi cd.geo k).mlo ≤ longSide z k := by
  have h' := h
  simp only [T2.kNum, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hme⟩, hmf⟩, hmk⟩, hae⟩, haf⟩, hAe⟩, hAf⟩, hsub⟩, hs0⟩ := h'
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hζ1 : 0 ≤ ζ1 := hζ.trans hζζ
  have hlk : Elem.Lo (Elem.chk κ) kappa0 := (Elem.lo_chk κ).mono hκ.le
  have h2 : Elem.Hi (Elem.mulHi (Elem.cUp 2 0) zhi : α × Bool) (2 * ζ1) := by
    have := Elem.hi_mul (Elem.hi_cUp (α := α) 2 0) hzhi (by norm_num) hζ1
    exact this.mono (by norm_num)
  have hMk := WP_N5.muIv_encl hg k
  have hMe : Encl (T.muIv cd.geo (T2.nearI k)) (longSide z (nearV k)) :=
    (WP_N5.muIv_encl hg (T2.nearI k)).congr (by rw [nearI_eq])
  have hMf : Encl (T.muIv cd.geo (T2.farI k)) (longSide z (farV k)) :=
    (WP_N5.muIv_encl hg (T2.farI k)).congr (by rw [farI_eq])
  -- `ā`
  have hA : 2 * ζ + side z (nearV k) (farV k) / kappa0 ≤ vl (T.aBar κ zhi cd.geo k).1 := by
    have h1 : Elem.Hi (T.aBar κ zhi cd.geo k) (2 * ζ1 + side z (k + 1) (k + 2) / kappa0) :=
      Elem.hi_add h2 (Elem.hi_div (Elem.lo_hi_of_encl (WP_N5.sideOpp_encl hg k)).2 hlk
        (WP_N5.side_nonneg z _ _))
    have h3 := (h1 hab).2
    rw [side_ef]
    linarith
  -- `Ā_e`
  have hae' : 2 * ζ + side z (nearV k) k / kappa0 - longSide z k ≤
      vl (T2.aeArg κ zhi cd.geo k).1 := by
    have h1 : Elem.Hi (T2.aeArg κ zhi cd.geo k)
        (2 * ζ1 + side z (nearV k) k / kappa0 - longSide z k) :=
      Elem.hi_sub (Elem.hi_add h2 (Elem.hi_div
        (Elem.lo_hi_of_encl (sideEK_encl hg k)).2 hlk (WP_N5.side_nonneg z _ _)))
        (Elem.lo_hi_of_encl hMk).1
    have h3 := (h1 hae).2
    linarith
  -- `Ā_f`
  have haf' : 2 * ζ + (1 - kappa0) * longSide z k / kappa0 ≤ vl (T2.afArg κ zhi cd.geo k).1 := by
    have hr : Elem.Hi (Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk κ)) (Elem.chk κ) : α × Bool)
        ((1 - kappa0) / kappa0) := by
      have := Elem.hi_div (Elem.hi_sub (Elem.hi_cUp (α := α) 1 0) hlk) hlk (by norm_num; linarith)
      exact this.mono (by norm_num)
    have h1 : Elem.Hi (T2.afArg κ zhi cd.geo k)
        (2 * ζ1 + (1 - kappa0) / kappa0 * longSide z k) :=
      Elem.hi_add h2 (Elem.hi_mul hr (Elem.lo_hi_of_encl hMk).2
        (div_nonneg (by linarith) hκ0.le) (longSide_nonneg z k))
    have h3 := (h1 haf).2
    have e : (1 - kappa0) * longSide z k / kappa0 = (1 - kappa0) / kappa0 * longSide z k := by
      ring
    rw [e]
    linarith
  have hAe' := maxIv_hi _ _ hAe
  have hAf' := maxIv_hi _ _ hAf
  have hs0' := maxIv_hi _ _ hs0
  have hsub' := (Encl.sub (Encl.point (T.aBar κ zhi cd.geo k).1)
    (Encl.point (T2.maxIv (T.muIv cd.geo (T2.farI k)).hi (T2.afArg κ zhi cd.geo k).1).hi)).le_hi
    hsub
  refine ⟨hA, ?_, ?_, ?_, hMk.le_hi hmk, hMk.lo_le hmk⟩
  · exact max_le ((hMe.le_hi hme).trans (le_max_left _ _ |>.trans hAe'))
      (hae'.trans (le_max_right _ _ |>.trans hAe'))
  · exact max_le ((hMf.le_hi hmf).trans (le_max_left _ _ |>.trans hAf'))
      (haf'.trans (le_max_right _ _ |>.trans hAf'))
  · exact (max_le (le_max_left _ _) (hsub'.trans (le_max_right _ _))).trans hs0'

theorem rbarOf_ok {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) {zlo : α × Bool} {ζ0 ζ : ℝ}
    (hzlo : Elem.Lo zlo ζ0) (hζ0 : 0 < ζ0) (hζ : ζ0 < ζ) (h : (T2.rbarOf κ c zlo).2 = true) :
    -c0 / (2 * kappa0 * ζ) ≤ vl (T2.rbarOf κ c zlo).1 ∧ 0 < vl (T2.rbarOf κ c zlo).1 := by
  have hκ0 := kappa0_pos
  have hc0 := c0_neg
  have hk2 := Elem.lo_add ((Elem.lo_chk κ).mono hκ.le) ((Elem.lo_chk κ).mono hκ.le)
  have hden := Elem.lo_mul hk2 hzlo (by linarith) hζ0.le
  have hnum : Elem.Hi (Elem.negB (Elem.chk c)) (-c0) :=
    (Elem.hi_neg (Elem.lo_chk c)).mono (by rw [hc])
  have h2 := ((Elem.hi_div hnum hden (by linarith)) h).2
  have hle : -c0 / (2 * kappa0 * ζ) ≤ -c0 / ((kappa0 + kappa0) * ζ0) := by
    refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
    nlinarith
  have hζp : 0 < ζ := hζ0.trans hζ
  have hpos : 0 < -c0 / (2 * kappa0 * ζ) := div_pos (by linarith) (by positivity)
  exact ⟨hle.trans h2, hpos.trans_le (hle.trans h2)⟩

/-! ## Unions, free areas and rings of an open vertex -/

theorem mem_cdisk_mono {p q : Pt} {r r' : ℝ} (h : q ∈ cdisk p r) (hr : r ≤ r') :
    q ∈ cdisk p r' := le_trans h hr

/-- The union of three disks at the vertices `i, j, l` lies in the union of the disks of radii
`R` at the vertices `0, 1, 2`, when the radii are at most `R`. -/
theorem area_union3_le_unionArea (z : Pt) {i j l : Fin 3} {a b c : ℝ} {R : Fin 3 → ℝ}
    (hi : a ≤ R i) (hj : b ≤ R j) (hl : c ≤ R l) :
    area (cdisk (triV z i) a ∪ cdisk (triV z j) b ∪ cdisk (triV z l) c) ≤
      unionArea (triV z) R := by
  unfold unionArea area
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun m _ =>
    WP_N3a.volume_cdisk_ne_top _ _) (measure_iUnion_fintype_le _ _)) (measure_mono ?_)
  rintro q ((hq | hq) | hq)
  · exact mem_iUnion.2 ⟨i, mem_cdisk_mono hq hi⟩
  · exact mem_iUnion.2 ⟨j, mem_cdisk_mono hq hj⟩
  · exact mem_iUnion.2 ⟨l, mem_cdisk_mono hq hl⟩

/-- **The union bound of an open vertex** (Proposition 8.12 (iv)). -/
theorem unionK_sound' (cd : TriCell.Cell α) (k : Fin 3) (xe xf xk : α) {z : Pt}
    (hz : euclidDist z (vl cd.zx, vl cd.zy) ≤ vl cd.delta) {ρ : ℝ} (hk : ρ ≤ vl xk)
    (h : (T2.unionK cd k xe xf xk).2 = true) :
    U3 z k ρ (vl xe) (vl xf) ≤ vl (T2.unionK cd k xe xf xk).1 ∧
      0 < vl (T2.unionK cd k xe xf xk).1 := by
  have h' := h
  simp only [T2.unionK, Bool.and_eq_true] at h'
  obtain ⟨⟨hr2, hu⟩, hp⟩ := h'
  refine ⟨?_, (Elem.pos_spec hp).2⟩
  set r := T2.radK k xe xf xk with hr
  have h2 := ((Elem.hi_add (Elem.hi_chk r.2.2) (Elem.hi_chk cd.delta)) hr2).2
  have hU := (Union3.union3Hi_triV cd.zx cd.zy cd.delta r.1 r.2.1
    (Elem.addHi (Elem.chk r.2.2) (Elem.chk cd.delta)).1 hz
    (R := fun i => vl (T.sel3 r.1 r.2.1 r.2.2 i)) le_rfl le_rfl h2 hu).2
  refine le_trans ?_ hU
  unfold U3
  fin_cases k
  · exact area_union3_le_unionArea z (R := fun i => vl (T.sel3 r.1 r.2.1 r.2.2 i))
      (i := 2) (j := 1) (l := 0) le_rfl le_rfl hk
  · exact area_union3_le_unionArea z (R := fun i => vl (T.sel3 r.1 r.2.1 r.2.2 i))
      (i := 2) (j := 0) (l := 1) le_rfl le_rfl hk
  · exact area_union3_le_unionArea z (R := fun i => vl (T.sel3 r.1 r.2.1 r.2.2 i))
      (i := 0) (j := 1) (l := 2) le_rfl le_rfl hk

theorem unionK_sound (cd : TriCell.Cell α) (k : Fin 3) (xe xf xk : α) {z : Pt}
    (hz : euclidDist z (vl cd.zx, vl cd.zy) ≤ vl cd.delta) (hk : longSide z k ≤ vl xk)
    (h : (T2.unionK cd k xe xf xk).2 = true) :
    U2 z k (vl xe) (vl xf) ≤ vl (T2.unionK cd k xe xf xk).1 ∧
      0 < vl (T2.unionK cd k xe xf xk).1 :=
  unionK_sound' cd k xe xf xk hz hk h

theorem dist_triV (z : Pt) (i j : Fin 3) : euclidDist (triV z j) (triV z i) = side z i j := by
  rw [side, BHHBounds.euclidDist_symm]

/-- **The free area of an open vertex** (Proposition 8.12 (v), Lemma 8.10): a lower bound of
`Λ(x_e, x_f)`, the area of `B(v_k, μ_k)` outside `B(v_e, x_e) ∪ B(v_f, x_f)`. -/
theorem freeK_sound' {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (xe xf mlo : α) (n : ℕ) (hxe : side z (nearV k) k ≤ vl xe)
    (hxf : side z (farV k) k ≤ vl xf) {ρ : ℝ} (hmlo : vl mlo ≤ ρ) :
    Elem.Lo (T2.freeK cd.geo k xe xf mlo n) (Lam3 z k ρ (vl xe) (vl xf)) := by
  have hl1 : Encl (T.sideP cd.geo k) (euclidDist (triV z (k + 1)) (triV z k)) :=
    (WP_N5.sideP_encl hg k).congr (dist_triV z k (k + 1)).symm
  have hl2 : Encl (T.sideQ cd.geo k) (euclidDist (triV z (k + 2)) (triV z k)) :=
    (WP_N5.sideQ_encl hg k).congr (dist_triV z k (k + 2)).symm
  have hom : Elem.Hi (T.omegaAt cd.geo k) (vAngle (triV z k) (triV z (k + 1)) (triV z (k + 2))) :=
    WP_N5.omegaAt_hi hg k
  have hsub : ∀ (A B : Set Pt), A ∪ B = cdisk (triV z (nearV k)) (vl xe) ∪
      cdisk (triV z (farV k)) (vl xf) →
      area (cdisk (triV z k) (vl mlo) \ (A ∪ B)) ≤ Lam3 z k ρ (vl xe) (vl xf) := by
    intro A B hAB
    rw [hAB]
    refine WP_N3a.area_mono_of_subset_cdisk (p := triV z k) (r := ρ) ?_ sdiff_subset
    exact sdiff_subset_sdiff_left fun q hq => mem_cdisk_mono hq hmlo
  unfold T2.freeK
  fin_cases k
  · refine (FreeArea.freeLo_sound hl1 hl2 hom hxf hxe mlo n).mono (hsub _ _ ?_)
    exact union_comm _ _
  · exact (FreeArea.freeLo_sound hl1 hl2 hom hxe hxf mlo n).mono (hsub _ _ rfl)
  · exact (FreeArea.freeLo_sound hl1 hl2 hom hxe hxf mlo n).mono (hsub _ _ rfl)

theorem freeK_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (xe xf mlo : α) (n : ℕ) (hxe : side z (nearV k) k ≤ vl xe)
    (hxf : side z (farV k) k ≤ vl xf) (hmlo : vl mlo ≤ longSide z k) :
    Elem.Lo (T2.freeK cd.geo k xe xf mlo n) (Lam2 z k (vl xe) (vl xf)) :=
  freeK_sound' hg k xe xf mlo n hxe hxf hmlo

/-- **The ring bound of a strip** (Proposition 8.12 (vi), Lemma 6.6 at `v_e`): a lower bound of
the area of the ring `s < |q - v_e| ≤ sp` outside `B(v_f, b) ∪ B(v_k, μ_k)`. -/
theorem ringK_sound' {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (s sp b mk : α) (hb : side z (nearV k) (farV k) ≤ vl b) (hek : side z (nearV k) k ≤ vl mk)
    {ρ : ℝ} (hmk : ρ ≤ vl mk)
    (hss : vl s ≤ vl sp) (h : (T2.ringK cd.geo k s sp b mk).2 = true) :
    0 ≤ vl (T2.ringK cd.geo k s sp b mk).1 ∧ vl (T2.ringK cd.geo k s sp b mk).1 ≤
      area (annulus (triV z (nearV k)) (vl s) (vl sp) \
        (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) ρ)) := by
  have hR := Ring.stripRingLo_triV (s := s) (s' := sp) (i := T2.nearI k)
    (bj := (T2.ringPair k b mk).1) (bk := (T2.ringPair k b mk).2)
    (WP_N5.sideP_encl hg (T2.nearI k)) (WP_N5.sideQ_encl hg (T2.nearI k))
    (WP_N5.omegaAt_hi hg (T2.nearI k))
  have hmono : ∀ (A B : Set Pt), cdisk (triV z (farV k)) (vl b) ∪
      cdisk (triV z k) ρ ⊆ A ∪ B →
      area (annulus (triV z (nearV k)) (vl s) (vl sp) \ (A ∪ B)) ≤
      area (annulus (triV z (nearV k)) (vl s) (vl sp) \
        (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) ρ)) := by
    intro A B hAB
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top _ _ _)
      (measure_mono sdiff_subset)) (measure_mono (sdiff_subset_sdiff_right hAB))
  unfold T2.ringK
  fin_cases k
  · obtain ⟨h0, h1⟩ := hR hek hb hss h
    refine ⟨h0, h1.trans (hmono _ _ ?_)⟩
    rintro q (hq | hq)
    · exact Or.inr hq
    · exact Or.inl (mem_cdisk_mono hq hmk)
  · obtain ⟨h0, h1⟩ := hR hb hek hss h
    refine ⟨h0, h1.trans (hmono _ _ ?_)⟩
    rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr (mem_cdisk_mono hq hmk)
  · obtain ⟨h0, h1⟩ := hR hb hek hss h
    refine ⟨h0, h1.trans (hmono _ _ ?_)⟩
    rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr (mem_cdisk_mono hq hmk)

theorem ringK_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (s sp b mk : α) (hb : side z (nearV k) (farV k) ≤ vl b) (hmk : longSide z k ≤ vl mk)
    (hss : vl s ≤ vl sp) (h : (T2.ringK cd.geo k s sp b mk).2 = true) :
    0 ≤ vl (T2.ringK cd.geo k s sp b mk).1 ∧ vl (T2.ringK cd.geo k s sp b mk).1 ≤
      area (annulus (triV z (nearV k)) (vl s) (vl sp) \
        (cdisk (triV z (farV k)) (vl b) ∪ cdisk (triV z k) (longSide z k))) :=
  ringK_sound' hg k s sp b mk hb ((side_ek_le_long_k z k).trans hmk) hmk hss h

/-! ## The strips of an open vertex -/

theorem stepAt_spec (d : α) (N : T2.KNum α) (sp : α) (h : (T2.stepAt d N sp).ok = true) :
    vl N.Ae ≤ vl (T2.stepAt d N sp).s ∧ vl (T2.stepAt d N sp).s < vl sp ∧
    max (vl N.abar - vl (T2.stepAt d N sp).s) (vl N.Af) ≤ vl (T2.stepAt d N sp).b := by
  have h' : (Elem.leC N.Ae (T2.stepAt d N sp).s &&
      (Elem.subLo (Elem.chk sp) (Elem.chk (T2.stepAt d N sp).s)).2 &&
      Elem.pos (Elem.subLo (Elem.chk sp) (Elem.chk (T2.stepAt d N sp).s)).1 &&
      (((Ival.point N.abar).sub (Ival.point (T2.stepAt d N sp).s)).max
        (Ival.point N.Af)).ok) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  have e1 := (Elem.leC_spec h1).2.2
  have e2 := ((Elem.lo_sub (Elem.lo_chk sp) (Elem.hi_chk (T2.stepAt d N sp).s)) h2).2
  have e3 := (Elem.pos_spec h3).2
  have hb := Encl.max (Encl.sub (Encl.point N.abar) (Encl.point (T2.stepAt d N sp).s))
    (Encl.point N.Af)
  exact ⟨e1, by linarith, hb.le_hi h4⟩

/-- The contribution of a strip to the value of Proposition 8.9. -/
noncomputable def contrib2 (rb : ℝ) (s : T2Strip) : ℝ :=
  s.L * (Ip 7 s.Ubar rb - Ip 7 (s.Ubar + s.Dlow) rb) + s.Lring * Ip 7 s.Ubar rb

theorem stripTerm_lo {rb U L dA : α} (hU : 0 < vl U) (hL : 0 ≤ vl L) (hd : 0 ≤ vl dA)
    (hrb : 0 ≤ vl rb) :
    Elem.Lo (T2.stripTerm rb U L dA) (vl L * (Ip 7 (vl U) (vl rb) - Ip 7 (vl U + vl dA) (vl rb))) :=
  Elem.lo_mul (Elem.lo_chk L) (Elem.lo_sub (Gamma.ipLo_sound 7 (Elem.hi_chk U) (Elem.hi_chk rb) hU
    hrb) (Gamma.ipHi_sound 7 (Elem.lo_add (Elem.lo_chk U) (Elem.lo_chk dA)) (Elem.lo_chk rb))) hL
    (sub_nonneg.2 (Gamma.Ip_anti_UR 7 hU (by linarith) hrb le_rfl))

/-- The real strips of the loop `T2.stripLoop`, in the same order. -/
noncomputable def stripsR (cd : TriCell.Cell α) (k : Fin 3) (N : T2.KNum α) (rb d : α)
    (nR : ℕ) : ℕ → α → List T2Strip
  | 0, _ => []
  | n + 1, sp =>
    if Elem.leC sp N.Ae then []
    else
      let r := T2.stepAt d N sp
      if r.ok then
        let dA := T2.ringK cd.geo k r.s sp r.b N.muk
        if dA.2 && Elem.pos dA.1 then
          let U := T2.unionK cd k r.s r.b N.muk
          let L := T2.freeK cd.geo k sp r.b N.mlo nR
          let c := T2.stripTerm rb U.1 L.1 dA.1
          (if U.2 && L.2 && Elem.pos L.1 && c.2 && Elem.pos c.1 then
            [⟨vl r.s, vl sp, vl r.b, vl U.1, vl L.1, vl dA.1, 0⟩] else []) ++
            stripsR cd k N rb d nR n r.s
        else stripsR cd k N rb d nR n r.s
      else []

/-- The conditions of `T2Data.Admissible.strip_ok` for one strip. -/
def StripOK2 (z : Pt) (k : Fin 3) (Ae abar Af s0 : ℝ) (s : T2Strip) : Prop :=
  Ae ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ s0 ∧
    max (abar - s.sLo) Af ≤ s.b ∧ U2 z k s.sLo s.b ≤ s.Ubar ∧
    0 ≤ s.L ∧ s.L ≤ Lam2 z k s.sHi s.b ∧
    0 ≤ s.Dlow ∧ s.Dlow ≤ area (annulus (triV z (nearV k)) s.sLo s.sHi \
      (cdisk (triV z (farV k)) s.b ∪ cdisk (triV z k) (longSide z k))) ∧
    0 ≤ s.Lring ∧ s.Lring ≤ area ((annulus (triV z (nearV k)) s.sLo s.sHi ∩
      cdisk (triV z k) (longSide z k)) \ cdisk (triV z (farV k)) s.b)

/-- **Soundness of the strips** of one open vertex (Proposition 8.12 (iii)-(vi) with
Proposition 8.9): every strip satisfies the conditions of Proposition 8.9, the strips are
disjoint, and the loop adds lower bounds of their contributions. -/
theorem stripLoop_sound {cd : TriCell.Cell α} {k : Fin 3} {N : T2.KNum α} {rb d : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KOK z ζ k N rb) (s0r : ℝ) :
    ∀ (n : ℕ) (sp : α), vl sp ≤ s0r →
      (∀ st ∈ stripsR cd k N rb d nR n sp,
        StripOK2 z k (vl N.Ae) (vl N.abar) (vl N.Af) s0r st ∧ st.sHi ≤ vl sp) ∧
      (stripsR cd k N rb d nR n sp).Pairwise
        (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
      ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
        Elem.Lo (T2.stripLoop cd k N rb d nR n sp acc)
          (x + ((stripsR cd k N rb d nR n sp).map (contrib2 (vl rb))).sum) := by
  have hek : side z (nearV k) k ≤ vl N.Ae :=
    (side_ek_le_long_e z k).trans ((le_max_left _ _).trans hK.Ae)
  have hfk : side z (farV k) k ≤ vl N.Af :=
    (side_fk_le_long_f z k).trans ((le_max_left _ _).trans hK.Af)
  have hef : side z (nearV k) (farV k) ≤ vl N.Af :=
    (side_ef_le_long_f z k).trans ((le_max_left _ _).trans hK.Af)
  intro n
  induction n with
  | zero =>
    intro sp _
    simp only [stripsR, T2.stripLoop, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero, true_and]
    exact fun _ _ h => h
  | succ n ih =>
    intro sp hsp
    by_cases hstop : Elem.leC sp N.Ae = true
    · simp only [stripsR, T2.stripLoop, hstop, ↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero, true_and]
      exact fun _ _ h => h
    have hstop' : Elem.leC sp N.Ae = false := by simpa using hstop
    by_cases hok : (T2.stepAt d N sp).ok = true
    swap
    · have hok' : (T2.stepAt d N sp).ok = false := by simpa using hok
      simp only [stripsR, T2.stripLoop, hstop', hok', Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, List.map_nil,
        List.sum_nil, add_zero, true_and]
      exact fun _ _ h => h
    obtain ⟨hs1, hs2, hb1⟩ := stepAt_spec d N sp hok
    set r := T2.stepAt d N sp with hr
    have hsr : vl r.s ≤ s0r := by linarith
    obtain ⟨ihA, ihB, ihC⟩ := ih r.s hsr
    have hbf : vl N.Af ≤ vl r.b := (le_max_right _ _).trans hb1
    set dA := T2.ringK cd.geo k r.s sp r.b N.muk with hdA
    by_cases hd : (dA.2 && Elem.pos dA.1) = true
    swap
    · have hd' : (dA.2 && Elem.pos dA.1) = false := by simpa using hd
      have eL : stripsR cd k N rb d nR (n + 1) sp = stripsR cd k N rb d nR n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      have eM : ∀ acc, T2.stripLoop cd k N rb d nR (n + 1) sp acc =
          T2.stripLoop cd k N rb d nR n r.s acc := by
        intro acc
        simp only [T2.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      rw [eL]
      refine ⟨fun st hst => ⟨(ihA st hst).1, (ihA st hst).2.trans hs2.le⟩, ihB, ?_⟩
      intro acc x hx
      rw [eM]
      exact ihC acc x hx
    have hd2 := hd
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hD0, hD1⟩ := ringK_sound hg k r.s sp r.b N.muk (hef.trans hbf) hK.muk hs2.le hd.1
    set U := T2.unionK cd k r.s r.b N.muk with hU
    set L := T2.freeK cd.geo k sp r.b N.mlo nR with hL
    set c := T2.stripTerm rb U.1 L.1 dA.1 with hc
    by_cases hgood : (U.2 && L.2 && Elem.pos L.1 && c.2 && Elem.pos c.1) = true
    swap
    · have hgood' : (U.2 && L.2 && Elem.pos L.1 && c.2 && Elem.pos c.1) = false := by
        simpa using hgood
      have eL : stripsR cd k N rb d nR (n + 1) sp = stripsR cd k N rb d nR n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hU, ← hL, ← hc, hgood', List.nil_append]
      have eM : ∀ acc, T2.stripLoop cd k N rb d nR (n + 1) sp acc =
          T2.stripLoop cd k N rb d nR n r.s acc := by
        intro acc
        simp only [T2.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hU, ← hL, ← hc, hgood']
      rw [eL]
      refine ⟨fun st hst => ⟨(ihA st hst).1, (ihA st hst).2.trans hs2.le⟩, ihB, ?_⟩
      intro acc x hx
      rw [eM]
      exact ihC acc x hx
    set st : T2Strip := ⟨vl r.s, vl sp, vl r.b, vl U.1, vl L.1, vl dA.1, 0⟩ with hst
    have eL : stripsR cd k N rb d nR (n + 1) sp = [st] ++ stripsR cd k N rb d nR n r.s := by
      simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2, ← hU,
        ← hL, ← hc, hgood, hst]
    have eM : ∀ acc, T2.stripLoop cd k N rb d nR (n + 1) sp acc =
        T2.stripLoop cd k N rb d nR n r.s (Elem.addLo acc c) := by
      intro acc
      simp only [T2.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
        ← hU, ← hL, ← hc, hgood]
    have hgood2 := hgood
    simp only [Bool.and_eq_true] at hgood2
    obtain ⟨⟨⟨⟨hUt, hLt⟩, hLp⟩, hct⟩, hcp⟩ := hgood2
    obtain ⟨hUle, hUpos⟩ := unionK_sound cd k r.s r.b N.muk hg.hz hK.muk hUt
    have hLle := ((freeK_sound hg k sp r.b N.mlo nR (hek.trans (by linarith))
      (hfk.trans hbf) hK.mlo) hLt).2
    have hL0 := (Elem.pos_spec hLp).2
    have hCt := stripTerm_lo (rb := rb) (dA := dA.1) hUpos hL0.le hD0 hK.rbpos.le
    have hstOK : StripOK2 z k (vl N.Ae) (vl N.abar) (vl N.Af) s0r st := by
      refine ⟨hs1, hs2, hsp, hb1, hUle, hL0.le, hLle, hD0, hD1, le_rfl, area_nonneg _⟩
    rw [eL]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · rw [List.mem_singleton] at hs
        subst hs
        exact ⟨hstOK, le_rfl⟩
      · exact ⟨(ihA s hs).1, (ihA s hs).2.trans hs2.le⟩
    · refine List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, ihB, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at ha
      subst ha
      refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
      have := (ihA b hb).2
      simp only [Set.mem_Ioc] at ht1 ht2
      simp only [hst] at ht1
      linarith [ht1.1, ht2.2]
    · intro acc x hx
      rw [eM]
      have h1 := ihC (Elem.addLo acc c) (x + contrib2 (vl rb) st) (Elem.lo_add hx
        (by simpa [contrib2, hst] using hCt))
      simpa [List.map_append, List.sum_append, add_assoc] using h1

end WP_N6

end TSPConstant
