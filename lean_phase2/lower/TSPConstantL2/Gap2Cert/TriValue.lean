/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriLensHess
import TSPConstantL2.Gap2Cert.AtanFastEq
import TSPConstantL2.Gap2Cert.TriMeanCert

/-!
# G12 (iii): value enclosures of the three-disc area

* `inclusion_sound`: the inclusion bounds (`0` or `|Dᵢ ∩ Dⱼ| + |Dᵢ ∩ Dₖ| - |Dᵢ|` below, the smallest
  disc and lens above);
* `eulerIv_sound`: Euler's relation `A = (1/2) Σ (x - q)·g` for a real gradient `g` in `G`;
* `mvSum_sound`: the mean-value form from slopes;
* `cap_sound`, `clampLo_sound`.
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG minA discHi sqOk lensHiP lensLoP bonLo maxStep
  PairB eulerIv midOf pt halfIv mvSum midBox midsIn clampLo discG lensG zeroG twoPiIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Real bounds of the area -/

theorem triArea_nonneg (x : V9 ℝ) : 0 ≤ triArea x := ENNReal.toReal_nonneg

theorem triArea_le_disc (x : V9 ℝ) (i : Fin 3) (hr : 0 ≤ x.rr i) :
    triArea x ≤ Real.pi * x.rr i ^ 2 := by
  have h := measure_mono (μ := volume) (tri_sub_disc x i)
  rw [volume_cdisk _ hr] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

theorem triArea_le_lens (x : V9 ℝ) {i j : Fin 3} (hij : i < j) :
    triArea x ≤ lens (x.rr i) (x.rr j) (cdist x i j) := by
  unfold triArea
  rw [← euclid_csOf]
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact tri3_le_lens _ _ _ _ _ _
  · rw [tri3_comm23]; exact tri3_le_lens _ _ _ _ _ _
  · rw [tri3_comm12, tri3_comm23]; exact tri3_le_lens _ _ _ _ _ _

/-- The three discs in the order `i, j, k`. -/
theorem triArea_perm (x : V9 ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triArea x = area (cdisk (csOf x i) (x.rr i) ∩ cdisk (csOf x j) (x.rr j) ∩
      cdisk (csOf x k) (x.rr k)) := by
  unfold triArea tri3
  congr 1
  ext p
  simp only [mem_inter_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> tauto

/-- **Bonferroni**: `|Dᵢ ∩ Dⱼ| + |Dᵢ ∩ Dₖ| - |Dᵢ| ≤ |Dᵢ ∩ Dⱼ ∩ Dₖ|`. -/
theorem triArea_ge_bon (x : V9 ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hr : 0 ≤ x.rr i) :
    lens (x.rr i) (x.rr j) (cdist x i j) + lens (x.rr i) (x.rr k) (cdist x i k) -
      Real.pi * x.rr i ^ 2 ≤ triArea x := by
  rw [triArea_perm x hij hik hjk]
  set A := cdisk (csOf x i) (x.rr i)
  set Bj := cdisk (csOf x j) (x.rr j)
  set Bk := cdisk (csOf x k) (x.rr k)
  have hA : volume A ≠ ⊤ := volume_cdisk_ne_top _ _
  have fin : ∀ S ⊆ A, volume S ≠ ⊤ := fun S hS => ne_top_of_le_ne_top hA (measure_mono hS)
  have e1 : (A ∩ Bj) ∩ (A ∩ Bk) = A ∩ Bj ∩ Bk := by
    ext p; simp only [mem_inter_iff]; tauto
  have h1 : volume (A ∩ Bj) + volume (A ∩ Bk) ≤ volume A + volume (A ∩ Bj ∩ Bk) := by
    rw [← measure_union_add_inter (A ∩ Bj) ((measurableSet_cdisk' _ _).inter
      (measurableSet_cdisk' _ _)), e1]
    gcongr
    exact union_subset inter_subset_left inter_subset_left
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, fin _ (inter_subset_left.trans
    inter_subset_left)⟩) h1
  rw [ENNReal.toReal_add (fin _ inter_subset_left) (fin _ inter_subset_left),
    ENNReal.toReal_add hA (fin _ (inter_subset_left.trans inter_subset_left))] at h2
  have e2 : (volume (A ∩ Bj)).toReal = lens (x.rr i) (x.rr j) (cdist x i j) := by
    rw [← euclid_csOf]; exact area_cdisk_inter _ _ _ _
  have e3 : (volume (A ∩ Bk)).toReal = lens (x.rr i) (x.rr k) (cdist x i k) := by
    rw [← euclid_csOf]; exact area_cdisk_inter _ _ _ _
  have e4 : (volume A).toReal = Real.pi * x.rr i ^ 2 := by
    rw [volume_cdisk _ hr, ENNReal.toReal_ofReal (by positivity)]
  rw [e2, e3, e4] at h2
  unfold area
  linarith

/-! ## Rounded bounds -/

theorem le_minA' {a b : α} {y : ℝ} (ha : isFin a = true → y ≤ val a)
    (hb : isFin b = true → y ≤ val b) : isFin (minA a b) = true → y ≤ val (minA a b) := by
  rcases minA_eq a b with e | e <;> rw [e]
  · exact ha
  · exact hb

theorem le_discHi {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i : Fin 3}
    (hok : (B.rr i).ok = true) (hsq : sqOk B i = true) (hpi : (Elem.piHi : α × Bool).2 = true) :
    isFin (discHi B i) = true → triArea x ≤ val (discHi B i) := by
  intro hf
  have hri : Encl (B.rr i) (x.rr i) := hx i 2
  have fh := hri.fin_hi hok
  have hh := hri.le_hi hok
  obtain ⟨fp, hp⟩ := Elem.piHi_sound hpi
  unfold sqOk at hsq
  unfold discHi at hf ⊢
  have hsq' : val (B.rr i).hi * val (B.rr i).hi ≤ val (mulUp (B.rr i).hi (B.rr i).hi) :=
    le_mulUp _ _ fh fh hsq
  have hm := le_mulUp _ _ fp hsq hf
  have hsq0 : 0 ≤ val (mulUp (B.rr i).hi (B.rr i).hi) := (mul_self_nonneg _).trans hsq'
  have hpi0 : 0 ≤ Real.pi * val (mulUp (B.rr i).hi (B.rr i).hi) := by positivity
  have hpv : Real.pi * val (mulUp (B.rr i).hi (B.rr i).hi) ≤
      val (Elem.piHi : α × Bool).1 * val (mulUp (B.rr i).hi (B.rr i).hi) :=
    mul_le_mul_of_nonneg_right hp hsq0
  rcases le_or_gt (x.rr i) 0 with h0 | h0
  · rw [triArea_zero_of_rr x i h0]; linarith
  · have h1 := triArea_le_disc x i h0.le
    have h2 : x.rr i ^ 2 ≤ val (B.rr i).hi * val (B.rr i).hi := by nlinarith
    have h3 : Real.pi * x.rr i ^ 2 ≤ Real.pi * val (mulUp (B.rr i).hi (B.rr i).hi) :=
      mul_le_mul_of_nonneg_left (h2.trans hsq') Real.pi_pos.le
    linarith

theorem le_lensHiP {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3} (hij : i < j)
    (hi : (B.rr i).ok = true) (hj : (B.rr j).ok = true) (hd : (pairB B i j).d.ok = true) :
    (lensHiP B i j (pairB B i j)).2 = true → triArea x ≤ val (lensHiP B i j (pairB B i j)).1 := by
  intro h2
  have hri : Encl (B.rr i) (x.rr i) := hx i 2
  have hrj : Encl (B.rr j) (x.rr j) := hx j 2
  have hdd := (pairB_sound hx i j).2.2
  unfold lensHiP at h2 ⊢
  rw [AF.lensHiF_eq] at h2 ⊢
  have hL := TSPConstant.Lens.lensHi_sound (S := x.rr i) (T := x.rr j) (R := cdist x i j)
    (fun _ => ⟨hri.fin_hi hi, hri.le_hi hi⟩) (fun _ => ⟨hrj.fin_hi hj, hrj.le_hi hj⟩)
    (fun _ => ⟨hdd.fin_lo hd, hdd.lo_le hd⟩) h2
  exact (triArea_le_lens x hij).trans hL.2

theorem lensLoP_le {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3} {P : PairB α}
    (hP : Encl P.d (cdist x i j)) (hi : (B.rr i).ok = true) (hj : (B.rr j).ok = true)
    (hd : P.d.ok = true) :
    (lensLoP B i j P).2 = true →
      isFin (lensLoP B i j P).1 = true ∧ val (lensLoP B i j P).1 ≤ lens (x.rr i) (x.rr j) (cdist x i j) := by
  intro h2
  have hri : Encl (B.rr i) (x.rr i) := hx i 2
  have hrj : Encl (B.rr j) (x.rr j) := hx j 2
  unfold lensLoP at h2 ⊢
  rw [AF.lensLoF_eq] at h2 ⊢
  exact TSPConstant.Lens.lensLo_sound (S := x.rr i) (T := x.rr j) (R := cdist x i j)
    (fun _ => ⟨hri.fin_lo hi, hri.lo_le hi⟩) (fun _ => ⟨hrj.fin_lo hj, hrj.lo_le hj⟩)
    (fun _ => ⟨hP.fin_hi hd, hP.le_hi hd⟩) (Real.sqrt_nonneg _) h2

theorem bonLo_le {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j k : Fin 3} {Pj Pk : PairB α}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hPj : Encl Pj.d (cdist x i j)) (hPk : Encl Pk.d (cdist x i k))
    (hok : ∀ m, (B.rr m).ok = true) (hdj : Pj.d.ok = true) (hdk : Pk.d.ok = true)
    (hr : 0 ≤ x.rr i) :
    (bonLo B i Pj Pk j k).2 = true → val (bonLo B i Pj Pk j k).1 ≤ triArea x := by
  intro h2
  unfold bonLo at h2 ⊢
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨⟨⟨hl1, hl2⟩, hfb⟩, hpi⟩, hfa⟩, hfd⟩, hsq⟩ := h2
  obtain ⟨f1, v1⟩ := lensLoP_le hx hPj (hok i) (hok j) hdj hl1
  obtain ⟨f2, v2⟩ := lensLoP_le hx hPk (hok i) (hok k) hdk hl2
  have hD := le_discHi hx (hok i) hsq hpi hfd
  have hdisc : Real.pi * x.rr i ^ 2 ≤ val (discHi B i) := by
    have hri : Encl (B.rr i) (x.rr i) := hx i 2
    obtain ⟨fp, hp⟩ := Elem.piHi_sound hpi
    have fh := hri.fin_hi (hok i)
    have hh := hri.le_hi (hok i)
    unfold sqOk at hsq
    unfold discHi at hfd ⊢
    have hsq' := le_mulUp _ _ fh fh hsq
    have hm := le_mulUp _ _ fp hsq hfd
    have h2 : x.rr i ^ 2 ≤ val (B.rr i).hi * val (B.rr i).hi := by nlinarith
    have hsq0 : 0 ≤ val (mulUp (B.rr i).hi (B.rr i).hi) := (sq_nonneg _).trans (h2.trans hsq')
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hp hsq0]
  have hb := subDn_le_of_le hfa hfd hfb (addDn_le_of_le f1 f2 hfa v1 v2) hdisc
  have hbon := triArea_ge_bon x hij hik hjk hr
  linarith

theorem maxStep_le {v : α} {b : α × Bool} {y : ℝ} (hv : isFin v = true → val v ≤ y)
    (hb : b.2 = true → val b.1 ≤ y) : isFin (maxStep v b) = true → val (maxStep v b) ≤ y := by
  unfold maxStep
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact fun _ => hb h.1
  · exact hv

theorem incl_hi_le {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (hr : ∀ m, (B.rr m).ok = true)
    (hok' : ((lensHiP B 0 1 (pairB B 0 1)).2 && (lensHiP B 0 2 (pairB B 0 2)).2 &&
      (lensHiP B 1 2 (pairB B 1 2)).2 && (B.rr 0).ok && (B.rr 1).ok && (B.rr 2).ok &&
      (pairB B 0 1).d.ok && (pairB B 0 2).d.ok && (pairB B 1 2).d.ok && (Elem.piHi : α × Bool).2 &&
      sqOk B 0 && sqOk B 1 && sqOk B 2) = true) :
    isFin (minA (minA (minA (minA (minA (discHi B 0) (discHi B 1)) (discHi B 2))
      (lensHiP B 0 1 (pairB B 0 1)).1) (lensHiP B 0 2 (pairB B 0 2)).1)
      (lensHiP B 1 2 (pairB B 1 2)).1) = true →
    triArea x ≤ val (minA (minA (minA (minA (minA (discHi B 0) (discHi B 1)) (discHi B 2))
      (lensHiP B 0 1 (pairB B 0 1)).1) (lensHiP B 0 2 (pairB B 0 2)).1)
      (lensHiP B 1 2 (pairB B 1 2)).1) := by
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, -⟩, -⟩, -⟩, hd01⟩, hd02⟩, hd12⟩, hpi⟩, s0⟩, s1⟩, s2⟩ := hok'
  refine le_minA' (le_minA' (le_minA' (le_minA' (le_minA' ?_ ?_) ?_) ?_) ?_) ?_
  · exact le_discHi hx (hr 0) s0 hpi
  · exact le_discHi hx (hr 1) s1 hpi
  · exact le_discHi hx (hr 2) s2 hpi
  · exact fun _ => le_lensHiP hx (by decide) (hr 0) (hr 1) hd01 h01
  · exact fun _ => le_lensHiP hx (by decide) (hr 0) (hr 2) hd02 h02
  · exact fun _ => le_lensHiP hx (by decide) (hr 1) (hr 2) hd12 h12

/-- **The inclusion bounds enclose the area.** -/
theorem inclusion_sound {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {x : V9 ℝ}
    (hx : InBox B x) : Encl (TSPCheckL2.Gap2.Tri.inclusion B) (triArea x) := by
  have hr : ∀ m, (B.rr m).ok = true := fun m => hok m 2
  unfold TSPCheckL2.Gap2.Tri.inclusion
  split_ifs with hnp hpos
  · have hz : triArea x = 0 := by
      simp only [Bool.or_eq_true] at hnp
      have key : ∀ m, isNonpos (B.rr m).hi = true → triArea x = 0 := fun m hm =>
        triArea_zero_of_rr x m (((hx m 2).le_hi (hr m)).trans (isNonpos_sound hm).2)
      rcases hnp with (h | h) | h
      · exact key 0 h
      · exact key 1 h
      · exact key 2 h
    rw [hz]
    exact Encl.mkChk fun _ hl hh => ⟨val_zeroDn_le hl, zero_le_val_zeroUp hh⟩
  · refine Encl.mkChk fun hok' hlo hhi => ⟨?_, incl_hi_le hx hr hok' hhi⟩
    simp only [Bool.and_eq_true] at hpos
    obtain ⟨⟨p0, p1⟩, p2⟩ := hpos
    have hrp : ∀ m, isPos (B.rr m).lo = true → 0 ≤ x.rr m := fun m hm =>
      ((isPos_sound hm).2.le).trans ((hx m 2).lo_le (hr m))
    simp only [Bool.and_eq_true] at hok'
    have hd01 : (pairB B 0 1).d.ok = true := by tauto
    have hd02 : (pairB B 0 2).d.ok = true := by tauto
    have hd12 : (pairB B 1 2).d.ok = true := by tauto
    have e01 := (pairB_sound hx 0 1).2.2
    have e02 := (pairB_sound hx 0 2).2.2
    have e12 := (pairB_sound hx 1 2).2.2
    have e10 : Encl (pairB B 0 1).d (cdist x 1 0) := by rw [cdist_comm]; exact e01
    have e20 : Encl (pairB B 0 2).d (cdist x 2 0) := by rw [cdist_comm]; exact e02
    have e21 : Encl (pairB B 1 2).d (cdist x 2 1) := by rw [cdist_comm]; exact e12
    refine maxStep_le (maxStep_le (maxStep_le (fun h => (val_zeroDn_le h).trans
      (triArea_nonneg x)) ?_) ?_) ?_ hlo
    · exact bonLo_le hx (by decide) (by decide) (by decide) e01 e02 hr hd01 hd02 (hrp 0 p0)
    · exact bonLo_le hx (by decide) (by decide) (by decide) e12 e10 hr hd12 hd01 (hrp 1 p1)
    · exact bonLo_le hx (by decide) (by decide) (by decide) e20 e21 hr hd02 hd12 (hrp 2 p2)
  · exact Encl.mkChk fun hok' hlo hhi =>
      ⟨(val_zeroDn_le hlo).trans (triArea_nonneg x), incl_hi_le hx hr hok' hhi⟩

/-! ## Euler's relation -/

/-- **Euler's relation in intervals**: if `g` is enclosed by `G` and `2A = Σ (x - q)·g` for every
centre `q`, `eulerIv B G` encloses `A`. -/
theorem eulerIv_sound {B G : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (g : V9 ℝ)
    (hg : ∀ i c, Encl (G.ent i c) (g.ent i c))
    (hE : ∀ qx qy : ℝ, 2 * triArea x = ∑ i, (x.rr i * g.rr i + (x.cx i - qx) * g.cx i +
      (x.cy i - qy) * g.cy i)) :
    Encl (eulerIv B G) (triArea x) := by
  unfold eulerIv
  simp only []
  have t : ∀ (i : Fin 3) (acc : Ival α) (a : ℝ), Encl acc a →
      Encl (((acc.add ((B.rr i).mul (G.rr i))).add (((B.cx i).sub (pt (midOf B.x0))).mul (G.cx i))).add
        (((B.cy i).sub (pt (midOf B.y0))).mul (G.cy i)))
        (a + x.rr i * g.rr i + (x.cx i - val (midOf B.x0)) * g.cx i +
          (x.cy i - val (midOf B.y0)) * g.cy i) := fun i acc a h =>
    ((h.add ((hx i 2).mul (hg i 2))).add (((hx i 0).sub (encl_pt _)).mul (hg i 0))).add
      (((hx i 1).sub (encl_pt _)).mul (hg i 1))
  refine (encl_halfIv.mul (t 2 _ _ (t 1 _ _ (t 0 _ _ Encl.zero)))).congr ?_
  have := hE (val (midOf B.x0)) (val (midOf B.y0))
  rw [Fin.sum_univ_three] at this
  linarith

/-- The real gradient of one disc. -/
def gDisc (x : V9 ℝ) (i : Fin 3) : V9 ℝ :=
  V9.ofFn fun i' c => if i' = i && c.val = 2 then 2 * Real.pi * x.rr i else 0

theorem discG_encl {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (i i' c : Fin 3) :
    Encl ((discG B i).ent i' c) ((gDisc x i).ent i' c) := by
  unfold discG gDisc
  rw [ent_ofFn9, ent_ofFn9]
  split_ifs
  · exact (twoPiIv_encl.mul (hx i 2)).congr (by unfold V9.rr; ring)
  · exact Encl.zero

theorem euler_disc (x : V9 ℝ) (i : Fin 3) (hA : triArea x = Real.pi * x.rr i ^ 2) (qx qy : ℝ) :
    2 * triArea x = ∑ k, (x.rr k * (gDisc x i).rr k + (x.cx k - qx) * (gDisc x i).cx k +
      (x.cy k - qy) * (gDisc x i).cy k) := by
  rw [hA]
  unfold gDisc
  simp only [V9.rr, V9.cx, V9.cy, ent_ofFn9]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

theorem euler_lens (x : V9 ℝ) {i j : Fin 3} (hij : i < j) (hc : Cross (cdist x i j) (x.rr i) (x.rr j))
    (qx qy : ℝ) :
    2 * lens (x.rr i) (x.rr j) (cdist x i j) = ∑ k, (x.rr k * (gL x i j).rr k +
      (x.cx k - qx) * (gL x i j).cx k + (x.cy k - qy) * (gL x i j).cy k) := by
  have hd : cdist x i j ≠ 0 := hc.1.ne'
  have hd2 : (x.cx j - x.cx i) ^ 2 + (x.cy j - x.cy i) ^ 2 = cdist x i j ^ 2 := by
    unfold cdist; rw [Real.sq_sqrt (by positivity)]
  have hK : trK (cdist x i j) (x.rr i) (x.rr j) = lensP (x.rr i) (x.rr j) (cdist x i j) :=
    trK_eq_lensP hc
  rw [lens_eq_lensArccos hc.ri_pos hc.rj_pos (abs_sub_lt_iff.mpr ⟨hc.2.1, hc.2.2.1⟩) hc.2.2.2]
  have key : ∑ k, (x.rr k * (gL x i j).rr k + (x.cx k - qx) * (gL x i j).cx k +
      (x.cy k - qy) * (gL x i j).cy k) =
      2 * x.rr i ^ 2 * Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j)) +
        2 * x.rr j ^ 2 * Real.arccos (trGam (cdist x i j) (x.rr j) (x.rr i)) -
        √(lensP (x.rr i) (x.rr j) (cdist x i j)) / cdist x i j ^ 2 *
          ((x.cx j - x.cx i) ^ 2 + (x.cy j - x.cy i) ^ 2) := by
    simp only [gL, trH]
    rw [hK]
    generalize Real.arccos (trGam (cdist x i j) (x.rr i) (x.rr j)) = A1
    generalize Real.arccos (trGam (cdist x i j) (x.rr j) (x.rr i)) = A2
    generalize √(lensP (x.rr i) (x.rr j) (cdist x i j)) = Q
    generalize cdist x i j = d at hd ⊢
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Fin.sum_univ_three, ent_ofFn9, V9.rr, V9.cx, V9.cy] <;> field_simp <;> ring
  rw [key, hd2]
  unfold lensArccos trGam lensP
  field_simp

/-! ## The mean-value form -/

theorem mvSum_sound {B M G : V9 (Ival α)} {acc : Ival α} {x m θ : V9 ℝ} {a0 : ℝ}
    (hacc : Encl acc a0) (hx : InBox B x) (hm : ∀ i c, Encl (M.ent i c) (m.ent i c))
    (hθ : ∀ i c, Encl (G.ent i c) (θ.ent i c)) :
    Encl (mvSum B M G acc) (a0 + ∑ i, ∑ c, θ.ent i c * (x.ent i c - m.ent i c)) := by
  unfold mvSum
  simp only []
  have t := fun i c => (hθ i c).mul ((hx i c).sub (hm i c))
  refine ((((((((((hacc.add (t 0 0)).add (t 0 1)).add (t 0 2)).add (t 1 0)).add (t 1 1)).add
    (t 1 2)).add (t 2 0)).add (t 2 1)).add (t 2 2))).congr ?_
  simp only [Fin.sum_univ_three]
  ring

/-- The midpoint of a box with `midsIn`. -/
theorem midsIn_spec {B : V9 (Ival α)} (h : midsIn B = true) :
    InBox B (V9.ofFn fun i c => val (midOf (B.ent i c))) ∧
      InBox (midBox B) (V9.ofFn fun i c => val (midOf (B.ent i c))) := by
  unfold midsIn at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true] at h
  constructor
  · intro i c _
    obtain ⟨f1, -, l1⟩ := leFin_sound (h i c).1
    obtain ⟨-, f2, l2⟩ := leFin_sound (h i c).2
    rw [ent_ofFn9]; exact ⟨f1, f2, l1, l2⟩
  · intro i c; rw [ent_midBox, ent_ofFn9]; exact Encl.point _

/-! ## Clamps -/

theorem clampLo_sound {I : Ival α} {A : ℝ} (h : Encl I A) (hA : 0 ≤ A) :
    Encl (clampLo I zeroDn) A := by
  unfold clampLo
  refine Encl.mkChk fun hok hlo hhi => ?_
  simp only [Bool.and_eq_true] at hok
  refine ⟨?_, h.le_hi hok.1⟩
  split_ifs at hlo ⊢
  · exact h.lo_le hok.1
  · exact (val_zeroDn_le hlo).trans hA

theorem cap_sound {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {x : V9 ℝ}
    (hx : InBox B x) :
    Encl (Ival.mkChk zeroDn (minA (minA (discHi B 0) (discHi B 1)) (discHi B 2))
      ((Elem.piHi : α × Bool).2 && sqOk B 0 && sqOk B 1 && sqOk B 2)) (triArea x) := by
  refine Encl.mkChk fun hc hlo hhi => ⟨(val_zeroDn_le hlo).trans (triArea_nonneg x), ?_⟩
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hpi, s0⟩, s1⟩, s2⟩ := hc
  exact le_minA' (le_minA' (le_discHi hx (hok 0 2) s0 hpi) (le_discHi hx (hok 1 2) s1 hpi))
    (le_discHi hx (hok 2 2) s2 hpi) hhi

end T3

end Gap2

end

end TSPConstantL2
