/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensHessRef

/-!
# Soundness of `aaaRefine`, `addRefine` and `lensHessIv`

* `aaaPtLo_sound`, `aaaPtHi_sound`, `addPoint_sound`: bounds of `A_aa` and `A_dd` at a crossing
  point;
* `addDer_sound`: the partials of `A_dd` over a box (with `sinFromZ_sound`);
* `aaaLeaf_sound`, `aaaRefine_sound`, `addRefine_sound`: the refinements keep enclosures;
* `lensHessIv_sound`: `lensHessIv` with flag `false` gives region `0`, `2`, `3` with the constant
  Hessian or region `1` with the six entries enclosed.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Lens

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheck.Elem TSPCheckL2.Gap2.LensJ

/-! ## Angles at a crossing point -/

theorem gam_mem {a b d : ℝ} (hc : LensCross a b d) :
    0 < lensAng a d b ∧ lensAng a d b < Real.pi := by
  have h := abs_lt.mp (LensCross.swap hc).lensCos_lt_one
  unfold lensAng
  exact ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

theorem cot_eq_tan_half {H : ℝ} (h0 : 0 < H) (hπ : H < Real.pi) :
    2 * (Real.cos H / Real.sin H) = 1 / Real.tan (H / 2) - Real.tan (H / 2) := by
  have ht : 0 < Real.tan (H / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  conv_lhs => rw [← two_arctan_tan_half h0.le hπ]
  rw [sin_two_arctan, cos_two_arctan]
  have : (0 : ℝ) < 1 + Real.tan (H / 2) ^ 2 := by positivity
  field_simp
  ring

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Point bounds -/

/-- **`aaaPtLo`** is a lower bound of `A_aa` at a crossing point. -/
theorem aaaPtLo_sound {d a b : α} (hc : LensCross (val a) (val b) (val d)) :
    Lo (aaaPtLo d a b) (hAA (val a) (val b) (val d)) := by
  have hd0 := hc.rho_pos
  have hZa := zcLo_sound (ρ := a) (r := d) (R := b) hc.1.le hd0.le
  have hZg := zcLo_sound (ρ := a) (r := b) (R := d) hc.1.le hc.2.1.le
  rw [angH_eq_lensAng hc.1 hd0 hc.2.1.le] at hZa
  rw [angH_eq_lensAng hc.1 hc.2.1 hd0.le] at hZg
  obtain ⟨g0, gπ⟩ := gam_mem hc
  obtain ⟨a0, -⟩ := lensAng_mem (val a) (val b) (val d)
  unfold aaaPtLo
  generalize zcLo a d b = oz at hZa ⊢
  generalize zcLo a b d = og at hZg ⊢
  rcases oz with _ | z <;> rcases og with _ | g
  · exact fun h => by simp at h
  · exact fun h => by simp at h
  · exact fun h => by simp at h
  dsimp only
  split_ifs with hg
  · simp only [Bool.and_eq_true] at hg
    obtain ⟨hg2, hgp⟩ := hg
    obtain ⟨fg, hgle⟩ := hZg hg2
    have ht := le_tan_half_of g0.le gπ hgle
    have Lg : Lo g (Real.tan (lensAng (val a) (val d) (val b) / 2)) := fun _ => ⟨fg, ht⟩
    have Hct := hi_sub (hi_div hi_one Lg zero_le_one) Lg
    have Lal := angLoZ_sound hZa a0
    refine (lo_sub (lo_add Lal Lal) Hct).mono (le_of_eq ?_)
    rw [hAA_eq hc, cot_eq_tan_half g0 gπ]
    ring
  · exact fun h => by simp at h

/-- **`aaaPtHi`** is an upper bound of `A_aa` at a crossing point. -/
theorem aaaPtHi_sound {d a b : α} (hc : LensCross (val a) (val b) (val d)) :
    Hi (aaaPtHi d a b) (hAA (val a) (val b) (val d)) := by
  have hd0 := hc.rho_pos
  have hZa := zcHi_sound (ρ := a) (r := d) (R := b) hc.1.le hd0.le
  have hZg := zcHi_sound (ρ := a) (r := b) (R := d) hc.1.le hc.2.1.le
  rw [angH_eq_lensAng hc.1 hd0 hc.2.1.le] at hZa
  rw [angH_eq_lensAng hc.1 hc.2.1 hd0.le] at hZg
  obtain ⟨g0, gπ⟩ := gam_mem hc
  obtain ⟨-, aπ⟩ := lensAng_mem (val a) (val b) (val d)
  have tpos : 0 < Real.tan (lensAng (val a) (val d) (val b) / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  unfold aaaPtHi
  generalize zcHi a d b = oz at hZa ⊢
  generalize zcHi a b d = og at hZg ⊢
  rcases oz with _ | z <;> rcases og with _ | g
  · exact fun h => by simp at h
  · exact fun h => by simp at h
  · exact fun h => by simp at h
  dsimp only
  split_ifs with hg
  · exact fun h => by simp at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or,
      Bool.not_eq_false, Bool.and_eq_true] at hg
    have hg2 : g.2 = true := by
      by_contra hn
      simp only [Bool.not_eq_true] at hn
      simp [hn] at hg
    obtain ⟨fg, hgle⟩ := hZg hg2
    have ht := tan_half_le_of g0.le gπ hgle
    have Hg : Hi g (Real.tan (lensAng (val a) (val d) (val b) / 2)) := fun _ => ⟨fg, ht⟩
    have Lct := lo_sub (lo_div lo_one Hg zero_le_one tpos) Hg
    have Hal := angHiZ_sound hZa aπ
    refine (hi_sub (hi_add Hal Hal) Lct).mono (le_of_eq ?_)
    rw [hAA_eq hc, cot_eq_tan_half g0 gπ]
    ring

theorem zhi_filter {H : ℝ} (oz : ZB α) (h : ZHi oz H) :
    ZHi (match oz with
      | none => none
      | some p => if leC zcap p.1 then none else some p) H := by
  rcases oz with _ | p
  · trivial
  · dsimp only
    split_ifs
    · trivial
    · exact h

/-- **`addPoint`** encloses `A_dd` at a crossing point. -/
theorem addPoint_sound {d a b : α} (hc : LensCross (val a) (val b) (val d)) {I : Ival α}
    (hI : addPoint d a b = some I) : Encl I (hDD (val a) (val b) (val d)) := by
  have hd0 := hc.rho_pos
  have hZa := zcLo_sound (ρ := a) (r := d) (R := b) hc.1.le hd0.le
  have hZb := zcLo_sound (ρ := b) (r := d) (R := a) hc.2.1.le hd0.le
  have hZg := zcLo_sound (ρ := a) (r := b) (R := d) hc.1.le hc.2.1.le
  have hHg := zcHi_sound (ρ := a) (r := b) (R := d) hc.1.le hc.2.1.le
  have hHa := zcHi_sound (ρ := a) (r := d) (R := b) hc.1.le hd0.le
  have hHb := zcHi_sound (ρ := b) (r := d) (R := a) hc.2.1.le hd0.le
  rw [angH_eq_lensAng hc.1 hd0 hc.2.1.le] at hZa hHa
  rw [angH_eq_lensAng hc.2.1 hd0 hc.1.le] at hZb hHb
  rw [angH_eq_lensAng hc.1 hc.2.1 hd0.le] at hZg hHg
  obtain ⟨a0, aπ⟩ := lensAng_mem (val a) (val b) (val d)
  obtain ⟨b0, bπ⟩ := lensAng_mem (val b) (val a) (val d)
  obtain ⟨g0, -⟩ := lensAng_mem (val a) (val d) (val b)
  have hca : ∀ zal : α × Bool, ZLo (some zal) (lensAng (val a) (val b) (val d)) →
      Encl (cosFromZ zal (match zcHi a d b with
        | none => none
        | some p => if leC zcap p.1 then none else some p)) (Real.cos (lensAng (val a) (val b) (val d))) :=
    fun zal h => cosFromZ_sound h (zhi_filter _ hHa) a0 aπ
  have hcb : ∀ zbl : α × Bool, ZLo (some zbl) (lensAng (val b) (val a) (val d)) →
      Encl (cosFromZ zbl (match zcHi b d a with
        | none => none
        | some p => if leC zcap p.1 then none else some p)) (Real.cos (lensAng (val b) (val a) (val d))) :=
    fun zbl h => cosFromZ_sound h (zhi_filter _ hHb) b0 bπ
  unfold addPoint at hI
  generalize zcLo a d b = o1 at hZa hI
  generalize zcLo b d a = o2 at hZb hI
  generalize zcLo a b d = o3 at hZg hI
  generalize zcHi a b d = o4 at hHg hI
  rcases o1 with _ | zal <;> rcases o2 with _ | zbl <;> rcases o3 with _ | zgl <;>
    rcases o4 with _ | zgh <;> (try (simp at hI; done))
  dsimp only at hI
  split_ifs at hI with hcond
  · simp only [Option.some.injEq] at hI
    subst hI
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hcond
    have his := cscFromZ_sound hZg hHg g0 h1 h3 (pos_spec h2).2
    exact (encl_two.mul (((hca zal hZa).mul (hcb zbl hZb)).mul his)).congr (hDD_eq hc).symm

/-! ## Partials of `A_dd` over a box -/

theorem addDer_sound {dl dh al ah bl bh : α} {Z : ZAng α} {zah zbh zgh : α × Bool}
    (hza : zFin Z.zal Z.zah = some zah) (hzb : zFin Z.zbl Z.zbh = some zbh)
    (hzg : zFin Z.zgl Z.zgh = some zgh) {d a b : ℝ}
    (hZ : ZOK Z a b d) (hd : d ∈ Icc (val dl) (val dh)) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) :
    Encl (addDer dl dh al ah bl bh Z zah zbh zgh).1 (ddTd a b d) ∧
      Encl (addDer dl dh al ah bl bh Z zah zbh zgh).2.1 (ddTa a b d) ∧
      Encl (addDer dl dh al ah bl bh Z zah zbh zgh).2.2 (ddTb a b d) := by
  obtain ⟨hA, hB, hG⟩ := hZ
  obtain ⟨hza', ha2, hapos, hah2⟩ := zFin_some hza
  obtain ⟨hzb', hb2, hbpos, hbh2⟩ := zFin_some hzb
  obtain ⟨hzg', hg2, hgpos, hgh2⟩ := zFin_some hzg
  obtain ⟨a0, aπ⟩ := lensAng_mem a b d
  obtain ⟨b0, bπ⟩ := lensAng_mem b a d
  obtain ⟨g0, -⟩ := lensAng_mem a d b
  have hsa := sinFromZ_sound hA.1 hA.2 a0 aπ
  have hsb := sinFromZ_sound hB.1 hB.2 b0 bπ
  have hca := cosFromZ_sound hA.1 hA.2 a0 aπ
  have hcb := cosFromZ_sound hB.1 hB.2 b0 bπ
  rw [hza'] at hA
  rw [hzb'] at hB
  rw [hzg'] at hG
  have hka := cotFromZ_sound hA.1 hA.2 a0 ha2 hah2 hapos
  have hkb := cotFromZ_sound hB.1 hB.2 b0 hb2 hbh2 hbpos
  have hs := cscFromZ_sound hG.1 hG.2 g0 hg2 hgh2 hgpos
  have hct := cotFromZ_sound hG.1 hG.2 g0 hg2 hgh2 hgpos
  have eA : Encl (Ival.mkChk al ah true) a := Encl.mkChk fun _ _ _ => ha
  have eB : Encl (Ival.mkChk bl bh true) b := Encl.mkChk fun _ _ _ => hb
  have eD : Encl (Ival.mkChk dl dh true) d := Encl.mkChk fun _ _ _ => hd
  have hw := ((hct.mul hs).mul eD).div (eA.mul eB)
  unfold addDer
  dsimp only
  exact ⟨encl_two.mul (hs.mul (((((hsa.mul hcb).mul hkb).add ((hca.mul hsb).mul hka)).div eD).sub
      ((hca.mul hcb).mul hw))),
    encl_two.mul (hs.mul (((((hsa.mul hcb).mul hct).div eA).sub (((hca.mul hsb).mul hs).div eB)).add
      ((hca.sqr.mul hcb).mul hw))),
    encl_two.mul (hs.mul (((((hca.mul hsb).mul hct).div eB).sub (((hsa.mul hcb).mul hs).div eA)).add
      ((hca.mul hcb.sqr).mul hw)))⟩

/-! ## The leaf of `aaaRefine` -/

theorem ite_mem {lo hi : α} {x : ℝ} (hx : x ∈ Icc (val lo) (val hi)) (c : Prop) [Decidable c] :
    val (if c then lo else hi) ∈ Icc (val lo) (val hi) ∧
      val (if c then hi else lo) ∈ Icc (val lo) (val hi) := by
  split_ifs
  · exact ⟨⟨le_rfl, hx.1.trans hx.2⟩, ⟨hx.1.trans hx.2, le_rfl⟩⟩
  · exact ⟨⟨hx.1.trans hx.2, le_rfl⟩, ⟨le_rfl, hx.1.trans hx.2⟩⟩

theorem sgn_pm {I : Ival α} (h : ¬sgnI I = 0) : sgnI I = 1 ∨ sgnI I = -1 := by
  rcases sgnI_mem I with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 h

/-- **`aaaLeaf`** keeps an enclosure of `A_aa` at every point of a box of crossing points whose
angle bounds `Z` hold on the box. -/
theorem aaaLeaf_sound {dl dh al ah bl bh : α} {Z : ZAng α} {cur : LoHi α}
    (fdl : isFin dl = true) (fdh : isFin dh = true) (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hZ : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      ZOK Z a b d)
    {d a b : ℝ} (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b)
    (hcur : Lo cur.1 (hAA a b d) ∧ Hi cur.2 (hAA a b d)) :
    Lo (aaaLeaf dl dh al ah bl bh Z cur).1.1 (hAA a b d) ∧
      Hi (aaaLeaf dl dh al ah bl bh Z cur).1.2 (hAA a b d) := by
  have hD : BoxDeriv (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => hAA a b d) (fun d a b => aaTd a b d) (fun d a b => aaTa a b d)
      (fun d a b => aaTb a b d) := fun d a b hq =>
    ⟨hasDerivAt_hAA_d (hbox d a b hq), hasDerivAt_hAA_a (hbox d a b hq),
      hasDerivAt_hAA_b (hbox d a b hq)⟩
  unfold aaaLeaf
  rcases hzb : zFin Z.zbl Z.zbh with _ | zbh
  · exact hcur
  rcases hzg : zFin Z.zgl Z.zgh with _ | zgh
  · exact hcur
  have DT : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      Encl (aaaDer dl dh al ah bl bh Z zbh zgh).1 (aaTa a b d) ∧
        Encl (aaaDer dl dh al ah bl bh Z zbh zgh).2.1 (aaTb a b d) ∧
        Encl (aaaDer dl dh al ah bl bh Z zbh zgh).2.2 (aaTd a b d) := fun d a b hq =>
    aaaDer_sound hzb hzg (hZ d a b hq) hq.1 hq.2.1 hq.2.2
  dsimp only
  generalize aaaDer dl dh al ah bl bh Z zbh zgh = T at DT ⊢
  by_cases h0 : (sgnI T.1 == 0 || sgnI T.2.1 == 0 || sgnI T.2.2 == 0) = true
  · rw [if_pos h0]
    split_ifs with hm hcf
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨ma, mb⟩, md⟩ := hm
      obtain ⟨-, fac, -, mac⟩ := midC_spec ma
      obtain ⟨-, fbc, -, mbc⟩ := midC_spec mb
      obtain ⟨-, fdc, -, mdc⟩ := midC_spec md
      have hq : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) (val (midC dl dh).1)
          (val (midC al ah).1) (val (midC bl bh).1) := ⟨mdc, mac, mbc⟩
      have hcc := hbox _ _ _ hq
      obtain ⟨td, ta, tb, Ed, Ea, Eb, e⟩ := box_mvt hD (Pd := fun t => Encl T.2.2 t)
        (Pa := fun t => Encl T.1 t) (Pb := fun t => Encl T.2.1 t)
        (fun d a b hq => (DT d a b hq).2.2) (fun d a b hq => (DT d a b hq).1)
        (fun d a b hq => (DT d a b hq).2.1) hp hq
      have e' : hAA a b d - hAA (val (midC al ah).1) (val (midC bl bh).1) (val (midC dl dh).1) =
          td * (d - val (midC dl dh).1) + ta * (a - val (midC al ah).1) +
            tb * (b - val (midC bl bh).1) := e
      have hm' := ((mvTerm_sound Ea fal fah fac hp.2.1).add (mvTerm_sound Eb fbl fbh fbc hp.2.2)).add
        (mvTerm_sound Ed fdl fdh fdc hp.1)
      obtain ⟨Lm, Hm⟩ := lo_hi_of_encl hm'
      have L0 := aaaPtLo_sound hcc
      have H0 := aaaPtHi_sound hcc
      refine ⟨lo_max ((lo_add L0 Lm).mono (by linarith)) hcur.1,
        hi_min ((hi_add H0 Hm).mono (by linarith)) hcur.2⟩
    · exact hcur
    · exact hcur
  rw [if_neg h0]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
  obtain ⟨⟨na, nb⟩, nd⟩ := h0
  have C := corner3 hD (sgn_pm nd) (sgn_pm na) (sgn_pm nb)
    (sgnI_signOn fun d a b hq => (DT d a b hq).2.2) (sgnI_signOn fun d a b hq => (DT d a b hq).1)
    (sgnI_signOn fun d a b hq => (DT d a b hq).2.1) hp
  simp only [← val_ite] at C
  obtain ⟨dm, dM⟩ := ite_mem hp.1 (sgnI T.2.2 > 0)
  obtain ⟨am, aM⟩ := ite_mem hp.2.1 (sgnI T.1 > 0)
  obtain ⟨bm, bM⟩ := ite_mem hp.2.2 (sgnI T.2.1 > 0)
  exact ⟨lo_max ((aaaPtLo_sound (hbox _ _ _ ⟨dm, am, bm⟩)).mono C.1) hcur.1,
    hi_min ((aaaPtHi_sound (hbox _ _ _ ⟨dM, aM, bM⟩)).mono C.2) hcur.2⟩

/-! ## `aaaRefine`: the hull of the eight half-box leaves -/

/-- The hull `o` is valid for `v` when the condition `Q` holds. -/
def HullOK (o : Option (LoHi α)) (Q : Prop) (v : ℝ) : Prop :=
  ∀ u, o = some u → u.1.2 = true ∧ u.2.2 = true ∧ (Q → Lo u.1 v ∧ Hi u.2 v)

theorem hullInit_ok {s0 : LoHi α} {Q : Prop} {v : ℝ} (h : Q → Lo s0.1 v ∧ Hi s0.2 v) :
    HullOK (hullInit s0) Q v := by
  intro u hu
  unfold hullInit at hu
  split_ifs at hu with hc
  simp only [Option.some.injEq] at hu
  subst hu
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, h⟩

theorem hullStep_ok {s : LoHi α} {o : Option (LoHi α)} {Q Qs : Prop} {v : ℝ}
    (ho : HullOK o Q v) (hs : Qs → Lo s.1 v ∧ Hi s.2 v) : HullOK (hullStep s o) (Q ∨ Qs) v := by
  intro u hu
  rcases o with _ | acc
  · simp [hullStep] at hu
  obtain ⟨a1, a2, hacc⟩ := ho acc rfl
  unfold hullStep at hu
  dsimp only at hu
  split_ifs at hu with hc hm
  simp only [Option.some.injEq] at hu
  subst hu
  simp only [Bool.and_eq_true] at hc hm
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, -⟩, -⟩, fs1⟩, fs2⟩ := hc
  obtain ⟨-, -, fl, vl⟩ := minChk_spec hm.1
  obtain ⟨-, -, fh, vh⟩ := maxChk_spec hm.2
  refine ⟨rfl, rfl, ?_⟩
  rintro (hq | hq)
  · obtain ⟨L, H⟩ := hacc hq
    exact ⟨fun _ => ⟨fl, by rw [vl]; exact (min_le_left _ _).trans (L a1).2⟩,
      fun _ => ⟨fh, by rw [vh]; exact (H a2).2.trans (le_max_left _ _)⟩⟩
  · obtain ⟨L, H⟩ := hs hq
    exact ⟨fun _ => ⟨fl, by rw [vl]; exact (min_le_right _ _).trans (L s1).2⟩,
      fun _ => ⟨fh, by rw [vh]; exact (H s2).2.trans (le_max_right _ _)⟩⟩

theorem half_spec {lo m hi : α} (fl : isFin lo = true) (fm : isFin m = true)
    (fh : isFin hi = true) (hm : val m ∈ Icc (val lo) (val hi)) (up : Bool) :
    isFin (half lo m hi up).1 = true ∧ isFin (half lo m hi up).2 = true ∧
      val lo ≤ val (half lo m hi up).1 ∧ val (half lo m hi up).2 ≤ val hi := by
  cases up
  · exact ⟨fl, fm, le_rfl, hm.2⟩
  · exact ⟨fm, fh, hm.1, le_rfl⟩

/-- The point lies in the `k`-th half-box. -/
def InHalf (dl dh al ah bl bh dm am bm : α) (k : Nat) (d a b : ℝ) : Prop :=
  d ∈ Icc (val (half dl dm dh (k % 2 == 1)).1) (val (half dl dm dh (k % 2 == 1)).2) ∧
    a ∈ Icc (val (half al am ah ((k / 2) % 2 == 1)).1) (val (half al am ah ((k / 2) % 2 == 1)).2) ∧
    b ∈ Icc (val (half bl bm bh ((k / 4) % 2 == 1)).1) (val (half bl bm bh ((k / 4) % 2 == 1)).2)

/-- Every point of the box lies in one of the eight half-boxes. -/
theorem inHalf_cover {dl dh al ah bl bh dm am bm : α} {d a b : ℝ}
    (hd : d ∈ Icc (val dl) (val dh)) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) :
    (((((((InHalf dl dh al ah bl bh dm am bm 0 d a b ∨ InHalf dl dh al ah bl bh dm am bm 1 d a b) ∨
      InHalf dl dh al ah bl bh dm am bm 2 d a b) ∨ InHalf dl dh al ah bl bh dm am bm 3 d a b) ∨
      InHalf dl dh al ah bl bh dm am bm 4 d a b) ∨ InHalf dl dh al ah bl bh dm am bm 5 d a b) ∨
      InHalf dl dh al ah bl bh dm am bm 6 d a b) ∨ InHalf dl dh al ah bl bh dm am bm 7 d a b) := by
  unfold InHalf
  simp only [half]
  norm_num
  rcases le_total d (val dm) with h1 | h1 <;> rcases le_total a (val am) with h2 | h2 <;>
    rcases le_total b (val bm) with h3 | h3 <;>
    simp only [mem_Icc, hd.1, hd.2, ha.1, ha.2, hb.1, hb.2, h1, h2, h3, and_self, true_or,
      or_true]

/-- **`aaaSub`** keeps `A_aa` at the points of its half-box. -/
theorem aaaSub_sound {dl dh al ah bl bh dm am bm : α} (fdl : isFin dl = true)
    (fdh : isFin dh = true) (fal : isFin al = true) (fah : isFin ah = true)
    (fbl : isFin bl = true) (fbh : isFin bh = true) (fdm : isFin dm = true)
    (fam : isFin am = true) (fbm : isFin bm = true) (hdm : val dm ∈ Icc (val dl) (val dh))
    (ham : val am ∈ Icc (val al) (val ah)) (hbm : val bm ∈ Icc (val bl) (val bh))
    (hdl0 : 0 ≤ val dl) (hal0 : 0 ≤ val al) (hbl0 : 0 ≤ val bl)
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (k : Nat) {d a b : ℝ} (hk : InHalf dl dh al ah bl bh dm am bm k d a b) :
    Lo (aaaSub dl dh al ah bl bh dm am bm k).1 (hAA a b d) ∧
      Hi (aaaSub dl dh al ah bl bh dm am bm k).2 (hAA a b d) := by
  obtain ⟨f1, f2, l1, u1⟩ := half_spec fdl fdm fdh hdm (k % 2 == 1)
  obtain ⟨f3, f4, l2, u2⟩ := half_spec fal fam fah ham ((k / 2) % 2 == 1)
  obtain ⟨f5, f6, l3, u3⟩ := half_spec fbl fbm fbh hbm ((k / 4) % 2 == 1)
  unfold aaaSub
  dsimp only
  have sub : ∀ d a b, InBoxR (val (half dl dm dh (k % 2 == 1)).1) (val (half dl dm dh (k % 2 == 1)).2)
      (val (half al am ah ((k / 2) % 2 == 1)).1) (val (half al am ah ((k / 2) % 2 == 1)).2)
      (val (half bl bm bh ((k / 4) % 2 == 1)).1) (val (half bl bm bh ((k / 4) % 2 == 1)).2) d a b →
      InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b := fun d a b hq =>
    ⟨⟨l1.trans hq.1.1, hq.1.2.trans u1⟩, ⟨l2.trans hq.2.1.1, hq.2.1.2.trans u2⟩,
      ⟨l3.trans hq.2.2.1, hq.2.2.2.trans u3⟩⟩
  exact aaaLeaf_sound f1 f2 f3 f4 f5 f6 (fun d a b hq => hbox d a b (sub d a b hq))
    (fun d a b hq => lensAngles_sound f1 f2 f3 f4 f5 f6 (hal0.trans l2) (hbl0.trans l3)
      (hdl0.trans l1) hq.1 hq.2.1 hq.2.2 (hbox d a b (sub d a b hq))) hk
    ⟨fun h => by simp at h, fun h => by simp at h⟩

/-- **`aaaRefine` keeps an enclosure of `A_aa`** at every point of a box of crossing points with
finite ends, `al, bl, dl ≥ 0`, whose angle bounds `Z` hold on the box. -/
theorem aaaRefine_sound {dl dh al ah bl bh : α} {Z : ZAng α} {cur : LoHi α}
    (fdl : isFin dl = true) (fdh : isFin dh = true) (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hdl0 : 0 ≤ val dl) (hal0 : 0 ≤ val al) (hbl0 : 0 ≤ val bl)
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hZ : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      ZOK Z a b d)
    {d a b : ℝ} (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b)
    (hcur : Lo cur.1 (hAA a b d) ∧ Hi cur.2 (hAA a b d)) :
    Lo (aaaRefine dl dh al ah bl bh Z cur).1 (hAA a b d) ∧
      Hi (aaaRefine dl dh al ah bl bh Z cur).2 (hAA a b d) := by
  have R := aaaLeaf_sound fdl fdh fal fah fbl fbh hbox hZ hp hcur
  unfold aaaRefine
  dsimp only
  split_ifs with hr hm
  · exact R
  · simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨md, ma⟩, mb⟩ := hm
    obtain ⟨-, fdm, -, hdm⟩ := midC_spec md
    obtain ⟨-, fam, -, ham⟩ := midC_spec ma
    obtain ⟨-, fbm, -, hbm⟩ := midC_spec mb
    have S := aaaSub_sound fdl fdh fal fah fbl fbh fdm fam fbm hdm ham hbm hdl0 hal0 hbl0 hbox
      (d := d) (a := a) (b := b)
    have G := hullStep_ok (hullStep_ok (hullStep_ok (hullStep_ok (hullStep_ok (hullStep_ok
      (hullStep_ok (hullInit_ok (S 0)) (S 1)) (S 2)) (S 3)) (S 4)) (S 5)) (S 6)) (S 7)
    rcases hu : hullStep _ (hullStep _ (hullStep _ (hullStep _ (hullStep _ (hullStep _
      (hullStep _ (hullInit _))))))) with _ | u
    · exact R
    · dsimp only
      rw [hu] at G
      obtain ⟨-, -, hQ⟩ := G u rfl
      obtain ⟨L, H⟩ := hQ (inHalf_cover hp.1 hp.2.1 hp.2.2)
      exact ⟨lo_max R.1 L, hi_min R.2 H⟩
  · exact R

/-! ## `addRefine` -/

/-- **`addRefine` keeps an enclosure of `A_dd`** at every point of a box of crossing points whose
angle bounds `Z` hold on the box. -/
theorem addRefine_sound {dl dh al ah bl bh : α} {Z : ZAng α} {cur : LoHi α}
    (fdl : isFin dl = true) (fdh : isFin dh = true) (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hbox : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      LensCross a b d)
    (hZ : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      ZOK Z a b d)
    {d a b : ℝ} (hp : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b)
    (hcur : Lo cur.1 (hDD a b d) ∧ Hi cur.2 (hDD a b d)) :
    Lo (addRefine dl dh al ah bl bh Z cur).1 (hDD a b d) ∧
      Hi (addRefine dl dh al ah bl bh Z cur).2 (hDD a b d) := by
  have hD : BoxDeriv (val dl) (val dh) (val al) (val ah) (val bl) (val bh)
      (fun d a b => hDD a b d) (fun d a b => ddTd a b d) (fun d a b => ddTa a b d)
      (fun d a b => ddTb a b d) := fun d a b hq =>
    ⟨hasDerivAt_hDD_d (hbox d a b hq), hasDerivAt_hDD_a (hbox d a b hq),
      hasDerivAt_hDD_b (hbox d a b hq)⟩
  unfold addRefine
  rcases hza : zFin Z.zal Z.zah with _ | zah
  · exact hcur
  rcases hzb : zFin Z.zbl Z.zbh with _ | zbh
  · exact hcur
  rcases hzg : zFin Z.zgl Z.zgh with _ | zgh
  · exact hcur
  have DT : ∀ d a b, InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) d a b →
      Encl (addDer dl dh al ah bl bh Z zah zbh zgh).1 (ddTd a b d) ∧
        Encl (addDer dl dh al ah bl bh Z zah zbh zgh).2.1 (ddTa a b d) ∧
        Encl (addDer dl dh al ah bl bh Z zah zbh zgh).2.2 (ddTb a b d) := fun d a b hq =>
    addDer_sound hza hzb hzg (hZ d a b hq) hq.1 hq.2.1 hq.2.2
  dsimp only
  generalize addDer dl dh al ah bl bh Z zah zbh zgh = T at DT ⊢
  by_cases h0 : (sgnI T.1 != 0 && sgnI T.2.1 != 0 && sgnI T.2.2 != 0) = true
  · rw [if_pos h0]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h0
    obtain ⟨⟨nd, na⟩, nb⟩ := h0
    have C := corner3 hD (sgn_pm nd) (sgn_pm na) (sgn_pm nb)
      (sgnI_signOn fun d a b hq => (DT d a b hq).1) (sgnI_signOn fun d a b hq => (DT d a b hq).2.1)
      (sgnI_signOn fun d a b hq => (DT d a b hq).2.2) hp
    simp only [← val_ite] at C
    obtain ⟨dm, dM⟩ := ite_mem hp.1 (sgnI T.1 > 0)
    obtain ⟨am, aM⟩ := ite_mem hp.2.1 (sgnI T.2.1 > 0)
    obtain ⟨bm, bM⟩ := ite_mem hp.2.2 (sgnI T.2.2 > 0)
    constructor
    · rcases hI : addPoint (if sgnI T.1 > 0 then dl else dh) (if sgnI T.2.1 > 0 then al else ah)
          (if sgnI T.2.2 > 0 then bl else bh) with _ | I
      · exact hcur.1
      · exact lo_max hcur.1 ((lo_hi_of_encl (addPoint_sound (hbox _ _ _ ⟨dm, am, bm⟩) hI)).1.mono
          C.1)
    · rcases hI : addPoint (if sgnI T.1 > 0 then dh else dl) (if sgnI T.2.1 > 0 then ah else al)
          (if sgnI T.2.2 > 0 then bh else bl) with _ | I
      · exact hcur.2
      · exact hi_min hcur.2 ((lo_hi_of_encl (addPoint_sound (hbox _ _ _ ⟨dM, aM, bM⟩) hI)).2.mono
          C.2)
  · rw [if_neg h0]
    split_ifs with hm
    · simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨ma, mb⟩, md⟩ := hm
      obtain ⟨-, fac, -, mac⟩ := midC_spec ma
      obtain ⟨-, fbc, -, mbc⟩ := midC_spec mb
      obtain ⟨-, fdc, -, mdc⟩ := midC_spec md
      have hq : InBoxR (val dl) (val dh) (val al) (val ah) (val bl) (val bh) (val (midC dl dh).1)
          (val (midC al ah).1) (val (midC bl bh).1) := ⟨mdc, mac, mbc⟩
      rcases hI : addPoint (midC dl dh).1 (midC al ah).1 (midC bl bh).1 with _ | c0
      · exact hcur
      · dsimp only
        have E0 := addPoint_sound (hbox _ _ _ hq) hI
        obtain ⟨td, ta, tb, Ed, Ea, Eb, e⟩ := box_mvt hD (Pd := fun t => Encl T.1 t)
          (Pa := fun t => Encl T.2.1 t) (Pb := fun t => Encl T.2.2 t)
          (fun d a b hq => (DT d a b hq).1) (fun d a b hq => (DT d a b hq).2.1)
          (fun d a b hq => (DT d a b hq).2.2) hp hq
        have e' : hDD a b d - hDD (val (midC al ah).1) (val (midC bl bh).1) (val (midC dl dh).1) =
            td * (d - val (midC dl dh).1) + ta * (a - val (midC al ah).1) +
              tb * (b - val (midC bl bh).1) := e
        have hv := E0.add (((mvTerm_sound Ed fdl fdh fdc hp.1).add
          (mvTerm_sound Ea fal fah fac hp.2.1)).add (mvTerm_sound Eb fbl fbh fbc hp.2.2))
        obtain ⟨Lv, Hv⟩ := lo_hi_of_encl hv
        exact ⟨lo_max hcur.1 (Lv.mono (by linarith)), hi_min hcur.2 (Hv.mono (by linarith))⟩
    · exact hcur

/-! ## `lensHessIv` -/

theorem lensAng_gam_swap (a b d : ℝ) : lensAng b d a = lensAng a d b := by
  unfold lensAng lensCos; congr 1; ring

/-- **`lensHessIv`**: when `nonsmooth = false`, at every point of the box with `d ≥ 0` the region
code is `0` (area `0`), `2` (area `πa²`), `3` (area `πb²`), each with the constant Hessian, or `1`
(a crossing point with the six entries enclosed, `A_aa`, `A_bb`, `A_dd` after the refinements). -/
theorem lensHessIv_sound {dl0 dh0 al ah bl bh : α} (fal : isFin al = true)
    (fah : isFin ah = true) (fbl : isFin bl = true) (fbh : isFin bh = true)
    (hfl : (lensHessIv dl0 dh0 al ah bl bh).1 = false) {d a b : ℝ} (hd0 : 0 ≤ d)
    (hdl : isFin dl0 = true → val dl0 ≤ d) (hdh : d ≤ val dh0) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) :
    (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 0 ∧ lens a b d = 0 ∧
        HessConst (lensHessIv dl0 dh0 al ah bl bh).2 0 0) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 2 ∧ lens a b d = Real.pi * a ^ 2 ∧
        HessConst (lensHessIv dl0 dh0 al ah bl bh).2 (2 * Real.pi) 0) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 3 ∧ lens a b d = Real.pi * b ^ 2 ∧
        HessConst (lensHessIv dl0 dh0 al ah bl bh).2 0 (2 * Real.pi)) ∨
      (lensReg (clampLo dl0) (clampHi dh0) al ah bl bh = 1 ∧ LensCross a b d ∧
        HessEncl (lensHessIv dl0 dh0 al ah bl bh).2 a b d) := by
  unfold lensHessIv at hfl ⊢
  dsimp only at hfl ⊢
  set Z := lensAngles (clampLo dl0) (clampHi dh0) al ah bl bh with hZdef
  split_ifs at hfl ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨h1, hb0⟩ := hc
    have B := lensHessBase_sound fal fah fbl fbh hb0 hd0 hdl hdh ha hb
    have hE : LensCross a b d ∧ HessEncl (lensHessBase dl0 dh0 al ah bl bh).2 a b d := by
      rcases B with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hc, hE⟩
      · simp [h1] at h
      · simp [h1] at h
      · simp [h1] at h
      · exact ⟨hc, hE⟩
    right; right; right
    refine ⟨h1, hE.1, ?_⟩
    have hdl' : isFin (clampLo dl0) = true → val (clampLo dl0) ≤ d :=
      fun hf => clampLo_le hf hdl hd0
    have hdh' : isFin (clampHi dh0) = true → d ≤ val (clampHi dh0) :=
      fun hf => clampHi_ge hf hdh hd0
    obtain ⟨-, hal, hbl, fdl, fdh, hdl0⟩ := (lensReg_sound fal fah fbl fbh hdl' hdh' ha hb).2.1 h1
    have hbox : ∀ d' a' b', InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah)
        (val bl) (val bh) d' a' b' → LensCross a' b' d' := fun d' a' b' hq =>
      ((lensReg_sound fal fah fbl fbh (fun _ => hq.1.1) (fun _ => hq.1.2) hq.2.1
        hq.2.2).2.1 h1).1
    have hZ : ∀ d' a' b', InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah)
        (val bl) (val bh) d' a' b' → ZOK Z a' b' d' := fun d' a' b' hq =>
      lensAngles_sound fdl fdh fal fah fbl fbh hal.le hbl.le hdl0 hq.1 hq.2.1 hq.2.2
        (hbox d' a' b' hq)
    have hp : InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val al) (val ah) (val bl) (val bh)
        d a b := ⟨⟨hdl' fdl, hdh' fdh⟩, ha, hb⟩
    have hbox' : ∀ d' x y, InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val bl) (val bh)
        (val al) (val ah) d' x y → LensCross x y d' := fun d' x y hq =>
      (hbox d' y x ⟨hq.1, hq.2.2, hq.2.1⟩).symm
    have hZ' : ∀ d' x y, InBoxR (val (clampLo dl0)) (val (clampHi dh0)) (val bl) (val bh)
        (val al) (val ah) d' x y →
        ZOK (⟨Z.zbl, Z.zbh, Z.zal, Z.zah, Z.zgl, Z.zgh⟩ : ZAng α) x y d' := fun d' x y hq => by
      obtain ⟨hA, hB, hG⟩ := hZ d' y x ⟨hq.1, hq.2.2, hq.2.1⟩
      refine ⟨hB, hA, ?_⟩
      rw [lensAng_gam_swap y x d']
      exact hG
    obtain ⟨E1, E2, E3, E4, E5, E6⟩ := hE.2
    set H := (lensHessBase dl0 dh0 al ah bl bh).2
    have AA := aaaRefine_sound (cur := ((H.aa.lo, H.aa.ok), (H.aa.hi, H.aa.ok))) fdl fdh fal fah
      fbl fbh hdl0 hal.le hbl.le hbox hZ hp (lo_hi_of_encl E4)
    have BB := aaaRefine_sound (cur := ((H.bb.lo, H.bb.ok), (H.bb.hi, H.bb.ok))) fdl fdh fbl fbh
      fal fah hdl0 hbl.le hal.le hbox' hZ' ⟨hp.1, hp.2.2, hp.2.1⟩
      (by rw [hAA_swap]; exact lo_hi_of_encl E6)
    rw [hAA_swap] at BB
    have DD := addRefine_sound (cur := ((H.dd.lo, H.dd.ok), (H.dd.hi, H.dd.ok))) fdl fdh fal fah
      fbl fbh hbox hZ hp (lo_hi_of_encl E1)
    unfold HessEncl
    exact ⟨encl_of_lo_hi DD.1 DD.2, E2, E3, encl_of_lo_hi AA.1 AA.2, E5, encl_of_lo_hi BB.1 BB.2⟩
  · exact lensHessBase_sound fal fah fbl fbh hfl hd0 hdl hdh ha hb

/-! ## Interface for the chain rule -/

/-- `lensDC` (the derivative of `hasDerivAt_lens_clamp`) through the three clamped partials
enclosed by `lensGradIv_sound`. -/
theorem lensDC_eq (a b d x y z : ℝ) :
    lensDC a b d x y z = (2 * a * Real.arccos (lensCos a b d)) * x +
      (2 * b * Real.arccos (lensCos b a d)) * y + (-2 * a * √(1 - lensCos a b d ^ 2)) * z := by
  unfold lensDC; ring

end Lens

end Gap2

end

end TSPConstantL2
