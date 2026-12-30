/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlDistSound
import TSPConstantL2.Gap2Cert.AreaSound
import TSPConstantL2.Overlap.Mixture

/-!
# Soundness of the overlap checker: the discs of a box and a piece (Lemma O4)

For `boxDiscs` and `xDiscs` of `TSPCheckL2/Gap2/OvlGeom.lean`, in every model `DirArithModel`,
for every configuration `(r₃, s, φ)` of the box and every far point `(r₃ + u) e(θ)` of the piece:

* `wtentMin_spec`, `wtentMax_spec`: for `1 ≤ 1/κ ≤ 2`, `g_{r₃}(r₃ + off) ∓ |r₃ - r₃ᶜ|` is bounded by
  its values at the ends of `[r₃^lo, r₃^hi]`;
* `centrePt_spec`: `|q e(a) - (x₀, y₀)|` is at most the returned bound for `q ∈ [q^lo, q^hi]`;
* `b2in_sub`, `sub_b2out`, `b3in_sub`, `sub_b3out`, `sub_oout`, `p1in_sub`, `sub_p1out`: the
  checker discs lie inside, or contain, `B₂ = B(p₂, g(|p₂|))`, `B₃`, `O = B(o, r₃)` and
  `B(o, r₂)`;
* `xs_sub`, `sub_xe`: the same for `X = B(x, g(|x|))`.
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR ePt_norm ed_polar_le ed_smulPt ed_triangle
  ed_comm ed_nonneg disc_subset_disc_of_le disc_subset_disc_of_ge)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Small rules -/

theorem lo_withFlag' {c : Bool} {p : α × Bool} {x : ℝ} (h : c = true → Lo p x) :
    Lo (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.1 hp.2

theorem hi_withFlag' {c : Bool} {p : α × Bool} {x : ℝ} (h : c = true → Hi p x) :
    Hi (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.1 hp.2

theorem hi_subUpC {a b : α} (fa : fin a = true) (fb : fin b = true) :
    Hi (chk (subUp a b)) (vl a - vl b) := fun h => ⟨h, DirArithModel.le_subUp a b fa fb h⟩

theorem lo_subDnC {a b : α} (fa : fin a = true) (fb : fin b = true) :
    Lo (chk (subDn a b)) (vl a - vl b) := fun h => ⟨h, DirArithModel.subDn_le a b fa fb h⟩

theorem hi_chk_of {a : α} {x : ℝ} (h : fin a = true → x ≤ vl a) : Hi (chk a) x := fun hf =>
  ⟨hf, h hf⟩

theorem lo_chk_of {a : α} {x : ℝ} (h : fin a = true → vl a ≤ x) : Lo (chk a) x := fun hf =>
  ⟨hf, h hf⟩

theorem gR_sub (κ c t r3 q q' : ℝ) : gR κ c t r3 q' - gR κ c t r3 q = (q' - q) * (1 / κ) := by
  unfold gR; ring

/-- `W_{r₃}(q)` at a point `r₃` over an interval of `q`. -/
theorem wIv_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (r3 : α) {Q : Ival α}
    {q : ℝ} (hQ : Encl Q q) : Encl (wIv L r3 Q) (gR κ c t (vl r3) q) :=
  (((hQ.add hL.2.2.1).mul hL.1).sub (Encl.point r3)).congr (by unfold gR; ring)

/-! ## `wtent` -/

theorem wtent_min_real {κ c t lo hi r3c r3 off : ℝ} (hk1 : 1 ≤ 1 / κ) (hk2 : 1 / κ ≤ 2)
    (hr1 : lo ≤ r3) (hr2 : r3 ≤ hi) :
    min (gR κ c t lo (lo + off) - (r3c - lo)) (gR κ c t hi (hi + off) - (hi - r3c)) ≤
      gR κ c t r3 (r3 + off) - |r3 - r3c| := by
  have e : ∀ z, gR κ c t z (z + off) = (z + off - c - t) * (1 / κ) - z := by
    intro z; unfold gR; ring
  rw [e, e, e]
  rcases le_total r3 r3c with h | h
  · rw [abs_of_nonpos (by linarith)]
    refine (min_le_left _ _).trans ?_
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    refine (min_le_right _ _).trans ?_
    nlinarith

theorem wtent_max_real {κ c t lo hi r3c r3 off : ℝ} (hk1 : 1 ≤ 1 / κ) (hk2 : 1 / κ ≤ 2)
    (hr1 : lo ≤ r3) (hr2 : r3 ≤ hi) :
    gR κ c t r3 (r3 + off) + |r3 - r3c| ≤
      max (gR κ c t lo (lo + off) + (r3c - lo)) (gR κ c t hi (hi + off) + (hi - r3c)) := by
  have e : ∀ z, gR κ c t z (z + off) = (z + off - c - t) * (1 / κ) - z := by
    intro z; unfold gR; ring
  rw [e, e, e]
  rcases le_total r3 r3c with h | h
  · rw [abs_of_nonpos (by linarith)]
    refine le_trans ?_ (le_max_left _ _)
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    refine le_trans ?_ (le_max_right _ _)
    nlinarith

/-- The hypotheses on the level and the interval of `r₃` shared by the disc lemmas. -/
structure WHyp (L : LevelC α) (κ c t : ℝ) (r3lo r3hi r3c : α) (r3 : ℝ) : Prop where
  hL : LevelValid L κ c t
  k1 : 1 ≤ 1 / κ
  k2 : 1 / κ ≤ 2
  flo : fin r3lo = true
  fhi : fin r3hi = true
  fc : fin r3c = true
  c_lo : vl r3lo ≤ vl r3c
  c_hi : vl r3c ≤ vl r3hi
  r_lo : vl r3lo ≤ r3
  r_hi : r3 ≤ vl r3hi

theorem wtentMin_spec {L : LevelC α} {κ c t : ℝ} {r3lo r3hi r3c : α} {r3 : ℝ}
    (H : WHyp L κ c t r3lo r3hi r3c r3) (off : α) :
    Lo (wtentMin L r3lo r3hi r3c off) (gR κ c t r3 (r3 + vl off) - |r3 - vl r3c|) := by
  unfold wtentMin
  dsimp only
  have w0 := wIv_encl H.hL r3lo ((Encl.point r3lo).add (Encl.point off))
  have w1 := wIv_encl H.hL r3hi ((Encl.point r3hi).add (Encl.point off))
  have v1 := lo_sub (lo_of_encl w0) (hi_subUpC H.fc H.flo)
  have v2 := lo_sub (lo_of_encl w1) (hi_subUpC H.fhi H.fc)
  exact (lo_minLB v1 v2).mono (wtent_min_real H.k1 H.k2 H.r_lo H.r_hi)

theorem wtentMax_spec {L : LevelC α} {κ c t : ℝ} {r3lo r3hi r3c : α} {r3 : ℝ}
    (H : WHyp L κ c t r3lo r3hi r3c r3) (off : α) :
    Hi (wtentMax L r3lo r3hi r3c off) (gR κ c t r3 (r3 + vl off) + |r3 - vl r3c|) := by
  unfold wtentMax
  dsimp only
  have w0 := wIv_encl H.hL r3lo ((Encl.point r3lo).add (Encl.point off))
  have w1 := wIv_encl H.hL r3hi ((Encl.point r3hi).add (Encl.point off))
  have v1 := hi_add (hi_of_encl w0) (hi_subUpC H.fc H.flo)
  have v2 := hi_add (hi_of_encl w1) (hi_subUpC H.fhi H.fc)
  exact (hi_maxUB v1 v2).mono (wtent_max_real H.k1 H.k2 H.r_lo H.r_hi)

/-! ## Centres -/

/-- **`centre_pt`**: `|q e(a) - (x₀, y₀)| ≤ E` for `q ∈ [q^lo, q^hi]`. -/
theorem centrePt_spec (qlo qhi ang : α) {q : ℝ} (h1 : vl qlo ≤ q) (h2 : q ≤ vl qhi) :
    Hi (centrePt qlo qhi ang).2.2
      (ed (smulPt q (ePt (vl ang))) (vl (centrePt qlo qhi ang).1,
        vl (centrePt qlo qhi ang).2.1)) := by
  have hQ : Encl (Ival.mkChk qlo qhi true : Ival α) q := Encl.mkChk fun _ _ _ => ⟨h1, h2⟩
  have hX := hQ.mul (cosPt_encl ang)
  have hY := hQ.mul (sinPt_encl ang)
  unfold centrePt
  dsimp only
  refine hi_withFlag' fun hf => ?_
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨hXo, hYo⟩, fx⟩, fy⟩ := hf
  have dev : ∀ {I : Ival α} {z : ℝ} (hI : Encl I z) (hIo : I.ok = true) (m : α)
      (fm : fin m = true),
      Hi (maxUB (chk (subUp I.hi m)) (chk (subUp m I.lo))) |z - vl m| := by
    intro I z hI hIo m fm
    obtain ⟨fl, fh, l, h⟩ := hI hIo
    refine (hi_maxUB (hi_subUpC fh fm) (hi_subUpC fm fl)).mono ?_
    rcases le_total (vl m) z with hz | hz
    · rw [abs_of_nonneg (by linarith)]; exact le_max_of_le_left (by linarith)
    · rw [abs_of_nonpos (by linarith)]; exact le_max_of_le_right (by linarith)
  have ex := dev hX hXo _ fx
  have ey := dev hY hYo _ fy
  have e2 := hi_add (hi_mul ex ex (abs_nonneg _) (abs_nonneg _))
    (hi_mul ey ey (abs_nonneg _) (abs_nonneg _))
  refine (hi_sqrt e2 (by positivity)).mono (le_of_eq ?_)
  unfold ed smulPt ePt
  simp only [abs_mul_abs_self]
  ring_nf

/-- The distance of a polar point to a centre near another polar point. -/
theorem polar_centre_ed {q qc θ θc E : ℝ} {c0 : ℝ × ℝ}
    (hE : ed (smulPt qc (ePt θc)) c0 ≤ E) (hqc : 0 ≤ qc) :
    ed (smulPt q (ePt θ)) c0 ≤ |q - qc| + qc * |θ - θc| + E := by
  have h1 := ed_polar_le q qc θ θc
  rw [abs_of_nonneg hqc] at h1
  have h2 := ed_triangle (smulPt q (ePt θ)) (smulPt qc (ePt θc)) c0
  linarith

/-- The real disc of a checker disc. -/
def dsk (D : Disc α) : Set (ℝ × ℝ) := disc (vl D.cx, vl D.cy) (vl D.R.1)

theorem innerDisc_empty {cx cy : α} {R : α × Bool} (h : (innerDisc cx cy R).empty = false) :
    R.2 = true ∧ pos R.1 = true := by
  unfold innerDisc at h
  simpa using h

theorem dsk_innerDisc (cx cy : α) (R : α × Bool) :
    dsk (innerDisc cx cy R) = disc (vl cx, vl cy) (vl R.1) := rfl

/-! ## The discs of a box -/

/-- The hypotheses of the box lemmas: the checks of `corrBox` and `boxDiscs`, and a configuration
`(r₃, s, φ)` of the box. -/
structure BoxHyp (L : LevelC α) (κ c t : ℝ) (r3lo r3hi slo shi phlo phhi : α) (r3 s φ : ℝ) :
    Prop where
  hC : constOK α = true
  hL : LevelValid L κ c t
  k1 : 1 ≤ 1 / κ
  k2 : 1 / κ ≤ 2
  ok : (boxDiscs L r3lo r3hi slo shi phlo phhi).ok = true
  fslo : fin slo = true
  fshi : fin shi = true
  fphlo : fin phlo = true
  fphhi : fin phhi = true
  r_lo : vl r3lo ≤ r3
  r_hi : r3 ≤ vl r3hi
  s_lo : vl slo ≤ s
  s_hi : s ≤ vl shi
  ph_lo : vl phlo ≤ φ
  ph_hi : φ ≤ vl phhi

section Box

variable {L : LevelC α} {κ c t : ℝ} {r3lo r3hi slo shi phlo phhi : α} {r3 s φ : ℝ}

theorem BoxHyp.okParts (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) :
    pos (subDn r3lo shi) = true ∧ fin (subUp r3hi slo) = true ∧
      ((Ival.point (midDn r3lo r3hi)).sub (Ival.point slo)).ok = true ∧
      isNonneg ((Ival.point (midDn r3lo r3hi)).sub (Ival.point slo)).lo = true ∧
      leC r3lo (midDn r3lo r3hi) = true ∧ leC (midDn r3lo r3hi) r3hi = true ∧
      leC phlo (midDn phlo phhi) = true ∧ leC (midDn phlo phhi) phhi = true := by
  have h := H.ok
  simp only [boxDiscs, Bool.and_eq_true] at h
  tauto

theorem BoxHyp.whyp (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) :
    WHyp L κ c t r3lo r3hi (midDn r3lo r3hi) r3 := by
  obtain ⟨-, -, -, -, h1, h2, -, -⟩ := H.okParts
  obtain ⟨f1, f2, v1⟩ := leC_spec h1
  obtain ⟨-, f3, v2⟩ := leC_spec h2
  exact ⟨H.hL, H.k1, H.k2, f1, f3, f2, v1, v2, H.r_lo, H.r_hi⟩

/-- `|φ - φᶜ| ≤ hph`. -/
theorem BoxHyp.hph (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) :
    Hi (maxUB (chk (subUp (midDn phlo phhi) phlo)) (chk (subUp phhi (midDn phlo phhi))))
      |φ - vl (midDn phlo phhi)| := by
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := H.okParts
  obtain ⟨f1, f2, v1⟩ := leC_spec h1
  obtain ⟨-, f3, v2⟩ := leC_spec h2
  refine (hi_maxUB (hi_subUpC f2 f1) (hi_subUpC f3 f2)).mono ?_
  rcases le_total φ (vl (midDn phlo phhi)) with h | h
  · rw [abs_of_nonpos (by linarith)]; exact le_max_of_le_left (by linarith [H.ph_lo])
  · rw [abs_of_nonneg (by linarith)]; exact le_max_of_le_right (by linarith [H.ph_hi])

/-- **`B₂^in ⊆ B₂`.** -/
theorem b2in_sub (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (he : (boxDiscs L r3lo r3hi slo shi phlo phhi).b2in.empty = false) :
    dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).b2in ⊆
      disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)) := by
  have W := H.whyp
  have hph := H.hph
  revert he
  simp only [boxDiscs]
  split_ifs with hq
  · intro he
    obtain ⟨heR, -⟩ := innerDisc_empty he
    simp only [Bool.and_eq_true] at hq
    set r3c := midDn r3lo r3hi
    set phc := midDn phlo phhi
    set qi := (Ival.point r3c).sub (Ival.point shi)
    have hqe : Encl qi (vl r3c - vl shi) := (Encl.point r3c).sub (Encl.point shi)
    obtain ⟨-, -, ql, qh⟩ := hqe hq.1
    have qpos := (pos_spec hq.2).2
    set qc := vl r3c - vl shi
    have hcen := centrePt_spec qi.lo qi.hi phc ql qh
    have hw := wtentMin_spec W (neg shi)
    have hvn : vl (neg shi) = -vl shi := (DirArithModel.val_neg shi H.fshi).2
    have hm : Hi (mulHi (chk qi.hi) (maxUB (chk (subUp phc phlo)) (chk (subUp phhi phc))))
        (qc * |φ - vl phc|) :=
      hi_mul (hi_chk_of fun _ => qh) hph (by linarith) (abs_nonneg _)
    have hR := lo_sub (lo_sub hw hm) hcen
    obtain ⟨-, hRv⟩ := hR heR
    rw [dsk_innerDisc]
    refine disc_subset_disc_of_le ?_
    have hd := polar_centre_ed (q := r3 - s) (θ := φ) (qc := qc) (θc := vl phc)
      (c0 := (vl (centrePt qi.lo qi.hi phc).1, vl (centrePt qi.lo qi.hi phc).2.1)) le_rfl
      (by linarith)
    have hg := gR_sub κ c t r3 (r3 - vl shi) (r3 - s)
    have habs : |r3 - s - qc| ≤ |r3 - vl r3c| + (vl shi - s) := by
      rw [show r3 - s - qc = (r3 - vl r3c) + (vl shi - s) by ring]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (show 0 ≤ vl shi - s by linarith [H.s_hi])]
    have hk : vl shi - s ≤ (r3 - s - (r3 - vl shi)) * (1 / κ) := by
      nlinarith [H.s_hi, H.k1]
    rw [hvn, ← sub_eq_add_neg] at hRv
    linarith
  · intro he; exact absurd he (by decide)

/-- **`B₂ ⊆ B₂^out`.** -/
theorem sub_b2out (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (hR : (boxDiscs L r3lo r3hi slo shi phlo phhi).b2out.R.2 = true) :
    disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)) ⊆
      dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).b2out := by
  have W := H.whyp
  have hph := H.hph
  obtain ⟨-, -, hqo, hqn, -, -, -, -⟩ := H.okParts
  simp only [boxDiscs] at hR ⊢
  set r3c := midDn r3lo r3hi
  set phc := midDn phlo phhi
  set qo := (Ival.point r3c).sub (Ival.point slo)
  have hqe : Encl qo (vl r3c - vl slo) := (Encl.point r3c).sub (Encl.point slo)
  obtain ⟨-, -, ql, qh⟩ := hqe hqo
  have qnn := (DirArithModel.isNonneg_sound hqn).2
  set qc := vl r3c - vl slo
  have hcen := centrePt_spec qo.lo qo.hi phc ql qh
  have hw := wtentMax_spec W (neg slo)
  have hvn : vl (neg slo) = -vl slo := (DirArithModel.val_neg slo H.fslo).2
  have hm : Hi (mulHi (chk qo.hi) (maxUB (chk (subUp phc phlo)) (chk (subUp phhi phc))))
      (qc * |φ - vl phc|) :=
    hi_mul (hi_chk_of fun _ => qh) hph (by linarith) (abs_nonneg _)
  have hR' := hi_withFlag (c := qo.ok) (hi_add (hi_add hw hm) hcen)
  obtain ⟨-, hRv⟩ := hR' hR
  unfold dsk
  refine disc_subset_disc_of_ge ?_
  have hd := polar_centre_ed (q := r3 - s) (θ := φ) (qc := qc) (θc := vl phc)
    (c0 := (vl (centrePt qo.lo qo.hi phc).1, vl (centrePt qo.lo qo.hi phc).2.1)) le_rfl
    (by linarith)
  have hg := gR_sub κ c t r3 (r3 - s) (r3 - vl slo)
  have habs : |r3 - s - qc| ≤ |r3 - vl r3c| + (s - vl slo) := by
    rw [show r3 - s - qc = (r3 - vl r3c) + -(s - vl slo) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_of_nonneg (show 0 ≤ s - vl slo by linarith [H.s_lo])]
  have hk : s - vl slo ≤ (r3 - vl slo - (r3 - s)) * (1 / κ) := by
    nlinarith [H.s_lo, H.k1]
  rw [hvn, ← sub_eq_add_neg] at hRv
  simp only
  linarith

theorem ePt_zero_smul (q : ℝ) : smulPt q (ePt 0) = (q, 0) := by
  simp [smulPt, ePt]

theorem ed_axis (a b : ℝ) : ed (a, 0) (b, 0) = |a - b| := by
  rw [← ePt_zero_smul, ← ePt_zero_smul, ed_smulPt a b (ePt_norm 0)]

/-- **`B₃^in ⊆ B₃`.** -/
theorem b3in_sub (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (he : (boxDiscs L r3lo r3hi slo shi phlo phhi).b3in.empty = false) :
    dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).b3in ⊆
      disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3) := by
  have W := H.whyp
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec H.hC
  simp only [boxDiscs] at he ⊢
  obtain ⟨heR, -⟩ := innerDisc_empty he
  rw [dsk_innerDisc]
  obtain ⟨-, hRv⟩ := wtentMin_spec W zeroDn heR
  rw [z0, add_zero] at hRv
  refine disc_subset_disc_of_le ?_
  rw [z0, ePt_zero_smul, ed_axis]
  linarith

/-- **`B₃ ⊆ B₃^out`.** -/
theorem sub_b3out (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (hR : (boxDiscs L r3lo r3hi slo shi phlo phhi).b3out.R.2 = true) :
    disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3) ⊆
      dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).b3out := by
  have W := H.whyp
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec H.hC
  simp only [boxDiscs] at hR ⊢
  obtain ⟨-, hRv⟩ := wtentMax_spec W zeroDn hR
  rw [z0, add_zero] at hRv
  unfold dsk
  refine disc_subset_disc_of_ge ?_
  simp only
  rw [z0, ePt_zero_smul, ed_axis]
  linarith

theorem disc0_mono {r r' : ℝ} (h : r ≤ r') : disc (0, 0) r ⊆ disc (0, 0) r' :=
  fun _ hq => le_trans hq h

/-- **`O ⊆ O^out`.** -/
theorem sub_oout (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) :
    disc (0, 0) r3 ⊆ dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).oout := by
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec H.hC
  simp only [boxDiscs, dsk, chk]
  rw [z0]
  exact disc0_mono H.r_hi

/-- **`P₁^in ⊆ B(o, r₂)`.** -/
theorem p1in_sub (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (he : (boxDiscs L r3lo r3hi slo shi phlo phhi).p1in.empty = false) :
    dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).p1in ⊆ disc (0, 0) (r3 - s) := by
  have W := H.whyp
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec H.hC
  simp only [boxDiscs] at he ⊢
  obtain ⟨heR, -⟩ := innerDisc_empty he
  rw [dsk_innerDisc, z0]
  have := DirArithModel.subDn_le r3lo shi W.flo H.fshi heR
  exact disc0_mono (by simp only [chk]; linarith [H.r_lo, H.s_hi])

/-- **`B(o, r₂) ⊆ P₁^out`.** -/
theorem sub_p1out (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ)
    (hR : (boxDiscs L r3lo r3hi slo shi phlo phhi).p1out.R.2 = true) :
    disc (0, 0) (r3 - s) ⊆ dsk (boxDiscs L r3lo r3hi slo shi phlo phhi).p1out := by
  have W := H.whyp
  obtain ⟨-, z0, -, -, -, -, -, -⟩ := constOK_spec H.hC
  simp only [boxDiscs, chk] at hR ⊢
  unfold dsk
  simp only
  rw [z0]
  have := DirArithModel.le_subUp r3hi slo W.fhi H.fslo hR
  exact disc0_mono (by linarith [H.r_hi, H.s_lo])

end Box

/-! ## The discs of a piece -/

theorem subLo_flag {a b : α × Bool} (h : (subLo a b).2 = true) : a.2 = true ∧ b.2 = true := by
  simp only [subLo, addLo, negB, Bool.and_eq_true] at h; exact h.1

theorem addHi_flag {a b : α × Bool} (h : (addHi a b).2 = true) : a.2 = true ∧ b.2 = true := by
  simp only [addHi, Bool.and_eq_true] at h; exact h.1

theorem mulHi_flag {a b : α × Bool} (h : (mulHi a b).2 = true) : a.2 = true ∧ b.2 = true := by
  simp only [mulHi, Bool.and_eq_true] at h; exact h.1

/-- The hypotheses of the piece lemmas. -/
structure PieceHyp (L : LevelC α) (κ c t : ℝ) (r3lo r3hi ua ub tha thb : α) (r3 u θ : ℝ) :
    Prop where
  hL : LevelValid L κ c t
  k1 : 1 ≤ 1 / κ
  k2 : 1 / κ ≤ 2
  flo : fin r3lo = true
  fhi : fin r3hi = true
  fua : fin ua = true
  fub : fin ub = true
  ftha : fin tha = true
  fthb : fin thb = true
  r_lo : vl r3lo ≤ r3
  r_hi : r3 ≤ vl r3hi
  u_lo : vl ua ≤ u
  u_hi : u ≤ vl ub
  th_lo : vl tha ≤ θ
  th_hi : θ ≤ vl thb

section Piece

variable {L : LevelC α} {κ c t : ℝ} {r3lo r3hi ua ub tha thb : α} {r3 u θ : ℝ}

/-- What the flag `inside` of `xDiscs` gives. -/
theorem PieceHyp.inside (H : PieceHyp L κ c t r3lo r3hi ua ub tha thb r3 u θ)
    (h : (leC r3lo (midDn r3lo r3hi) && leC (midDn r3lo r3hi) r3hi && leC tha (midDn tha thb) &&
      leC (midDn tha thb) thb &&
      isNonneg ((Ival.point (midDn r3lo r3hi)).add (Ival.point ua)).lo) = true) :
    WHyp L κ c t r3lo r3hi (midDn r3lo r3hi) r3 ∧
      Hi (maxUB (chk (subUp (midDn tha thb) tha)) (chk (subUp thb (midDn tha thb))))
        |θ - vl (midDn tha thb)| ∧
      0 ≤ vl ((Ival.point (midDn r3lo r3hi)).add (Ival.point ua)).lo := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨f1, f2, v1⟩ := leC_spec h1
  obtain ⟨-, f3, v2⟩ := leC_spec h2
  obtain ⟨g1, g2, w1⟩ := leC_spec h3
  obtain ⟨-, g3, w2⟩ := leC_spec h4
  refine ⟨⟨H.hL, H.k1, H.k2, f1, f3, f2, v1, v2, H.r_lo, H.r_hi⟩, ?_,
    (DirArithModel.isNonneg_sound h5).2⟩
  refine (hi_maxUB (hi_subUpC g2 g1) (hi_subUpC g3 g2)).mono ?_
  rcases le_total θ (vl (midDn tha thb)) with h | h
  · rw [abs_of_nonpos (by linarith)]; exact le_max_of_le_left (by linarith [H.th_lo])
  · rw [abs_of_nonneg (by linarith)]; exact le_max_of_le_right (by linarith [H.th_hi])

/-- **`X_s ⊆ X`.** -/
theorem xs_sub (H : PieceHyp L κ c t r3lo r3hi ua ub tha thb r3 u θ)
    (hg : (xDiscs L r3lo r3hi ua ub tha thb).2.2.1.2 = true) :
    disc (vl (xDiscs L r3lo r3hi ua ub tha thb).1, vl (xDiscs L r3lo r3hi ua ub tha thb).2.1)
        (vl (xDiscs L r3lo r3hi ua ub tha thb).2.2.1.1) ⊆
      disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) := by
  simp only [xDiscs, withFlag] at hg ⊢
  rw [Bool.and_eq_true] at hg
  obtain ⟨hin, hR⟩ := hg
  obtain ⟨W, hth, qnn⟩ := H.inside hin
  set r3c := midDn r3lo r3hi
  set thc := midDn tha thb
  set q := (Ival.point r3c).add (Ival.point ua)
  have hqe : Encl q (vl r3c + vl ua) := (Encl.point r3c).add (Encl.point ua)
  have hqo : q.ok = true := (mulHi_flag (subLo_flag (subLo_flag hR).1).2).1
  obtain ⟨-, -, ql, qh⟩ := hqe hqo
  set qc := vl r3c + vl ua
  have hcen := centrePt_spec q.lo q.hi thc ql qh
  have hw := wtentMin_spec W ua
  have hm : Hi (mulHi (q.hi, q.ok) (maxUB (chk (subUp thc tha)) (chk (subUp thb thc))))
      (qc * |θ - vl thc|) :=
    hi_mul (fun _ => ⟨(hqe hqo).2.1, qh⟩) hth (by linarith) (abs_nonneg _)
  obtain ⟨-, hRv⟩ := lo_sub (lo_sub hw hm) hcen hR
  refine disc_subset_disc_of_le ?_
  have hd := polar_centre_ed (q := r3 + u) (θ := θ) (qc := qc) (θc := vl thc)
    (c0 := (vl (centrePt q.lo q.hi thc).1, vl (centrePt q.lo q.hi thc).2.1)) le_rfl
    (by linarith)
  have hgs := gR_sub κ c t r3 (r3 + vl ua) (r3 + u)
  have habs : |r3 + u - qc| ≤ |r3 - vl r3c| + (u - vl ua) := by
    rw [show r3 + u - qc = (r3 - vl r3c) + (u - vl ua) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (show 0 ≤ u - vl ua by linarith [H.u_lo])]
  have hk : u - vl ua ≤ (r3 + u - (r3 + vl ua)) * (1 / κ) := by
    nlinarith [H.u_lo, H.k1]
  linarith

/-- **`X ⊆ X_e`.** -/
theorem sub_xe (H : PieceHyp L κ c t r3lo r3hi ua ub tha thb r3 u θ)
    (hg : (xDiscs L r3lo r3hi ua ub tha thb).2.2.2.2 = true) :
    disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) ⊆
      disc (vl (xDiscs L r3lo r3hi ua ub tha thb).1, vl (xDiscs L r3lo r3hi ua ub tha thb).2.1)
        (vl (xDiscs L r3lo r3hi ua ub tha thb).2.2.2.1) := by
  simp only [xDiscs, withFlag] at hg ⊢
  rw [Bool.and_eq_true] at hg
  obtain ⟨hin, hR⟩ := hg
  obtain ⟨W, hth, qnn⟩ := H.inside hin
  set r3c := midDn r3lo r3hi
  set thc := midDn tha thb
  set q := (Ival.point r3c).add (Ival.point ua)
  have hqe : Encl q (vl r3c + vl ua) := (Encl.point r3c).add (Encl.point ua)
  have hqo : q.ok = true := (mulHi_flag (addHi_flag (addHi_flag hR).1).2).1
  obtain ⟨-, -, ql, qh⟩ := hqe hqo
  set qc := vl r3c + vl ua
  have hcen := centrePt_spec q.lo q.hi thc ql qh
  have hw := wtentMax_spec W ub
  have hm : Hi (mulHi (q.hi, q.ok) (maxUB (chk (subUp thc tha)) (chk (subUp thb thc))))
      (qc * |θ - vl thc|) :=
    hi_mul (fun _ => ⟨(hqe hqo).2.1, qh⟩) hth (by linarith) (abs_nonneg _)
  obtain ⟨-, hRv⟩ := hi_add (hi_add (hi_add hw (hi_subUpC H.fub H.fua)) hm) hcen hR
  refine disc_subset_disc_of_ge ?_
  have hd := polar_centre_ed (q := r3 + u) (θ := θ) (qc := qc) (θc := vl thc)
    (c0 := (vl (centrePt q.lo q.hi thc).1, vl (centrePt q.lo q.hi thc).2.1)) le_rfl
    (by linarith)
  have hgs := gR_sub κ c t r3 (r3 + u) (r3 + vl ub)
  have habs : |r3 + u - qc| ≤ |r3 - vl r3c| + (u - vl ua) := by
    rw [show r3 + u - qc = (r3 - vl r3c) + (u - vl ua) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (show 0 ≤ u - vl ua by linarith [H.u_lo])]
  have hk : 0 ≤ (r3 + vl ub - (r3 + u)) * (1 / κ) := by
    nlinarith [H.u_hi, H.k1]
  linarith [H.u_hi]

end Piece

end Gap2.Ovl

end

end TSPConstantL2
