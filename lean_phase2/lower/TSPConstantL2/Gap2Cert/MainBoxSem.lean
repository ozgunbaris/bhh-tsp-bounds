/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainGeoSem
import TSPConstantL2.Gap2Cert.MainRho

/-!
# G12 (iv): the geometry jets of a checker box

On a box `B` with `GeomBox B` (finite ordered ends, `0 ≤ s ≤ r₃`, `0 ≤ φ ≤ π`):

* `base_sem2`: the base jets of `baseJets L B` have second-order semantics (`BaseS2`);
* `halfw_spec`, `hwOf_spec`: the half-widths `hwOf B` bound `|qᵢ - cᵢ|` about the centre `c`;
* `geoCOK_centre`: the value rows of `geomJets` at order `0` on `centreBox B` are valid centre data
  (`GeoCOK`) for `B` with the half-widths `hwOf B`, when `Good` holds on `B`;
* `geomCentre_sem1`, `geomCentre_derH`: the jets `geomJets L B order (some C) (hwOf B)` with these
  centre data have first-order semantics and valid second-derivative rows on a box of positive
  widths with `Good` at every point.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Base Geo GeoC geomFromBase geomJets baseJets Box centreBox centre
  halfw hwOf w2Range w3Range)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Base jets -/

/-- Second-order semantics of the base jets. -/
structure BaseS2 (b : Base α) (κ c t : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  r3 : JSem2 b.r3 (fun q => crd q 0) lo hi
  r2 : JSem2 b.r2 r2F lo hi
  w2 : JSem2 b.w2 (w2F κ c t) lo hi
  w3 : JSem2 b.w3 (w3F κ c t) lo hi
  p2x : JSem2 b.p2x p2xF lo hi
  p2y : JSem2 b.p2y p2yF lo hi
  d23 : JSem2 b.d23 d23F lo hi
  rho : JSem2 b.rho rhoF lo hi

theorem GeomBox.pos {R : Box α} (h : GeomBox R) :
    ∀ q ∈ cbox (boxLo R) (boxHi R), 0 ≤ crd q 0 ∧ crd q 1 ≤ crd q 0 := by
  intro q hq
  obtain ⟨h0, -, h2, h3, -, -⟩ := h.pt hq
  have := h.s0
  have := h.sr
  constructor <;> linarith

theorem GeomBox.sub {B R : Box α} (hB : GeomBox B) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R)) : GeomBox R :=
  ⟨hR, hB.s0.trans (hs 1).1, ((hs 1).2.trans hB.sr).trans (hs 0).1, hB.p0.trans (hs 2).1,
    (hs 2).2.trans hB.ppi⟩

theorem base_sem2 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {R : Box α} (hR : GeomBox R) : BaseS2 (baseJets L R) κ c t (boxLo R) (boxHi R) :=
  ⟨coordJet_sem2 0 rfl rfl, r2J_sem2 R hR.ok, w2J_sem2 hL hκ hκ1 R, w3J_sem2 hL hκ hκ1 R,
    p2xJ_sem2 L R hR.ok, p2yJ_sem2 L R hR.ok, by rw [baseJets_d23]; exact d23Jet_sem2 hR,
    rhoJ_sem2 L R hR.ok hR.pos⟩

section BaseS2

variable {b : Base α} {κ c t : ℝ} {lo hi : Fin 3 → ℝ}

theorem BaseS2.val' (h : BaseS2 b κ c t lo hi) : BaseVal b κ c t lo hi :=
  ⟨h.r3.1, h.r2.1, h.w2.1, h.w3.1, h.p2x.1, h.p2y.1, h.d23.1, h.rho.1⟩

theorem BaseS2.s1 (h : BaseS2 b κ c t lo hi) (hab : ∀ i, lo i < hi i) : BaseS1 b κ c t lo hi :=
  ⟨h.r3.sem1 hab, h.r2.sem1 hab, h.w2.sem1 hab, h.w3.sem1 hab, h.p2x.sem1 hab, h.p2y.sem1 hab,
    h.d23.sem1 hab, h.rho.sem1 hab⟩

theorem BaseS2.dh (h : BaseS2 b κ c t lo hi) : BaseDH b κ c t lo hi :=
  ⟨h.r3.derH, h.r2.derH, h.w2.derH, h.w3.derH, h.p2x.derH, h.p2y.derH, h.d23.derH, h.rho.derH⟩

theorem BaseS2.mono (h : BaseS2 b κ c t lo hi) {lo' hi' : Fin 3 → ℝ} (hs : SubBox lo hi lo' hi') :
    BaseS2 b κ c t lo' hi' :=
  ⟨h.r3.mono hs, h.r2.mono hs, h.w2.mono hs, h.w3.mono hs, h.p2x.mono hs, h.p2y.mono hs,
    h.d23.mono hs, h.rho.mono hs⟩

end BaseS2

/-- `w₂, w₃ ≥ 0` and `r₂ > 0` on a box from the checker ranges. -/
theorem good_of_ranges {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (hr2 : val B.shi < val B.r3lo)
    (hw2 : (w2Range L B).ok = true) (hw2p : 0 ≤ val (w2Range L B).lo)
    (hw3 : (w3Range L B).ok = true) (hw3p : 0 ≤ val (w3Range L B).lo) :
    ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q := by
  intro q hq
  obtain ⟨h0, -, -, h3, -, -⟩ := hB.pt hq
  have e2 := ((w2J_sem2 hL hκ hκ1 B).1 q hq hw2).2.2.1
  have e3 := ((w3J_sem2 hL hκ hκ1 B).1 q hq hw3).2.2.1
  refine ⟨(hB.pos q hq).1, ?_, hw2p.trans e2, hw3p.trans e3⟩
  unfold r2F
  linarith

/-! ## Half-widths and centre data -/

theorem halfw_spec {lo hi : α} (fl : isFin lo = true) (fh : isFin hi = true)
    (hle : val lo ≤ val hi) (hf : isFin (halfw lo hi) = true) :
    (val hi - val lo) / 2 ≤ val (halfw lo hi) := by
  unfold halfw at hf ⊢
  dsimp only at hf ⊢
  split_ifs at hf ⊢ with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨fd, fe⟩ := h
    have k1 := le_subUp hi lo fh fl fd
    have k2 := le_ofDyadicUp (α := α) 1 1 fe
    norm_num at k2
    have k3 := le_mulUp_of_le fd fe hf (sub_nonneg.2 hle) (by norm_num : (0 : ℝ) ≤ 1 / 2) k1
      (by linarith)
    linarith
  · have k1 := le_subUp hi lo fh fl hf
    linarith

theorem hwOf_spec {B : Box α} (hB : BoxOK B) :
    ∀ q ∈ cbox (boxLo B) (boxHi B), ∀ i, isFin ((hwOf B).get i) = true →
      |crd q i - crd (ctr (boxLo B) (boxHi B)) i| ≤ val ((hwOf B).get i) := by
  intro q hq i hf
  rw [mem_cbox_iff] at hq
  have key : ∀ (lo hi : α), isFin lo = true → isFin hi = true → val lo ≤ val hi →
      isFin (halfw lo hi) = true → ∀ x : ℝ, val lo ≤ x → x ≤ val hi →
        |x - (val lo + val hi) / 2| ≤ val (halfw lo hi) := by
    intro lo hi fl fh hle hf' x h1 h2
    have := halfw_spec fl fh hle hf'
    rw [abs_le]
    constructor <;> linarith
  rw [crd_ctr]
  fin_cases i
  · exact key B.r3lo B.r3hi hB.f0 hB.f1 (hB.le 0) hf _ (hq 0).1 (hq 0).2
  · exact key B.slo B.shi hB.f2 hB.f3 (hB.le 1) hf _ (hq 1).1 (hq 1).2
  · exact key B.phlo B.phhi hB.f4 hB.f5 (hB.le 2) hf _ (hq 2).1 (hq 2).2

/-- A row enclosing `F` on the centre box gives centre data for the cell. -/
theorem centreOK_of {B : Box α} (hB : BoxOK B) {cv : Ival α} {F : P3 → ℝ}
    (h : ∀ q ∈ cbox (boxLo (centreBox B)) (boxHi (centreBox B)), Encl cv (F q)) :
    CentreOK (some cv) F (boxLo B) (boxHi B) (hwOf B) := by
  intro cv' e
  obtain rfl := Option.some.inj e
  exact ⟨_, ctr_mem_cbox hB.le, h _ (centreBox_ok hB).2.1, hwOf_spec hB⟩

/-- The centre box of a `GeomBox` with `Good` everywhere. -/
theorem centre_geom {κ c t : ℝ} {B : Box α} (hB : GeomBox B)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) :
    GeomBox (centreBox B) ∧ ∀ q ∈ cbox (boxLo (centreBox B)) (boxHi (centreBox B)), Good κ c t q := by
  obtain ⟨okP, -, hsub⟩ := centreBox_ok hB.ok
  exact ⟨hB.sub okP hsub, fun q hq => hG q (cbox_mono hsub hq)⟩

/-- **Centre data of the geometry jets.** -/
theorem geoCOK_centre (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) (hw0 : TSPCheckL2.Gap2.MainCell.T3 α) :
    GeoCOK (some (geomJets L (centreBox B) 0 none hw0).centre) κ c t (boxLo B) (boxHi B)
      (hwOf B) := by
  obtain ⟨hP, hGP⟩ := centre_geom hB hG
  have V := geo_val hAG 0 hw0 (base_sem2 hL hκ hκ1 hP).val' hGP
  have K := fun {cv : Ival α} {F : P3 → ℝ} (h : ∀ q ∈ cbox (boxLo (centreBox B))
    (boxHi (centreBox B)), Encl cv (F q)) => centreOK_of hB.ok h
  exact ⟨K V.p2x, K V.p2y, K V.d23, K V.rho, K V.b2o, K V.b3o, K V.b23, K V.q2, K V.q3, K V.b23o,
    K V.q23, K V.U, K V.a2, K V.a3, K (V.pi 0), K (V.pi 1), K (V.pi 2), K (V.pi 3)⟩

/-- **First-order semantics of the geometry jets of a cell** (centre data from `centreBox`). -/
theorem geomCentre_sem1 (hAG : TriAGHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (hlt : ∀ i, boxLo B i < boxHi B i)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) (order : Nat)
    (hw0 : TSPCheckL2.Gap2.MainCell.T3 α) :
    GeoS1 (geomJets L B order (some (geomJets L (centreBox B) 0 none hw0).centre) (hwOf B)) κ c t
      (boxLo B) (boxHi B) :=
  geo_sem1 hAG order ((base_sem2 hL hκ hκ1 hB).s1 hlt) hG (geoCOK_centre hAG hL hκ hκ1 hB hG hw0)

/-- **Second-derivative rows of the geometry jets of a cell.** -/
theorem geomCentre_derH (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B)
    (hlt : ∀ i, boxLo B i < boxHi B i) (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q)
    (order : Nat) (hw0 : TSPCheckL2.Gap2.MainCell.T3 α) :
    GeoDH (geomJets L B order (some (geomJets L (centreBox B) 0 none hw0).centre) (hwOf B)) κ c t
      (boxLo B) (boxHi B) :=
  geo_derH hH order (geomCentre_sem1 hAG hL hκ hκ1 hB hlt hG order hw0)
    (base_sem2 hL hκ hκ1 hB).dh hG

end MainCell

end

end Gap2

end TSPConstantL2
