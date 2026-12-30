/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlLoopSound
import TSPCheckL2.Gap2.OvlMain
import TSPConstantL2.Gap2Cert.MainBase

/-!
# Soundness of `mainBoxL` and of `corrBoxM`

`mainBoxL` (the Lean `main_box`) gives `MainOK` at every configuration of the box from two named
hypotheses on the main-cell geometry of `TSPCheckL2.Gap2.MainCell`, both stated only for boxes
`B` that pass `mainGate L B n` (`mainGate_facts`: finite ends, strictly increasing sub-box edges,
`0 ≤ s^lo`, `s^hi < r₃^lo`, `0 ≤ φ^lo`, `φ^hi ≤ π`, `w2Range`, `w3Range` valid with lower ends
`> 0`):

* `GeoRowsHyp`: at a configuration of a sub-box of `B`, the value rows of `geomBox` on the
  sub-box (`a₂, a₃, U, π₀₀, π₁₀, π₀₁, π₁₁`) enclose the true values;
* `D23Hyp`: at a configuration of `B`, `memRanges L B 2`, `memRanges L B 3` enclose
  `|p₃ - p₂| - w₂`, `|p₂ - p₃| - w₃`; `rangeHyp_of` adds the other four ranges (`RangeHyp`).

Everything else (covering by the sub-boxes, the hull, the clamps, the statuses) is proved here:
`mainBoxL_sound`, and `corrBoxM_farCorr_hyp`, the `FarCorr` statement for `corrBoxM` under the
two hypotheses. `OvlHyp.lean` proves both hypotheses from the main-cell theorems of
`MainOvlHyp.lean` and states `corrBoxM_farCorr` with `TriAGHyp` as its only named hypothesis.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR D1 memOf Pw patReg polarPiece argPt bitZ Pat)
open BHHBounds (Pt euclidDist)
open Classical

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## The hull -/

theorem hullPair_spec {p q : α × α} {I : Ival α} (h : hullPair p I = some q)
    (f1 : fin p.1 = true) (f2 : fin p.2 = true) (f3 : fin I.lo = true) (f4 : fin I.hi = true) :
    fin q.1 = true ∧ fin q.2 = true ∧ vl q.1 ≤ vl p.1 ∧ vl q.1 ≤ vl I.lo ∧ vl p.2 ≤ vl q.2 ∧
      vl I.hi ≤ vl q.2 := by
  unfold hullPair at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    refine ⟨by assumption, by assumption, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact le_rfl
      | exact DirArithModel.le_sound _ _ (by assumption) (by assumption) (by assumption)

theorem foldl_hull_none (Js : List (Ival α)) :
    Js.foldl (fun acc J => acc.bind fun p => hullPair p J) (none : Option (α × α)) = none := by
  induction Js with
  | nil => rfl
  | cons J Js ih => exact ih

theorem foldl_hull_spec : ∀ (Js : List (Ival α)) (p0 p : α × α), fin p0.1 = true →
    fin p0.2 = true → (∀ J ∈ Js, fin J.lo = true ∧ fin J.hi = true) →
    Js.foldl (fun acc J => acc.bind fun p => hullPair p J) (some p0) = some p →
    fin p.1 = true ∧ fin p.2 = true ∧ vl p.1 ≤ vl p0.1 ∧ vl p0.2 ≤ vl p.2 ∧
      ∀ J ∈ Js, vl p.1 ≤ vl J.lo ∧ vl J.hi ≤ vl p.2
  | [], p0, p, f1, f2, _, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨f1, f2, le_rfl, le_rfl, fun J hJ => by simp at hJ⟩
  | J :: Js, p0, p, f1, f2, hf, h => by
    simp only [List.foldl_cons, Option.bind_some] at h
    rcases hq : hullPair p0 J with _ | q
    · rw [hq, foldl_hull_none] at h; exact absurd h (by simp)
    · rw [hq] at h
      obtain ⟨fJ1, fJ2⟩ := hf J (List.mem_cons_self ..)
      obtain ⟨g1, g2, a1, a2, a3, a4⟩ := hullPair_spec hq f1 f2 fJ1 fJ2
      obtain ⟨e1, e2, b1, b2, hb⟩ :=
        foldl_hull_spec Js q p g1 g2 (fun K hK => hf K (List.mem_cons_of_mem _ hK)) h
      refine ⟨e1, e2, b1.trans a1, a3.trans b2, fun K hK => ?_⟩
      rcases List.mem_cons.1 hK with rfl | hK
      · exact ⟨b1.trans a2, a4.trans b2⟩
      · exact hb K hK

theorem hullOne_spec {Is : List (Ival α)} {p : α × α} (h : hullOne Is = some p)
    (hf : ∀ I ∈ Is, fin I.lo = true ∧ fin I.hi = true) :
    fin p.1 = true ∧ fin p.2 = true ∧ ∀ I ∈ Is, vl p.1 ≤ vl I.lo ∧ vl I.hi ≤ vl p.2 := by
  cases Is with
  | nil => simp [hullOne] at h
  | cons I Js =>
    unfold hullOne at h
    obtain ⟨fI1, fI2⟩ := hf I (List.mem_cons_self ..)
    obtain ⟨e1, e2, b1, b2, hb⟩ := foldl_hull_spec Js (I.lo, I.hi) p fI1 fI2
      (fun K hK => hf K (List.mem_cons_of_mem _ hK)) h
    refine ⟨e1, e2, fun K hK => ?_⟩
    rcases List.mem_cons.1 hK with rfl | hK
    · exact ⟨b1, b2⟩
    · exact hb K hK

/-! ## Covering by the sub-boxes -/

theorem edge_zero (lo hi : α) (n : ℕ) : edge lo hi n 0 = lo := by unfold edge; simp

theorem edge_last (lo hi : α) {n : ℕ} (hn : 0 < n) : edge lo hi n n = hi := by
  unfold edge; simp [hn.ne']

theorem edge_cover {lo hi : α} {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : vl lo ≤ x) (h1 : x ≤ vl hi) :
    ∃ k < n, vl (edge lo hi n k) ≤ x ∧ x ≤ vl (edge lo hi n (k + 1)) := by
  by_contra hne
  push_neg at hne
  have hall : ∀ k ≤ n, vl (edge lo hi n k) ≤ x := by
    intro k hk
    induction k with
    | zero => rw [edge_zero]; exact h0
    | succ k ih => exact (hne k (by omega) (ih (by omega))).le
  have := hne (n - 1) (by omega) (hall (n - 1) (by omega))
  rw [Nat.sub_add_cancel hn, edge_last lo hi hn] at this
  linarith

theorem edgesOK_fin {lo hi : α} {n : ℕ} (hn : 0 < n) (h : edgesOK lo hi n = true) :
    fin lo = true ∧ fin hi = true := by
  simp only [edgesOK, List.all_eq_true, List.mem_range] at h
  have a := (ltC_spec (h 0 hn)).1
  have b := (ltC_spec (h (n - 1) (by omega))).2.1
  rw [edge_zero] at a
  rw [Nat.sub_add_cancel hn, edge_last lo hi hn] at b
  exact ⟨a, b⟩

theorem subBox_mem (B : MainCell.Box α) {n i1 i2 i3 : ℕ} (h1 : i1 < n) (h2 : i2 < n)
    (h3 : i3 < n) : subBox B n i1 i2 i3 ∈ subBoxes B n := by
  simp only [subBoxes, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i1, h1, i2, h2, i3, h3, rfl⟩

theorem edgesOK_step {lo hi : α} {n : ℕ} (h : edgesOK lo hi n = true) {k : ℕ} (hk : k < n) :
    fin (edge lo hi n k) = true ∧ fin (edge lo hi n (k + 1)) = true ∧
      vl (edge lo hi n k) < vl (edge lo hi n (k + 1)) := by
  simp only [edgesOK, List.all_eq_true, List.mem_range] at h
  exact ltC_spec (h k hk)

theorem edgesOK_mono {lo hi : α} {n : ℕ} (h : edgesOK lo hi n = true) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ n) : vl (edge lo hi n k) ≤ vl (edge lo hi n m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (edgesOK_step h (by omega)).2.2.le

/-- The ends of the sub-interval `k < n` are finite, lie in `[lo, hi]` and increase strictly. -/
theorem edge_sub {lo hi : α} {n : ℕ} (h : edgesOK lo hi n = true) {k : ℕ} (hk : k < n) :
    fin (edge lo hi n k) = true ∧ fin (edge lo hi n (k + 1)) = true ∧
      vl lo ≤ vl (edge lo hi n k) ∧ vl (edge lo hi n k) < vl (edge lo hi n (k + 1)) ∧
      vl (edge lo hi n (k + 1)) ≤ vl hi := by
  obtain ⟨f1, f2, l⟩ := edgesOK_step h hk
  have a := edgesOK_mono h (Nat.zero_le k) hk.le
  have b := edgesOK_mono h (Nat.succ_le_of_lt hk) le_rfl
  rw [edge_zero] at a
  rw [edge_last lo hi (by omega : 0 < n)] at b
  exact ⟨f1, f2, a, l, b⟩

/-! ## What `mainGate` certifies -/

/-- The facts certified by `mainGate L B n`. -/
structure GateFacts (L : LevelC α) (B : MainCell.Box α) (n : ℕ) : Prop where
  hC : constOK α = true
  w2ok : (MainCell.w2Range L B).ok = true
  w2pos : 0 < vl (MainCell.w2Range L B).lo
  w3ok : (MainCell.w3Range L B).ok = true
  w3pos : 0 < vl (MainCell.w3Range L B).lo
  hn : 0 < n
  e1 : edgesOK B.r3lo B.r3hi n = true
  e2 : edgesOK B.slo B.shi n = true
  e3 : edgesOK B.phlo B.phhi n = true
  sr : vl B.shi < vl B.r3lo
  s0 : 0 ≤ vl B.slo
  p0 : 0 ≤ vl B.phlo
  ppi : vl B.phhi ≤ Real.pi

theorem mainGate_facts {L : LevelC α} {B : MainCell.Box α} {n : ℕ}
    (h : mainGate L B n = true) : GateFacts L B n := by
  unfold mainGate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z0, z1⟩, p1⟩, p2⟩, w2ok⟩, w2pos⟩, w3ok⟩, w3pos⟩, r2pos⟩, hn⟩, e1⟩, e2⟩,
    e3⟩, s0⟩, p0⟩, ppi⟩ := h
  have hC : constOK α = true := by simp [constOK, z0, z1, p1, p2]
  obtain ⟨-, -, -, -, -, hpL, -, -⟩ := constOK_spec hC
  obtain ⟨fr3lo, -⟩ := edgesOK_fin hn e1
  obtain ⟨-, fshi⟩ := edgesOK_fin hn e2
  obtain ⟨fr2, pr2⟩ := pos_spec r2pos
  have hsr := val_subDn_le fr3lo fshi fr2
  obtain ⟨-, -, vpp⟩ := leC_spec ppi
  exact ⟨hC, w2ok, (pos_spec w2pos).2, w3ok, (pos_spec w3pos).2, hn, e1, e2, e3, by linarith,
    (DirArithModel.isNonneg_sound s0).2, (DirArithModel.isNonneg_sound p0).2, vpp.trans hpL⟩

/-! ## The named hypotheses -/

/-- `(r₃, s, φ)` lies in the closed box `B`. -/
def InBox (B : MainCell.Box α) (r3 s φ : ℝ) : Prop :=
  vl B.r3lo ≤ r3 ∧ r3 ≤ vl B.r3hi ∧ vl B.slo ≤ s ∧ s ≤ vl B.shi ∧ vl B.phlo ≤ φ ∧ φ ≤ vl B.phhi

/-- The true values of `a₂, a₃, U, π₀₀, π₁₀, π₀₁, π₁₁` at `(r₃, s, φ)`. -/
def trueRows (κ c t r3 s φ : ℝ) : List ℝ :=
  [areaA κ c t (pt2 r3 s φ) (pt3 r3), areaB κ c t (pt2 r3 s φ) (pt3 r3),
    areaU κ c t (pt2 r3 s φ) (pt3 r3),
    piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
      (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf 0),
    piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
      (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf 1),
    piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
      (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf 2),
    piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
      (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf 3)]

/-- A configuration of a box that passes `mainGate` has `s ≥ 0` and `r₂ = r₃ - s > 0`. -/
theorem GateFacts.cfg {L : LevelC α} {B : MainCell.Box α} {n : ℕ} (G : GateFacts L B n)
    {r3 s φ : ℝ} (hB : InBox B r3 s φ) : 0 ≤ s ∧ 0 < r3 - s := by
  obtain ⟨hb1, -, hb3, hb4, -, -⟩ := hB
  exact ⟨G.s0.trans hb3, by linarith [G.sr]⟩

/-- **Named hypothesis** (main-cell geometry on the sub-boxes of a box that passes `mainGate`):
for a box `B` with `mainGate L B n`, at every configuration of the sub-box `(i₁, i₂, i₃)`
(`i₁, i₂, i₃ < n`) the value rows of `geomBox` on the sub-box enclose
`a₂, a₃, U, π₀₀, π₁₀, π₀₁, π₁₁`. Proved by `geoRowsHyp_of` (`OvlHyp.lean`) under `TriAGHyp`. -/
def GeoRowsHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (B : MainCell.Box α) (n : ℕ), mainGate L B n = true → ∀ i1 i2 i3 : ℕ, i1 < n → i2 < n →
    i3 < n → ∀ r3 s φ : ℝ, InBox (subBox B n i1 i2 i3) r3 s φ →
    ∀ k < 7, Encl ((rows7 (geomBox L (subBox B n i1 i2 i3))).getD k (Ival.point zeroDn))
      ((trueRows κ c t r3 s φ).getD k 0)

/-- The ranges of `MainGeom` and `MainCell` on a box that passes `mainGate`: at every
configuration of the box, `w2Range`, `w3Range` and `memRanges` enclose `w₂`, `w₃`,
`|o - p₂| - w₂`, `|o - p₃| - w₃`, `|p₃ - p₂| - w₂`, `|p₂ - p₃| - w₃` (`rangeHyp_of`). -/
def RangeHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (B : MainCell.Box α) (n : ℕ), mainGate L B n = true → ∀ r3 s φ : ℝ, InBox B r3 s φ →
    Encl (MainCell.w2Range L B) (gR κ c t r3 (r3 - s)) ∧
    Encl (MainCell.w3Range L B) (gR κ c t r3 r3) ∧
    Encl (MainCell.memRanges L B 0) (euclidDist (0, 0) (pt2 r3 s φ) - gR κ c t r3 (r3 - s)) ∧
    Encl (MainCell.memRanges L B 1) (euclidDist (0, 0) (pt3 r3) - gR κ c t r3 r3) ∧
    Encl (MainCell.memRanges L B 2) (euclidDist (pt3 r3) (pt2 r3 s φ) - gR κ c t r3 (r3 - s)) ∧
    Encl (MainCell.memRanges L B 3) (euclidDist (pt2 r3 s φ) (pt3 r3) - gR κ c t r3 r3)

/-- **Named hypothesis** (the `d₂₃` ranges of `MainCell.memRanges` on a box that passes
`mainGate`): at every configuration of the box, `memRanges L B 2`, `memRanges L B 3` enclose
`|p₃ - p₂| - w₂` and `|p₂ - p₃| - w₃`. With `rangeHyp_of`, this is all of `RangeHyp` that is not
proved here; `d23Hyp_of` (`OvlHyp.lean`) proves it. -/
def D23Hyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (B : MainCell.Box α) (n : ℕ), mainGate L B n = true → ∀ r3 s φ : ℝ, InBox B r3 s φ →
    Encl (MainCell.memRanges L B 2) (euclidDist (pt3 r3) (pt2 r3 s φ) - gR κ c t r3 (r3 - s)) ∧
    Encl (MainCell.memRanges L B 3) (euclidDist (pt2 r3 s φ) (pt3 r3) - gR κ c t r3 r3)

/-- `w2Range`, `w3Range` and the first two `memRanges` from the monotonicity of `w₂`, `w₃`,
`r₂ - w₂`, `r₃ - w₃` (`1 ≤ 1/κ ≤ 2`). -/
theorem rangeHyp_of {L : LevelC α} {κ c t : ℝ} (hK : KapOk κ) (hL : LevelValid L κ c t)
    (hD : D23Hyp L κ c t) : RangeHyp L κ c t := by
  intro B n hg r3 s φ hB
  obtain ⟨hs, hr2⟩ := (mainGate_facts hg).cfg hB
  obtain ⟨E2, E3⟩ := hD B n hg r3 s φ hB
  obtain ⟨hb1, hb2, hb3, hb4, -, -⟩ := hB
  have k1 := kap_k1 hK
  have k2 := kap_k2 hK
  set k := 1 / κ with hk
  have eg : ∀ a b : ℝ, gR κ c t a b = (b + (-c - t)) * k - a := fun a b => by
    rw [hk]; unfold gR; ring
  have hp2n : euclidDist (0, 0) (pt2 r3 s φ) = r3 - s := by
    rw [BHHBounds.euclidDist_symm]; exact nrm_pt2' hr2.le
  have hp3n : euclidDist (0, 0) (pt3 r3) = r3 := by
    rw [BHHBounds.euclidDist_symm]; exact nrm_pt3' (by linarith)
  have hr0 : 0 ≤ r3 - vl B.r3lo := by linarith
  have hr1 : 0 ≤ vl B.r3hi - r3 := by linarith
  have hs0 : 0 ≤ s - vl B.slo := by linarith
  have hs1 : 0 ≤ vl B.shi - s := by linarith
  refine ⟨?_, ?_, ?_, ?_, E2, E3⟩
  · unfold MainCell.w2Range
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, a1, -⟩ := MainCell.w2Pt_encl hL B.r3lo B.shi hok.1
    obtain ⟨-, -, -, b2⟩ := MainCell.w2Pt_encl hL B.r3hi B.slo hok.2
    rw [eg]
    constructor
    · nlinarith [mul_nonneg hr0 (sub_nonneg.2 k1), mul_nonneg hs1 (zero_le_one.trans k1)]
    · nlinarith [mul_nonneg hr1 (sub_nonneg.2 k1), mul_nonneg hs0 (zero_le_one.trans k1)]
  · unfold MainCell.w3Range
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, a1, -⟩ := MainCell.w3Pt_encl hL B.r3lo hok.1
    obtain ⟨-, -, -, b2⟩ := MainCell.w3Pt_encl hL B.r3hi hok.2
    rw [eg]
    rw [← hk] at a1 b2
    have e1 : (-c - t) / κ = (-c - t) * k := by rw [hk]; ring
    rw [e1] at a1 b2
    constructor
    · nlinarith [mul_nonneg hr0 (sub_nonneg.2 k1)]
    · nlinarith [mul_nonneg hr1 (sub_nonneg.2 k1)]
  · unfold MainCell.memRanges
    dsimp only
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, a1, -⟩ := (((Encl.point B.r3lo).sub (Encl.point B.slo)).sub
      (MainCell.w2Pt_encl hL B.r3lo B.slo)) hok.1
    obtain ⟨-, -, -, b2⟩ := (((Encl.point B.r3hi).sub (Encl.point B.shi)).sub
      (MainCell.w2Pt_encl hL B.r3hi B.shi)) hok.2
    rw [hp2n, eg]
    constructor
    · nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 2 - k), mul_nonneg hs0 (sub_nonneg.2 k1)]
    · nlinarith [mul_nonneg hr1 (by linarith : (0 : ℝ) ≤ 2 - k), mul_nonneg hs1 (sub_nonneg.2 k1)]
  · unfold MainCell.memRanges
    dsimp only
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, a1, -⟩ := ((Encl.point B.r3lo).sub (MainCell.w3Pt_encl hL B.r3lo)) hok.1
    obtain ⟨-, -, -, b2⟩ := ((Encl.point B.r3hi).sub (MainCell.w3Pt_encl hL B.r3hi)) hok.2
    rw [← hk] at a1 b2
    have e1 : (-c - t) / κ = (-c - t) * k := by rw [hk]; ring
    rw [e1] at a1 b2
    rw [hp3n, eg]
    constructor
    · nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 2 - k)]
    · nlinarith [mul_nonneg hr1 (by linarith : (0 : ℝ) ≤ 2 - k)]

/-! ## Statuses and clamps -/

theorem status_stOK {I : Ival α} {d R : ℝ} {P : Prop} (hI : Encl I (d - R)) (hP : P ↔ d ≤ R) :
    StOK (MainCell.status I) P := by
  unfold MainCell.status
  constructor
  · intro h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨-, -, -, hx⟩ := hI h1.1
      have := (DirArithModel.isNonpos_sound h1.2).2
      exact hP.2 (by linarith)
    · exact absurd h (by decide)
  · intro h
    split_ifs at h with h1 h2
    · exact absurd h (by decide)
    · unfold MainCell.posI at h2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨-, -, hx, -⟩ := hI h2.1
      have := (DirArithModel.isPos_sound h2.2).2
      intro hp
      have := hP.1 hp
      linarith

theorem piT_nonneg (r2 : ℝ) (B2 B3 : Set Pt) (i : Pat) : 0 ≤ piT r2 B2 B3 i :=
  mul_nonneg (inv_nonneg.2 (by positivity)) measureReal_nonneg

theorem piT_le_one {r2 : ℝ} (hr : 0 < r2) (B2 B3 : Set Pt) (i : Pat) : piT r2 B2 B3 i ≤ 1 := by
  unfold piT
  have hD : 0 < Real.pi * r2 ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hD, mul_one, ← Overlap.volume_real_D1 hr]
  exact measureReal_mono inter_subset_left (Overlap.volume_D1_ne_top _)

theorem clampP_spec (hC : constOK α = true) {x : α} {y : ℝ} (fx : fin x = true)
    (hx : vl x ≤ y) (hy : 0 ≤ y) : fin (clampP x) = true ∧ vl (clampP x) ≤ y := by
  obtain ⟨fz, z0, -⟩ := constOK_spec hC
  unfold clampP
  split_ifs
  · exact ⟨fx, hx⟩
  · exact ⟨fz, z0 ▸ hy⟩

theorem clampU_hi {x : α} {y : ℝ} (fx : fin x = true) (hx : y ≤ vl x) (hy : y ≤ 1) :
    Hi (chk (clampU x)) y := by
  unfold clampU
  split_ifs
  · exact hi_chk_of fun _ => hx
  · exact hi_chk_of fun h => by
      have := DirArithModel.le_ofDyadicUp (α := α) 1 0 h
      norm_num at this; linarith

/-! ## `mainBoxL` and `corrBoxM` -/

theorem getD_mem_of_lt {β : Type*} {l : List β} {k : ℕ} (hk : k < l.length) (d : β) :
    l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

/-- The hull of quantity `k` as `mainBoxL` reads it. -/
def gOf (rows : List (List (Ival α))) (k : ℕ) : α × α :=
  (((List.range 7).map fun k => hullOne (colOf rows k)).getD k none).getD (zeroDn, zeroUp)

/-- **`mainBoxL` is sound**: under the named hypotheses `GeoRowsHyp` and `RangeHyp`, a result of
`mainBoxL` satisfies `MainOK` at every configuration of the box; the configuration has `s ≥ 0` and
`r₃ - s > 0` (from the gate). -/
theorem mainBoxL_sound {L : LevelC α} {κ c t : ℝ} (GH : GeoRowsHyp L κ c t)
    (RH : RangeHyp L κ c t) {r3lo r3hi slo shi phlo phhi : α} {n : ℕ} {MA : MainBox α}
    (h : mainBoxL L r3lo r3hi slo shi phlo phhi n = some MA) {r3 s φ : ℝ}
    (hB : InBox (⟨r3lo, r3hi, slo, shi, phlo, phhi⟩ : MainCell.Box α) r3 s φ) :
    0 ≤ s ∧ 0 < r3 - s ∧ MainOK MA κ c t (pt2 r3 s φ) (pt3 r3) := by
  unfold mainBoxL at h
  dsimp only at h
  split_ifs at h with hg hr hH hf <;> (try simp only [reduceCtorEq] at h)
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hg hr hH
  have GF := mainGate_facts hg
  have hC := GF.hC
  have hn := GF.hn
  obtain ⟨hs, hr2⟩ := GF.cfg hB
  obtain ⟨-, -, E0, E1, E2, E3⟩ := RH _ n hg r3 s φ hB
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hB
  -- the sub-box of the configuration
  obtain ⟨i1, hi1, a1, a2⟩ := edge_cover hn hb1 hb2
  obtain ⟨i2, hi2, b1, b2⟩ := edge_cover hn hb3 hb4
  obtain ⟨i3, hi3, c1, c2⟩ := edge_cover hn hb5 hb6
  set B : MainCell.Box α := ⟨r3lo, r3hi, slo, shi, phlo, phhi⟩ with hBdef
  have hsb : InBox (subBox B n i1 i2 i3) r3 s φ := ⟨a1, a2, b1, b2, c1, c2⟩
  have G := GH B n hg i1 i2 i3 hi1 hi2 hi3 r3 s φ hsb
  set rows := (subBoxes B n).map fun b => rows7 (geomBox L b) with hrows
  have hmem : rows7 (geomBox L (subBox B n i1 i2 i3)) ∈ rows :=
    List.mem_map.2 ⟨_, subBox_mem B hi1 hi2 hi3, rfl⟩
  simp only [List.all_eq_true] at hr hH
  have hK : ∀ k < 7, fin (gOf rows k).1 = true ∧ fin (gOf rows k).2 = true ∧
      vl (gOf rows k).1 ≤ (trueRows κ c t r3 s φ).getD k 0 ∧
      (trueRows κ c t r3 s φ).getD k 0 ≤ vl (gOf rows k).2 := by
    intro k hk
    have e : ((List.range 7).map fun k => hullOne (colOf rows k)).getD k none =
        hullOne (colOf rows k) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
    have hsome := hH _ (getD_mem_of_lt (l := (List.range 7).map fun k => hullOne (colOf rows k))
      (by simpa using hk) none)
    rw [e] at hsome
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
    have hgk : gOf rows k = p := by unfold gOf; rw [e, hp]; rfl
    have hfin : ∀ I ∈ colOf rows k, fin I.lo = true ∧ fin I.hi = true := by
      intro I hI
      simp only [colOf, List.mem_map] at hI
      obtain ⟨r, hr', rfl⟩ := hI
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr'
      have := hr _ hr' _ (getD_mem_of_lt (by simp [rows7]; omega) (Ival.point zeroDn))
      simp only [rowOK, Bool.and_eq_true] at this
      exact ⟨this.1.1.2, this.1.2⟩
    obtain ⟨f1, f2, hb⟩ := hullOne_spec hp hfin
    have hI : (rows7 (geomBox L (subBox B n i1 i2 i3))).getD k (Ival.point zeroDn) ∈
        colOf rows k := List.mem_map.2 ⟨_, hmem, rfl⟩
    have hok := hr _ hmem _ (getD_mem_of_lt (by simp [rows7]; omega) (Ival.point zeroDn))
    simp only [rowOK, Bool.and_eq_true] at hok
    obtain ⟨-, -, l1, l2⟩ := G k hk hok.1.1.1
    obtain ⟨m1, m2⟩ := hb _ hI
    rw [hgk]
    exact ⟨f1, f2, m1.trans l1, l2.trans m2⟩
  have hp2n : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hr2.le
  have hp3n : nrm (pt3 r3) = r3 := nrm_pt3' (by linarith)
  have hr2' : 0 < nrm (pt2 r3 s φ) := by rw [hp2n]; exact hr2
  obtain ⟨k0a, k0b, k0c, k0d⟩ := hK 0 (by norm_num)
  obtain ⟨k1a, k1b, k1c, k1d⟩ := hK 1 (by norm_num)
  obtain ⟨k2a, k2b, k2c, k2d⟩ := hK 2 (by norm_num)
  have hpl : ∀ m < 4, Lo (chk (clampP (gOf rows (3 + m)).1))
      (piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
        (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf m)) := by
    intro m hm
    obtain ⟨fa, -, la, -⟩ := hK (3 + m) (by omega)
    refine lo_chk_of fun _ => (clampP_spec hC fa ?_ (piT_nonneg _ _ _ _)).2
    interval_cases m <;> exact la
  have hph : ∀ m < 4, Hi (chk (clampU (gOf rows (3 + m)).2))
      (piT (nrm (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
        (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) (patOf m)) := by
    intro m hm
    obtain ⟨-, fb, -, lb⟩ := hK (3 + m) (by omega)
    refine clampU_hi fb ?_ (piT_le_one hr2' _ _ _)
    interval_cases m <;> exact lb
  refine ⟨hs, hr2, ⟨(clampP_spec hC k0a k0c area_nonneg').1, k0b, (clampP_spec hC k1a k1c
    area_nonneg').1, k1b, (clampP_spec hC k2a k2c area_nonneg').1, k2b,
    (clampP_spec hC k0a k0c area_nonneg').2, k0d, (clampP_spec hC k1a k1c area_nonneg').2, k1d,
    (clampP_spec hC k2a k2c area_nonneg').2, k2d, fun m hm => ?_, fun m hm => ?_, ?_, ?_, ?_, ?_⟩⟩
  · interval_cases m
    · exact hpl 0 (by norm_num)
    · exact hpl 1 (by norm_num)
    · exact hpl 2 (by norm_num)
    · exact hpl 3 (by norm_num)
  · interval_cases m
    · exact hph 0 (by norm_num)
    · exact hph 1 (by norm_num)
    · exact hph 2 (by norm_num)
    · exact hph 3 (by norm_num)
  · refine status_stOK E0 ?_
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n, hp2n]; rfl
  · refine status_stOK E2 ?_
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n, hp2n]; rfl
  · refine status_stOK E1 ?_
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n]; rfl
  · refine status_stOK E3 ?_
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n]; rfl

/-- `FarCorr` with a constant `≤ 0` (Lemma 3.6). -/
theorem farCorr_of_nonpos {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p2 p3 : Pt}
    (hr2 : 0 < nrm p2) {corr : ℝ} (h : corr ≤ 0) : FarCorr κ c t p2 p3 corr := by
  have := farCorr_zero (c := c) (t := t) (p3 := p3) hκ hκ1 hr2
  unfold FarCorr at this ⊢
  linarith

/-- **Proposition O8 for one box without Python input, under the main-cell hypotheses**: a value
of `corrBoxM` with its flag set gives `FarCorr` at every configuration `(r₃, s, φ)` of the box with
`r₃ - s > 0`, under the named hypotheses `GeoRowsHyp` and `D23Hyp` on the main-cell geometry.
`corrBoxM_farCorr` (`OvlHyp.lean`) proves both hypotheses from `TriAGHyp`. -/
theorem corrBoxM_farCorr_hyp {Lv : OvlLevel α} {κ c t : ℝ} (GH : GeoRowsHyp Lv.L κ c t)
    (DH : D23Hyp Lv.L κ c t) (hK : KapOk κ) (hL : LevelValid Lv.L κ c t)
    (homk : Encl Lv.omk (1 - κ)) {ang : Array α} {CS : Array (Ival α × Ival α)}
    (hT : TableOK ang CS) {r3lo r3hi slo shi phlo phhi : α} {ugrid : Array α}
    {nth nsub nsplit : ℕ} {r3 s φ : ℝ}
    (hB : InBox (⟨r3lo, r3hi, slo, shi, phlo, phhi⟩ : MainCell.Box α) r3 s φ)
    (hr2 : 0 < r3 - s)
    (hv : (corrBoxM Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS).val.2 = true) :
    FarCorr κ c t (pt2 r3 s φ) (pt3 r3)
      (vl (corrBoxM Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS).val.1) := by
  have hr2' : 0 < nrm (pt2 r3 s φ) := by rw [nrm_pt2' hr2.le]; exact hr2
  unfold corrBoxM at hv ⊢
  split
  · next hm =>
    rw [hm] at hv
    exact farCorr_of_nonpos hK.pos hK.lt1 hr2' ((lo_zLo (α := α) le_rfl) hv).2
  · next MA hm =>
    rw [hm] at hv
    obtain ⟨hs, -, hMA⟩ := mainBoxL_sound GH (rangeHyp_of hK hL DH) hm hB
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hB
    exact corrBox_farCorr ⟨hK, hL, homk, hT, hb1, hb2, hb3, hb4, hb5, hb6, hr2, hs, hMA⟩ hv

end Gap2.Ovl

end

end TSPConstantL2
