/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Band
import TSPConstantL2.Gap2Cert.BandGeom
import TSPConstantL2.Gap2Cert.FarTabSound
import TSPConstantL2.Gap2Cert.TailSound
import TSPConstantL2.Gap2Cert.BonusSound
import TSPConstantL2.Gap2Cert.Subcell
import TSPConstantL2.Gap2Cert.OvlFastEq
import TSPConstantL2.Gap2Cert.CellsFastEq

/-!
# Band checker, soundness part 1: level constants, `gather_z`, the tables of a sub-cell, the
rounding of `lk_verified`, the folds of `Corr⁻` and of the sums

* `levelOf_valid`, `ovlOf_omk`: the level constants of `levelOf` enclose `1/κ`, `1/κ - 1`, `-c - t`,
  `(-c - t)/κ` and `1 - κ`;
* `gather_spec`: what `gather` certifies for every bin it uses;
* `tabs_valid`: at a configuration of the table box whose `φ` lies in the open `φ` range, the
  gathered constants bound `IQ_ab^in`, `K_ab^in`, `Ψ_ab` and the tail (from `binTab_far_sound`,
  `bonusBin_sound`, `tailTau_sound`);
* `posOf_le`, `negOf_ge`: the rounded `pos` and `neg` of `lk_verified` against their real values;
* `corrOf_spec`, `corrG_spec`, `sumPos_le`, `sumDn_le`: the folds of `Corr⁻` and of the sums;
* `runOK_cover`, `selOf_spec`: the runs of correction intervals cover the region.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC Box Acc8 Acc4 farSteps binTab boxOk farUmax bSteps bStart bBinStep
  bacc0 bonusOk bonusBin tailTau)
open TSPCheckL2.Gap2.Band
open BHHBounds (Pt)
open TSPCheck.Elem (piHi piLo)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Level constants -/

theorem levelOf_valid (kF cF tF : α) :
    LevelValid (levelOf kF cF tF) (val kF) (val cF) (val tF) := by
  have hik : Encl ((Ival.ofInt 1).div (Ival.point kF) : Ival α) (1 / val kF) :=
    ((Encl.ofInt (α := α) 1).div (Encl.point kF)).congr (by push_cast; ring)
  have hct : Encl ((Ival.point cF).neg.sub (Ival.point tF) : Ival α) (-val cF - val tF) :=
    (Encl.point cF).neg.sub (Encl.point tF)
  unfold levelOf
  split_ifs with hz
  · simp only [Bool.and_eq_true] at hz
    obtain ⟨⟨hc, h1⟩, h2⟩ := hz
    have e1 := (leFin_sound h1).2.2
    have e2 := (leFin_sound h2).2.2
    rw [(val_neg cF hc).2] at e1 e2
    have h0 : -val cF - val tF = 0 := by linarith
    have hz0 : Encl (Ival.ofInt 0 : Ival α) (-val cF - val tF) :=
      (Encl.ofInt (α := α) 0).congr (by push_cast; linarith)
    exact ⟨hik, (hik.sub (Encl.ofInt 1)).congr (by push_cast; ring), hz0,
      (Encl.ofInt (α := α) 0).congr (by rw [h0]; push_cast; ring)⟩
  · exact ⟨hik, (hik.sub (Encl.ofInt 1)).congr (by push_cast; ring), hct, hct.div (Encl.point kF)⟩

theorem ovlOf_omk (kF cF tF : α) : Encl (ovlOf kF cF tF).omk (1 - val kF) :=
  ((Encl.ofInt (α := α) 1).sub (Encl.point kF)).congr (by push_cast; ring)

theorem ovlOf_L (kF cF tF : α) : (ovlOf kF cF tF).L = levelOf kF cF tF := rfl

/-! ## `Q4` -/

@[simp] theorem Q4.get_ofFun (f : Bool → Bool → α) (a b : Bool) : (Q4.ofFun f).get a b = f a b := by
  cases a <;> cases b <;> rfl

theorem Q4.all_get {q : Q4 α} {p : α → Bool} (h : q.all p = true) (a b : Bool) :
    p (q.get a b) = true := by
  simp only [Q4.all, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases a <;> cases b <;> assumption

theorem Q4.max_spec {x y : Q4 α} (h : (x.max y).2 = true) (a b : Bool) :
    isFin ((x.max y).1.get a b) = true ∧ val (x.get a b) ≤ val ((x.max y).1.get a b) ∧
      val (y.get a b) ≤ val ((x.max y).1.get a b) := by
  have h' : ((maxChk (x.get false false) (y.get false false)).2 &&
      (maxChk (x.get true false) (y.get true false)).2 &&
      (maxChk (x.get false true) (y.get false true)).2 &&
      (maxChk (x.get true true) (y.get true true)).2) = true := h
  have hab : (maxChk (x.get a b) (y.get a b)).2 = true := by
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    cases a <;> cases b <;> assumption
  have e : (x.max y).1.get a b = (maxChk (x.get a b) (y.get a b)).1 := by
    cases a <;> cases b <;> rfl
  obtain ⟨-, -, hf, hv⟩ := maxChk_spec hab
  rw [e]
  exact ⟨hf, hv ▸ le_max_left _ _, hv ▸ le_max_right _ _⟩

theorem Q4.min_spec {x y : Q4 α} (h : (x.min y).2 = true) (a b : Bool) :
    isFin ((x.min y).1.get a b) = true ∧ val ((x.min y).1.get a b) ≤ val (x.get a b) ∧
      val ((x.min y).1.get a b) ≤ val (y.get a b) := by
  have h' : ((minChk (x.get false false) (y.get false false)).2 &&
      (minChk (x.get true false) (y.get true false)).2 &&
      (minChk (x.get false true) (y.get false true)).2 &&
      (minChk (x.get true true) (y.get true true)).2) = true := h
  have hab : (minChk (x.get a b) (y.get a b)).2 = true := by
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    cases a <;> cases b <;> assumption
  have e : (x.min y).1.get a b = (minChk (x.get a b) (y.get a b)).1 := by
    cases a <;> cases b <;> rfl
  obtain ⟨-, -, hf, hv⟩ := minChk_spec hab
  rw [e]
  exact ⟨hf, hv ▸ min_le_left _ _, hv ▸ min_le_right _ _⟩

/-! ## `gather_z` -/

/-- What the accumulated constants certify for the bins processed so far. -/
def ZInv (phl phh : α) (done : List (Bin α)) (A : ZAcc α) : Prop :=
  A.ok = true →
    (A.seen = true → ∀ a b, isFin (A.u.get a b) = true ∧ isFin (A.k.get a b) = true ∧
      isFin (A.p.get a b) = true) ∧
    ∀ bn ∈ done, offB bn.lo bn.hi phl phh = false →
      A.seen = true ∧ bn.far.ok = true ∧ bn.bon.ok = true ∧
        ∀ a b, val (bn.far.u a b) ≤ val (A.u.get a b) ∧
          val (A.k.get a b) ≤ val (clamp0 (bn.far.l a b)) ∧
          val (A.p.get a b) ≤ val (clamp0 (bn.bon.l a b))

theorem zInv_init (phl phh : α) : ZInv phl phh [] (zInit : ZAcc α) := fun _ =>
  ⟨fun h => absurd h (by simp [zInit]), fun _ h => absurd h (by simp)⟩

theorem zStep_off {phl phh : α} {A : ZAcc α} {bn : Bin α} (h : offB bn.lo bn.hi phl phh = true) :
    zStep phl phh A bn = A := by
  simp [zStep, h]

theorem zStep_seen {phl phh : α} {A : ZAcc α} {bn : Bin α} (h : offB bn.lo bn.hi phl phh = false)
    (hs : A.seen = true) :
    zStep phl phh A bn =
      ⟨(A.u.max (Q4.ofFun bn.far.u)).1, (A.k.min (Q4.ofFun fun x y => clamp0 (bn.far.l x y))).1,
        (A.p.min (Q4.ofFun fun x y => clamp0 (bn.bon.l x y))).1,
        A.ok && bn.far.ok && bn.bon.ok && (A.u.max (Q4.ofFun bn.far.u)).2 &&
          (A.k.min (Q4.ofFun fun x y => clamp0 (bn.far.l x y))).2 &&
          (A.p.min (Q4.ofFun fun x y => clamp0 (bn.bon.l x y))).2, true⟩ := by
  simp [zStep, h, hs]

theorem zStep_first {phl phh : α} {A : ZAcc α} {bn : Bin α} (h : offB bn.lo bn.hi phl phh = false)
    (hs : A.seen = false) :
    zStep phl phh A bn =
      ⟨(A.u.max (Q4.ofFun bn.far.u)).1, Q4.ofFun fun x y => clamp0 (bn.far.l x y),
        Q4.ofFun fun x y => clamp0 (bn.bon.l x y),
        A.ok && bn.far.ok && bn.bon.ok && (A.u.max (Q4.ofFun bn.far.u)).2 &&
          (Q4.ofFun fun x y => clamp0 (bn.far.l x y)).all isFin &&
          (Q4.ofFun fun x y => clamp0 (bn.bon.l x y)).all isFin, true⟩ := by
  simp [zStep, h, hs]

theorem zInv_step {phl phh : α} {done : List (Bin α)} {A : ZAcc α} (hA : ZInv phl phh done A)
    (bn : Bin α) : ZInv phl phh (done ++ [bn]) (zStep phl phh A bn) := by
  intro hok
  by_cases hoff : offB bn.lo bn.hi phl phh = true
  · rw [zStep_off hoff] at hok ⊢
    obtain ⟨h1, h2⟩ := hA hok
    refine ⟨h1, fun b' hb' hoff' => ?_⟩
    rcases List.mem_append.1 hb' with hb' | hb'
    · exact h2 b' hb' hoff'
    · rw [List.mem_singleton.1 hb', hoff] at hoff'
      exact absurd hoff' (by simp)
  · have hoff0 : offB bn.lo bn.hi phl phh = false := by simpa using hoff
    by_cases hs : A.seen = true
    · rw [zStep_seen hoff0 hs] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨hA0, hfo⟩, hbo⟩, hmu⟩, hmk⟩, hmp⟩ := hok
      obtain ⟨h1, h2⟩ := hA hA0
      refine ⟨fun _ a b => ⟨(Q4.max_spec hmu a b).1, (Q4.min_spec hmk a b).1,
        (Q4.min_spec hmp a b).1⟩, fun b' hb' hoff' => ⟨rfl, ?_⟩⟩
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain ⟨-, f1, f2, hr⟩ := h2 b' hb' hoff'
        refine ⟨f1, f2, fun a b => ⟨?_, ?_, ?_⟩⟩
        · exact (hr a b).1.trans (Q4.max_spec hmu a b).2.1
        · exact (Q4.min_spec hmk a b).2.1.trans (hr a b).2.1
        · exact (Q4.min_spec hmp a b).2.1.trans (hr a b).2.2
      · rw [List.mem_singleton.1 hb']
        refine ⟨hfo, hbo, fun a b => ⟨?_, ?_, ?_⟩⟩
        · have := (Q4.max_spec hmu a b).2.2
          rwa [Q4.get_ofFun] at this
        · have := (Q4.min_spec hmk a b).2.2
          rwa [Q4.get_ofFun] at this
        · have := (Q4.min_spec hmp a b).2.2
          rwa [Q4.get_ofFun] at this
    · have hs0 : A.seen = false := by simpa using hs
      rw [zStep_first hoff0 hs0] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨hA0, hfo⟩, hbo⟩, hmu⟩, hkf⟩, hpf⟩ := hok
      obtain ⟨-, h2⟩ := hA hA0
      refine ⟨fun _ a b => ⟨(Q4.max_spec hmu a b).1, Q4.all_get hkf a b, Q4.all_get hpf a b⟩,
        fun b' hb' hoff' => ⟨rfl, ?_⟩⟩
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact absurd (h2 b' hb' hoff').1 (by simp [hs0])
      · rw [List.mem_singleton.1 hb']
        refine ⟨hfo, hbo, fun a b => ⟨?_, le_of_eq (by simp), le_of_eq (by simp)⟩⟩
        have := (Q4.max_spec hmu a b).2.2
        rwa [Q4.get_ofFun] at this

theorem zInv_foldl {phl phh : α} : ∀ (rest done : List (Bin α)) (A : ZAcc α),
    ZInv phl phh done A → ZInv phl phh (done ++ rest) (rest.foldl (zStep phl phh) A)
  | [], done, A, h => by simpa using h
  | bn :: rest, done, A, h => by
    have := zInv_foldl rest (done ++ [bn]) _ (zInv_step h bn)
    simpa [List.foldl_cons, List.append_assoc] using this

/-- **What `gather` certifies.** -/
theorem gather_spec {T : Tabs α} {phl phh : α} (h : (gather T phl phh).ok = true) :
    T.fok = true ∧ T.bok = true ∧ T.tau.2 = true ∧ isNonneg T.tau.1 = true ∧
      (∀ a b, isNonneg ((gather T phl phh).u.get a b) = true ∧
        isNonneg ((gather T phl phh).k.get a b) = true ∧
        isNonneg ((gather T phl phh).p.get a b) = true) ∧
      leFin ((gather T phl phh).u.get false false) oneDn = true ∧
      ∀ bn ∈ T.bins, offB bn.lo bn.hi phl phh = false →
        bn.far.ok = true ∧ bn.bon.ok = true ∧
          ∀ a b, val (bn.far.u a b) ≤ val ((gather T phl phh).u.get a b) ∧
            val ((gather T phl phh).k.get a b) ≤ val (clamp0 (bn.far.l a b)) ∧
            val ((gather T phl phh).p.get a b) ≤ val (clamp0 (bn.bon.l a b)) := by
  have hA := zInv_foldl T.bins [] zInit (zInv_init phl phh)
  rw [List.nil_append] at hA
  set A := T.bins.foldl (zStep phl phh) zInit with hAdef
  have h' : (A.ok && A.seen && T.fok && T.bok && T.tau.2 && isNonneg T.tau.1 &&
      A.u.all isNonneg && A.k.all isNonneg && A.p.all isNonneg &&
      leFin (A.u.get false false) oneDn) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hs⟩, hf⟩, hb⟩, ht⟩, htn⟩, hu⟩, hk⟩, hp⟩, h1⟩ := h'
  refine ⟨hf, hb, ht, htn, fun a b => ⟨Q4.all_get hu a b, Q4.all_get hk a b, Q4.all_get hp a b⟩,
    h1, fun bn hbn hoff => ?_⟩
  obtain ⟨-, f1, f2, hr⟩ := (hA hok).2 bn hbn hoff
  exact ⟨f1, f2, hr⟩

/-! ## The tables at a configuration -/

theorem exists_bin {l : List α} (hz : leFin (zeroUp : α) zeroDn = true)
    (h0 : isNonpos (l.headD zeroUp) = true) (hpi : (piHi (α := α)).2 = true)
    (h1 : leFin (piHi (α := α)).1 (l.getLastD zeroDn) = true) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφπ : φ ≤ Real.pi) : ∃ e ∈ pairs l, val e.1 ≤ φ ∧ φ ≤ val e.2 := by
  have hpv := (piHi_sound (α := α) hpi).2
  have hl := (leFin_sound h1).2.2
  have h0v := (isNonpos_sound h0).2
  have hzd : val (zeroDn : α) ≤ 0 := val_zeroDn_le (leFin_sound hz).2.1
  have hpi0 := Real.pi_pos
  match l, h0v, hl with
  | [], _, hl => simp only [List.getLastD_nil] at hl; linarith
  | [a], h0v, hl => simp only [List.headD_cons] at h0v; simp only [List.getLastD_cons,
      List.getLastD_nil] at hl; linarith
  | a :: b :: rest, h0v, hl =>
    exact exists_pair_mem val (a :: b :: rest) zeroUp zeroDn φ (h0v.trans hφ0)
      (hφπ.trans (hpv.trans hl)) (by simp)

theorem Kin_nonneg' {κ c t : ℝ} {p2 p3 : Pt} {U : ℝ} (a b : Bool) : 0 ≤ Kin κ c t p2 p3 U a b :=
  integral_nonneg fun x => mul_nonneg (fcx_nonneg x) (dQf_nonneg _ _)

theorem clamp0_le {v : α} {x : ℝ} (hz : isFin (zeroDn : α) = true) (hx : 0 ≤ x)
    (h : isNonneg v = true → val v ≤ x) : val (clamp0 v) ≤ x := by
  unfold clamp0
  split_ifs with hv
  · exact h hv
  · exact (val_zeroDn_le hz).trans hx

/-- **The table constants of a sub-cell at a configuration** (G11 with `gather_z`). -/
theorem tabs_valid {C : Cfg α} {L : LevelC α} {TB : Box α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hK : KapOk κ) (hcfg : cfgOK C = true) {phl phh : α}
    (hg : (gather (tabsOf C L TB) phl phh).ok = true) {r3 s φ : ℝ} (hB : InBox TB r3 s)
    (hφ : val phl < φ ∧ φ < val phh) (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi) :
    (∀ a b, IQin κ c t (pt2 r3 s φ) (pt3 r3) (val (farUmax (gridOf C L TB))) a b ≤
        val ((gather (tabsOf C L TB) phl phh).u.get a b)) ∧
      (∀ a b, val ((gather (tabsOf C L TB) phl phh).k.get a b) ≤
        Kin κ c t (pt2 r3 s φ) (pt3 r3) (val (farUmax (gridOf C L TB))) a b) ∧
      (∀ a b, val ((gather (tabsOf C L TB) phl phh).p.get a b) ≤
        Psi κ c t (pt2 r3 s φ) (pt3 r3) a b) ∧
      tailQ κ c t (pt2 r3 s φ) (pt3 r3) (val (farUmax (gridOf C L TB))) ≤ val (tabsOf C L TB).tau.1 := by
  have hc : (leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
      leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) && isNonpos (C.cP.headD zeroUp) &&
      (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)) = true := hcfg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, he0⟩, hpi⟩, he1⟩, -⟩, -⟩, -⟩ := hc
  have hzf : isFin (zeroDn : α) = true := (leFin_sound hz).2.1
  obtain ⟨hfok, hbok, htau, -, -, -, hbins⟩ := gather_spec hg
  obtain ⟨e, he, he1', he2'⟩ := exists_bin hz he0 hpi he1 hφ0 hφπ
  let S := bSteps L TB C.h1 (subDn TB.r3lo TB.shi) 100000 (bStart L TB C.h1)
  let bn : Bin α := ⟨e.1, e.2, binTab e.1 e.2 (farSteps L TB (gridOf C L TB)),
    S.1.foldl (bBinStep e.1 e.2) bacc0⟩
  have hbn : bn ∈ (tabsOf C L TB).bins := List.mem_map.2 ⟨e, he, rfl⟩
  have hoff : offB bn.lo bn.hi phl phh = false := by
    rcases hx : offB bn.lo bn.hi phl phh
    · rfl
    · simp only [offB, Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · have := (leFin_sound hx).2.2
        change val e.2 ≤ val phl at this
        linarith [hφ.1]
      · have := (leFin_sound hx).2.2
        change val phh ≤ val e.1 at this
        linarith [hφ.2]
  obtain ⟨hfo, hbo, hrel⟩ := hbins bn hbn hoff
  have hC : CfgOK L TB e.1 e.2 κ c t r3 s φ := ⟨hL, hK, hB, ⟨he1', he2'⟩, hφ0, hφπ⟩
  have hbok' : bonusOk L TB C.h1 = true := hbok
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, ?_⟩
  · exact (binTab_far_sound hC hfok hfo a b).1.trans (hrel a b).1
  · refine (hrel a b).2.1.trans (clamp0_le hzf (Kin_nonneg' a b) fun _ => ?_)
    exact (binTab_far_sound hC hfok hfo a b).2
  · refine (hrel a b).2.2.trans (clamp0_le hzf (Psi_nonneg _ _ _ _ _ a b) fun _ => ?_)
    exact bonusBin_sound hC hbok' hbo a b
  · exact tailTau_sound hL hK hB htau

/-! ## `lk_verified` -/

theorem dotDn_le : ∀ (l : List (α × α)) (acc : α × Bool), (dotDn acc l).2 = true →
    (acc.2 = true → isFin acc.1 = true) →
    acc.2 = true ∧ val (dotDn acc l).1 ≤ val acc.1 + (l.map fun p => val p.1 * val p.2).sum
  | [], acc, h, _ => ⟨h, by simp [dotDn]⟩
  | p :: l, acc, h, hf => by
    have ih := dotDn_le l (addDn acc.1 (mulDn p.1 p.2),
      acc.2 && isFin p.1 && isFin p.2 && isFin (mulDn p.1 p.2) &&
        isFin (addDn acc.1 (mulDn p.1 p.2))) h
      (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2)
    obtain ⟨h2, h3⟩ := ih
    simp only [Bool.and_eq_true] at h2
    obtain ⟨⟨⟨⟨ha, hp1⟩, hp2⟩, hm⟩, hv⟩ := h2
    have e1 := addDn_le _ _ (hf ha) hm hv
    have e2 := mulDn_le _ _ hp1 hp2 hm
    refine ⟨ha, ?_⟩
    have e3 : (dotDn acc (p :: l)).1 = (dotDn (addDn acc.1 (mulDn p.1 p.2),
      acc.2 && isFin p.1 && isFin p.2 && isFin (mulDn p.1 p.2) &&
        isFin (addDn acc.1 (mulDn p.1 p.2))) l).1 := rfl
    rw [e3, List.map_cons, List.sum_cons]
    linarith

theorem dotUp_ge : ∀ (l : List (α × α)) (acc : α × Bool), (dotUp acc l).2 = true →
    (acc.2 = true → isFin acc.1 = true) →
    acc.2 = true ∧ val acc.1 + (l.map fun p => val p.1 * val p.2).sum ≤ val (dotUp acc l).1
  | [], acc, h, _ => ⟨h, by simp [dotUp]⟩
  | p :: l, acc, h, hf => by
    have ih := dotUp_ge l (addUp acc.1 (mulUp p.1 p.2),
      acc.2 && isFin p.1 && isFin p.2 && isFin (mulUp p.1 p.2) &&
        isFin (addUp acc.1 (mulUp p.1 p.2))) h
      (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2)
    obtain ⟨h2, h3⟩ := ih
    simp only [Bool.and_eq_true] at h2
    obtain ⟨⟨⟨⟨ha, hp1⟩, hp2⟩, hm⟩, hv⟩ := h2
    have e1 := le_addUp _ _ (hf ha) hm hv
    have e2 := le_mulUp _ _ hp1 hp2 hm
    refine ⟨ha, ?_⟩
    have e3 : (dotUp acc (p :: l)).1 = (dotUp (addUp acc.1 (mulUp p.1 p.2),
      acc.2 && isFin p.1 && isFin p.2 && isFin (mulUp p.1 p.2) &&
        isFin (addUp acc.1 (mulUp p.1 p.2))) l).1 := rfl
    rw [e3, List.map_cons, List.sum_cons] at *
    linarith

/-- The index of `W` for the class `ab` (`00, 10, 01, 11 ↦ 0, 1, 2, 3`). -/
def wIx : Bool → Bool → Fin 4
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

/-- **`pos` of `lk_verified`** is at most its real value. -/
theorem posOf_le {Z : ZAcc α} {r : TSPCheckL2.Gap2.MainCell.MRow α} (h : (posOf Z r).2 = true)
    (hz : val (zeroDn : α) = 0) (hfu : isFin (Z.u.get false false) = true)
    (hu : val (Z.u.get false false) ≤ 1) (hM : 0 ≤ val r.M) (h1 : isFin (oneDn : α) = true) :
    val (posOf Z r).1 ≤ (1 - val (Z.u.get false false)) * val r.M +
      ∑ a : Bool, ∑ b : Bool,
        (val (Z.k.get a b) * val (r.W (wIx a b)) + val (Z.p.get a b) * val (r.W (wIx a b))) := by
  set a0 := subDn oneDn (Z.u.get false false)
  set a := if isNonneg a0 then a0 else zeroDn
  have ha : val a ≤ 1 - val (Z.u.get false false) := by
    simp only [a]
    split_ifs with hn
    · have := subDn_le oneDn (Z.u.get false false) h1 hfu (isNonneg_sound hn).1
      linarith [val_oneDn_le h1]
    · rw [hz]; linarith
  obtain ⟨h0, hle⟩ := dotDn_le _ _ h (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2)
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨hfa, hfM⟩, hfm⟩ := h0
  have hm := mulDn_le _ _ hfa hfM hfm
  have hm' : val a * val r.M ≤ (1 - val (Z.u.get false false)) * val r.M :=
    mul_le_mul_of_nonneg_right ha hM
  have e : (posOf Z r).1 = (dotDn (mulDn a r.M, isFin a && isFin r.M && isFin (mulDn a r.M))
    [(Z.k.get false false, r.W 0), (Z.k.get true false, r.W 1), (Z.k.get false true, r.W 2),
      (Z.k.get true true, r.W 3), (Z.p.get false false, r.W 0), (Z.p.get true false, r.W 1),
      (Z.p.get false true, r.W 2), (Z.p.get true true, r.W 3)]).1 := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  simp only [Fintype.sum_bool, wIx]
  linarith

/-- **`neg` of `lk_verified`** is at least its real value. -/
theorem negOf_ge {Z : ZAcc α} {tau : α} {r : TSPCheckL2.Gap2.MainCell.MRow α} (h : (negOf Z tau r).2 = true) :
    val (Z.u.get true false) * val (r.V 0) + val (Z.u.get false true) * val (r.V 1) +
      val (Z.u.get true true) * val (r.V 2) + val tau * val r.Dp ≤ val (negOf Z tau r).1 := by
  obtain ⟨h0, hle⟩ := dotUp_ge _ _ h (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2)
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨hf1, hf2⟩, hfm⟩ := h0
  have hm := le_mulUp _ _ hf1 hf2 hfm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  have e : (negOf Z tau r).1 = (dotUp (mulUp (Z.u.get true false) (r.V 0),
    isFin (Z.u.get true false) && isFin (r.V 0) && isFin (mulUp (Z.u.get true false) (r.V 0)))
    [(Z.u.get false true, r.V 1), (Z.u.get true true, r.V 2), (tau, r.Dp)]).1 := rfl
  rw [e]
  linarith

/-! ## The fold of `Corr⁻` -/

/-- What the accumulated `Corr⁻` certifies for the boxes processed so far. -/
def CInv (s : Sel) (done : List (CBox α)) (acc : α × Bool × Bool) : Prop :=
  acc.2.1 = true → (acc.2.2 = true → isFin acc.1 = true) ∧
    ∀ X ∈ done, X.off s = false → acc.2.2 = true ∧ X.cv.get.2 = true ∧ val acc.1 ≤ val X.cv.get.1

theorem cInv_step {s : Sel} {done : List (CBox α)} {acc : α × Bool × Bool}
    (hA : CInv s done acc) (X : CBox α) : CInv s (done ++ [X]) (cStep s acc X) := by
  intro hok
  by_cases hoff : X.off s = true
  · have e : cStep s acc X = acc := by simp [cStep, hoff]
    rw [e] at hok ⊢
    obtain ⟨h1, h2⟩ := hA hok
    refine ⟨h1, fun Y hY hoffY => ?_⟩
    rcases List.mem_append.1 hY with hY | hY
    · exact h2 Y hY hoffY
    · rw [List.mem_singleton.1 hY, hoff] at hoffY
      exact absurd hoffY (by simp)
  · have hoff0 : X.off s = false := by simpa using hoff
    by_cases hs : acc.2.2 = true
    · have e : cStep s acc X = ((minChk acc.1 X.cv.get.1).1,
          acc.2.1 && X.cv.get.2 && (minChk acc.1 X.cv.get.1).2, true) := by simp [cStep, hoff0, hs]
      rw [e] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hA0, hcv⟩, hm⟩ := hok
      obtain ⟨-, h2⟩ := hA hA0
      obtain ⟨-, -, hf, hv⟩ := minChk_spec hm
      refine ⟨fun _ => hf, fun Y hY hoffY => ⟨rfl, ?_⟩⟩
      rcases List.mem_append.1 hY with hY | hY
      · obtain ⟨-, h3, h4⟩ := h2 Y hY hoffY
        exact ⟨h3, by rw [hv]; exact (min_le_left _ _).trans h4⟩
      · rw [List.mem_singleton.1 hY]
        exact ⟨hcv, by rw [hv]; exact min_le_right _ _⟩
    · have hs0 : acc.2.2 = false := by simpa using hs
      have e : cStep s acc X = (X.cv.get.1, acc.2.1 && X.cv.get.2 && isFin X.cv.get.1, true) := by
        simp [cStep, hoff0, hs0]
      rw [e] at hok ⊢
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hA0, hcv⟩, hf⟩ := hok
      obtain ⟨-, h2⟩ := hA hA0
      refine ⟨fun _ => hf, fun Y hY hoffY => ⟨rfl, ?_⟩⟩
      rcases List.mem_append.1 hY with hY | hY
      · exact absurd (h2 Y hY hoffY).1 (by simp [hs0])
      · rw [List.mem_singleton.1 hY]
        exact ⟨hcv, le_rfl⟩

theorem cInv_foldl {s : Sel} : ∀ (rest done : List (CBox α)) (acc : α × Bool × Bool),
    CInv s done acc → CInv s (done ++ rest) (rest.foldl (cStep s) acc)
  | [], done, acc, h => by simpa using h
  | X :: rest, done, acc, h => by
    have := cInv_foldl rest (done ++ [X]) _ (cInv_step h X)
    simpa [List.foldl_cons, List.append_assoc] using this

/-- **What `corrOf` certifies**: with its flag, `Corr⁻` is at most the value of every box in the
runs `s`, and those values have their flags. -/
theorem corrOf_spec {bs : List (CBox α)} {s : Sel} (h : (corrOf bs s).2.1 = true) :
    ((corrOf bs s).2.2 = true → isFin (corrOf bs s).1 = true) ∧
      ∀ X ∈ bs, X.off s = false →
        (corrOf bs s).2.2 = true ∧ X.cv.get.2 = true ∧ val (corrOf bs s).1 ≤ val X.cv.get.1 := by
  have hA := cInv_foldl (s := s) bs [] (zeroDn, true, false)
    (fun _ => ⟨fun h => absurd h (by simp), fun _ h => absurd h (by simp)⟩)
  rw [List.nil_append] at hA
  exact hA h

/-- `corrG` certifies what `corrOf` certifies for the runs of the region (its flag is `false`
when no correction is asked or the runs do not exist). -/
theorem corrG_spec {w : Bool} {C : Cfg α} {wid : Bool} {bs : List (CBox α)}
    {B : TSPCheckL2.Gap2.MainCell.Box α} (h : (corrG w C wid bs B).2.1 = true) :
    ∃ s, selOf C wid B = some s ∧ corrG w C wid bs B = corrOf bs s := by
  unfold corrG at h ⊢
  split_ifs at h ⊢ with hw
  · rcases hsel : selOf C wid B with _ | s
    · simp [hsel] at h
    · exact ⟨s, rfl, rfl⟩

theorem corrG_nil (w : Bool) (C : Cfg α) (wid : Bool) (B : TSPCheckL2.Gap2.MainCell.Box α) :
    (corrG w C wid ([] : List (CBox α)) B).2.2 = false := by
  unfold corrG
  split_ifs
  · split <;> rfl
  · rfl

/-! ## The runs of correction intervals -/

/-- A point between the start of interval `k0` and the end of interval `k0 + n` lies in one of the
intervals `k0 .. k0 + n` when consecutive intervals overlap. -/
theorem chain_cover (a b : ℕ → ℝ) (x : ℝ) : ∀ (n k0 : ℕ),
    (∀ k, k0 ≤ k → k < k0 + n → a (k + 1) ≤ b k) → a k0 ≤ x → x ≤ b (k0 + n) →
      ∃ k, k0 ≤ k ∧ k ≤ k0 + n ∧ a k ≤ x ∧ x ≤ b k
  | 0, k0, _, h1, h2 => ⟨k0, le_rfl, le_rfl, h1, by simpa using h2⟩
  | n + 1, k0, hc, h1, h2 => by
    by_cases hx : x ≤ b k0
    · exact ⟨k0, le_rfl, by omega, h1, hx⟩
    · have h1' : a (k0 + 1) ≤ x := (hc k0 le_rfl (by omega)).trans (not_le.1 hx).le
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := chain_cover a b x n (k0 + 1)
        (fun k hk hk' => hc k (by omega) (by omega)) h1'
        (by rw [show k0 + 1 + n = k0 + (n + 1) by omega]; exact h2)
      exact ⟨k, by omega, by omega, hk3, hk4⟩

/-- **What `runOK` certifies**: every point of `[lo, hi]` lies in an interval of the run. -/
theorem runOK_cover {I : Array (α × α)} {lo hi : α} {k0 k1 : ℕ} (h : runOK I lo hi k0 k1 = true)
    {x : ℝ} (h1 : val lo ≤ x) (h2 : x ≤ val hi) :
    ∃ k, k0 ≤ k ∧ k ≤ k1 ∧ k < I.size ∧ val (ivAt I k).1 ≤ x ∧ x ≤ val (ivAt I k).2 := by
  simp only [runOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at h
  obtain ⟨⟨⟨⟨hk, hs⟩, ha⟩, hb⟩, hc⟩ := h
  obtain ⟨k, e1, e2, e3, e4⟩ := chain_cover (fun k => val (ivAt I k).1)
    (fun k => val (ivAt I k).2) x (k1 - k0) k0
    (fun k hk hk' => (leFin_sound (hc k ⟨hk, hk'⟩)).2.2) ((leFin_sound ha).2.2.trans h1)
    (by rw [show k0 + (k1 - k0) = k1 by omega]; exact h2.trans (leFin_sound hb).2.2)
  exact ⟨k, e1, by omega, by omega, e3, e4⟩

theorem runOf_spec {I : Array (α × α)} {lo hi : α} {r : ℕ × ℕ} (h : runOf I lo hi = some r) :
    runOK I lo hi r.1 r.2 = true := by
  unfold runOf at h
  dsimp only at h
  split_ifs at h with hr
  cases h
  exact hr

/-- The runs of `selOf` certify the covering of the region in each coordinate. -/
theorem selOf_spec {C : Cfg α} {wid : Bool} {B : TSPCheckL2.Gap2.MainCell.Box α} {s : Sel}
    (h : selOf C wid B = some s) :
    runOK (ivsOf wid C.cR) B.r3lo B.r3hi s.1.1 s.1.2 = true ∧
      runOK (ivsOf wid C.cS) B.slo B.shi s.2.1.1 s.2.1.2 = true ∧
      runOK (ivsOf wid C.cP) B.phlo B.phhi s.2.2.1 s.2.2.2 = true := by
  unfold selOf at h
  split at h
  · next a b c ha hb hc =>
    cases h
    exact ⟨runOf_spec ha, runOf_spec hb, runOf_spec hc⟩
  · exact absurd h (by simp)

/-! ## Correction boxes and aligned cells read through the fast versions -/

/-- The value of a correction box is the `corrBoxM` value of its intervals (`corrBoxMF_eq`). -/
theorem mkCB_cv (C : Cfg α) (Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α)
    (tab : Array α × Array (Ival α × Ival α)) (pr ps pq : α × α) (i j p : ℕ) :
    (mkCB C Lv tab pr ps pq i j p).cv.get = (TSPCheckL2.Gap2.Ovl.corrBoxM Lv pr.1 pr.2 ps.1 ps.2
      pq.1 pq.2 C.ugrid C.nth C.nsub C.nsplit tab.1 tab.2).val := by
  show (TSPCheckL2.Gap2.Ovl.Fast.corrBoxMF Lv pr.1 pr.2 ps.1 ps.2 pq.1 pq.2 C.ugrid C.nth C.nsub
    C.nsplit tab.1 tab.2).val = _
  rw [OvlFastEq.corrBoxMF_eq]

/-- The correction box `(i, j, p)` of the grid of `C`, as `cboxesOf` lists it. -/
def gridCB (C : Cfg α) (Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α) (wid : Bool) (i j p : ℕ) :
    CBox α :=
  mkCB C Lv (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec) (ivAt (ivsOf wid C.cR) i)
    (ivAt (ivsOf wid C.cS) j) (ivAt (ivsOf wid C.cP) p) i j p

theorem gridCB_cv (C : Cfg α) (Lv : TSPCheckL2.Gap2.Ovl.OvlLevel α) (wid : Bool) (i j p : ℕ) :
    (gridCB C Lv wid i j p).cv.get = (TSPCheckL2.Gap2.Ovl.corrBoxM Lv (ivAt (ivsOf wid C.cR) i).1
      (ivAt (ivsOf wid C.cR) i).2 (ivAt (ivsOf wid C.cS) j).1 (ivAt (ivsOf wid C.cS) j).2
      (ivAt (ivsOf wid C.cP) p).1 (ivAt (ivsOf wid C.cP) p).2 C.ugrid C.nth C.nsub C.nsplit
      (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).1
      (TSPCheckL2.Gap2.Ovl.sectorTable (α := α) C.msec).2).val :=
  mkCB_cv _ _ _ _ _ _ _ _ _

/-- The bounds of an aligned cell are `cellBoundsC` (`cellBoundsCF_eq`). -/
theorem mkACell_out (L : LevelC α) (P : TSPCheckL2.Gap2.Cells.CellP α) :
    (mkACell L P).out = TSPCheckL2.Gap2.Cells.cellBoundsC L P :=
  CellsFastEq.cellBoundsCF_eq L P

/-! ## The sums -/

/-- The sum of the positive values of the valid entries. -/
def posPart (l : List (α × Bool)) : ℝ :=
  ((l.filter fun x => x.2).map fun x => max (val x.1) 0).sum

theorem sumPos_foldl : ∀ (l : List (α × Bool)) (acc : α × Bool), (l.foldl sStep acc).2 = true →
    (acc.2 = true → isFin acc.1 = true) →
    acc.2 = true ∧ val (l.foldl sStep acc).1 ≤ val acc.1 + posPart l
  | [], acc, h, _ => ⟨h, by simp [posPart]⟩
  | x :: l, acc, h, hf => by
    by_cases hx : (x.2 && isPos x.1) = true
    · have e : sStep acc x = (addDn acc.1 x.1, acc.2 && isFin (addDn acc.1 x.1)) := by
        simp [sStep, hx]
      rw [List.foldl_cons, e] at h ⊢
      obtain ⟨h2, h3⟩ := sumPos_foldl l _ h (fun h' => by
        simp only [Bool.and_eq_true] at h'; exact h'.2)
      simp only [Bool.and_eq_true] at h2 hx
      obtain ⟨ha, hv⟩ := h2
      obtain ⟨hx2, hxp⟩ := hx
      have hxv := isPos_sound hxp
      have e1 := addDn_le _ _ (hf ha) hxv.1 hv
      refine ⟨ha, ?_⟩
      have e2 : posPart (x :: l) = max (val x.1) 0 + posPart l := by
        simp [posPart, List.filter_cons, hx2]
      rw [e2, max_eq_left hxv.2.le]
      linarith
    · have e : sStep acc x = acc := by simp [sStep, hx]
      rw [List.foldl_cons, e] at h ⊢
      obtain ⟨h2, h3⟩ := sumPos_foldl l acc h hf
      refine ⟨h2, h3.trans ?_⟩
      have : posPart l ≤ posPart (x :: l) := by
        unfold posPart
        rw [List.filter_cons]
        split_ifs
        · rw [List.map_cons, List.sum_cons]
          linarith [le_max_right (val x.1) 0]
        · exact le_rfl
      linarith

/-- **The rounded sum of the positive valid values** is at most the real sum. -/
theorem sumPos_le {l : List (α × Bool)} (h : (sumPos l).2 = true) (hz : val (zeroDn : α) = 0) :
    val (sumPos l).1 ≤ posPart l := by
  have e : sumPos l = l.foldl sStep (zeroDn, isFin (zeroDn : α)) := rfl
  rw [e] at h ⊢
  obtain ⟨-, h2⟩ := sumPos_foldl l (zeroDn, isFin (zeroDn : α)) h fun h => h
  simpa [hz] using h2

theorem sumDn_foldl : ∀ (l : List (α × Bool)) (acc : α × Bool), (l.foldl dStep acc).2 = true →
    (acc.2 = true → isFin acc.1 = true) →
    acc.2 = true ∧ val (l.foldl dStep acc).1 ≤ val acc.1 + (l.map fun x => val x.1).sum
  | [], acc, h, _ => ⟨h, by simp⟩
  | x :: l, acc, h, hf => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h2, h4⟩ := sumDn_foldl l _ h (fun h' => by
      simp only [dStep, Bool.and_eq_true] at h'; exact h'.2)
    simp only [dStep, Bool.and_eq_true] at h2
    obtain ⟨⟨⟨ha, -⟩, hx⟩, hv⟩ := h2
    have e1 := addDn_le _ _ (hf ha) hx hv
    refine ⟨ha, ?_⟩
    simp only [dStep] at h4 ⊢
    rw [List.map_cons, List.sum_cons]
    linarith

/-- **The rounded sum** is at most the real sum. -/
theorem sumDn_le {l : List (α × Bool)} (h : (sumDn l).2 = true) (hz : val (zeroDn : α) = 0) :
    val (sumDn l).1 ≤ (l.map fun x => val x.1).sum := by
  have e : sumDn l = l.foldl dStep (zeroDn, isFin (zeroDn : α)) := rfl
  rw [e] at h ⊢
  obtain ⟨-, h2⟩ := sumDn_foldl l (zeroDn, isFin (zeroDn : α)) h fun h => h
  simpa [hz] using h2

theorem sumDn_flags : ∀ (l : List (α × Bool)) (acc : α × Bool), (l.foldl dStep acc).2 = true →
    ∀ x ∈ l, x.2 = true
  | [], _, _ => by simp
  | x :: l, acc, h => by
    rw [List.foldl_cons] at h
    intro y hy
    have h2 := sumDn_foldl l _ h (fun h' => by
      simp only [dStep, Bool.and_eq_true] at h'; exact h'.2)
    rcases List.mem_cons.1 hy with rfl | hy
    · have := h2.1
      simp only [dStep, Bool.and_eq_true] at this
      exact this.1.1.2
    · exact sumDn_flags l _ h y hy

end Band

end Gap2

end

end TSPConstantL2
