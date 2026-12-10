/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound
import TSPConstant.Geom.TriCell
import TSPConstant.Geom.Ring
import TSPConstant.Geom.Union3
import TSPCheck.Lower.T

/-!
# The strips of the check of `T`

Helper module of WP-N5 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 6.7 (v), (vi)
(`prop:Tcells`, paper:972-976) with Lemma 6.1 (`lem:pieces`, paper:732-777) and Lemma 6.6
(`lem:ring`, paper:928-957). `stripsR` lists the strips that the loop `TSPCheck.T.stripLoop` adds,
as real data of Definition 6.4 (`TStrip`), and `stripLoop_sound` proves that each satisfies the
conditions of `TData.Admissible.strip_ok`, that their ranges `(s_{v,n}, s_{v,n-1}]` are disjoint,
and that the loop adds lower bounds of their contributions `I(Ū, r̄) - I(Ū + Δ̲, r̄)`.
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N5

open BHHBounds (Pt euclidDist)
open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-! ## One step -/

theorem stepAt_spec (d : α) (V : T.Vert α) (sp : α) (h : (T.stepAt d V sp).ok = true) :
    vl V.mu ≤ vl (T.stepAt d V sp).s ∧ vl (T.stepAt d V sp).s < vl sp ∧
    max (vl V.aP - vl (T.stepAt d V sp).s) (vl V.muP) ≤ vl (T.stepAt d V sp).bp ∧
    max (vl V.aQ - vl (T.stepAt d V sp).s) (vl V.muQ) ≤ vl (T.stepAt d V sp).bq := by
  have h' : (Elem.leC V.mu (T.stepAt d V sp).s &&
      (Elem.subLo (Elem.chk sp) (Elem.chk (T.stepAt d V sp).s)).2 &&
      Elem.pos (Elem.subLo (Elem.chk sp) (Elem.chk (T.stepAt d V sp).s)).1 &&
      (((Ival.point V.aP).sub (Ival.point (T.stepAt d V sp).s)).max (Ival.point V.muP)).ok &&
      (((Ival.point V.aQ).sub (Ival.point (T.stepAt d V sp).s)).max (Ival.point V.muQ)).ok &&
      (T.stepAt d V sp).th.2 && Elem.pos (T.stepAt d V sp).th.1) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩ := h'
  have e1 := (Elem.leC_spec h1).2.2
  have e2 := ((Elem.lo_sub (Elem.lo_chk sp) (Elem.hi_chk (T.stepAt d V sp).s)) h2).2
  have e3 := (Elem.pos_spec h3).2
  have hb := Encl.max (Encl.sub (Encl.point V.aP) (Encl.point (T.stepAt d V sp).s))
    (Encl.point V.muP)
  have hc := Encl.max (Encl.sub (Encl.point V.aQ) (Encl.point (T.stepAt d V sp).s))
    (Encl.point V.muQ)
  exact ⟨e1, by linarith, hb.le_hi h4, hc.le_hi h5⟩

omit [DirArithModel α] in
theorem stepAt_th (d : α) (V : T.Vert α) (sp : α) :
    Ring.ringLo (T.stepAt d V sp).s sp (T.stepAt d V sp).th =
      Ring.stripRingLo (T.stepAt d V sp).s sp (T.stepAt d V sp).bp (T.stepAt d V sp).bq
        V.lP V.lQ V.om := rfl

/-! ## The union and the contribution of a strip -/

/-- The contribution `I(Ū, r̄) - I(Ū + Δ̲, r̄)` of a strip to the value of Definition 6.4. -/
noncomputable def contrib (rb : ℝ) (s : TStrip) : ℝ := Ip 5 s.Ubar rb - Ip 5 (s.Ubar + s.Dlow) rb

theorem radii_eq (v : Fin 3) (s bp bq : α) (st : TStrip) (h1 : st.sLo = vl s)
    (h2 : st.b1 = vl bp) (h3 : st.b2 = vl bq) :
    st.radii v 0 = vl (T.radii v s bp bq).1 ∧ st.radii v 1 = vl (T.radii v s bp bq).2.1 ∧
      st.radii v 2 = vl (T.radii v s bp bq).2.2 := by
  fin_cases v <;> simp [TStrip.radii, T.radii, T.sel3, h1, h2, h3]

theorem stripC_spec (cx cy δ rbar : α) (v : Fin 3) (s bp bq dA : α) {z : Pt}
    (hz : euclidDist z (vl cx, vl cy) ≤ vl δ) (st : TStrip) (h1 : st.sLo = vl s)
    (h2 : st.b1 = vl bp) (h3 : st.b2 = vl bq)
    (h : (T.stripC cx cy δ rbar v s bp bq dA).c.2 = true) :
    unionArea (triV z) (st.radii v) ≤ vl (T.stripC cx cy δ rbar v s bp bq dA).U ∧
    Elem.Lo (T.stripC cx cy δ rbar v s bp bq dA).c
      (Ip 5 (vl (T.stripC cx cy δ rbar v s bp bq dA).U) (vl rbar) -
        Ip 5 (vl (T.stripC cx cy δ rbar v s bp bq dA).U + vl dA) (vl rbar)) := by
  set r := T.radii v s bp bq with hr
  set r2 := Elem.addHi (Elem.chk r.2.2) (Elem.chk δ) with hr2
  set u := Union3.union3Hi cx cy r.1 r.2.1 r2.1 with hu
  have hU : (T.stripC cx cy δ rbar v s bp bq dA).U = u.1 := rfl
  have hC : (T.stripC cx cy δ rbar v s bp bq dA).c = Elem.withFlag (r2.2 && u.2 && Elem.pos u.1)
      (Elem.subLo (Elem.ip5Lo (Elem.chk u.1) (Elem.chk rbar))
        (Elem.ip5Hi (Elem.addLo (Elem.chk u.1) (Elem.chk dA)) (Elem.chk rbar))) := rfl
  rw [hU, hC]
  rw [hC] at h
  have h' := h
  simp only [Elem.withFlag, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨hr2t, hut⟩, hup⟩, -⟩ := h'
  obtain ⟨e0, e1, e2⟩ := radii_eq v s bp bq st h1 h2 h3
  have hr2b := ((Elem.hi_add (Elem.hi_chk r.2.2) (Elem.hi_chk δ)) hr2t).2
  have hun := Union3.union3Hi_triV cx cy δ r.1 r.2.1 r2.1 hz (R := st.radii v) e0.le e1.le
    (by rw [e2]; exact hr2b)
  refine ⟨(hun hut).2, ?_⟩
  refine Elem.lo_withFlag _ (Elem.lo_sub (Elem.ip5Lo_sound (Elem.hi_chk u.1) (Elem.hi_chk rbar)
    (Elem.pos_spec hup).2) (Elem.ip5Hi_sound (Elem.lo_add (Elem.lo_chk u.1) (Elem.lo_chk dA))
    (Elem.lo_chk rbar)))

/-! ## The strip loop -/

/-- The real strips of the loop `T.stripLoop`, in the same order. -/
noncomputable def stripsR (cx cy δ rbar d : α) (v : Fin 3) (V : T.Vert α) :
    ℕ → α → List TStrip
  | 0, _ => []
  | n + 1, sp =>
    if Elem.leC sp V.mu then []
    else
      let r := T.stepAt d V sp
      if r.ok then
        let dA := Ring.ringLo r.s sp r.th
        if dA.2 && Elem.pos dA.1 then
          let q := T.stripC cx cy δ rbar v r.s r.bp r.bq dA.1
          (if q.c.2 && Elem.pos q.c.1 then
            [⟨vl r.s, vl sp, vl r.bp, vl r.bq, vl q.U, vl dA.1⟩] else []) ++
            stripsR cx cy δ rbar d v V n r.s
        else stripsR cx cy δ rbar d v V n r.s
      else []

/-- The conditions of `TData.Admissible.strip_ok` for one strip at the vertex `v`. -/
def StripOK (z : Pt) (aP mu : Fin 3 → ℝ) (tb : ℝ) (v : Fin 3) (s : TStrip) : Prop :=
  mu v ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ tb ∧
    max (aP (v + 2) - s.sLo) (mu (v + 1)) ≤ s.b1 ∧
    max (aP (v + 1) - s.sLo) (mu (v + 2)) ≤ s.b2 ∧
    unionArea (triV z) (s.radii v) ≤ s.Ubar ∧ 0 ≤ s.Dlow ∧
    s.Dlow ≤ area (annulus (triV z v) s.sLo s.sHi \
      (cdisk (triV z (v + 1)) s.b1 ∪ cdisk (triV z (v + 2)) s.b2))

/-- **Soundness of the strips** at one vertex (Proposition 6.7 (v), (vi) with Lemma 6.1): every
strip satisfies the conditions of Lemma 6.1, the strips are disjoint, and the loop adds lower
bounds of their contributions. -/
theorem stripLoop_sound {cx cy δ rbar d : α} {v : Fin 3} {V : T.Vert α} {z : Pt}
    (hz : euclidDist z (vl cx, vl cy) ≤ vl δ) {aP mu : Fin 3 → ℝ}
    (hmu : vl V.mu = mu v) (hmuP : vl V.muP = mu (v + 1)) (hmuQ : vl V.muQ = mu (v + 2))
    (haP : vl V.aP = aP (v + 2)) (haQ : vl V.aQ = aP (v + 1))
    (hlP : Encl V.lP (side z v (v + 1))) (hlQ : Encl V.lQ (side z v (v + 2)))
    (hom : Elem.Hi V.om (triAngle z v))
    (hP : side z v (v + 1) ≤ mu (v + 1)) (hQ : side z v (v + 2) ≤ mu (v + 2)) (tb : ℝ) :
    ∀ (n : ℕ) (sp : α), vl sp ≤ tb →
      (∀ st ∈ stripsR cx cy δ rbar d v V n sp, StripOK z aP mu tb v st ∧ st.sHi ≤ vl sp) ∧
      (stripsR cx cy δ rbar d v V n sp).Pairwise
        (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
      ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
        Elem.Lo (T.stripLoop cx cy δ rbar d v V n sp acc)
          (x + ((stripsR cx cy δ rbar d v V n sp).map (contrib (vl rbar))).sum) := by
  intro n
  induction n with
  | zero =>
    intro sp _
    simp only [stripsR, T.stripLoop, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero, true_and]
    exact fun _ _ h => h
  | succ n ih =>
    intro sp hsp
    by_cases hstop : Elem.leC sp V.mu = true
    · simp only [stripsR, T.stripLoop, hstop, ↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero, true_and]
      exact fun _ _ h => h
    have hstop' : Elem.leC sp V.mu = false := by simpa using hstop
    by_cases hok : (T.stepAt d V sp).ok = true
    swap
    · have hok' : (T.stepAt d V sp).ok = false := by simpa using hok
      simp only [stripsR, T.stripLoop, hstop', hok', Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, List.map_nil,
        List.sum_nil, add_zero, true_and]
      exact fun _ _ h => h
    obtain ⟨hs1, hs2, hb1, hb2⟩ := stepAt_spec d V sp hok
    set r := T.stepAt d V sp with hr
    have hsr : vl r.s ≤ tb := by linarith
    obtain ⟨ihA, ihB, ihC⟩ := ih r.s hsr
    set dA := Ring.ringLo r.s sp r.th with hdA
    by_cases hd : (dA.2 && Elem.pos dA.1) = true
    swap
    · have hd' : (dA.2 && Elem.pos dA.1) = false := by simpa using hd
      have eL : stripsR cx cy δ rbar d v V (n + 1) sp = stripsR cx cy δ rbar d v V n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      have eM : ∀ acc, T.stripLoop cx cy δ rbar d v V (n + 1) sp acc =
          T.stripLoop cx cy δ rbar d v V n r.s acc := by
        intro acc
        simp only [T.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      rw [eL]
      refine ⟨fun st hst => ⟨(ihA st hst).1, (ihA st hst).2.trans hs2.le⟩, ihB, ?_⟩
      intro acc x hx
      rw [eM]
      exact ihC acc x hx
    set q := T.stripC cx cy δ rbar v r.s r.bp r.bq dA.1 with hq
    have hdA' : dA = Ring.stripRingLo r.s sp r.bp r.bq V.lP V.lQ V.om := stepAt_th d V sp
    simp only [Bool.and_eq_true] at hd
    have hring := Ring.stripRingLo_triV (s := r.s) (s' := sp) (bj := r.bp) (bk := r.bq)
      hlP hlQ hom (hP.trans (by rw [← hmuP]; exact (le_max_right _ _).trans hb1))
      (hQ.trans (by rw [← hmuQ]; exact (le_max_right _ _).trans hb2)) hs2.le
    rw [← hdA'] at hring
    obtain ⟨hD0, hD1⟩ := hring hd.1
    by_cases hc : (q.c.2 && Elem.pos q.c.1) = true
    swap
    · have hc' : (q.c.2 && Elem.pos q.c.1) = false := by simpa using hc
      have hd2 : (dA.2 && Elem.pos dA.1) = true := by simp [hd.1, hd.2]
      have eL : stripsR cx cy δ rbar d v V (n + 1) sp = stripsR cx cy δ rbar d v V n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hq, hc', List.nil_append]
      have eM : ∀ acc, T.stripLoop cx cy δ rbar d v V (n + 1) sp acc =
          T.stripLoop cx cy δ rbar d v V n r.s acc := by
        intro acc
        simp only [T.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hq, hc']
      rw [eL]
      refine ⟨fun st hst => ⟨(ihA st hst).1, (ihA st hst).2.trans hs2.le⟩, ihB, ?_⟩
      intro acc x hx
      rw [eM]
      exact ihC acc x hx
    have hd2 : (dA.2 && Elem.pos dA.1) = true := by simp [hd.1, hd.2]
    set st : TStrip := ⟨vl r.s, vl sp, vl r.bp, vl r.bq, vl q.U, vl dA.1⟩ with hst
    have eL : stripsR cx cy δ rbar d v V (n + 1) sp =
        [st] ++ stripsR cx cy δ rbar d v V n r.s := by
      simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2, ← hq,
        hc, hst]
    have eM : ∀ acc, T.stripLoop cx cy δ rbar d v V (n + 1) sp acc =
        T.stripLoop cx cy δ rbar d v V n r.s (Elem.addLo acc q.c) := by
      intro acc
      simp only [T.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
        ← hq, hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hU, hC⟩ := stripC_spec cx cy δ rbar v r.s r.bp r.bq dA.1 hz st rfl rfl rfl hc.1
    have hstOK : StripOK z aP mu tb v st := by
      refine ⟨by simpa [hst, ← hmu] using hs1, by simpa [hst] using hs2,
        by simpa [hst] using hsp, ?_, ?_, ?_, by simpa [hst] using hD0, ?_⟩
      · simpa [hst, ← haP, ← hmuP] using hb1
      · simpa [hst, ← haQ, ← hmuQ] using hb2
      · simpa [hst, ← hq] using hU
      · simpa [hst] using hD1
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
      have h1 := ihC (Elem.addLo acc q.c) (x + contrib (vl rbar) st) (Elem.lo_add hx
        (by simpa [contrib, hst] using hC))
      simpa [List.map_append, List.sum_append, add_assoc] using h1

end WP_N5

end TSPConstant
