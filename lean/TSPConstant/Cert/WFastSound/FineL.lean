/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WFastSound.Model
import TSPConstant.Geom.Group4Rule

/-!
# The reduced term of a fine cell in the fast kernel (WP-N9b)

`fineLF_sound`: for a shape with six different distances and a size `r` with `sm ≤ -c/r ≤ sp`,
`TSPCheck.WFast.fineLF` of a fine record bounds `χ₄ / r` from below (Lemma 8.43 for the fast
kernel; the same statement as `fineL_sound` of WP-N9 with doubles in place of flagged pairs).
The choices of the kernel (the path in each class, the pair of each degree term, the tests against
zero) use round-to-nearest comparisons; the proof shows that every choice gives a valid bound.
-/

/-! ## The reduced term `fineLF` (Lemma 8.43) -/

namespace TSPConstant.WP_N9b

open TSPCheck TSPCheck.FloatDir TSPCheck.WFast TSPConstant.WP_N11 TSPConstant.WP_N9 Finset
open BHHBounds (Pt euclidDist)

theorem pick2_mem {β : Type} (P : β → Prop) (kx ky : Float) {x y : β} (hx : P x) (hy : P y) :
    P (pick2 kx ky x y) := by
  unfold pick2; split_ifs <;> assumption

theorem pick3_mem {β : Type} (P : β → Prop) (kx ky kz : Float) {x y z : β} (hx : P x) (hy : P y)
    (hz : P z) : P (pick3 kx ky kz x y z) := by
  unfold pick3; split_ifs <;> assumption

theorem subDn_spec {s y : Float} (h : isFin (subDn s y) = true) :
    isFin s = true ∧ isFin y = true ∧ fval (subDn s y) ≤ fval s - fval y := by
  obtain ⟨f1, f2⟩ := fin_of_addDn h
  have f3 := fin_of_neg f2
  refine ⟨f1, f3, ?_⟩
  have := lf_subDn (lf_self s) (hf_self y) h
  exact this

theorem addUp_spec {x y : Float} (h : isFin (addUp x y) = true) :
    isFin x = true ∧ isFin y = true ∧ fval x + fval y ≤ fval (addUp x y) := by
  obtain ⟨f1, f2⟩ := fin_of_addUp h
  exact ⟨f1, f2, hf_addUp (hf_self x) (hf_self y) h⟩

theorem sQ_spec {w : F6} {a b c : ℕ} (h : isFin (sQ w a b c) = true) :
    isFin (w.get a) = true ∧ isFin (w.get b) = true ∧ isFin (w.get c) = true ∧
      fval (sQ w a b c) ≤ fval (w.get a) + fval (w.get b) + fval (w.get c) := by
  unfold sQ at h ⊢
  obtain ⟨f12, f3⟩ := fin_of_addDn h
  obtain ⟨f1, f2⟩ := fin_of_addDn f12
  exact ⟨f1, f2, f3, lf_addDn (lf_addDn (lf_self _) (lf_self _)) (lf_self _) h⟩

/-- The cost of one selection (`cost_one` of WP-N9 with the hypotheses that are used). -/
theorem cost_one' {W lo hi : ℕ → ℝ} {a b c e : ℕ} (ha : lo a ≤ W a) (hb : lo b ≤ W b)
    (hc : lo c ≤ W c) (he : (e == a || e == b || e == c) = false → W e ≤ hi e) :
    lo a + lo b + lo c - (if (e == a || e == b || e == c) = true then lo e else hi e) ≤
      W a + W b + W c - W e := by
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> linarith
  · have := he (by simpa using h)
    linarith

/-- The cost of two selections. -/
theorem cost_two' {W lo hi : ℕ → ℝ} {a b c e0 e : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : lo a ≤ W a) (hb : lo b ≤ W b) (hc : lo c ≤ W c)
    (he0 : (e0 == a || e0 == b || e0 == c) = false → W e0 ≤ hi e0)
    (he : ((e == a || e == b || e == c) && e != e0) = false → W e ≤ hi e) :
    lo a + lo b + lo c - ((if (e0 == a || e0 == b || e0 == c) = true then lo e0 else hi e0) +
      (if ((e == a || e == b || e == c) && e != e0) = true then lo e else hi e)) ≤
      W a + W b + W c - W e0 - W e := by
  split_ifs with h1 h2 h2
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
    obtain ⟨h2, h3⟩ := h2
    rcases h1 with (rfl | rfl) | rfl <;> rcases h2 with (rfl | rfl) | rfl <;>
      first | contradiction | linarith
  · have := he (by simpa using h2)
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | rfl) | rfl <;> linarith
  · have := he0 (by simpa using h1)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨h2, -⟩ := h2
    rcases h2 with (rfl | rfl) | rfl <;> linarith
  · have := he0 (by simpa using h1)
    have := he (by simpa using h2)
    linarith

/-- The code of the sets of triples: `0` none, `1` `S₀`, `2` `S₁`, `3` both. -/
def tcode (b0 b1 : Bool) : ℕ := (if b0 then 1 else 0) + (if b1 then 2 else 0)

section Path

variable {w u : F6} {Wv : ℕ → ℝ}

theorem c0_val (w u : F6) (a b c e : ℕ) :
    fval (WFast.c0 w u a b c e) =
      if (e == a || e == b || e == c) = true then fval (w.get e) else fval (u.get e) := by
  unfold WFast.c0 inQ; split_ifs <;> rfl

theorem c0_fin {a b c e : ℕ} (h : isFin (WFast.c0 w u a b c e) = true) :
    (e == a || e == b || e == c) = false → isFin (u.get e) = true := by
  intro hq; unfold WFast.c0 inQ at h; rw [hq] at h; simpa using h

theorem c1_val (w u : F6) (a b c e0 e : ℕ) :
    fval (WFast.c1 w u a b c e0 e) =
      if ((e == a || e == b || e == c) && e != e0) = true then fval (w.get e)
      else fval (u.get e) := by
  unfold WFast.c1 inQ; split_ifs <;> rfl

theorem c1_fin {a b c e0 e : ℕ} (h : isFin (WFast.c1 w u a b c e0 e) = true) :
    ((e == a || e == b || e == c) && e != e0) = false → isFin (u.get e) = true := by
  intro hq; unfold WFast.c1 inQ at h; rw [hq] at h; simpa using h

/-- **One path**: `pathV` bounds every value `∑_{e ∈ Q} W_e - (W_{e0} if S₀) - (W_{e1} if S₁)`
with `e0 ∈ {12, 13, 23}` and `e1 ∈ {02, 03, 23}` from below. -/
theorem pathV_lf (hwl : ∀ e < 6, LF (w.get e) (Wv e)) (hwu : ∀ e < 6, HF (u.get e) (Wv e))
    {a b c : ℕ} (hq : (a, b, c) ∈ pathsR) (b0 b1 : Bool) {X : ℝ}
    (hX : ∀ e0 ∈ [3, 4, 5], ∀ e1 ∈ [1, 2, 5], Wv a + Wv b + Wv c -
      (if b0 then Wv e0 else 0) - (if b1 then Wv e1 else 0) ≤ X) :
    LF (pathV w u (tcode b0 b1) a b c) X := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := paths_ok (a, b, c) hq
  simp only at ha hb hc hab hac hbc
  have lo3 : ∀ e ∈ [3, 4, 5], e < 6 := by simp
  have lo1 : ∀ e ∈ [1, 2, 5], e < 6 := by simp
  intro hfin
  cases b0 <;> cases b1
  · -- no triple
    have h1 := hX 3 (by simp) 1 (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
    change isFin (sQ w a b c) = true at hfin
    change fval (sQ w a b c) ≤ X
    obtain ⟨fa, fb, fc, hs⟩ := sQ_spec hfin
    linarith [hwl a ha fa, hwl b hb fb, hwl c hc fc]
  · -- `S₁` only
    change isFin (subDn (sQ w a b c) (pick3 (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
      (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
      (WFast.c0 w u a b c 5))) = true at hfin
    change fval (subDn (sQ w a b c) (pick3 (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
      (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
      (WFast.c0 w u a b c 5))) ≤ X
    obtain ⟨e, he, hy⟩ : ∃ e ∈ [1, 2, 5], pick3 (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
        (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 1) (WFast.c0 w u a b c 2)
        (WFast.c0 w u a b c 5) = WFast.c0 w u a b c e :=
      pick3_mem (fun y => ∃ e ∈ [1, 2, 5], y = WFast.c0 w u a b c e) _ _ _
        ⟨1, by simp, rfl⟩ ⟨2, by simp, rfl⟩ ⟨5, by simp, rfl⟩
    rw [hy] at hfin ⊢
    obtain ⟨fs, fy, hsy⟩ := subDn_spec hfin
    obtain ⟨fa, fb, fc, hs⟩ := sQ_spec fs
    have h1 := hX 3 (by simp) e he
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
    have hk := cost_one' (W := Wv) (lo := fun e => fval (w.get e)) (hi := fun e => fval (u.get e))
      (e := e) (hwl a ha fa) (hwl b hb fb) (hwl c hc fc)
      (fun hq' => hwu e (lo1 e he) (c0_fin fy hq'))
    rw [c0_val] at hsy
    linarith
  · -- `S₀` only
    change isFin (subDn (sQ w a b c) (pick3 (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
      (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
      (WFast.c0 w u a b c 5))) = true at hfin
    change fval (subDn (sQ w a b c) (pick3 (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
      (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
      (WFast.c0 w u a b c 5))) ≤ X
    obtain ⟨e, he, hy⟩ : ∃ e ∈ [3, 4, 5], pick3 (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
        (WFast.c0 w u a b c 5) (WFast.c0 w u a b c 3) (WFast.c0 w u a b c 4)
        (WFast.c0 w u a b c 5) = WFast.c0 w u a b c e :=
      pick3_mem (fun y => ∃ e ∈ [3, 4, 5], y = WFast.c0 w u a b c e) _ _ _
        ⟨3, by simp, rfl⟩ ⟨4, by simp, rfl⟩ ⟨5, by simp, rfl⟩
    rw [hy] at hfin ⊢
    obtain ⟨fs, fy, hsy⟩ := subDn_spec hfin
    obtain ⟨fa, fb, fc, hs⟩ := sQ_spec fs
    have h1 := hX e he 1 (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
    have hk := cost_one' (W := Wv) (lo := fun e => fval (w.get e)) (hi := fun e => fval (u.get e))
      (e := e) (hwl a ha fa) (hwl b hb fb) (hwl c hc fc)
      (fun hq' => hwu e (lo3 e he) (c0_fin fy hq'))
    rw [c0_val] at hsy
    linarith
  · -- both triples
    change isFin (subDn (sQ w a b c) (pick3 (kTT w u a b c 3) (kTT w u a b c 4)
      (kTT w u a b c 5) (cTT w u a b c 3) (cTT w u a b c 4) (cTT w u a b c 5))) = true at hfin
    change fval (subDn (sQ w a b c) (pick3 (kTT w u a b c 3) (kTT w u a b c 4)
      (kTT w u a b c 5) (cTT w u a b c 3) (cTT w u a b c 4) (cTT w u a b c 5))) ≤ X
    have hm : ∀ e0, ∃ e ∈ [1, 2, 5], m1 w u a b c e0 = WFast.c1 w u a b c e0 e := fun e0 =>
      pick3_mem (fun y => ∃ e ∈ [1, 2, 5], y = WFast.c1 w u a b c e0 e) _ _ _
        ⟨1, by simp, rfl⟩ ⟨2, by simp, rfl⟩ ⟨5, by simp, rfl⟩
    obtain ⟨e0, he0, hy⟩ : ∃ e0 ∈ [3, 4, 5], pick3 (kTT w u a b c 3) (kTT w u a b c 4)
        (kTT w u a b c 5) (cTT w u a b c 3) (cTT w u a b c 4) (cTT w u a b c 5) =
          cTT w u a b c e0 :=
      pick3_mem (fun y => ∃ e0 ∈ [3, 4, 5], y = cTT w u a b c e0) _ _ _
        ⟨3, by simp, rfl⟩ ⟨4, by simp, rfl⟩ ⟨5, by simp, rfl⟩
    obtain ⟨e, he, hme⟩ := hm e0
    rw [hy] at hfin ⊢
    obtain ⟨fs, fy, hsy⟩ := subDn_spec hfin
    obtain ⟨fa, fb, fc, hs⟩ := sQ_spec fs
    unfold cTT at fy hsy ⊢
    rw [hme] at fy hsy ⊢
    obtain ⟨f0, f1, hc01⟩ := addUp_spec fy
    have h1 := hX e0 he0 e he
    simp only [↓reduceIte] at h1
    have hk := cost_two' (W := Wv) (lo := fun e => fval (w.get e))
      (hi := fun e => fval (u.get e)) (e0 := e0) (e := e) hab hac hbc (hwl a ha fa) (hwl b hb fb)
      (hwl c hc fc) (fun hq' => hwu e0 (lo3 e0 he0) (c0_fin f0 hq'))
      (fun hq' => hwu e (lo1 e he) (c1_fin f1 hq'))
    rw [c0_val, c1_val] at hc01
    linarith

end Path

/-! ### The minimum over the paths -/

/-- Strict minimum of a list (`NaN` for the empty list). -/
def minSL : List Float → Float
  | [] => nanF
  | [x] => x
  | x :: y :: l => minS x (minSL (y :: l))

theorem minSL_le : ∀ (l : List Float), isFin (minSL l) = true →
    ∀ y ∈ l, isFin y = true ∧ fval (minSL l) ≤ fval y
  | [], _, y, hy => by simp at hy
  | [x], h, y, hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact ⟨h, le_rfl⟩
  | x :: z :: l, h, y, hy => by
    simp only [minSL] at h ⊢
    obtain ⟨f1, f2, l1, l2⟩ := minS_spec h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨f1, l1⟩
    · obtain ⟨f3, l3⟩ := minSL_le (z :: l) f2 y hy'
      exact ⟨f3, l2.trans l3⟩

theorem dT_eq (w u : F6) (t : ℕ) :
    dT w u t = minSL (pathsR.map fun q => pathV w u t q.1 q.2.1 q.2.2) := rfl

/-! ### The minimum over the sets of triples -/

/-- After the steps so far: without a present set (`h = false`) the predicate `S` is empty;
with one, a finite minimum `a` is at most every bound of `S`, and these are finite. -/
def Inv (h : Bool) (a : Float) (S : Float → Prop) : Prop :=
  (h = false → ∀ d, ¬ S d) ∧
    (h = true → isFin a = true → ∀ d, S d → isFin d = true ∧ fval a ≤ fval d)

theorem inv_start : Inv false zero fun _ => False :=
  ⟨fun _ _ h => h, fun h => by simp at h⟩

theorem inv_step {h bit : Bool} {a d : Float} {S : Float → Prop} (hI : Inv h a S) :
    Inv (h || bit) (step h a bit d) fun d' => S d' ∨ (bit = true ∧ d' = d) := by
  obtain ⟨hE, hI⟩ := hI
  refine ⟨fun hh d' hd' => ?_, fun hh hf d' hd' => ?_⟩
  · simp only [Bool.or_eq_false_iff] at hh
    rcases hd' with hd' | ⟨hb, -⟩
    · exact hE hh.1 d' hd'
    · rw [hh.2] at hb; exact absurd hb (by simp)
  unfold step at hf ⊢
  cases bit <;> cases h
  · simp at hh
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    rcases hd' with hd' | ⟨hb, -⟩
    · exact hI rfl hf d' hd'
    · simp at hb
  · simp only [↓reduceIte, Bool.false_eq_true] at hf ⊢
    rcases hd' with hd' | ⟨-, rfl⟩
    · exact absurd hd' (hE rfl d')
    · exact ⟨hf, le_rfl⟩
  · simp only [↓reduceIte] at hf ⊢
    obtain ⟨f1, f2, l1, l2⟩ := minS_spec hf
    rcases hd' with hd' | ⟨-, rfl⟩
    · obtain ⟨f3, l3⟩ := hI rfl f1 d' hd'
      exact ⟨f3, l1.trans l3⟩
    · exact ⟨f2, l2⟩

/-- The bit of the sets of triples `(b0, b1)` in a record. -/
def tbit (R : FRec) : Bool → Bool → Bool
  | false, false => R.t0
  | true, false => R.t1
  | false, true => R.t2
  | true, true => R.t3

theorem dAll_le (R : FRec) (w u : F6) (hany : anyT R = true) (h : isFin (dAll R w u) = true)
    (b0 b1 : Bool) (hb : tbit R b0 b1 = true) :
    isFin (dT w u (tcode b0 b1)) = true ∧ fval (dAll R w u) ≤ fval (dT w u (tcode b0 b1)) := by
  have hI := inv_step (d := dT3 w u) (bit := R.t3) (inv_step (d := dT2 w u) (bit := R.t2)
    (inv_step (d := dT1 w u) (bit := R.t1) (inv_step (d := dT0 w u) (bit := R.t0) inv_start)))
  refine hI.2 hany h _ ?_
  cases b0 <;> cases b1 <;> simp only [tbit] at hb
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hb, rfl⟩)))
  · exact Or.inl (Or.inr ⟨hb, rfl⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨hb, rfl⟩))
  · exact Or.inr ⟨hb, rfl⟩

/-! ### The degree terms -/

theorem degY_hf {w u : F6} {Wv : ℕ → ℝ} (hwl : ∀ e < 6, LF (w.get e) (Wv e))
    (hwu : ∀ e < 6, HF (u.get e) (Wv e)) {D : ℝ}
    {p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 : ℕ}
    (hD : ∀ pq ∈ [(p0, q0), (p1, q1), (p2, q2), (p3, q3), (p4, q4), (p5, q5)],
      pq.1 < 6 ∧ pq.2 < 6 ∧ D ≤ 1 / 2 * max (Wv pq.1 - Wv pq.2) 0) :
    HF (degY w u p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5) D := by
  set L := [(p0, q0), (p1, q1), (p2, q2), (p3, q3), (p4, q4), (p5, q5)]
  have hP : ∀ pq ∈ L, (fun y => ∃ pq ∈ L, y = dPair w u pq.1 pq.2) (dPair w u pq.1 pq.2) :=
    fun pq hpq => ⟨pq, hpq, rfl⟩
  obtain ⟨pq, hpq, hd⟩ := pick3_mem (fun y => ∃ pq ∈ L, y = dPair w u pq.1 pq.2) _ _ _
    (pick2_mem (fun y => ∃ pq ∈ L, y = dPair w u pq.1 pq.2) _ _ (hP (p0, q0) (by simp [L]))
      (hP (p1, q1) (by simp [L])))
    (pick2_mem (fun y => ∃ pq ∈ L, y = dPair w u pq.1 pq.2) _ _ (hP (p2, q2) (by simp [L]))
      (hP (p3, q3) (by simp [L])))
    (pick2_mem (fun y => ∃ pq ∈ L, y = dPair w u pq.1 pq.2) _ _ (hP (p4, q4) (by simp [L]))
      (hP (p5, q5) (by simp [L])))
  obtain ⟨h1, h2, h3⟩ := hD pq hpq
  unfold degY
  dsimp only
  rw [hd]
  have hdp : HF (dPair w u pq.1 pq.2) (Wv pq.1 - Wv pq.2) := hf_subUp (hwu _ h1) (hwl _ h2)
  have hh : HF half (1 / 2) := fun _ => by rw [half_val]
  refine (hf_mulUp (hf_posHi hdp) hh (le_max_right _ _) (by norm_num)).mono ?_
  linarith

theorem degSum_hf {κ c r : ℝ} (hr : 0 < r) {x : Fin 4 → Pt} {w u : F6}
    (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r)) :
    HF (WFast.degSum w u) ((∑ y, (sampleNear (dm x)).degTerm (wPair κ c (dm x)) y) / r) := by
  have hpairs : ∀ y : Fin 4, ∀ pq ∈ degPairsR y.val, pq.1 < 6 ∧ pq.2 < 6 ∧
      (sampleNear (dm x)).degTerm (wPair κ c (dm x)) y / r ≤
        1 / 2 * max (W6 κ c x pq.1 / r - W6 κ c x pq.2 / r) 0 := by
    intro y pq hpq
    have lt6 : pq.1 < 6 ∧ pq.2 < 6 := by
      fin_cases y <;>
        simp only [degPairsR, List.mem_cons, List.not_mem_nil, or_false] at hpq <;>
        rcases hpq with h | h | h | h | h | h <;> simp [h]
    refine ⟨lt6.1, lt6.2, ?_⟩
    have := degTerm_le_pair κ c x y hpq
    rw [← sub_div, show max ((W6 κ c x pq.1 - W6 κ c x pq.2) / r) 0 =
      max (W6 κ c x pq.1 - W6 κ c x pq.2) 0 / r by
        rw [← max_div_div_right hr.le, zero_div]]
    rw [div_le_iff₀ hr]
    calc _ ≤ 1 / 2 * max (W6 κ c x pq.1 - W6 κ c x pq.2) 0 := this
      _ = _ := by field_simp
  have h0 := degY_hf hwl hwu (hpairs 0)
  have h1 := degY_hf hwl hwu (hpairs 1)
  have h2 := degY_hf hwl hwu (hpairs 2)
  have h3 := degY_hf hwl hwu (hpairs 3)
  refine (hf_addUp (hf_addUp h0 h1) (hf_addUp h2 h3)).mono (le_of_eq ?_)
  rw [Fin.sum_univ_four]
  ring

theorem tbit_ofRec (R : W.FineRec Float) {f2 f3 : Fin 4} (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (h2 : candV R.F f2 = true) (h3 : candZ R.F f3 = true) :
    tbit (ofRec R) (decide (f2 = 0 ∨ f3 = 0)) (decide (f2 = 1 ∨ f3 = 1)) = true := by
  fin_cases f2 <;> fin_cases f3 <;> simp_all [tbit, ofRec, candV, candZ]

/-- The bound of the reduced term without the cheap tests (as `core_lo` of WP-N9). -/
theorem core_lf {κ c r : ℝ} (hr : 0 < r) {x : Fin 4 → Pt} (hx : Distinct6 x)
    (hmax : ∀ i j, dm x i j ≤ dm x 0 1) (w u : F6)
    (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r))
    (R : FRec) (hany : anyT R = true)
    (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) →
        tbit R (decide (f2 = 0 ∨ f3 = 0)) (decide (f2 = 1 ∨ f3 = 1)) = true) :
    LF (subDn (dAll R w u) (WFast.degSum w u)) (chi4 κ c x / r) := by
  obtain ⟨f2, f3, hf2, hf3, hle2, hle3, hsub⟩ := famPlus_sub hx hmax
  obtain ⟨q, hq, hpm⟩ := pathMin_eq κ c x
  have hb := hF f2 f3 hf2 hf3 hle2 hle3
  set b0 := decide (f2 = 0 ∨ f3 = 0)
  set b1 := decide (f2 = 1 ∨ f3 = 1)
  have hD : LF (dAll R w u) ((pathMin (wPair κ c (dm x)) univ -
      ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
        minExcess (dm x) (pot κ c (dm x)) S) / r) := by
    intro hfin
    obtain ⟨fT, lT⟩ := dAll_le R w u hany hfin b0 b1 hb
    rw [dT_eq] at fT lT
    have hq' : (q.1, q.2.1, q.2.2) ∈ pathsR := hq
    obtain ⟨fP, lP⟩ := minSL_le _ fT (pathV w u (tcode b0 b1) q.1 q.2.1 q.2.2)
      (List.mem_map_of_mem hq')
    have hP := pathV_lf (Wv := fun e => W6 κ c x e / r) hwl hwu hq' b0 b1 (X := (pathMin
      (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
        minExcess (dm x) (pot κ c (dm x)) S) / r) (by
      intro e0 he0 e1 he1
      have h := famSum_le κ c x hsub he0 he1
      have hsum3 : W6 κ c x q.1 + W6 κ c x q.2.1 + W6 κ c x q.2.2 -
          (if b0 = true then W6 κ c x e0 else 0) - (if b1 = true then W6 κ c x e1 else 0) ≤
          pathMin (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
            minExcess (dm x) (pot κ c (dm x)) S := by
        rw [hpm]; linarith
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hsum3 hr.le)
      split_ifs <;> ring) fP
    exact lT.trans (lP.trans hP)
  refine (lf_subDn hD (degSum_hf hr hwl hwu)).mono (le_of_eq ?_)
  have hchi : chi4 κ c x = pathMin (wPair κ c (dm x)) univ -
      ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ), minExcess (dm x) (pot κ c (dm x)) S -
      ∑ i, (sampleNear (dm x)).degTerm (wPair κ c (dm x)) i := rfl
  rw [hchi]
  ring

theorem lo_get_ofRec (R : W.FineRec Float) {aR : ℕ → ℝ}
    (hlo : ∀ e < 6, Elem.Lo (R.alo.get e) (aR e)) : ∀ e < 6, LF ((ofRec R).lo.get e) (aR e) := by
  intro e he
  interval_cases e
  · exact lf_ent (hlo 0 (by norm_num))
  · exact lf_ent (hlo 1 (by norm_num))
  · exact lf_ent (hlo 2 (by norm_num))
  · exact lf_ent (hlo 3 (by norm_num))
  · exact lf_ent (hlo 4 (by norm_num))
  · exact lf_ent (hlo 5 (by norm_num))

theorem hi_get_ofRec (R : W.FineRec Float) {aR : ℕ → ℝ}
    (hhi : ∀ e < 6, Elem.Hi (R.ahi.get e) (aR e)) : ∀ e < 6, HF ((ofRec R).hi.get e) (aR e) := by
  intro e he
  interval_cases e
  · exact hf_ent (hhi 0 (by norm_num))
  · exact hf_ent (hhi 1 (by norm_num))
  · exact hf_ent (hhi 2 (by norm_num))
  · exact hf_ent (hhi 3 (by norm_num))
  · exact hf_ent (hhi 4 (by norm_num))
  · exact hf_ent (hhi 5 (by norm_num))

/-- **Lemma 8.43 for the fast kernel**: `fineLF` bounds `χ₄ / r` from below under the hypotheses
of `fineL_sound` (WP-N9), with the levels as flag-free bounds. -/
theorem fineLF_sound {κ c r ς : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (hr : 0 < r)
    {x : Fin 4 → Pt} (hx : Distinct6 x) (hmax : ∀ i j, dm x i j ≤ dm x 0 1)
    {aR : ℕ → ℝ} (hW : ∀ e < 6, W6 κ c x e / r = max (aR e - ς) 0)
    (R : W.FineRec Float) (hlo : ∀ e < 6, Elem.Lo (R.alo.get e) (aR e))
    (hhi : ∀ e < 6, Elem.Hi (R.ahi.get e) (aR e)) {sp sm : Float} (hsp : HF sp ς)
    (hsm : LF sm ς)
    (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) → candV R.F f2 = true ∧ candZ R.F f3 = true) :
    LF (fineLF (ofRec R) sp sm) (chi4 κ c x / r) := by
  have hz : LF zero (chi4 κ c x / r) := lf_zero (div_nonneg (chi4_nonneg hκ hκ1 hc x) hr.le)
  have hl := lo_get_ofRec R hlo
  have hh := hi_get_ofRec R hhi
  have hwl : ∀ e < 6, LF (F6.get ⟨posLo (subDn (ofRec R).lo.a0 sp),
      posLo (subDn (ofRec R).lo.a1 sp), posLo (subDn (ofRec R).lo.a2 sp),
      posLo (subDn (ofRec R).lo.a3 sp), posLo (subDn (ofRec R).lo.a4 sp),
      posLo (subDn (ofRec R).lo.a5 sp)⟩ e) (W6 κ c x e / r) := by
    intro e he
    rw [hW e he]
    interval_cases e
    · exact lf_posLo (lf_subDn (hl 0 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 1 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 2 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 3 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 4 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 5 (by norm_num)) hsp)
  have hwu : ∀ e < 6, HF (F6.get ⟨posHi (subUp (ofRec R).hi.a0 sm),
      posHi (subUp (ofRec R).hi.a1 sm), posHi (subUp (ofRec R).hi.a2 sm),
      posHi (subUp (ofRec R).hi.a3 sm), posHi (subUp (ofRec R).hi.a4 sm),
      posHi (subUp (ofRec R).hi.a5 sm)⟩ e) (W6 κ c x e / r) := by
    intro e he
    rw [hW e he]
    interval_cases e
    · exact hf_posHi (hf_subUp (hh 0 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 1 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 2 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 3 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 4 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 5 (by norm_num)) hsm)
  unfold fineLF
  dsimp only
  split_ifs with h1 h2 h3
  · exact hz
  · exact hz
  · have := core_lf hr hx hmax _ _ hwl hwu (ofRec R) h3 fun f2 f3 hf2 hf3 hl2 hl3 => by
      obtain ⟨c2, c3⟩ := hF f2 f3 hf2 hf3 hl2 hl3
      exact tbit_ofRec R hf2 hf3 c2 c3
    exact (lf_posLo this).mono (le_of_eq (max_eq_left
      (div_nonneg (chi4_nonneg hκ hκ1 hc x) hr.le)))
  · exact hz

end TSPConstant.WP_N9b
