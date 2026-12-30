/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainRule

/-!
# G12 (iv): first-order soundness of the jet operations (`TSPCheckL2/Gap2/MainJet.lean`)

`JSem1 J F a b`: the value row of `J` encloses `F` on the closed box `[a, b]` and the gradient
rows enclose slopes of `F` along the coordinates (`JSlopes`). The operations of the checker keep
this semantics:

* `jConst`, `jAdd`, `jSub`, `jScale`, `jMul`, `jRecip` (`jRecip` for `F > 0` on the box: the slope
  of `1/F` is `-θ/(F(q) F(q'))`, and `F(q) F(q') = z²` with `z = √(F(q) F(q'))` in the value row);
* `jCompose` (chain rule, first order): if `Φ` has slopes `θₖ ∈ gₖ` between any two points of the
  box of the input value rows, then `Φ ∘ (F₁, …, Fₙ)` has slopes `Σₖ θₖ φₖ`, `φₖ` the slopes of
  `Fₖ`; the rows `gSum` enclose this sum (a certified zero input row contributes `0`);
* `jTighten`: the mean-value form `F(q) ∈ F(m) + Σᵢ [-|θᵢ| hwᵢ, |θᵢ| hwᵢ]` about a point `m` of
  the box with `|qᵢ - mᵢ| ≤ hwᵢ`;
* `capLo0`, `raise0`, `cap01`: the value row cut to `[0, ∞)` or `[0, 1]` for functions with
  values there.

Rows with `ok = false` enclose every number, so a jet whose gradient rows are all invalid has
slopes for every function (`JSlopes.of_bad`); order-0 jets are of this kind.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (T3 Jet bad3 zero3 jConst jZero jZip jAdd jSub jScale jMul jRecip
  gSum jCompose amax mvStep mvRad jTighten capLo0 cap01 raise0 divZ isZeroI twoI)
open TSPCheckL2.Gap2 (badIv unitIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Rows of a `T3` -/

omit [DirArith α] [DirArithModel α] in
theorem T3.get_ofFn {β : Type} (f : Fin 3 → β) (i : Fin 3) : (T3.ofFn f).get i = f i := by
  fin_cases i <;> rfl

omit [DirArithModel α] in
theorem bad3_get (i : Fin 3) : (bad3 : T3 (Ival α)).get i = badIv := by
  fin_cases i <;> rfl

omit [DirArithModel α] in
theorem zero3_get (i : Fin 3) : (zero3 : T3 (Ival α)).get i = Ival.zero := by
  fin_cases i <;> rfl

omit [DirArith α] [DirArithModel α] in
theorem jZip_g (f : Ival α → Ival α → Ival α) (a b : Jet α) (i : Fin 3) :
    (jZip f a b).g.get i = f (a.g.get i) (b.g.get i) := by
  fin_cases i <;> rfl

omit [DirArithModel α] in
theorem jScale_g (c : Ival α) (a : Jet α) (i : Fin 3) :
    (jScale c a).g.get i = c.mul (a.g.get i) := by
  fin_cases i <;> rfl

/-! ## Semantics -/

/-- The value row encloses `F` on the closed box. -/
def JVal (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∀ q ∈ cbox a b, Encl J.v (F q)

/-- First-order semantics: values and slopes. -/
def JSem1 (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  JVal J F a b ∧ JSlopes J F a b

/-- A jet whose gradient rows are all invalid has slopes for every function. -/
theorem JSlopes.of_bad {J : Jet α} (F : P3 → ℝ) (a b : Fin 3 → ℝ)
    (h : ∀ i, (J.g.get i).ok = false) : JSlopes J F a b := by
  intro q _ i v _
  by_cases hv : v = crd q i
  · refine ⟨0, Encl.of_not_ok (h i), ?_⟩
    rw [hv, upd_crd_self]; ring
  · refine ⟨(F (upd q i v) - F q) / (v - crd q i), Encl.of_not_ok (h i), ?_⟩
    have : v - crd q i ≠ 0 := sub_ne_zero.2 hv
    field_simp

theorem JSlopes.of_bad3 {J : Jet α} (F : P3 → ℝ) (a b : Fin 3 → ℝ) (h : J.g = bad3) :
    JSlopes J F a b :=
  JSlopes.of_bad F a b fun i => by rw [h, bad3_get]; rfl

/-! ## Constants, sums, scalar multiples -/

theorem jConst_sem {I : Ival α} {c : ℝ} (hI : Encl I c) (a b : Fin 3 → ℝ) :
    JSem1 (jConst I) (fun _ => c) a b := by
  refine ⟨fun _ _ => hI, fun q _ i v _ => ⟨0, ?_, by ring⟩⟩
  show Encl ((zero3 : T3 (Ival α)).get i) 0
  rw [zero3_get]; exact Encl.zero

theorem jAdd_sem {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem1 A f a b)
    (hB : JSem1 B g a b) : JSem1 (jAdd A B) (fun q => f q + g q) a b := by
  refine ⟨fun q hq => (hA.1 q hq).add (hB.1 q hq), fun q hq i v hv => ?_⟩
  obtain ⟨θ, hθ, he⟩ := hA.2 q hq i v hv
  obtain ⟨φ, hφ, he'⟩ := hB.2 q hq i v hv
  refine ⟨θ + φ, ?_, by rw [add_mul, ← he, ← he']; ring⟩
  show Encl ((jZip Ival.add A B).g.get i) (θ + φ)
  rw [jZip_g]; exact hθ.add hφ

theorem jSub_sem {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem1 A f a b)
    (hB : JSem1 B g a b) : JSem1 (jSub A B) (fun q => f q - g q) a b := by
  refine ⟨fun q hq => (hA.1 q hq).sub (hB.1 q hq), fun q hq i v hv => ?_⟩
  obtain ⟨θ, hθ, he⟩ := hA.2 q hq i v hv
  obtain ⟨φ, hφ, he'⟩ := hB.2 q hq i v hv
  refine ⟨θ - φ, ?_, by rw [sub_mul, ← he, ← he']; ring⟩
  show Encl ((jZip Ival.sub A B).g.get i) (θ - φ)
  rw [jZip_g]; exact hθ.sub hφ

theorem jScale_sem {c : Ival α} {κ : ℝ} (hc : Encl c κ) {A : Jet α} {f : P3 → ℝ}
    {a b : Fin 3 → ℝ} (hA : JSem1 A f a b) : JSem1 (jScale c A) (fun q => κ * f q) a b := by
  refine ⟨fun q hq => hc.mul (hA.1 q hq), fun q hq i v hv => ?_⟩
  obtain ⟨θ, hθ, he⟩ := hA.2 q hq i v hv
  refine ⟨κ * θ, ?_, by rw [mul_assoc, ← he]; ring⟩
  rw [jScale_g]; exact hc.mul hθ

/-! ## Products and reciprocals -/

omit [DirArithModel α] in
theorem jMul_v (o : Nat) (A B : Jet α) : (jMul o A B).v = A.v.mul B.v := by
  unfold jMul; split_ifs <;> rfl

omit [DirArithModel α] in
theorem jMul_g (o : Nat) (A B : Jet α) (ho : ¬ o < 1) (i : Fin 3) :
    (jMul o A B).g.get i = ((A.g.get i).mul B.v).add (A.v.mul (B.g.get i)) := by
  unfold jMul; split_ifs <;> exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jMul_g0 (o : Nat) (A B : Jet α) (ho : o < 1) : (jMul o A B).g = bad3 := by
  unfold jMul; simp [ho]

theorem jMul_sem (o : Nat) {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem1 A f a b)
    (hB : JSem1 B g a b) : JSem1 (jMul o A B) (fun q => f q * g q) a b := by
  refine ⟨fun q hq => by rw [jMul_v]; exact (hA.1 q hq).mul (hB.1 q hq), ?_⟩
  by_cases ho : o < 1
  · exact JSlopes.of_bad3 _ a b (jMul_g0 o A B ho)
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hA.2 q hq i v hv
  obtain ⟨φ, hφ, he'⟩ := hB.2 q hq i v hv
  refine ⟨θ * g (upd q i v) + f q * φ, ?_, ?_⟩
  · rw [jMul_g o A B ho]
    exact (hθ.mul (hB.1 _ hv)).add ((hA.1 q hq).mul hφ)
  · have e1 : f (upd q i v) = f q + θ * (v - crd q i) := by linarith
    have e2 : g (upd q i v) = g q + φ * (v - crd q i) := by linarith
    show f (upd q i v) * g (upd q i v) - f q * g q = _
    rw [e1, e2]; ring

/-- `isZeroI` certifies the value `0`. -/
theorem isZeroI_eq {I : Ival α} {x : ℝ} (hI : Encl I x) (h : isZeroI I = true) : x = 0 := by
  unfold isZeroI at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hok, h1⟩, h2⟩ := h
  obtain ⟨fl, -, l, u⟩ := hI hok
  obtain ⟨-, n1⟩ := isNonpos_sound h1
  obtain ⟨-, n2⟩ := isNonpos_sound h2
  rw [(val_neg _ fl).2] at n1
  linarith

/-- `divZ` encloses the quotient. -/
theorem divZ_encl {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (divZ I J) (x / y) := by
  unfold divZ
  split_ifs with hz
  · rw [isZeroI_eq hI hz, zero_div]; exact Encl.zero
  · apply Encl.div _ hJ
    apply Encl.mkChk
    intro hok fl fh
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hIok, ft⟩ := hok
    obtain ⟨fl0, fh0, l0, u0⟩ := hI hIok
    obtain ⟨fnt, vnt⟩ := val_neg (ofDyadicUp 1 1000 : α) ft
    constructor
    · split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨c1, c2⟩ := hc
        have k1 := le_sound _ _ fl0 ft c2
        have k0 : 0 ≤ val (ofDyadicUp 1 1000 : α) := (val_ofDyadicUp_one_pos 1000 ft).le
        rw [vnt]
        have k2 := le_sound _ _ fnt fl0 c1
        rw [vnt] at k2
        linarith
      · exact l0
    · split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨c1, c2⟩ := hc
        exact u0.trans (le_sound _ _ fh0 ft c2)
      · exact u0

omit [DirArithModel α] in
theorem jRecip_v (o : Nat) (A : Jet α) : (jRecip o A).v = Ival.one.div A.v := by
  unfold jRecip; split_ifs <;> rfl

omit [DirArithModel α] in
theorem jRecip_g (o : Nat) (A : Jet α) (ho : ¬ o < 1) (i : Fin 3) :
    (jRecip o A).g.get i = (divZ (A.g.get i) A.v.sqr).neg := by
  unfold jRecip; split_ifs <;> exact T3.get_ofFn _ i

omit [DirArithModel α] in
theorem jRecip_g0 (o : Nat) (A : Jet α) (ho : o < 1) : (jRecip o A).g = bad3 := by
  unfold jRecip; simp [ho]

/-- Two numbers of an interval with a nonnegative lower end: their product is the square of a
number of the interval. -/
theorem encl_geomean {I : Ival α} {x y : ℝ} (hx : Encl I x) (hy : Encl I y) (x0 : 0 < x)
    (y0 : 0 < y) : Encl I (Real.sqrt (x * y)) := by
  intro hok
  obtain ⟨fl, fh, lx, ux⟩ := hx hok
  obtain ⟨-, -, ly, uy⟩ := hy hok
  refine ⟨fl, fh, ?_, ?_⟩
  · rcases le_total x y with h | h
    · calc val I.lo ≤ x := lx
        _ = Real.sqrt (x * x) := (Real.sqrt_mul_self x0.le).symm
        _ ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h x0.le)
    · calc val I.lo ≤ y := ly
        _ = Real.sqrt (y * y) := (Real.sqrt_mul_self y0.le).symm
        _ ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h y0.le)
  · rcases le_total x y with h | h
    · calc Real.sqrt (x * y) ≤ Real.sqrt (y * y) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h y0.le)
        _ = y := Real.sqrt_mul_self y0.le
        _ ≤ val I.hi := uy
    · calc Real.sqrt (x * y) ≤ Real.sqrt (x * x) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h x0.le)
        _ = x := Real.sqrt_mul_self x0.le
        _ ≤ val I.hi := ux

theorem jRecip_sem (o : Nat) {A : Jet α} {f : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem1 A f a b)
    (hpos : ∀ q ∈ cbox a b, 0 < f q) : JSem1 (jRecip o A) (fun q => 1 / f q) a b := by
  refine ⟨fun q hq => by rw [jRecip_v]; exact Encl.one.div (hA.1 q hq), ?_⟩
  by_cases ho : o < 1
  · exact JSlopes.of_bad3 _ a b (jRecip_g0 o A ho)
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hA.2 q hq i v hv
  have p1 := hpos q hq
  have p2 := hpos _ hv
  refine ⟨-(θ / (f q * f (upd q i v))), ?_, ?_⟩
  · rw [jRecip_g o A ho]
    refine Encl.neg ?_
    have hz := encl_geomean (hA.1 q hq) (hA.1 _ hv) p1 p2
    have hs := hz.sqr
    rw [Real.sq_sqrt (mul_pos p1 p2).le] at hs
    exact divZ_encl hθ hs
  · show 1 / f (upd q i v) - 1 / f q = _
    rw [div_sub_div _ _ p2.ne' p1.ne']
    field_simp
    linarith

/-! ## The chain rule -/

theorem gSum_foldl {n : Nat} (X : Fin n → Jet α) (g : Fin n → Ival α) (i : Fin 3)
    {θ φ : Fin n → ℝ} (hθ : ∀ k, Encl (g k) (θ k)) (hφ : ∀ k, Encl ((X k).g.get i) (φ k))
    (l : List (Fin n)) {acc : Ival α} {s : ℝ} (hacc : Encl acc s) :
    Encl (l.foldl (fun acc k =>
      let a := (X k).g.get i
      if isZeroI a then acc else acc.add ((g k).mul a)) acc)
      (s + (l.map fun k => θ k * φ k).sum) := by
  induction l generalizing acc s with
  | nil => simpa using hacc
  | cons k l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with hz
    · have := isZeroI_eq (hφ k) hz
      rw [this, mul_zero, zero_add]
      exact ih hacc
    · have := ih (hacc.add ((hθ k).mul (hφ k)))
      rwa [add_assoc] at this

theorem gSum_encl {n : Nat} (X : Fin n → Jet α) (g : Fin n → Ival α) (i : Fin 3)
    {θ φ : Fin n → ℝ} (hθ : ∀ k, Encl (g k) (θ k)) (hφ : ∀ k, Encl ((X k).g.get i) (φ k)) :
    Encl (gSum n X g i) (∑ k, θ k * φ k) := by
  have h := gSum_foldl X g i hθ hφ (List.finRange n) (Encl.zero (α := α))
  rw [zero_add, ← Fin.sum_univ_def] at h
  exact h

omit [DirArithModel α] in
theorem jCompose_v (o n : Nat) (X : Fin n → Jet α) (val : Ival α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) : (jCompose o n X val g H).v = val := by
  unfold jCompose; split_ifs <;> rfl

/-- Slopes of an outer function `Φ` on the box of the input value rows. -/
def BoxSlopes {n : Nat} (V : Fin n → Ival α) (g : Fin n → Ival α) (Φ : (Fin n → ℝ) → ℝ) :
    Prop :=
  ∀ y y' : Fin n → ℝ, (∀ k, Encl (V k) (y k)) → (∀ k, Encl (V k) (y' k)) →
    ∃ θ : Fin n → ℝ, (∀ k, Encl (g k) (θ k)) ∧ Φ y' - Φ y = ∑ k, θ k * (y' k - y k)

/-- **Chain rule, first order** (`j_compose`). -/
theorem jCompose_sem (o n : Nat) {X : Fin n → Jet α} {Fs : Fin n → P3 → ℝ} {a b : Fin 3 → ℝ}
    (hX : ∀ k, JSem1 (X k) (Fs k) a b) {val : Ival α} {g : Fin n → Ival α}
    {H : Fin n → Fin n → Ival α} {Φ : (Fin n → ℝ) → ℝ}
    (hval : ∀ q ∈ cbox a b, Encl val (Φ fun k => Fs k q))
    (hΦ : BoxSlopes (fun k => (X k).v) g Φ) :
    JSem1 (jCompose o n X val g H) (fun q => Φ fun k => Fs k q) a b := by
  refine ⟨fun q hq => by rw [jCompose_v]; exact hval q hq, ?_⟩
  by_cases ho : o < 1
  · exact JSlopes.of_bad3 _ a b (by unfold jCompose; simp [ho])
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hΦ (fun k => Fs k q) (fun k => Fs k (upd q i v))
    (fun k => (hX k).1 q hq) (fun k => (hX k).1 _ hv)
  have hφ : ∀ k, ∃ φ, Encl ((X k).g.get i) φ ∧
      Fs k (upd q i v) - Fs k q = φ * (v - crd q i) := fun k => (hX k).2 q hq i v hv
  choose φ hφe hφd using hφ
  refine ⟨∑ k, θ k * φ k, ?_, ?_⟩
  · have hg : (jCompose o n X val g H).g.get i = gSum n X g i := by
      unfold jCompose; split_ifs <;> exact T3.get_ofFn _ i
    rw [hg]; exact gSum_encl X g i hθ hφe
  · show (Φ fun k => Fs k (upd q i v)) - (Φ fun k => Fs k q) = _
    rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hφd k]; ring

/-! ## Mean-value tightening and caps -/

theorem amax_spec {I : Ival α} (h : (amax I).2 = true) (fl : isFin I.lo = true)
    (fh : isFin I.hi = true) {x : ℝ} (hl : val I.lo ≤ x) (hu : x ≤ val I.hi) :
    isFin (amax I).1 = true ∧ |x| ≤ val (amax I).1 := by
  obtain ⟨fn, vn⟩ := val_neg I.lo fl
  unfold amax at h ⊢
  split_ifs at h ⊢ with h1 h2
  · have k := le_sound _ _ fn fh h1
    rw [vn] at k
    exact ⟨fh, abs_le.2 ⟨by linarith, hu⟩⟩
  · have k := le_sound _ _ fh fn h2
    rw [vn] at k ⊢
    exact ⟨fn, abs_le.2 ⟨by linarith, by linarith⟩⟩

omit [DirArithModel α] in
theorem mvStep_flag {acc : α × Bool} {gi : Ival α} {h : α} (H : (mvStep acc gi h).2 = true) :
    acc.2 = true ∧ gi.ok = true ∧ isFin gi.lo = true ∧ isFin gi.hi = true ∧
      (amax gi).2 = true := by
  unfold mvStep at H
  dsimp only at H
  split_ifs at H <;> simp only [Bool.and_eq_true] at H <;> tauto

theorem mvStep_spec {acc : α × Bool} {gi : Ival α} {h : α} {s θ d : ℝ}
    (hacc : isFin acc.1 = true) (hs : s ≤ val acc.1) (hθl : val gi.lo ≤ θ) (hθu : θ ≤ val gi.hi)
    (hd : isFin h = true → |d| ≤ val h) (H : (mvStep acc gi h).2 = true) :
    isFin (mvStep acc gi h).1 = true ∧ s + |θ * d| ≤ val (mvStep acc gi h).1 := by
  obtain ⟨-, -, fl, fh, ha⟩ := mvStep_flag H
  obtain ⟨fa, va⟩ := amax_spec ha fl fh hθl hθu
  unfold mvStep at H ⊢
  dsimp only at H ⊢
  split_ifs at H ⊢ with hz
  · dsimp only
    refine ⟨hacc, ?_⟩
    obtain ⟨-, fz, k⟩ := leFin_sound hz
    have := val_zeroDn_le fz
    have : θ = 0 := abs_nonpos_iff.1 (by linarith)
    rw [this, zero_mul, abs_zero, add_zero]; exact hs
  · dsimp only
    simp only [Bool.and_eq_true] at H
    obtain ⟨⟨⟨⟨-, fhh⟩, -⟩, fm⟩, facc⟩ := H
    refine ⟨facc, ?_⟩
    have k1 := le_mulUp_of_le fa fhh fm (abs_nonneg θ) (abs_nonneg d) va (hd fhh)
    rw [← abs_mul] at k1
    exact le_addUp_of_le hacc fm facc hs k1

omit [DirArithModel α] in
theorem mvRad_ok {o : Jet α} {hw : T3 α} (H : (mvRad o hw).2 = true) :
    ∀ i, (o.g.get i).ok = true := by
  unfold mvRad at H
  dsimp only at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨h2, ok2, -⟩ := mvStep_flag H.1
  obtain ⟨h1, ok1, -⟩ := mvStep_flag h2
  obtain ⟨-, ok0, -⟩ := mvStep_flag h1
  intro i; fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2

theorem mvRad_spec {o : Jet α} {hw : T3 α} (H : (mvRad o hw).2 = true) {θ d : Fin 3 → ℝ}
    (hθ : ∀ i, val (o.g.get i).lo ≤ θ i ∧ θ i ≤ val (o.g.get i).hi)
    (hd : ∀ i, isFin (hw.get i) = true → |d i| ≤ val (hw.get i)) :
    isFin (mvRad o hw).1 = true ∧ ∑ i, |θ i * d i| ≤ val (mvRad o hw).1 := by
  unfold mvRad at H ⊢
  dsimp only at H ⊢
  simp only [Bool.and_eq_true] at H
  obtain ⟨h3, hz⟩ := H
  obtain ⟨fz, vz⟩ := isNonneg_sound hz
  obtain ⟨h2, -⟩ := mvStep_flag h3
  obtain ⟨h1, -⟩ := mvStep_flag h2
  obtain ⟨f1, v1⟩ := mvStep_spec (s := 0) fz vz (hθ 0).1 (hθ 0).2 (hd 0) h1
  obtain ⟨f2, v2⟩ := mvStep_spec f1 v1 (hθ 1).1 (hθ 1).2 (hd 1) h2
  obtain ⟨f3, v3⟩ := mvStep_spec f2 v2 (hθ 2).1 (hθ 2).2 (hd 2) h3
  refine ⟨f3, ?_⟩
  rw [Fin.sum_univ_three]
  refine le_of_eq_of_le ?_ v3
  ring

omit [DirArithModel α] in
theorem jTighten_g (o : Jet α) (c : Ival α) (hw : T3 α) : (jTighten o c hw).g = o.g := by
  unfold jTighten; dsimp only; split_ifs <;> rfl

/-- **`j_tighten`**: the mean-value form about a point `m` of the box. -/
theorem jTighten_sem {o : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (ho : JSem1 o F a b)
    {c : Ival α} {hw : T3 α} {m : P3} (hm : m ∈ cbox a b) (hc : Encl c (F m))
    (hd : ∀ q ∈ cbox a b, ∀ i, isFin (hw.get i) = true → |crd q i - crd m i| ≤ val (hw.get i)) :
    JSem1 (jTighten o c hw) F a b := by
  refine ⟨?_, fun q hq i v hv => by rw [jTighten_g]; exact ho.2 q hq i v hv⟩
  intro q hq
  unfold jTighten
  dsimp only
  split_ifs with h1 h2 h3
  · exact ho.1 q hq
  · exact ho.1 q hq
  all_goals
    have h1 : c.ok = true := by simpa using h1
    have h2 : (mvRad o hw).2 = true := by simpa using h2
    have gok := mvRad_ok h2
    obtain ⟨θ, hθ, he⟩ := slope_path (ho.2.slopes gok) hq hm
    obtain ⟨-, hr⟩ := mvRad_spec h2 (θ := θ) (d := fun i => crd q i - crd m i)
      (fun i => hθ i) (fun i => hd q hq i)
    obtain ⟨fl, fh, l, u⟩ := hc h1
    have habs : |F q - F m| ≤ ∑ i, |θ i * (crd q i - crd m i)| := by
      rw [he]; exact Finset.abs_sum_le_sum_abs _ _
    have hmv : Encl (Ival.mkChk (subDn c.lo (mvRad o hw).1) (addUp c.hi (mvRad o hw).1) true)
        (F q) := by
      apply Encl.mkChk
      intro _ f1 f2
      have fr := (mvRad_spec h2 (θ := θ) (d := fun i => crd q i - crd m i)
        (fun i => hθ i) (fun i => hd q hq i)).1
      have k1 := subDn_le c.lo _ fl fr f1
      have k2 := le_addUp c.hi _ fh fr f2
      have := abs_le.1 (habs.trans hr)
      constructor <;> linarith
    first
    | exact (ho.1 q hq).meet hmv
    | exact hmv

omit [DirArithModel α] in
theorem capLo0_g (o : Jet α) : (capLo0 o).g = o.g := by
  unfold capLo0; split_ifs <;> rfl

omit [DirArithModel α] in
theorem cap01_g (o : Jet α) : (cap01 o).g = o.g := rfl

/-- `raise0` keeps an enclosure of a nonnegative number. -/
theorem raise0_encl {I : Ival α} {x : ℝ} (hI : Encl I x) (hx : 0 ≤ x) : Encl (raise0 I) x := by
  unfold raise0
  split_ifs with hok
  · apply Encl.mkChk
    intro hm _ _
    obtain ⟨-, fz, -, e⟩ := maxChk_spec hm
    obtain ⟨-, -, l, u⟩ := hI hok
    have := val_zeroDn_le fz
    rw [e]
    exact ⟨max_le l (by linarith), u⟩
  · exact hI

/-- `_cap(o, 0, ∞)` for a nonnegative function. -/
theorem capLo0_sem {o : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (ho : JSem1 o F a b)
    (h0 : ∀ q ∈ cbox a b, 0 ≤ F q) : JSem1 (capLo0 o) F a b := by
  refine ⟨fun q hq => ?_, fun q hq i v hv => by rw [capLo0_g]; exact ho.2 q hq i v hv⟩
  have e : (capLo0 o).v = raise0 o.v := by unfold capLo0 raise0; split_ifs <;> rfl
  rw [e]
  exact raise0_encl (ho.1 q hq) (h0 q hq)

/-- `unitIv` encloses `[0, 1]`. -/
theorem unitIv_encl {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Encl (unitIv : Ival α) x := by
  apply Encl.mkChk
  intro _ f0 f1
  exact ⟨(val_zeroDn_le f0).trans h0, h1.trans (one_le_val_oneUp f1)⟩

/-- `_cap(o, 0, 1)` for a function with values in `[0, 1]`. -/
theorem cap01_sem {o : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (ho : JSem1 o F a b)
    (h01 : ∀ q ∈ cbox a b, 0 ≤ F q ∧ F q ≤ 1) : JSem1 (cap01 o) F a b := by
  refine ⟨fun q hq => ?_, ho.2⟩
  have hu := unitIv_encl (α := α) (h01 q hq).1 (h01 q hq).2
  show Encl (if o.v.ok = true then o.v.meet unitIv else unitIv) (F q)
  split_ifs
  · exact (ho.1 q hq).meet hu
  · exact hu

end MainCell

end

end Gap2

end TSPConstantL2
