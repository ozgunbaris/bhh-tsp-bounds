/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainTrig
import TSPConstantL2.Gap2Cert.PoisTabSound
import TSPConstantL2.Gap2Cert.AreaSound
import TSPCheckL2.Gap2.MainGeom

/-!
# G12 (iv): second-order jets and the base jets (`TSPCheckL2/Gap2/MainGeom.lean`)

`JSem2 J F a b`: the value row encloses `F` on the closed box, `F` is continuous there, and along
every line parallel to coordinate `i` through a point of the box `F` is twice differentiable at
the interior points with first and second derivatives in the rows `J.g.get i`, `J.h.get i`
(`JDer2`). It gives the first-order semantics by the mean value theorem (`JSem2.sem1`, boxes of
positive width) and the Peano hypothesis of `l12Bounds` (`JSem2.line2`).

Proved here: `JSem2` for `jConst`, `jAdd`, `jSub`, `jScale`, `jMul` (order 2), the value cut
`raise0`, affine functions (`affine_sem2`) and functions of one coordinate (`single_sem2`); then
the base jets `r₃, s, φ, r₂, w₂, w₃, cos φ, sin φ, p₂, e^{-π r₃²}, ρ` of `baseJets` on the box of
a checker box (`BoxOK`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (T3 Jet zero3 jConst jAdd jSub jScale jMul jZip raise0 twoI piI
  ivOf Box coordJet fourPi2 expJet baseJets w2Range w3Range w2Pt w3Pt sc2 cosIvP sinIvP centre
  centreBox)
open TSPCheckL2.Gap2 (LevelC expNegIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Second-order semantics -/

/-- Derivatives along lines: for every coordinate with a certified first or second derivative row,
first and second derivatives along the lines in that direction, enclosed by the rows. -/
def JDer2 (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, ((J.g.get i).ok = true ∨ (J.h.get i).ok = true) →
    ∀ q ∈ cbox a b, ∃ D1 D2 : ℝ → ℝ, ∀ t ∈ Ioo (a i) (b i),
    HasDerivAt (fun x => F (upd q i x)) (D1 t) t ∧ HasDerivAt D1 (D2 t) t ∧
      Encl (J.g.get i) (D1 t) ∧ Encl (J.h.get i) (D2 t)

/-- Second-order semantics of a jet on the closed box. -/
def JSem2 (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  JVal J F a b ∧ ContinuousOn F (cbox a b) ∧ JDer2 J F a b

theorem continuous_upd (q : P3) (i : Fin 3) : Continuous fun x => upd q i x := by
  fin_cases i
  · change Continuous fun x : ℝ => ((x, q.2.1, q.2.2) : P3); fun_prop
  · change Continuous fun x : ℝ => ((q.1, x, q.2.2) : P3); fun_prop
  · change Continuous fun x : ℝ => ((q.1, q.2.1, x) : P3); fun_prop

/-- Slopes from derivatives along lines (mean value theorem). -/
theorem slopes_of_deriv {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i)
    (hc : ContinuousOn F (cbox a b))
    (hd : ∀ i, (J.g.get i).ok = true → ∀ q ∈ cbox a b, ∀ t ∈ Ioo (a i) (b i),
      ∃ D, HasDerivAt (fun x => F (upd q i x)) D t ∧ Encl (J.g.get i) D) :
    JSlopes J F a b := by
  intro q hq i v hv
  by_cases hok : (J.g.get i).ok = true
  swap
  · have hn : (J.g.get i).ok = false := by simpa using hok
    by_cases hv' : v = crd q i
    · exact ⟨0, Encl.of_not_ok hn, by rw [hv', upd_crd_self]; ring⟩
    · refine ⟨(F (upd q i v) - F q) / (v - crd q i), Encl.of_not_ok hn, ?_⟩
      field_simp [sub_ne_zero.2 hv']
  have hqi := (mem_cbox_iff.1 hq) i
  have hvi : v ∈ Icc (a i) (b i) := by
    have := (mem_cbox_iff.1 hv) i; rwa [crd_upd_self] at this
  have hf : ContinuousOn (fun x => F (upd q i x)) (Icc (a i) (b i)) :=
    hc.comp (continuous_upd q i).continuousOn (fun x hx => upd_mem_cbox hq hx)
  choose! D hD hE using hd i hok q hq
  rcases lt_trichotomy (crd q i) v with h | h | h
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope (fun x => F (upd q i x)) D h
      (hf.mono (Icc_subset_Icc hqi.1 hvi.2))
      (fun x hx => hD x ⟨hqi.1.trans_lt hx.1, hx.2.trans_le hvi.2⟩)
    refine ⟨D c, hE c ⟨hqi.1.trans_lt hc'.1, hc'.2.trans_le hvi.2⟩, ?_⟩
    simp only [upd_crd_self] at he
    rw [he]; field_simp [sub_ne_zero.2 h.ne']
  · have hm : (a i + b i) / 2 ∈ Ioo (a i) (b i) := ⟨by linarith [hab i], by linarith [hab i]⟩
    refine ⟨D ((a i + b i) / 2), hE _ hm, ?_⟩
    rw [← h, upd_crd_self]; ring
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope (fun x => F (upd q i x)) D h
      (hf.mono (Icc_subset_Icc hvi.1 hqi.2))
      (fun x hx => hD x ⟨hvi.1.trans_lt hx.1, hx.2.trans_le hqi.2⟩)
    refine ⟨D c, hE c ⟨hvi.1.trans_lt hc'.1, hc'.2.trans_le hqi.2⟩, ?_⟩
    simp only [upd_crd_self] at he
    rw [he]; field_simp [sub_ne_zero.2 h.ne']; ring

theorem JSem2.sem1 {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem2 J F a b)
    (hab : ∀ i, a i < b i) : JSem1 J F a b :=
  ⟨h.1, slopes_of_deriv hab h.2.1 fun i hok q hq t ht => by
    obtain ⟨D1, D2, hD⟩ := h.2.2 i (Or.inl hok) q hq
    exact ⟨D1 t, (hD t ht).1, (hD t ht).2.2.1⟩⟩

theorem JSem2.line2 {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem2 J F a b) :
    JLine2 J F a b := by
  intro i hok q hq
  obtain ⟨D1, D2, hD⟩ := h.2.2 i (Or.inr hok) q hq
  refine ⟨D1, D2, fun t ht => ⟨(hD t ht).1, (hD t ht).2.1, ?_⟩⟩
  obtain ⟨-, -, l, u⟩ := (hD t ht).2.2.2 hok
  exact ⟨l, u⟩

/-- A sub-box. -/
def SubBox (a b a' b' : Fin 3 → ℝ) : Prop := ∀ i, a i ≤ a' i ∧ b' i ≤ b i

theorem cbox_mono {a b a' b' : Fin 3 → ℝ} (h : SubBox a b a' b') : cbox a' b' ⊆ cbox a b := by
  intro q hq
  rw [mem_cbox_iff] at hq ⊢
  exact fun i => ⟨(h i).1.trans (hq i).1, (hq i).2.trans (h i).2⟩

theorem JSem2.mono {J : Jet α} {F : P3 → ℝ} {a b a' b' : Fin 3 → ℝ} (h : JSem2 J F a b)
    (hs : SubBox a b a' b') : JSem2 J F a' b' := by
  refine ⟨fun q hq => h.1 q (cbox_mono hs hq), h.2.1.mono (cbox_mono hs), fun i hi q hq => ?_⟩
  obtain ⟨D1, D2, hD⟩ := h.2.2 i hi q (cbox_mono hs hq)
  exact ⟨D1, D2, fun t ht => hD t ⟨(hs i).1.trans_lt ht.1, ht.2.trans_le (hs i).2⟩⟩

/-- Pointwise equal functions. -/
theorem JSem2.congr {J : Jet α} {F G : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem2 J F a b)
    (e : ∀ q, F q = G q) : JSem2 J G a b := by
  have : F = G := funext e
  exact this ▸ h

/-! ## Operations -/

theorem jConst_sem2 {I : Ival α} {c : ℝ} (hI : Encl I c) (a b : Fin 3 → ℝ) :
    JSem2 (jConst I) (fun _ => c) a b := by
  refine ⟨fun _ _ => hI, continuousOn_const, fun i _ q _ => ⟨fun _ => 0, fun _ => 0, fun t _ =>
    ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩⟩⟩
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero

omit [DirArith α] [DirArithModel α] in
theorem jZip_h (f : Ival α → Ival α → Ival α) (A B : Jet α) (i : Fin 3) :
    (jZip f A B).h.get i = f (A.h.get i) (B.h.get i) := by
  fin_cases i <;> rfl

omit [DirArithModel α] in
theorem jScale_h (c : Ival α) (A : Jet α) (i : Fin 3) :
    (jScale c A).h.get i = c.mul (A.h.get i) := by
  fin_cases i <;> rfl

omit [DirArithModel α] in
theorem add_ok {I J : Ival α} (h : (I.add J).ok = true) : I.ok = true ∧ J.ok = true := by
  simp only [Ival.add, Ival.mkChk, Bool.and_eq_true] at h; exact h.1.1

omit [DirArithModel α] in
theorem sub_ok {I J : Ival α} (h : (I.sub J).ok = true) : I.ok = true ∧ J.ok = true := by
  simp only [Ival.sub, Ival.mkChk, Bool.and_eq_true] at h; exact h.1.1

omit [DirArithModel α] in
theorem mul_ok {I J : Ival α} (h : (I.mul J).ok = true) : I.ok = true ∧ J.ok = true := by
  unfold Ival.mul at h
  split at h <;> simp_all [Ival.mkChk]

/-- The rows of `jZip f` are certified only where both input rows are. -/
theorem zip_or {f : Ival α → Ival α → Ival α}
    (hf : ∀ I J : Ival α, (f I J).ok = true → I.ok = true ∧ J.ok = true) {A B : Jet α} {i : Fin 3}
    (h : ((jZip f A B).g.get i).ok = true ∨ ((jZip f A B).h.get i).ok = true) :
    ((A.g.get i).ok = true ∨ (A.h.get i).ok = true) ∧
      ((B.g.get i).ok = true ∨ (B.h.get i).ok = true) := by
  rw [jZip_g, jZip_h] at h
  rcases h with h | h
  · exact ⟨Or.inl (hf _ _ h).1, Or.inl (hf _ _ h).2⟩
  · exact ⟨Or.inr (hf _ _ h).1, Or.inr (hf _ _ h).2⟩

theorem jAdd_sem2 {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem2 A f a b)
    (hB : JSem2 B g a b) : JSem2 (jAdd A B) (fun q => f q + g q) a b := by
  refine ⟨fun q hq => (hA.1 q hq).add (hB.1 q hq), hA.2.1.add hB.2.1, fun i hi q hq => ?_⟩
  obtain ⟨hiA, hiB⟩ := zip_or (fun _ _ h => add_ok h) hi
  obtain ⟨D1, D2, hD⟩ := hA.2.2 i hiA q hq
  obtain ⟨E1, E2, hE⟩ := hB.2.2 i hiB q hq
  refine ⟨fun t => D1 t + E1 t, fun t => D2 t + E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  refine ⟨a1.add b1, a2.add b2, ?_, ?_⟩
  · show Encl ((jZip Ival.add A B).g.get i) _
    rw [jZip_g]; exact a3.add b3
  · show Encl ((jZip Ival.add A B).h.get i) _
    rw [jZip_h]; exact a4.add b4

theorem jSub_sem2 {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem2 A f a b)
    (hB : JSem2 B g a b) : JSem2 (jSub A B) (fun q => f q - g q) a b := by
  refine ⟨fun q hq => (hA.1 q hq).sub (hB.1 q hq), hA.2.1.sub hB.2.1, fun i hi q hq => ?_⟩
  obtain ⟨hiA, hiB⟩ := zip_or (fun _ _ h => sub_ok h) hi
  obtain ⟨D1, D2, hD⟩ := hA.2.2 i hiA q hq
  obtain ⟨E1, E2, hE⟩ := hB.2.2 i hiB q hq
  refine ⟨fun t => D1 t - E1 t, fun t => D2 t - E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  refine ⟨a1.sub b1, a2.sub b2, ?_, ?_⟩
  · show Encl ((jZip Ival.sub A B).g.get i) _
    rw [jZip_g]; exact a3.sub b3
  · show Encl ((jZip Ival.sub A B).h.get i) _
    rw [jZip_h]; exact a4.sub b4

theorem jScale_sem2 {c : Ival α} {κ : ℝ} (hc : Encl c κ) {A : Jet α} {f : P3 → ℝ}
    {a b : Fin 3 → ℝ} (hA : JSem2 A f a b) : JSem2 (jScale c A) (fun q => κ * f q) a b := by
  refine ⟨fun q hq => hc.mul (hA.1 q hq), continuousOn_const.mul hA.2.1, fun i hi q hq => ?_⟩
  have hiA : (A.g.get i).ok = true ∨ (A.h.get i).ok = true := by
    rw [jScale_g, jScale_h] at hi
    exact hi.imp (fun h => (mul_ok h).2) (fun h => (mul_ok h).2)
  obtain ⟨D1, D2, hD⟩ := hA.2.2 i hiA q hq
  refine ⟨fun t => κ * D1 t, fun t => κ * D2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  refine ⟨a1.const_mul κ, a2.const_mul κ, ?_, ?_⟩
  · rw [jScale_g]; exact hc.mul a3
  · rw [jScale_h]; exact hc.mul a4

omit [DirArithModel α] in
theorem jMul_h2 (A B : Jet α) (i : Fin 3) :
    (jMul 2 A B).h.get i = (((A.h.get i).mul B.v).add (twoI.mul ((A.g.get i).mul (B.g.get i)))).add
      (A.v.mul (B.h.get i)) := by
  unfold jMul; simp only [show ¬ (2 : Nat) < 1 by decide, show ¬ (2 : Nat) < 2 by decide,
    ↓reduceIte]; exact T3.get_ofFn _ i

theorem jMul_sem2 {A B : Jet α} {f g : P3 → ℝ} {a b : Fin 3 → ℝ} (hA : JSem2 A f a b)
    (hB : JSem2 B g a b) : JSem2 (jMul 2 A B) (fun q => f q * g q) a b := by
  refine ⟨fun q hq => by rw [jMul_v]; exact (hA.1 q hq).mul (hB.1 q hq), hA.2.1.mul hB.2.1,
    fun i hi q hq => ?_⟩
  have hg : (A.g.get i).ok = true ∧ (B.g.get i).ok = true := by
    rw [jMul_g 2 A B (by decide), jMul_h2] at hi
    rcases hi with h | h
    · obtain ⟨h1, h2⟩ := add_ok h
      exact ⟨(mul_ok h1).1, (mul_ok h2).2⟩
    · obtain ⟨h1, -⟩ := add_ok h
      obtain ⟨-, h3⟩ := add_ok h1
      exact mul_ok (mul_ok h3).2
  obtain ⟨D1, D2, hD⟩ := hA.2.2 i (Or.inl hg.1) q hq
  obtain ⟨E1, E2, hE⟩ := hB.2.2 i (Or.inl hg.2) q hq
  refine ⟨fun t => D1 t * g (upd q i t) + f (upd q i t) * E1 t,
    fun t => D2 t * g (upd q i t) + 2 * (D1 t * E1 t) + f (upd q i t) * E2 t, fun t ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hD t ht
  obtain ⟨b1, b2, b3, b4⟩ := hE t ht
  have hu : upd q i t ∈ cbox a b := upd_mem_cbox hq (Ioo_subset_Icc_self ht)
  refine ⟨a1.mul b1, ?_, ?_, ?_⟩
  · have := (a2.mul b1).add (a1.mul b2)
    convert this using 1; ring
  · rw [jMul_g 2 A B (by decide)]
    exact (a3.mul (hB.1 _ hu)).add ((hA.1 _ hu).mul b3)
  · rw [jMul_h2]
    refine (((a4.mul (hB.1 _ hu)).add ((Encl.ofInt (α := α) 2).mul (a3.mul b3))).add
      ((hA.1 _ hu).mul b4)).congr ?_
    push_cast; ring

/-- The value row cut at `0` for a nonnegative function. -/
theorem raise0_sem2 {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem2 J F a b)
    (h0 : ∀ q ∈ cbox a b, 0 ≤ F q) : JSem2 ⟨raise0 J.v, J.g, J.h⟩ F a b :=
  ⟨fun q hq => raise0_encl (h.1 q hq) (h0 q hq), h.2.1, h.2.2⟩

/-! ## Affine functions and functions of one coordinate -/

theorem hasDerivAt_affine (m C t : ℝ) : HasDerivAt (fun x => m * x + C) m t := by
  simpa using ((hasDerivAt_id t).const_mul m).add_const C

theorem affine_line (c0 : ℝ) (k : Fin 3 → ℝ) (q : P3) (i : Fin 3) :
    ∃ C, ∀ x, c0 + ∑ j, k j * crd (upd q i x) j = k i * x + C := by
  fin_cases i
  · exact ⟨c0 + k 1 * q.2.1 + k 2 * q.2.2, fun x => by
      simp only [Fin.sum_univ_three]; simp [upd, crd]; ring⟩
  · exact ⟨c0 + k 0 * q.1 + k 2 * q.2.2, fun x => by
      simp only [Fin.sum_univ_three]; simp [upd, crd]; ring⟩
  · exact ⟨c0 + k 0 * q.1 + k 1 * q.2.1, fun x => by
      simp only [Fin.sum_univ_three]; simp [upd, crd]; ring⟩

/-- **Affine functions** `c₀ + Σᵢ kᵢ qᵢ`. -/
theorem affine_sem2 {J : Jet α} {a b : Fin 3 → ℝ} {c0 : ℝ} {k : Fin 3 → ℝ}
    (hv : ∀ q ∈ cbox a b, Encl J.v (c0 + ∑ i, k i * crd q i))
    (hg : ∀ i, Encl (J.g.get i) (k i)) (hh : ∀ i, Encl (J.h.get i) 0) :
    JSem2 J (fun q => c0 + ∑ i, k i * crd q i) a b := by
  refine ⟨hv, ?_, fun i _ q _ => ⟨fun _ => k i, fun _ => 0, fun t _ => ?_⟩⟩
  · exact (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_crd j))).continuousOn
  · obtain ⟨C, hC⟩ := affine_line c0 k q i
    refine ⟨?_, hasDerivAt_const _ _, hg i, hh i⟩
    rw [show (fun x => c0 + ∑ j, k j * crd (upd q i x) j) = fun x => k i * x + C from funext hC]
    exact hasDerivAt_affine _ _ _

theorem crd_upd_line {q : P3} {i j : Fin 3} (h : j ≠ i) :
    (fun x => crd (upd q i x) j) = fun _ => crd q j :=
  funext fun x => crd_upd_ne q h x

/-- **Functions of one coordinate** `f (q_{j₀})`. -/
theorem single_sem2 {J : Jet α} {a b : Fin 3 → ℝ} (j0 : Fin 3) {f f1 f2 : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f1 x) x) (hf1 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hv : ∀ x ∈ Icc (a j0) (b j0), Encl J.v (f x))
    (hg : ∀ x ∈ Icc (a j0) (b j0), Encl (J.g.get j0) (f1 x))
    (hh : ∀ x ∈ Icc (a j0) (b j0), Encl (J.h.get j0) (f2 x))
    (hg0 : ∀ j, j ≠ j0 → Encl (J.g.get j) 0) (hh0 : ∀ j, j ≠ j0 → Encl (J.h.get j) 0) :
    JSem2 J (fun q => f (crd q j0)) a b := by
  have fc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  refine ⟨fun q hq => hv _ ((mem_cbox_iff.1 hq) j0), (fc.comp (continuous_crd j0)).continuousOn,
    fun i _ q _ => ?_⟩
  by_cases hi : i = j0
  · subst hi
    refine ⟨f1, f2, fun t ht => ?_⟩
    have e : (fun x => f (crd (upd q i x) i)) = f := funext fun x => by rw [crd_upd_self]
    rw [e]
    exact ⟨hf t, hf1 t, hg t (Ioo_subset_Icc_self ht), hh t (Ioo_subset_Icc_self ht)⟩
  · refine ⟨fun _ => 0, fun _ => 0, fun t _ => ?_⟩
    have e : (fun x => f (crd (upd q i x) j0)) = fun _ => f (crd q j0) :=
      funext fun x => by rw [crd_upd_ne q (Ne.symm hi)]
    rw [e]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hg0 i hi, hh0 i hi⟩

/-! ## The box of a checker box -/

/-- Lower corner. -/
def boxLo (B : Box α) : Fin 3 → ℝ
  | 0 => val B.r3lo
  | 1 => val B.slo
  | 2 => val B.phlo

/-- Upper corner. -/
def boxHi (B : Box α) : Fin 3 → ℝ
  | 0 => val B.r3hi
  | 1 => val B.shi
  | 2 => val B.phhi

/-- A checker box with finite ordered ends. -/
structure BoxOK (B : Box α) : Prop where
  f0 : isFin B.r3lo = true
  f1 : isFin B.r3hi = true
  f2 : isFin B.slo = true
  f3 : isFin B.shi = true
  f4 : isFin B.phlo = true
  f5 : isFin B.phhi = true
  le : ∀ i, boxLo B i ≤ boxHi B i

/-- Abbreviation for the real box. -/
abbrev bA (B : Box α) := boxLo B
/-- Abbreviation for the real box. -/
abbrev bB (B : Box α) := boxHi B

omit [DirArithModel α] in
theorem coordJet_g (lo hi : α) (i j : Fin 3) :
    (coordJet lo hi i).g.get j = if j = i then Ival.one else Ival.zero := T3.get_ofFn _ j

/-- **Coordinate jets.** -/
theorem coordJet_sem2 {lo hi : α} {a b : Fin 3 → ℝ} (i : Fin 3) (hl : a i = val lo)
    (hh : b i = val hi) : JSem2 (coordJet lo hi i) (fun q => crd q i) a b := by
  have e : (fun q : P3 => crd q i) = fun q =>
      0 + ∑ j, (if j = i then (1 : ℝ) else 0) * crd q j := by
    funext q; simp
  rw [e]
  refine affine_sem2 (fun q hq => ?_) (fun j => ?_) (fun j => ?_)
  · have e2 : (0 + ∑ j, (if j = i then (1 : ℝ) else 0) * crd q j) = crd q i := by simp
    rw [e2]
    apply Encl.mkChk
    intro _ _ _
    have := (mem_cbox_iff.1 hq) i
    rw [← hl, ← hh]; exact this
  · rw [coordJet_g]; split_ifs
    · exact Encl.one
    · exact Encl.zero
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get j) 0
    rw [zero3_get]; exact Encl.zero

/-! ## The base jets -/

/-- `π` is enclosed. -/
theorem piI_encl : Encl (piI : Ival α) Real.pi := by
  apply Encl.mkChk
  intro hok _ _
  simp only [Bool.and_eq_true] at hok
  exact ⟨(TSPConstant.Elem.piLo_sound (α := α) hok.1).2, (TSPConstant.Elem.piHi_sound (α := α) hok.2).2⟩

theorem fourPi2_encl : Encl (fourPi2 : Ival α) (4 * Real.pi ^ 2) :=
  (((Encl.ofInt (α := α) 4).mul piI_encl).mul piI_encl).congr (by push_cast; ring)

/-- The real base functions in cell coordinates `q = (r₃, s, φ)`. -/
def r2F (q : P3) : ℝ := crd q 0 - crd q 1

/-- `w₂ = (r₂ - c - t)/κ - r₃`. -/
def w2F (κ c t : ℝ) (q : P3) : ℝ := (crd q 0 - crd q 1 - c - t) / κ - crd q 0

/-- `w₃ = (r₃ - c - t)/κ - r₃`. -/
def w3F (κ c t : ℝ) (q : P3) : ℝ := (crd q 0 - c - t) / κ - crd q 0

/-- `e^{-π r₃²}`. -/
def gaussF (x : ℝ) : ℝ := Real.exp (-(Real.pi * x ^ 2))

/-- `ρ = 4π² r₃ r₂³ e^{-π r₃²}` (the density of `Limit/Gap2.lean` on its support). -/
def rhoF (q : P3) : ℝ := 4 * Real.pi ^ 2 * crd q 0 * (crd q 0 - crd q 1) ^ 3 * gaussF (crd q 0)

/-- The `r₂` jet of `baseJets`. -/
def r2J (B : Box α) : Jet α :=
  ⟨(Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true),
    ⟨Ival.one, Ival.one.neg, Ival.zero⟩, zero3⟩

/-- The jet of `ρ` before the cut at `0`. -/
def rho0J (B : Box α) : Jet α :=
  jScale fourPi2 (jMul 2 (jMul 2 (jMul 2 (jMul 2 (r2J B) (r2J B)) (r2J B))
    (coordJet B.r3lo B.r3hi 0)) (expJet B.r3lo B.r3hi))

omit [DirArithModel α] in
theorem baseJets_rho (L : LevelC α) (B : Box α) :
    (baseJets L B).rho = ⟨raise0 (rho0J B).v, (rho0J B).g, (rho0J B).h⟩ := rfl

omit [DirArithModel α] in
theorem baseJets_r2 (L : LevelC α) (B : Box α) : (baseJets L B).r2 = r2J B := rfl

omit [DirArithModel α] in
theorem baseJets_r3 (L : LevelC α) (B : Box α) : (baseJets L B).r3 = coordJet B.r3lo B.r3hi 0 :=
  rfl

theorem encl_box (B : Box α) (hB : BoxOK B) (i : Fin 3) {x : ℝ}
    (hx : x ∈ Icc (boxLo B i) (boxHi B i)) :
    Encl (Ival.mkChk (match i with | 0 => B.r3lo | 1 => B.slo | 2 => B.phlo)
      (match i with | 0 => B.r3hi | 1 => B.shi | 2 => B.phhi) true) x := by
  apply Encl.mkChk
  intro _ _ _
  fin_cases i <;> exact hx

theorem r2J_sem2 (B : Box α) (hB : BoxOK B) : JSem2 (r2J B) r2F (boxLo B) (boxHi B) := by
  have e : r2F = fun q => 0 + ∑ i, (![1, -1, 0] : Fin 3 → ℝ) i * crd q i := by
    funext q; simp [r2F, Fin.sum_univ_three]; ring
  rw [e]
  refine affine_sem2 (fun q hq => ?_) (fun i => ?_) (fun i => ?_)
  · have h0 := (mem_cbox_iff.1 hq) 0
    have h1 := (mem_cbox_iff.1 hq) 1
    refine ((encl_box B hB 0 h0).sub (encl_box B hB 1 h1)).congr ?_
    simp [Fin.sum_univ_three]; ring
  · fin_cases i
    · exact Encl.one.congr (by simp)
    · exact Encl.one.neg.congr (by simp)
    · exact Encl.zero.congr (by simp)
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero

theorem w2Pt_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (r3 s : α) :
    Encl (w2Pt L r3 s) ((val r3 - val s + (-c - t)) * (1 / κ) - val r3) :=
  ((((Encl.point r3).sub (Encl.point s)).add hL.2.2.1).mul hL.1).sub (Encl.point r3)

theorem w3Pt_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (r3 : α) :
    Encl (w3Pt L r3) ((1 / κ - 1) * val r3 + (-c - t) / κ) :=
  (hL.2.1.mul (Encl.point r3)).add hL.2.2.2

/-- **`w₂`** (`0 < κ ≤ 1`). -/
theorem w2J_sem2 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (B : Box α) : JSem2 (baseJets L B).w2 (w2F κ c t) (boxLo B) (boxHi B) := by
  have hk : 0 ≤ 1 / κ - 1 := by rw [sub_nonneg, le_div_iff₀ hκ]; linarith
  have hk' : 0 ≤ 1 / κ := by positivity
  have e : w2F κ c t = fun q => (-c - t) / κ + ∑ i, (![1 / κ - 1, -(1 / κ), 0] : Fin 3 → ℝ) i *
      crd q i := by
    funext q; simp [w2F, Fin.sum_univ_three]; field_simp; ring
  rw [e]
  refine affine_sem2 (fun q hq => ?_) (fun i => ?_) (fun i => ?_)
  · have h0 := (mem_cbox_iff.1 hq) 0
    have h1 := (mem_cbox_iff.1 hq) 1
    show Encl (TSPCheckL2.Gap2.MainCell.w2Range L B) _
    unfold TSPCheckL2.Gap2.MainCell.w2Range
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, la, -⟩ := w2Pt_encl hL B.r3lo B.shi hok.1
    obtain ⟨-, -, -, ub⟩ := w2Pt_encl hL B.r3hi B.slo hok.2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have a0 : val B.r3lo ≤ crd q 0 := h0.1
    have b0 : crd q 0 ≤ val B.r3hi := h0.2
    have a1 : val B.slo ≤ crd q 1 := h1.1
    have b1 : crd q 1 ≤ val B.shi := h1.2
    have e1 : (-c - t) / κ = (-c - t) * (1 / κ) := by ring
    rw [e1]
    have k1 := mul_nonneg (sub_nonneg.2 a0) hk
    have k2 := mul_nonneg (sub_nonneg.2 b1) hk'
    have k3 := mul_nonneg (sub_nonneg.2 b0) hk
    have k4 := mul_nonneg (sub_nonneg.2 a1) hk'
    constructor
    · refine la.trans ?_
      nlinarith
    · refine le_trans ?_ ub
      nlinarith
  · fin_cases i
    · exact hL.2.1.congr (by simp)
    · exact hL.1.neg.congr (by simp)
    · exact Encl.zero.congr (by simp)
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero

/-- **`w₃`** (`0 < κ ≤ 1`). -/
theorem w3J_sem2 {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (B : Box α) : JSem2 (baseJets L B).w3 (w3F κ c t) (boxLo B) (boxHi B) := by
  have hk : 0 ≤ 1 / κ - 1 := by rw [sub_nonneg, le_div_iff₀ hκ]; linarith
  have e : w3F κ c t = fun q => (-c - t) / κ + ∑ i, (![1 / κ - 1, 0, 0] : Fin 3 → ℝ) i *
      crd q i := by
    funext q; simp [w3F, Fin.sum_univ_three]; field_simp; ring
  rw [e]
  refine affine_sem2 (fun q hq => ?_) (fun i => ?_) (fun i => ?_)
  · have h0 := (mem_cbox_iff.1 hq) 0
    show Encl (TSPCheckL2.Gap2.MainCell.w3Range L B) _
    unfold TSPCheckL2.Gap2.MainCell.w3Range
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, la, -⟩ := w3Pt_encl hL B.r3lo hok.1
    obtain ⟨-, -, -, ub⟩ := w3Pt_encl hL B.r3hi hok.2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have a0 : val B.r3lo ≤ crd q 0 := h0.1
    have b0 : crd q 0 ≤ val B.r3hi := h0.2
    constructor
    · refine la.trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 a0) hk]
    · refine le_trans ?_ ub
      nlinarith [mul_nonneg (sub_nonneg.2 b0) hk]
  · fin_cases i
    · exact hL.2.1.congr (by simp)
    · exact Encl.zero.congr (by simp)
    · exact Encl.zero.congr (by simp)
  · show Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0
    rw [zero3_get]; exact Encl.zero

theorem phi_mem {B : Box α} {x : ℝ} (hx : x ∈ Icc (boxLo B 2) (boxHi B 2)) :
    val B.phlo ≤ x ∧ x ≤ val B.phhi := hx

/-- **`cos φ`.** -/
theorem coJ_sem2 (L : LevelC α) (B : Box α) :
    JSem2 (baseJets L B).co (fun q => Real.cos (crd q 2)) (boxLo B) (boxHi B) := by
  refine single_sem2 (f1 := fun x => -Real.sin x) (f2 := fun x => -Real.cos x) 2
    Real.hasDerivAt_cos (fun x => (Real.hasDerivAt_sin x).neg) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · exact cosIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2
  · exact (sinIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2).neg
  · exact (cosIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2).neg
  · fin_cases j
    · exact Encl.zero
    · exact Encl.zero
    · exact absurd rfl hj
  · fin_cases j
    · exact Encl.zero
    · exact Encl.zero
    · exact absurd rfl hj

/-- **`sin φ`.** -/
theorem siJ_sem2 (L : LevelC α) (B : Box α) :
    JSem2 (baseJets L B).si (fun q => Real.sin (crd q 2)) (boxLo B) (boxHi B) := by
  refine single_sem2 (f1 := Real.cos) (f2 := fun x => -Real.sin x) 2
    Real.hasDerivAt_sin Real.hasDerivAt_cos (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · exact sinIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2
  · exact cosIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2
  · exact (sinIvP_sound (sc2_lo _ _) (sc2_hi _ _) (phi_mem hx).1 (phi_mem hx).2).neg
  · fin_cases j
    · exact Encl.zero
    · exact Encl.zero
    · exact absurd rfl hj
  · fin_cases j
    · exact Encl.zero
    · exact Encl.zero
    · exact absurd rfl hj

theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt gaussF (-(2 * Real.pi * x * gaussF x)) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul Real.pi).neg.exp
  unfold gaussF
  convert h using 1
  norm_num; ring

theorem hasDerivAt_gauss1 (x : ℝ) :
    HasDerivAt (fun x => -(2 * Real.pi * x * gaussF x))
      ((4 * Real.pi * (Real.pi * x ^ 2) - 2 * Real.pi) * gaussF x) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * Real.pi)).mul (hasDerivAt_gauss x)).neg
  convert h using 1
  · funext y; simp
  · simp; ring

/-- **`e^{-π r₃²}`.** -/
theorem expJet_sem2 (B : Box α) (hB : BoxOK B) :
    JSem2 (expJet B.r3lo B.r3hi) (fun q => gaussF (crd q 0)) (boxLo B) (boxHi B) := by
  have hR : ∀ x ∈ Icc (boxLo B 0) (boxHi B 0), Encl (Ival.mkChk B.r3lo B.r3hi true) x :=
    fun x hx => encl_box B hB 0 hx
  have hX : ∀ x ∈ Icc (boxLo B 0) (boxHi B 0),
      Encl (piI.mul (Ival.mkChk B.r3lo B.r3hi true).sqr) (Real.pi * x ^ 2) :=
    fun x hx => piI_encl.mul (hR x hx).sqr
  have hE : ∀ x ∈ Icc (boxLo B 0) (boxHi B 0),
      Encl (expNegIv (piI.mul (Ival.mkChk B.r3lo B.r3hi true).sqr)) (gaussF x) :=
    fun x hx => expNegIv_encl (hX x hx) (by positivity)
  refine single_sem2 0 hasDerivAt_gauss hasDerivAt_gauss1 (fun x hx => hE x hx) (fun x hx => ?_)
    (fun x hx => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · exact ((((Encl.ofInt (α := α) 2).mul piI_encl).mul (hR x hx)).mul (hE x hx)).neg.congr
      (by push_cast; ring)
  · exact (((((Encl.ofInt (α := α) 4).mul piI_encl).mul (hX x hx)).sub
      ((Encl.ofInt (α := α) 2).mul piI_encl)).mul (hE x hx)).congr (by push_cast; ring)
  · fin_cases j
    · exact absurd rfl hj
    · exact Encl.zero
    · exact Encl.zero
  · fin_cases j
    · exact absurd rfl hj
    · exact Encl.zero
    · exact Encl.zero

/-- **`ρ` before the cut**, on any box with finite ordered ends. -/
theorem rho0J_sem2 (B : Box α) (hB : BoxOK B) : JSem2 (rho0J B) rhoF (boxLo B) (boxHi B) := by
  have h2 := r2J_sem2 B hB
  have h3 := coordJet_sem2 (lo := B.r3lo) (hi := B.r3hi) (a := boxLo B) (b := boxHi B) 0 rfl rfl
  have hE := expJet_sem2 B hB
  have := jScale_sem2 fourPi2_encl (jMul_sem2 (jMul_sem2 (jMul_sem2 (jMul_sem2 h2 h2) h2) h3) hE)
  exact this.congr fun q => by simp only [rhoF, r2F]; ring

/-- **`ρ`** of `baseJets`, on a box where `r₃ ≥ 0` and `r₂ ≥ 0`. -/
theorem rhoJ_sem2 (L : LevelC α) (B : Box α) (hB : BoxOK B)
    (hpos : ∀ q ∈ cbox (boxLo B) (boxHi B), 0 ≤ crd q 0 ∧ crd q 1 ≤ crd q 0) :
    JSem2 (baseJets L B).rho rhoF (boxLo B) (boxHi B) := by
  rw [baseJets_rho]
  refine raise0_sem2 (rho0J_sem2 B hB) fun q hq => ?_
  obtain ⟨h0, h1⟩ := hpos q hq
  unfold rhoF gaussF
  have : 0 ≤ (crd q 0 - crd q 1) ^ 3 := pow_nonneg (by linarith) 3
  positivity

end MainCell

end

end Gap2

end TSPConstantL2
