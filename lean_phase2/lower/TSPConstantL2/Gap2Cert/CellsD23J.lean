/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsD23R

/-!
# G12 (v): semantics of the `d₂₃` jet of `baseJetsU` (`Cells.d23U`)

`d23U r3 s ph r2` composes `d₂₃ = √(s² + 4 r₂ r₃ sin²(φ/2))` with the jets of `r₃, s, φ` over the
hull box `B = [r₀, r₃_hi] × [s₀, s₁] × [φ_lo, φ_hi]` (`r₀ = max(r₃_lo, 0)`, `s₀ = max(s_lo, 0)`,
`s₁ = min(s_hi, r₃_hi)` as the checker forms them).

* `PtOK`: the point facts at which the enclosures of `d23U` hold (in `B`, `0 ≤ s ≤ r₃`,
  `0 ≤ φ ≤ π`, `r₃` and `r₂ = r₃ - s` in the value rows of the jets `r3`, `r2`); they hold on the
  segments between two such points (`PtOK.seg`).
* `d23_rows_pt`: the real inequalities behind the clamped gradient rows, at one point.
* **`d23U_sem`**: on a `u`-box where `0 ≤ s ≤ r₃` and `0 ≤ φ ≤ π` (so `r₂ ≥ 0`), with `USem` jets of
  `r₃, s, φ` and a value row of `r₂`, a jet `(d23U r3 s ph r2).1` with flag `true` has `USem` for
  `d₂₃ ∘ (r₃, s, φ)`.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd QF d23F sigF numG JVal JSem1 JDerH JSlopes
  sin_half_nonneg sigF_nonneg sigF_le_one sigF_eq d23G0_encl d23G1_encl d23G2_encl divZ_encl)
open TSPCheckL2.Gap2.MainCell (Box Jet jCompose posI d23G0 d23G1 d23G2 divZ twoI bad3 jZero)
open TSPCheckL2.Gap2 (badIv)
open TSPCheckL2.Gap2.Cells (trigR d23sqU d23U emptyI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The checker code after the guards -/

/-- `r₀` of `d23U`. -/
def r0f (r3 : Jet α) : α := if isNonneg r3.v.lo then r3.v.lo else zeroDn

/-- `s₀` of `d23U`. -/
def s0f (s : Jet α) : α := if s.v.ok && le s.v.lo zeroDn then zeroDn else s.v.lo

/-- `s₁` of `d23U`. -/
def s1f (r3 s : Jet α) : α := if le s.v.hi r3.v.hi then s.v.hi else r3.v.hi

/-- The body of `d23U` after its two guards (a copy of the checker code). -/
def d23Core (r3 s ph r2 : Jet α) (r0 s0 s1 : α) : Jet α × Bool :=
  let B : Box α := ⟨r0, r3.v.hi, s0, s1, ph.v.lo, ph.v.hi⟩
  let R := trigR ph.v.lo ph.v.hi
  let d := (d23sqU B R).sqrt
  let R3 := r3.v
  let r2v := r2.v
  let sv := Ival.mkChk s0 s1 s.v.ok
  let g : TSPCheckL2.Gap2.MainCell.T3 (Ival α) := ⟨d23G0 r2v R3 R.sg R.hs d, d23G1 sv R3 R.sg d, d23G2 r2v R3 R.S d⟩
  if posI r2v && (emptyI g.x || emptyI g.y || emptyI g.z) then (jZero, false) else
  let Dh : Fin 3 → Fin 3 → Ival α := fun i j =>
    match i, j with
    | 0, 0 => (Ival.ofInt 4).mul R.sg
    | 1, 1 => Ival.one
    | 2, 2 => (r2v.mul R3).mul R.C
    | 0, 1 | 1, 0 => (twoI.mul R.sg).neg
    | 0, 2 | 2, 0 => (r2v.add R3).mul R.S
    | 1, 2 | 2, 1 => (R3.mul R.S).neg
  let H : Fin 3 → Fin 3 → Ival α := fun i j => divZ ((Dh i j).sub ((g.get i).mul (g.get j))) d
  let Y : Fin 3 → Jet α := fun k => match k with | 0 => r3 | 1 => s | 2 => ph
  if d.ok && isPos d.lo then (jCompose 2 3 Y d (fun k => g.get k) H, true)
  else (⟨d, bad3, bad3⟩, true)

omit [DirArithModel α] in
theorem d23U_eq (r3 s ph r2 : Jet α) : d23U r3 s ph r2 =
    if !(r3.v.ok && s.v.ok && ph.v.ok) then (⟨badIv, bad3, bad3⟩, true) else
    if !(le (s0f s) (s1f r3 s)) then (jZero, false) else
    d23Core r3 s ph r2 (r0f r3) (s0f s) (s1f r3 s) := rfl

/-! ## Point facts -/

/-- The facts at a point `p` used by the enclosures of `d23U` over the box `B`. -/
structure PtOK (r3 r2 : Jet α) (B : Box α) (p : MainCell.P3) : Prop where
  pt : D23Pt B p
  b0 : crd p 0 ≤ val B.r3hi
  b2 : crd p 2 ≤ val B.phhi
  shr : val B.shi ≤ val B.r3hi
  fh : isFin B.phhi = true
  e3 : Encl r3.v (crd p 0)
  e2 : Encl r2.v (crd p 0 - crd p 1)

theorem seg_sub {a b c d lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (h : c ≤ a) (h' : d ≤ b) :
    c + lam * (d - c) ≤ a + lam * (b - a) := by nlinarith

/-- **The point facts on a segment.** -/
theorem PtOK.seg {r3 r2 : Jet α} {B : Box α} {y y' : Fin 3 → ℝ} (h : PtOK r3 r2 B (ptF y))
    (h' : PtOK r3 r2 B (ptF y')) {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) :
    PtOK r3 r2 B (ptF (segF y y' lam)) := by
  obtain ⟨l0, l1⟩ := hl
  have P := h.pt
  have P' := h'.pt
  have e2 := encl_between h.e2 h'.e2 (seg_between (a := y 0 - y 1) (b := y' 0 - y' 1) l0 l1).1
    (seg_between (a := y 0 - y 1) (b := y' 0 - y' 1) l0 l1).2
  refine ⟨⟨P.r0, seg_lo (a := y 0) (b := y' 0) l0 l1 P.a0 P'.a0,
    seg_lo (a := y 1) (b := y' 1) l0 l1 P.a1 P'.a1, seg_hi (a := y 1) (b := y' 1) l0 l1 P.b1 P'.b1,
    seg_lo (a := y 1) (b := y' 1) l0 l1 P.s0 P'.s0,
    seg_sub (a := y 0) (b := y' 0) (c := y 1) (d := y' 1) l0 l1 P.sr P'.sr, P.p0,
    seg_lo (a := y 2) (b := y' 2) l0 l1 P.a2 P'.a2, seg_hi (a := y 2) (b := y' 2) l0 l1 P.ppi P'.ppi⟩,
    seg_hi (a := y 0) (b := y' 0) l0 l1 h.b0 h'.b0, seg_hi (a := y 2) (b := y' 2) l0 l1 h.b2 h'.b2,
    h.shr, h.fh, encl_between h.e3 h'.e3 (seg_between l0 l1).1 (seg_between l0 l1).2,
    e2.congr ?_⟩
  show _ = segF y y' lam 0 - segF y y' lam 1
  simp only [segF]; ring

/-- The real inequalities behind the clamped gradient rows (`MainCell.d23_rows_real` at a point). -/
theorem d23_rows_pt {p : MainCell.P3} (hs0 : 0 ≤ crd p 1) (hsr : crd p 1 ≤ crd p 0)
    (hφ0 : 0 ≤ crd p 2) (hφπ : crd p 2 ≤ Real.pi) (hD : 0 < d23F p) :
    0 ≤ 2 * ((crd p 0 - crd p 1) + crd p 0) * sigF (crd p 2) ∧
    2 * ((crd p 0 - crd p 1) + crd p 0) * sigF (crd p 2) ≤
      2 * Real.sin (crd p 2 / 2) * d23F p ∧
    |crd p 1 - 2 * crd p 0 * sigF (crd p 2)| ≤ d23F p ∧
    0 ≤ (crd p 0 - crd p 1) * crd p 0 * Real.sin (crd p 2) ∧
    (crd p 0 - crd p 1) * crd p 0 * Real.sin (crd p 2) ≤ (crd p 0 - crd p 1) * d23F p := by
  have hr2 : 0 ≤ crd p 0 - crd p 1 := by linarith
  have hr3 : 0 ≤ crd p 0 := by linarith
  have hsh := sin_half_nonneg hφ0 hφπ
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
  have hσ := sigF_nonneg (crd p 2)
  have hσ1 := sigF_le_one (crd p 2)
  have hQ0 := QF_nonneg' hs0 hsr
  have le_d : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ QF p → y ≤ d23F p := fun y hy h => by
    rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h
  set r2 := crd p 0 - crd p 1
  set r3 := crd p 0
  set s := crd p 1
  have eQ : QF p = s ^ 2 + 4 * r2 * r3 * sigF (crd p 2) := rfl
  refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩
  · have hs2 : sigF (crd p 2) = Real.sin (crd p 2 / 2) ^ 2 := rfl
    have k : Real.sin (crd p 2 / 2) * (r2 + r3) ≤ d23F p := by
      refine le_d _ (by positivity) ?_
      have : QF p - (Real.sin (crd p 2 / 2) * (r2 + r3)) ^ 2 =
          (1 - Real.sin (crd p 2 / 2) ^ 2) * (r3 - r2) ^ 2 := by
        rw [eQ, hs2]; simp only [r2, r3, s]; ring
      nlinarith [sq_nonneg (r3 - r2)]
    rw [hs2]
    nlinarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2 * Real.sin (crd p 2 / 2))]
  · rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : QF p - (s - 2 * r3 * sigF (crd p 2)) ^ 2 =
        4 * r3 ^ 2 * (sigF (crd p 2) * (1 - sigF (crd p 2))) := by
      rw [eQ]; simp only [r2, r3, s]; ring
    have : 0 ≤ sigF (crd p 2) * (1 - sigF (crd p 2)) := mul_nonneg hσ (by linarith)
    nlinarith
  · have k : r3 * Real.sin (crd p 2) ≤ d23F p := by
      refine le_d _ (by positivity) ?_
      have e1 := sigF_eq (crd p 2)
      have e2 := Real.sin_sq_add_cos_sq (crd p 2)
      have : QF p - (r3 * Real.sin (crd p 2)) ^ 2 = (r2 - r3 * Real.cos (crd p 2)) ^ 2 := by
        rw [eQ, e1]
        have : Real.sin (crd p 2) ^ 2 = 1 - Real.cos (crd p 2) ^ 2 := by linarith
        rw [mul_pow, this]; simp only [r2, r3, s]; ring
      nlinarith [sq_nonneg (r2 - r3 * Real.cos (crd p 2))]
    have := mul_le_mul_of_nonneg_left k hr2
    linarith [show r2 * r3 * Real.sin (crd p 2) = r2 * (r3 * Real.sin (crd p 2)) by ring]

/-! ## The jet -/

theorem h2I_encl : Encl (twoI : Ival α) 2 := (Encl.ofInt (α := α) 2).congr (by norm_num)

/-- **The body of `d23U`.** -/
theorem d23Core_sem (hu : UnitOK α) {r3 s ph r2 : Jet α} {r0 s0 s1 : α}
    {f3 fs fφ : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (h3 : USem r3 f3 a b) (hs : USem s fs a b) (hph : USem ph fφ a b)
    (hpt : ∀ u ∈ cbox a b,
      PtOK r3 r2 ⟨r0, r3.v.hi, s0, s1, ph.v.lo, ph.v.hi⟩ (f3 u, fs u, fφ u))
    (hd : (d23Core r3 s ph r2 r0 s0 s1).2 = true) :
    USem (d23Core r3 s ph r2 r0 s0 s1).1 (fun u => d23F (f3 u, fs u, fφ u)) a b := by
  set B : Box α := ⟨r0, r3.v.hi, s0, s1, ph.v.lo, ph.v.hi⟩ with hBdef
  have hdv : ∀ p, PtOK r3 r2 B p → Encl (d23sqU B (trigR ph.v.lo ph.v.hi)).sqrt (d23F p) :=
    fun p hp => (d23sqU_sound hp.pt hp.b0 hp.b2 hp.shr hp.fh).sqrt
  unfold d23Core at hd ⊢
  dsimp only at hd ⊢
  split_ifs at hd ⊢ with hA hB
  · -- certified branch: `d₂₃ > 0` on the hull
    simp only [Bool.and_eq_true] at hB
    obtain ⟨hdok, hdpos⟩ := hB
    obtain ⟨-, dl0⟩ := isPos_sound hdpos
    have hpos : ∀ p, PtOK r3 r2 B p → 0 < d23F p := fun p hp =>
      dl0.trans_le ((hdv p hp).lo_le hdok)
    have hg : ∀ p, PtOK r3 r2 B p → ∀ k, Encl ((⟨d23G0 r2.v r3.v (trigR ph.v.lo ph.v.hi).sg
        (trigR ph.v.lo ph.v.hi).hs (d23sqU B (trigR ph.v.lo ph.v.hi)).sqrt,
        d23G1 (Ival.mkChk s0 s1 s.v.ok) r3.v (trigR ph.v.lo ph.v.hi).sg
          (d23sqU B (trigR ph.v.lo ph.v.hi)).sqrt,
        d23G2 r2.v r3.v (trigR ph.v.lo ph.v.hi).S (d23sqU B (trigR ph.v.lo ph.v.hi)).sqrt⟩ :
          TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get k) (gR k p) := by
      intro p hp k
      have P := hp.pt
      have hφ0 : 0 ≤ crd p 2 := P.p0.trans P.a2
      obtain ⟨eC, eS, ehs, esg⟩ := trigR_sound hu P.a2 hp.b2 hφ0 P.ppi
      have es : Encl (Ival.mkChk s0 s1 s.v.ok) (crd p 1) := Encl.mkChk fun _ _ _ => ⟨P.a1, P.b1⟩
      have hD := hpos p hp
      obtain ⟨k0, k1, k2, k3, k4⟩ := d23_rows_pt P.s0 P.sr hφ0 P.ppi hD
      fin_cases k
      · exact d23G0_encl hp.e2 hp.e3 esg ehs (hdv p hp) hD k0 (sin_half_nonneg hφ0 P.ppi) k1
      · exact d23G1_encl es hp.e3 esg (hdv p hp) hD k2
      · exact d23G2_encl hp.e2 hp.e3 eS (hdv p hp) hD k3 k4
    refine USem.congr (d23Comp_sem (Fs := fsel f3 fs fφ) (fun k => ?_) (PtOK r3 r2 B)
      (fun q hq => hpt q hq) (fun y y' h h' lam hl => h.seg h' hl) hdv hpos hg ?_) fun u => rfl
    · fin_cases k
      · exact h3
      · exact hs
      · exact hph
    · intro p hp k m
      refine divZ_encl (Encl.sub ?_ ((hg p hp k).mul (hg p hp m))) (hdv p hp)
      have P := hp.pt
      have hφ0 : 0 ≤ crd p 2 := P.p0.trans P.a2
      obtain ⟨eC, eS, -, esg⟩ := trigR_sound hu P.a2 hp.b2 hφ0 P.ppi
      fin_cases k <;> fin_cases m
      · exact ((Encl.ofInt (α := α) 4).mul esg).congr (by simp [DhR])
      · exact (h2I_encl.mul esg).neg.congr (by simp [DhR])
      · exact ((hp.e2.add hp.e3).mul eS).congr (by simp [DhR])
      · exact (h2I_encl.mul esg).neg.congr (by simp [DhR])
      · exact Encl.one.congr (by simp [DhR])
      · exact (hp.e3.mul eS).neg.congr (by simp [DhR])
      · exact ((hp.e2.add hp.e3).mul eS).congr (by simp [DhR])
      · exact (hp.e3.mul eS).neg.congr (by simp [DhR])
      · exact ((hp.e2.mul hp.e3).mul eC).congr (by simp [DhR])
  · -- value row only
    refine ⟨⟨fun u hu => hdv _ (hpt u hu), JSlopes.of_bad3 _ _ _ rfl⟩, JDerH.of_bad3 _ _ _ rfl⟩

/-- **The `d₂₃` jet of `baseJetsU`.** -/
theorem d23U_sem (hu : UnitOK α) {r3 s ph r2 : Jet α} {f3 fs fφ : MainCell.P3 → ℝ}
    {a b : Fin 3 → ℝ} (h3 : USem r3 f3 a b) (hs : USem s fs a b) (hph : USem ph fφ a b)
    (h2 : JVal r2 (fun u => f3 u - fs u) a b)
    (hs0 : ∀ u ∈ cbox a b, 0 ≤ fs u) (hsr : ∀ u ∈ cbox a b, fs u ≤ f3 u)
    (hpr : ∀ u ∈ cbox a b, 0 ≤ fφ u ∧ fφ u ≤ Real.pi)
    (hplo : ph.v.ok = true → 0 ≤ val ph.v.lo)
    (hd : (d23U r3 s ph r2).2 = true) :
    USem (d23U r3 s ph r2).1 (fun u => d23F (f3 u, fs u, fφ u)) a b := by
  obtain ⟨fz, vz, -⟩ := unitOK_spec hu
  rw [d23U_eq] at hd ⊢
  by_cases hA : (r3.v.ok && s.v.ok && ph.v.ok) = true
  · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd ⊢
    simp only [Bool.and_eq_true] at hA
    obtain ⟨⟨ok3, oks⟩, okp⟩ := hA
    by_cases hB : le (s0f s) (s1f r3 s) = true
    · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      refine d23Core_sem hu h3 hs hph (fun u hu => ?_) hd
      obtain ⟨f3l, f3h, l3, u3⟩ := h3.1.1 u hu ok3
      obtain ⟨fsl, fsh, ls, us⟩ := hs.1.1 u hu oks
      obtain ⟨fpl, fph, lp, up⟩ := hph.1.1 u hu okp
      have s0 := hs0 u hu
      have sr := hsr u hu
      have hshr : val (s1f r3 s) ≤ val r3.v.hi := by
        unfold s1f; split_ifs with h
        · exact le_sound _ _ fsh f3h h
        · exact le_rfl
      refine ⟨⟨?_, ?_, ?_, ?_, s0, sr, hplo okp, lp, (hpr u hu).2⟩, u3, up, hshr, fph,
        h3.1.1 u hu, h2 u hu⟩
      · show 0 ≤ val (r0f r3)
        unfold r0f; split_ifs with h
        · exact (isNonneg_sound h).2
        · rw [vz]
      · show val (r0f r3) ≤ f3 u
        unfold r0f; split_ifs with h
        · exact l3
        · rw [vz]; linarith
      · show val (s0f s) ≤ fs u
        unfold s0f; split_ifs with h
        · rw [vz]; exact s0
        · exact ls
      · show fs u ≤ val (s1f r3 s)
        unfold s1f; split_ifs with h
        · exact us
        · linarith
    · simp only [Bool.eq_false_iff.2 hB, Bool.not_false, ↓reduceIte] at hd
      exact absurd hd (by decide)
  · simp only [Bool.eq_false_iff.2 hA, Bool.not_false, ↓reduceIte]
    exact ⟨⟨fun u _ => Encl.of_not_ok rfl, JSlopes.of_bad3 _ _ _ rfl⟩, JDerH.of_bad3 _ _ _ rfl⟩

end Cells

end

end Gap2

end TSPConstantL2
