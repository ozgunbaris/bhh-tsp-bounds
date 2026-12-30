/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBase

/-!
# G12 (iv): the jets `p₂` and `d₂₃` of `baseJets`

`d₂₃ = √Q`, `Q = s² + 4 r₂ r₃ σ`, `r₂ = r₃ - s`, `σ = sin²(φ/2)` (`d23F`, `QF`), on a box with
`0 ≤ s ≤ r₃` and `0 ≤ φ ≤ π` (`GeomBox`):

* `sigRangeP_sound`, `d23sqRangeP_sound`: the value enclosures of `σ` and `Q`;
* `d23G0_encl`, `d23G1_encl`, `d23G2_encl`: the three clamped derivative rows;
* `d23Jet_sem2`: `JSem2` of the jet (rows certified only where `d₂₃ > 0` on the box);
* `p2xJ_sem2`, `p2yJ_sem2`: `p₂ = r₂ (cos φ, sin φ)`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (T3 Jet Box SC2 sigRangeP d23sqRangeP sinHalfIvP cosIvP sinIvP
  d23Jet d23G0 d23G1 d23G2 loCut0 divZ twoI bad3 sc2 baseJets jMul)
open TSPCheckL2.Gap2 (LevelC badIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Real functions -/

/-- `σ = sin²(φ/2)`. -/
def sigF (x : ℝ) : ℝ := Real.sin (x / 2) ^ 2

/-- `Q = d₂₃² = s² + 4 (r₃ - s) r₃ σ`. -/
def QF (q : P3) : ℝ := crd q 1 ^ 2 + 4 * (crd q 0 - crd q 1) * crd q 0 * sigF (crd q 2)

/-- `d₂₃`. -/
def d23F (q : P3) : ℝ := Real.sqrt (QF q)

theorem sigF_eq (x : ℝ) : sigF x = 1 / 2 - Real.cos x / 2 := by
  have h1 := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  have h2 := Real.sin_sq (x / 2)
  unfold sigF; linarith

theorem sigF_nonneg (x : ℝ) : 0 ≤ sigF x := sq_nonneg _

theorem sigF_le_one (x : ℝ) : sigF x ≤ 1 := Real.sin_sq_le_one _

theorem sin_half_nonneg {x : ℝ} (h0 : 0 ≤ x) (hpi : x ≤ Real.pi) : 0 ≤ Real.sin (x / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])

theorem sigF_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hpi : y ≤ Real.pi) : sigF x ≤ sigF y := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x / 2) (y := y / 2)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  exact pow_le_pow_left₀ (sin_half_nonneg h0 (hxy.trans hpi)) h 2

theorem continuous_QF : Continuous QF := by
  have c0 := continuous_crd 0
  have c1 := continuous_crd 1
  have c2 := continuous_crd 2
  unfold QF sigF
  exact (c1.pow 2).add (((continuous_const.mul (c0.sub c1)).mul c0).mul
    ((Real.continuous_sin.comp (c2.div_const 2)).pow 2))

theorem continuous_d23F : Continuous d23F := Real.continuous_sqrt.comp continuous_QF

/-! ## Boxes inside the support -/

/-- A checker box with `0 ≤ s ≤ r₃` and `0 ≤ φ ≤ π`. -/
structure GeomBox (B : Box α) : Prop where
  ok : BoxOK B
  s0 : 0 ≤ val B.slo
  sr : val B.shi ≤ val B.r3lo
  p0 : 0 ≤ val B.phlo
  ppi : val B.phhi ≤ Real.pi

theorem GeomBox.pt {B : Box α} (_h : GeomBox B) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    val B.r3lo ≤ crd q 0 ∧ crd q 0 ≤ val B.r3hi ∧ val B.slo ≤ crd q 1 ∧ crd q 1 ≤ val B.shi ∧
      val B.phlo ≤ crd q 2 ∧ crd q 2 ≤ val B.phhi := by
  rw [mem_cbox_iff] at hq
  exact ⟨(hq 0).1, (hq 0).2, (hq 1).1, (hq 1).2, (hq 2).1, (hq 2).2⟩

theorem QF_nonneg {B : Box α} (hB : GeomBox B) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    0 ≤ QF q := by
  obtain ⟨a0, -, a1, b1, -, -⟩ := hB.pt hq
  have h1 : 0 ≤ crd q 0 - crd q 1 := by linarith [hB.sr]
  have h2 : 0 ≤ crd q 0 := by linarith [hB.s0, hB.sr]
  unfold QF
  have := sigF_nonneg (crd q 2)
  positivity

/-! ## Value enclosures -/

omit [DirArith α] [DirArithModel α] in
theorem band_ok {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- A lower end replaced by `zeroDn` where it lies below. -/
theorem lowcut {I : Ival α} {y x : ℝ} (hI : Encl I y) (hok : I.ok = true) (hyx : y ≤ x)
    (hx : 0 ≤ x) (fl : isFin (if le I.lo zeroDn = true then zeroDn else I.lo) = true) :
    val (if le I.lo zeroDn = true then zeroDn else I.lo) ≤ x := by
  split_ifs at fl ⊢
  · exact (val_zeroDn_le fl).trans hx
  · exact (hI hok).2.2.1.trans hyx

/-- The lower end raised to `zeroDn` for a nonnegative quantity. -/
theorem cut0_encl {I : Ival α} {x : ℝ} (hI : Encl I x) (hx : 0 ≤ x) :
    Encl (if I.ok && le I.lo zeroDn then Ival.mkChk zeroDn I.hi I.ok else I) x := by
  split_ifs
  · apply Encl.mkChk
    intro hok fl _
    exact ⟨(val_zeroDn_le fl).trans hx, (hI hok).2.2.2⟩
  · exact hI

/-- **`σ` on `[lo, hi] ⊆ [0, π]`.** -/
theorem sigRangeP_sound {lo hi : α} {T : SC2 α} (hl : SCEncl T.lo (val lo))
    (hh : SCEncl T.hi (val hi)) {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi) (h0 : 0 ≤ x)
    (hpi : x ≤ Real.pi) : Encl (sigRangeP lo hi T) (sigF x) := by
  unfold sigRangeP
  dsimp only
  exact (cut0_encl (sinHalfIvP_sound hl hh hx hx') (sin_half_nonneg h0 hpi)).sqr

theorem quad_max {a b s g0 g1 β γ : ℝ} (ha : a ≤ s) (hb : s ≤ b)
    (h0 : a ^ 2 + β * a + γ ≤ g0) (h1 : b ^ 2 + β * b + γ ≤ g1) :
    s ^ 2 + β * s + γ ≤ max g0 g1 := by
  have m0 := le_max_left g0 g1
  have m1 := le_max_right g0 g1
  rcases eq_or_lt_of_le (ha.trans hb) with e | e
  · have : s = a := le_antisymm (e ▸ hb) ha
    subst this; linarith
  · have key : (b - a) * (s ^ 2 + β * s + γ) = (b - s) * (a ^ 2 + β * a + γ) +
        (s - a) * (b ^ 2 + β * b + γ) + (b - a) * ((s - a) * (s - b)) := by ring
    have k1 : (s - a) * (s - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have k2 : (b - s) * (a ^ 2 + β * a + γ) ≤ (b - s) * max g0 g1 :=
      mul_le_mul_of_nonneg_left (h0.trans m0) (by linarith)
    have k3 : (s - a) * (b ^ 2 + β * b + γ) ≤ (s - a) * max g0 g1 :=
      mul_le_mul_of_nonneg_left (h1.trans m1) (by linarith)
    have k4 : (b - a) * ((s - a) * (s - b)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) k1
    have : (b - a) * (s ^ 2 + β * s + γ) ≤ (b - a) * max g0 g1 := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)

/-- **`Q` on the box** (`d23sqRangeP`). -/
theorem d23sqRangeP_sound {B : Box α} (hB : GeomBox B) {T : SC2 α} (hl : SCEncl T.lo (val B.phlo))
    (hh : SCEncl T.hi (val B.phhi)) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (d23sqRangeP B T) (QF q) := by
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := hB.pt hq
  have p0 := hB.p0
  have ppi := hB.ppi
  have s0 := hB.s0
  have sr := hB.sr
  have hlohi : val B.phlo ≤ val B.phhi := a2.trans b2
  have hσ0 : sigF (val B.phlo) ≤ sigF (crd q 2) := sigF_mono p0 a2 (b2.trans ppi)
  have hσ1 : sigF (crd q 2) ≤ sigF (val B.phhi) := sigF_mono (p0.trans a2) b2 ppi
  have sg0 : Encl (sigRangeP B.phlo B.phlo ⟨T.lo, T.lo⟩) (sigF (val B.phlo)) :=
    sigRangeP_sound (T := ⟨T.lo, T.lo⟩) hl hl le_rfl le_rfl p0 (hlohi.trans ppi)
  have sg1 : Encl (sigRangeP B.phhi B.phhi ⟨T.hi, T.hi⟩) (sigF (val B.phhi)) :=
    sigRangeP_sound (T := ⟨T.hi, T.hi⟩) hh hh le_rfl le_rfl (p0.trans hlohi) ppi
  have hsv : Encl (Ival.mkChk B.slo B.shi true) (crd q 1) :=
    Encl.mkChk fun _ _ _ => ⟨a1, b1⟩
  have h2I : Encl (twoI : Ival α) 2 := (Encl.ofInt (α := α) 2).congr (by norm_num)
  have hu := hsv.sub ((h2I.mul (Encl.point B.r3lo)).mul sg0)
  have hqq := hu.sqr
  have hom := cut0_encl (Encl.one.sub sg0) (sub_nonneg.2 (sigF_le_one _))
  have he := ((Encl.ofInt (α := α) 4).mul (Encl.point B.r3lo).sqr).mul (sg0.mul hom)
  have hlo0 := (Encl.point (α := α) (Ival.sqr ((Ival.mkChk B.slo B.shi true).sub
    ((twoI.mul (Ival.point B.r3lo)).mul (sigRangeP B.phlo B.phlo ⟨T.lo, T.lo⟩)))).lo).add he
  have hiE : ∀ s0' : α, val B.slo ≤ val s0' → val s0' ≤ val B.shi →
      Encl ((Ival.point s0').sqr.add
        (((if ((Ival.point B.r3hi).sub (Ival.point s0')).ok &&
              le ((Ival.point B.r3hi).sub (Ival.point s0')).lo zeroDn then
            Ival.mkChk zeroDn ((Ival.point B.r3hi).sub (Ival.point s0')).hi
              ((Ival.point B.r3hi).sub (Ival.point s0')).ok
          else (Ival.point B.r3hi).sub (Ival.point s0')).mul
          ((Ival.ofInt 4).mul (Ival.point B.r3hi))).mul
          (sigRangeP B.phhi B.phhi ⟨T.hi, T.hi⟩)))
        (val s0' ^ 2 + (-(4 * val B.r3hi * sigF (val B.phhi))) * val s0' +
          4 * val B.r3hi ^ 2 * sigF (val B.phhi)) := by
    intro s0' l u
    have ha := cut0_encl ((Encl.point B.r3hi).sub (Encl.point s0'))
      (by linarith : 0 ≤ val B.r3hi - val s0')
    refine ((Encl.point s0').sqr.add ((ha.mul ((Encl.ofInt (α := α) 4).mul
      (Encl.point B.r3hi))).mul sg1)).congr ?_
    push_cast; ring
  unfold d23sqRangeP
  dsimp only
  apply Encl.mkChk
  intro hok flo fhi
  obtain ⟨hok, -⟩ := band_ok hok
  obtain ⟨hok, hi2⟩ := band_ok hok
  obtain ⟨hok, h1ok⟩ := band_ok hok
  obtain ⟨hok, h0ok⟩ := band_ok hok
  obtain ⟨hq_ok, hl0_ok⟩ := band_ok hok
  have r3lo0 : 0 ≤ val B.r3lo := by linarith
  have hQ0 := QF_nonneg hB hq
  constructor
  · refine lowcut hlo0 hl0_ok ?_ hQ0 flo
    · obtain ⟨-, -, k2, -⟩ := hqq hq_ok
      have m1 : val B.r3lo * (val B.r3lo - crd q 1) ≤ crd q 0 * (crd q 0 - crd q 1) :=
        mul_le_mul a0 (by linarith) (by linarith) (by linarith)
      have m2 : sigF (val B.phlo) * (val B.r3lo * (val B.r3lo - crd q 1)) ≤
          sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) :=
        mul_le_mul hσ0 m1 (mul_nonneg r3lo0 (by linarith)) (sigF_nonneg _)
      have e1 : (crd q 1 - 2 * val B.r3lo * sigF (val B.phlo)) ^ 2 =
          crd q 1 ^ 2 - 4 * crd q 1 * val B.r3lo * sigF (val B.phlo) +
            4 * val B.r3lo ^ 2 * sigF (val B.phlo) ^ 2 := by ring
      have e2 : QF q = crd q 1 ^ 2 + 4 * (sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1))) := by
        unfold QF; ring
      rw [e1] at k2
      rw [e2]
      push_cast
      nlinarith
  · obtain ⟨-, -, -, hmax⟩ := maxChk_spec hi2
    rw [hmax]
    obtain ⟨-, -, -, u0⟩ := hiE B.slo le_rfl (by linarith) h0ok
    obtain ⟨-, -, -, u1⟩ := hiE B.shi (by linarith) le_rfl h1ok
    have m1 : crd q 0 * (crd q 0 - crd q 1) ≤ val B.r3hi * (val B.r3hi - crd q 1) :=
      mul_le_mul b0 (by linarith) (by linarith) (by linarith)
    have m2 : sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1)) ≤
        sigF (val B.phhi) * (val B.r3hi * (val B.r3hi - crd q 1)) :=
      mul_le_mul hσ1 m1 (mul_nonneg (by linarith) (by linarith)) (sigF_nonneg _)
    have e2 : QF q = crd q 1 ^ 2 + 4 * (sigF (crd q 2) * (crd q 0 * (crd q 0 - crd q 1))) := by
      unfold QF; ring
    have := quad_max (s := crd q 1) a1 b1 u0 u1
    rw [e2]
    nlinarith

/-! ## Derivative rows -/

theorem div_le_of_le_mul' {x y z : ℝ} (hy : 0 < y) (h : x ≤ z * y) : x / y ≤ z :=
  (div_le_iff₀ hy).2 h

/-- **`∂d₂₃/∂r₃`** (`d23G0`). -/
theorem d23G0_encl {r2v R3 sg hs d : Ival α} {r2 r3 σ sh D : ℝ} (h2 : Encl r2v r2)
    (h3 : Encl R3 r3) (hsg : Encl sg σ) (hhs : Encl hs sh) (hd : Encl d D) (hD : 0 < D)
    (hn : 0 ≤ 2 * (r2 + r3) * σ) (hsh : 0 ≤ sh) (hk : 2 * (r2 + r3) * σ ≤ 2 * sh * D) :
    Encl (d23G0 r2v R3 sg hs d) (2 * (r2 + r3) * σ / D) := by
  have hg : Encl (divZ ((twoI.mul (r2v.add R3)).mul sg) d) (2 * (r2 + r3) * σ / D) :=
    (divZ_encl (((Encl.ofInt (α := α) 2).mul (h2.add h3)).mul hsg) hd).congr (by push_cast; ring)
  unfold d23G0 loCut0
  dsimp only
  apply Encl.mkChk
  intro hok fl fh
  obtain ⟨-, -, l, u⟩ := hg hok
  have hv0 : 0 ≤ 2 * (r2 + r3) * σ / D := div_nonneg hn hD.le
  constructor
  · split_ifs at fl ⊢
    · exact (val_zeroDn_le fl).trans hv0
    · exact l
  · split_ifs at fh ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hso, f2⟩, fc⟩, -⟩ := hc
      obtain ⟨-, fsh, -, ush⟩ := hhs hso
      have t2 := le_val_ofIntUp (α := α) 2 f2
      have tm := le_mulUp (ofIntUp 2 : α) hs.hi f2 fsh fc
      have hv : 2 * (r2 + r3) * σ / D ≤ 2 * sh := div_le_of_le_mul' hD (by linarith)
      have : 2 * sh ≤ val (ofIntUp 2 : α) * val hs.hi := by
        push_cast at t2
        nlinarith
      linarith
    · exact u

/-- **`∂d₂₃/∂s`** (`d23G1`). -/
theorem d23G1_encl {sv R3 sg d : Ival α} {s r3 σ D : ℝ} (hs : Encl sv s) (h3 : Encl R3 r3)
    (hsg : Encl sg σ) (hd : Encl d D) (hD : 0 < D) (hk : |s - 2 * r3 * σ| ≤ D) :
    Encl (d23G1 sv R3 sg d) ((s - 2 * r3 * σ) / D) := by
  have hg : Encl (divZ (sv.sub ((twoI.mul R3).mul sg)) d) ((s - 2 * r3 * σ) / D) :=
    (divZ_encl (hs.sub (((Encl.ofInt (α := α) 2).mul h3).mul hsg)) hd).congr (by push_cast; ring)
  have hab : |(s - 2 * r3 * σ) / D| ≤ 1 := by
    rw [abs_div, abs_of_pos hD]; exact div_le_of_le_mul' hD (by linarith)
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  unfold d23G1
  dsimp only
  apply Encl.mkChk
  intro hok fl fh
  obtain ⟨-, -, l, u⟩ := hg hok
  constructor
  · split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      rw [(val_neg _ hc.1).2]
      linarith [one_le_val_oneUp hc.1]
    · exact l
  · split_ifs at fh ⊢
    · exact hab2.trans (one_le_val_oneUp fh)
    · exact u

/-- **`∂d₂₃/∂φ`** (`d23G2`). -/
theorem d23G2_encl {r2v R3 S d : Ival α} {r2 r3 sφ D : ℝ} (h2 : Encl r2v r2) (h3 : Encl R3 r3)
    (hS : Encl S sφ) (hd : Encl d D) (hD : 0 < D) (hn : 0 ≤ r2 * r3 * sφ)
    (hk : r2 * r3 * sφ ≤ r2 * D) :
    Encl (d23G2 r2v R3 S d) (r2 * r3 * sφ / D) := by
  have hg : Encl (divZ ((r2v.mul R3).mul S) d) (r2 * r3 * sφ / D) :=
    divZ_encl ((h2.mul h3).mul hS) hd
  unfold d23G2 loCut0
  dsimp only
  apply Encl.mkChk
  intro hok fl fh
  obtain ⟨-, -, l, u⟩ := hg hok
  constructor
  · split_ifs at fl ⊢
    · exact (val_zeroDn_le fl).trans (div_nonneg hn hD.le)
    · exact l
  · split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      exact (div_le_of_le_mul' hD (by linarith)).trans (h2 hc.1).2.2.2
    · exact u

/-! ## Lines -/

/-- The derivative of `√Q` along a line and of `Q'/(2√Q)`. -/
theorem sqrt_line {Q Q1 Q2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt Q (Q1 x) x)
    (h2 : ∀ x, HasDerivAt Q1 (Q2 x) x) {t : ℝ} (hpos : 0 < Q t) :
    HasDerivAt (fun x => Real.sqrt (Q x)) (Q1 t / (2 * Real.sqrt (Q t))) t ∧
      HasDerivAt (fun x => Q1 x / (2 * Real.sqrt (Q x)))
        ((Q2 t / 2 - (Q1 t / (2 * Real.sqrt (Q t))) ^ 2) / Real.sqrt (Q t)) t := by
  have hs := (h1 t).sqrt hpos.ne'
  refine ⟨hs, ?_⟩
  have hS : 0 < Real.sqrt (Q t) := Real.sqrt_pos.2 hpos
  have hd := (h2 t).div (hs.const_mul 2) (by positivity)
  convert hd using 1
  field_simp

/-- The numerators `Q'/2` and `Q''/2` along coordinate `i`, at a point. -/
def numG (i : Fin 3) (p : P3) : ℝ :=
  match i with
  | 0 => 2 * ((crd p 0 - crd p 1) + crd p 0) * sigF (crd p 2)
  | 1 => crd p 1 - 2 * crd p 0 * sigF (crd p 2)
  | 2 => (crd p 0 - crd p 1) * crd p 0 * Real.sin (crd p 2)

/-- `Q''/2` along coordinate `i`. -/
def numH (i : Fin 3) (p : P3) : ℝ :=
  match i with
  | 0 => 4 * sigF (crd p 2)
  | 1 => 1
  | 2 => (crd p 0 - crd p 1) * crd p 0 * Real.cos (crd p 2)

theorem hasDerivAt_sigF (x : ℝ) : HasDerivAt sigF (Real.sin x / 2) x := by
  have e : sigF = fun x => 1 / 2 - Real.cos x / 2 := funext sigF_eq
  rw [e]
  have h := ((Real.hasDerivAt_cos x).div_const 2).const_sub (1 / 2)
  convert h using 1
  ring

theorem hasDerivAt_sin_half (x : ℝ) :
    HasDerivAt (fun x => Real.sin x / 2) (Real.cos x / 2) x :=
  (Real.hasDerivAt_sin x).div_const 2

theorem QF_line0 (q : P3) (x : ℝ) :
    HasDerivAt (fun x => QF (upd q 0 x)) (4 * sigF (crd q 2) * (2 * x - crd q 1)) x ∧
      HasDerivAt (fun x => 4 * sigF (crd q 2) * (2 * x - crd q 1)) (8 * sigF (crd q 2)) x := by
  constructor
  · have e : (fun x => QF (upd q 0 x)) = fun x =>
        crd q 1 ^ 2 + 4 * sigF (crd q 2) * (x ^ 2 - crd q 1 * x) := by
      funext x; simp only [QF, upd, crd]; ring
    rw [e]
    have := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul (crd q 1))).const_mul
      (4 * sigF (crd q 2))).const_add (crd q 1 ^ 2)
    convert this using 1 <;> first
      | (funext y; (try simp only [Pi.sub_apply, Pi.add_apply, id]); ring)
      | (norm_num <;> ring)
  · have := (((hasDerivAt_id x).const_mul 2).sub_const (crd q 1)).const_mul (4 * sigF (crd q 2))
    convert this using 1 <;> first
      | (funext y; (try simp only [Pi.sub_apply, Pi.add_apply, id]); ring)
      | (norm_num <;> ring)

theorem QF_line1 (q : P3) (x : ℝ) :
    HasDerivAt (fun x => QF (upd q 1 x)) (2 * x - 4 * crd q 0 * sigF (crd q 2)) x ∧
      HasDerivAt (fun x => 2 * x - 4 * crd q 0 * sigF (crd q 2)) 2 x := by
  constructor
  · have e : (fun x => QF (upd q 1 x)) = fun x =>
        x ^ 2 - 4 * crd q 0 * sigF (crd q 2) * x + 4 * crd q 0 ^ 2 * sigF (crd q 2) := by
      funext x; simp only [QF, upd, crd]; ring
    rw [e]
    have := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul
      (4 * crd q 0 * sigF (crd q 2)))).add_const (4 * crd q 0 ^ 2 * sigF (crd q 2)))
    convert this using 1 <;> first
      | (funext y; (try simp only [Pi.sub_apply, Pi.add_apply, id]); ring)
      | (norm_num <;> ring)
  · have := ((hasDerivAt_id x).const_mul 2).sub_const (4 * crd q 0 * sigF (crd q 2))
    convert this using 1 <;> first
      | (funext y; (try simp only [Pi.sub_apply, Pi.add_apply, id]); ring)
      | (norm_num <;> ring)

theorem QF_line2 (q : P3) (x : ℝ) :
    HasDerivAt (fun x => QF (upd q 2 x)) (4 * (crd q 0 - crd q 1) * crd q 0 * (Real.sin x / 2)) x ∧
      HasDerivAt (fun x => 4 * (crd q 0 - crd q 1) * crd q 0 * (Real.sin x / 2))
        (4 * (crd q 0 - crd q 1) * crd q 0 * (Real.cos x / 2)) x := by
  constructor
  · have e : (fun x => QF (upd q 2 x)) = fun x =>
        crd q 1 ^ 2 + 4 * (crd q 0 - crd q 1) * crd q 0 * sigF x := by
      funext x; simp only [QF, upd, crd]
    rw [e]
    exact ((hasDerivAt_sigF x).const_mul _).const_add _
  · exact (hasDerivAt_sin_half x).const_mul _

/-- `Q` along every coordinate line, with `Q'/2 = numG` and `Q''/2 = numH`. -/
theorem QF_line (q : P3) (i : Fin 3) : ∃ Q1 Q2 : ℝ → ℝ,
    (∀ x, HasDerivAt (fun x => QF (upd q i x)) (Q1 x) x) ∧ (∀ x, HasDerivAt Q1 (Q2 x) x) ∧
      (∀ x, Q1 x / 2 = numG i (upd q i x)) ∧ (∀ x, Q2 x / 2 = numH i (upd q i x)) := by
  fin_cases i
  · refine ⟨fun x => 4 * sigF (crd q 2) * (2 * x - crd q 1), fun _ => 8 * sigF (crd q 2),
      fun x => (QF_line0 q x).1, fun x => (QF_line0 q x).2, fun x => ?_, fun x => ?_⟩
    · show _ = numG 0 (upd q 0 x)
      simp only [numG, upd, crd]; ring
    · show _ = numH 0 (upd q 0 x)
      simp only [numH, upd, crd]; ring
  · refine ⟨fun x => 2 * x - 4 * crd q 0 * sigF (crd q 2), fun _ => 2,
      fun x => (QF_line1 q x).1, fun x => (QF_line1 q x).2, fun x => ?_, fun x => ?_⟩
    · show _ = numG 1 (upd q 1 x)
      simp only [numG, upd, crd]; ring
    · show _ = numH 1 (upd q 1 x)
      simp only [numH]; norm_num
  · refine ⟨fun x => 4 * (crd q 0 - crd q 1) * crd q 0 * (Real.sin x / 2),
      fun x => 4 * (crd q 0 - crd q 1) * crd q 0 * (Real.cos x / 2),
      fun x => (QF_line2 q x).1, fun x => (QF_line2 q x).2, fun x => ?_, fun x => ?_⟩
    · show _ = numG 2 (upd q 2 x)
      simp only [numG, upd, crd]; ring
    · show _ = numH 2 (upd q 2 x)
      simp only [numH, upd, crd]; ring

/-! ## The jet of `d₂₃` -/

theorem d23Jet_v (B : Box α) (T : SC2 α) : (d23Jet B T).v = (d23sqRangeP B T).sqrt := by
  unfold d23Jet; dsimp only; split_ifs <;> rfl

theorem d23_val {B : Box α} (hB : GeomBox B) {q : P3} (hq : q ∈ cbox (boxLo B) (boxHi B)) :
    Encl (d23Jet B (sc2 B.phlo B.phhi)).v (d23F q) := by
  rw [d23Jet_v]
  exact (d23sqRangeP_sound hB (sc2_lo _ _) (sc2_hi _ _) hq).sqrt

/-- The point facts used by the derivative rows. -/
theorem d23_rows_real {B : Box α} (hB : GeomBox B) {p : P3} (hp : p ∈ cbox (boxLo B) (boxHi B))
    (hD : 0 < d23F p) :
    0 ≤ 2 * ((crd p 0 - crd p 1) + crd p 0) * sigF (crd p 2) ∧
    2 * ((crd p 0 - crd p 1) + crd p 0) * sigF (crd p 2) ≤
      2 * Real.sin (crd p 2 / 2) * d23F p ∧
    |crd p 1 - 2 * crd p 0 * sigF (crd p 2)| ≤ d23F p ∧
    0 ≤ (crd p 0 - crd p 1) * crd p 0 * Real.sin (crd p 2) ∧
    (crd p 0 - crd p 1) * crd p 0 * Real.sin (crd p 2) ≤ (crd p 0 - crd p 1) * d23F p := by
  obtain ⟨a0, -, a1, b1, a2, b2⟩ := hB.pt hp
  have hr2 : 0 ≤ crd p 0 - crd p 1 := by linarith [hB.sr]
  have hr3 : 0 ≤ crd p 0 := by linarith [hB.s0, hB.sr]
  have hφ0 : 0 ≤ crd p 2 := hB.p0.trans a2
  have hφπ : crd p 2 ≤ Real.pi := b2.trans hB.ppi
  have hsh := sin_half_nonneg hφ0 hφπ
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
  have hσ := sigF_nonneg (crd p 2)
  have hσ1 := sigF_le_one (crd p 2)
  have hQ0 := QF_nonneg hB hp
  have hdd : d23F p ^ 2 = QF p := Real.sq_sqrt hQ0
  have hd0 : 0 ≤ d23F p := hD.le
  have le_d : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ QF p → y ≤ d23F p := fun y hy h => by
    rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt h
  set r2 := crd p 0 - crd p 1
  set r3 := crd p 0
  set s := crd p 1
  have eQ : QF p = s ^ 2 + 4 * r2 * r3 * sigF (crd p 2) := rfl
  refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩
  · -- σ (r₂ + r₃) ≤ sin(φ/2) d
    have hs2 : sigF (crd p 2) = Real.sin (crd p 2 / 2) ^ 2 := rfl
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

/-- The rows of the `d₂₃` jet in the certified branch, at a point of the box. -/
theorem d23_rows {B : Box α} (hB : GeomBox B) {p : P3} (hp : p ∈ cbox (boxLo B) (boxHi B))
    (hD : 0 < d23F p) (i : Fin 3) :
    let T := sc2 B.phlo B.phhi
    let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
    let d := (d23sqRangeP B T).sqrt
    let sg := sigRangeP B.phlo B.phhi T
    let R3 := Ival.mkChk B.r3lo B.r3hi true
    let gd : TSPCheckL2.Gap2.MainCell.T3 (Ival α) := ⟨d23G0 r2v R3 sg (sinHalfIvP B.phlo B.phhi T) d,
      d23G1 (Ival.mkChk B.slo B.shi true) R3 sg d, d23G2 r2v R3 (sinIvP B.phlo B.phhi T) d⟩
    let num : Fin 3 → Ival α := fun i =>
      match i with
      | 0 => (Ival.ofInt 4).mul sg
      | 1 => Ival.one
      | 2 => (r2v.mul R3).mul (cosIvP B.phlo B.phhi T)
    Encl (gd.get i) (numG i p / d23F p) ∧
      Encl (divZ ((num i).sub (gd.get i).sqr) d)
        ((numH i p - (numG i p / d23F p) ^ 2) / d23F p) := by
  intro T r2v d sg R3 gd num
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := hB.pt hp
  have hl := sc2_lo (α := α) B.phlo B.phhi
  have hh := sc2_hi (α := α) B.phlo B.phhi
  have hφ0 : 0 ≤ crd p 2 := hB.p0.trans a2
  have hφπ : crd p 2 ≤ Real.pi := b2.trans hB.ppi
  have e3 : Encl R3 (crd p 0) := Encl.mkChk fun _ _ _ => ⟨a0, b0⟩
  have es : Encl (Ival.mkChk B.slo B.shi true) (crd p 1) := Encl.mkChk fun _ _ _ => ⟨a1, b1⟩
  have e2 : Encl r2v (crd p 0 - crd p 1) := e3.sub es
  have esg : Encl sg (sigF (crd p 2)) := sigRangeP_sound hl hh a2 b2 hφ0 hφπ
  have ed : Encl d (d23F p) := (d23sqRangeP_sound hB hl hh hp).sqrt
  have eS := sinIvP_sound hl hh a2 b2
  have eC := cosIvP_sound hl hh a2 b2
  have ehs := sinHalfIvP_sound hl hh a2 b2
  obtain ⟨k0, k1, k2, k3, k4⟩ := d23_rows_real hB hp hD
  have g0 := d23G0_encl e2 e3 esg ehs ed hD k0 (sin_half_nonneg hφ0 hφπ) k1
  have g1 := d23G1_encl es e3 esg ed hD k2
  have g2 := d23G2_encl e2 e3 eS ed hD k3 k4
  have hG : Encl (gd.get i) (numG i p / d23F p) := by
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  refine ⟨hG, divZ_encl (Encl.sub ?_ hG.sqr) ed⟩
  fin_cases i
  · exact ((Encl.ofInt (α := α) 4).mul esg).congr (by simp [numH])
  · exact Encl.one.congr (by simp [numH])
  · exact ((e2.mul e3).mul eC).congr (by simp [numH])

/-- **`d₂₃`**: `JSem2` of the jet of `baseJets` on a box inside the support. -/
theorem d23Jet_sem2 {B : Box α} (hB : GeomBox B) :
    JSem2 (d23Jet B (sc2 B.phlo B.phhi)) d23F (boxLo B) (boxHi B) := by
  refine ⟨fun q hq => d23_val hB hq, continuous_d23F.continuousOn, fun i hi q hq => ?_⟩
  have hv := d23Jet_v B (sc2 B.phlo B.phhi)
  unfold d23Jet at hi ⊢
  dsimp only at hi ⊢
  split_ifs at hi ⊢ with hpos
  · simp only [Bool.and_eq_true] at hpos
    obtain ⟨hdok, hdpos⟩ := hpos
    obtain ⟨-, dl0⟩ := isPos_sound hdpos
    -- `d₂₃ > 0` on the box
    have hD : ∀ p ∈ cbox (boxLo B) (boxHi B), 0 < d23F p := fun p hp =>
      dl0.trans_le ((d23sqRangeP_sound hB (sc2_lo _ _) (sc2_hi _ _) hp).sqrt hdok).2.2.1
    obtain ⟨Q1, Q2, hQ1, hQ2, eG, eH⟩ := QF_line q i
    refine ⟨fun x => Q1 x / (2 * Real.sqrt (QF (upd q i x))),
      fun x => (Q2 x / 2 - (Q1 x / (2 * Real.sqrt (QF (upd q i x)))) ^ 2) /
        Real.sqrt (QF (upd q i x)), fun t ht => ?_⟩
    have hpt : upd q i t ∈ cbox (boxLo B) (boxHi B) := upd_mem_cbox hq (Ioo_subset_Icc_self ht)
    have hDt := hD _ hpt
    have hQt : 0 < QF (upd q i t) := Real.sqrt_pos.1 hDt
    obtain ⟨l1, l2⟩ := sqrt_line hQ1 hQ2 hQt
    have eD1 : Q1 t / (2 * Real.sqrt (QF (upd q i t))) = numG i (upd q i t) / d23F (upd q i t) := by
      rw [← eG t]; unfold d23F; ring
    have eD2 : Q2 t / 2 = numH i (upd q i t) := eH t
    obtain ⟨r1, r2⟩ := d23_rows (α := α) hB hpt hDt i
    refine ⟨l1, l2, ?_, ?_⟩
    · beta_reduce; rw [eD1]; exact r1
    · beta_reduce; rw [eD1, eD2, T3.get_ofFn]
      exact r2
  · exfalso
    rcases hi with h | h <;> simp [bad3_get, badIv] at h

/-! ## `p₂` -/

omit [DirArithModel α] in
theorem baseJets_p2x (L : LevelC α) (B : Box α) :
    (baseJets L B).p2x = jMul 2 (r2J B) (baseJets L B).co := rfl

omit [DirArithModel α] in
theorem baseJets_p2y (L : LevelC α) (B : Box α) :
    (baseJets L B).p2y = jMul 2 (r2J B) (baseJets L B).si := rfl

omit [DirArithModel α] in
theorem baseJets_d23 (L : LevelC α) (B : Box α) :
    (baseJets L B).d23 = d23Jet B (sc2 B.phlo B.phhi) := rfl

/-- **`p₂ₓ = r₂ cos φ`.** -/
theorem p2xJ_sem2 (L : LevelC α) (B : Box α) (hB : BoxOK B) :
    JSem2 (baseJets L B).p2x (fun q => r2F q * Real.cos (crd q 2)) (boxLo B) (boxHi B) := by
  rw [baseJets_p2x]; exact jMul_sem2 (r2J_sem2 B hB) (coJ_sem2 L B)

/-- **`p₂ᵧ = r₂ sin φ`.** -/
theorem p2yJ_sem2 (L : LevelC α) (B : Box α) (hB : BoxOK B) :
    JSem2 (baseJets L B).p2y (fun q => r2F q * Real.sin (crd q 2)) (boxLo B) (boxHi B) := by
  rw [baseJets_p2y]; exact jMul_sem2 (r2J_sem2 B hB) (siJ_sem2 L B)

end MainCell

end

end Gap2

end TSPConstantL2
