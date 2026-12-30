/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainIntegral
import TSPCheckL2.Gap2.MainJet
import TSPConstant.Num.IntervalSound

/-!
# G12 (iv): soundness of `l12Bounds` (`TSPCheckL2/Gap2/MainJet.lean`)

Semantics of a jet `J` for a function `F` on the closed box `[a, b]` of cell coordinates:

* `JSlopes J F a b`: moving coordinate `i` from `q` to `v` inside the box changes `F` by
  `θ (v - qᵢ)` with `θ` enclosed by the gradient row `J.g.get i`;
* `JLine2 J F a b`: every certified second-derivative row `J.h.get i` bounds the second derivative
  of `F` along the lines parallel to coordinate `i` (`Line2`).

With a centre enclosure `fc ∋ F(ctr a b)` and width enclosures `w.get i ∋ bᵢ - aᵢ`, the two ends
of `l12Bounds fc J w pe` are a lower and an upper bound of `∫_{[a,b]} F` when their flags are set
(`l12Bounds_lo`, `l12Bounds_hi`): the gradient rule `grad_rule_of_slopes_lo/hi`, and when `pe`
and the three second-derivative rows are certified also the Peano rule `peano_lo'/hi'`. Neither
theorem needs `ok` flags of the jet beyond those `l12Bounds` tests.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (T3 Jet radStep l12Rad peStep l12Peano l12Mean l12Bounds)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Semantics of a jet -/

/-- First-order semantics of a jet on the closed box `[a, b]`. -/
def JSlopes (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∀ q ∈ cbox a b, ∀ i v, upd q i v ∈ cbox a b →
    ∃ θ, Encl (J.g.get i) θ ∧ F (upd q i v) - F q = θ * (v - crd q i)

/-- Second-order semantics along lines. -/
def JLine2 (J : Jet α) (F : P3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∀ i, (J.h.get i).ok = true → Line2 F a b i (val (J.h.get i).lo) (val (J.h.get i).hi)

/-- A certified gradient row of a jet with slopes on a nonempty box has finite ordered ends. -/
theorem JSlopes.row {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (hS : JSlopes J F a b)
    (hab : ∀ i, a i ≤ b i) (i : Fin 3) (hok : (J.g.get i).ok = true) :
    isFin (J.g.get i).lo = true ∧ isFin (J.g.get i).hi = true ∧
      val (J.g.get i).lo ≤ val (J.g.get i).hi := by
  have hc := ctr_mem_cbox hab
  obtain ⟨θ, hθ, -⟩ := hS _ hc i (crd (ctr a b) i) (by rw [upd_crd_self]; exact hc)
  obtain ⟨h1, h2, h3, h4⟩ := hθ hok
  exact ⟨h1, h2, h3.trans h4⟩

/-- Certified gradient rows give real slopes. -/
theorem JSlopes.slopes {J : Jet α} {F : P3 → ℝ} {a b : Fin 3 → ℝ} (hS : JSlopes J F a b)
    (hok : ∀ i, (J.g.get i).ok = true) :
    Slopes F a b (fun i => val (J.g.get i).lo) (fun i => val (J.g.get i).hi) := by
  intro q hq i v hv
  obtain ⟨θ, hθ, he⟩ := hS q hq i v hv
  obtain ⟨-, -, h3, h4⟩ := hθ (hok i)
  exact ⟨θ, ⟨h3, h4⟩, he⟩

/-- Slopes on a box hold on every sub-box. -/
theorem JSlopes.mono {J : Jet α} {F : P3 → ℝ} {a b a' b' : Fin 3 → ℝ} (hS : JSlopes J F a b)
    (h : cbox a' b' ⊆ cbox a b) : JSlopes J F a' b' :=
  fun q hq i v hv => hS q (h hq) i v (h hv)

/-! ## The gradient radius -/

omit [DirArithModel α] in
theorem radStep_flag {e : α} {acc : α × Bool} {gi wi : Ival α}
    (h : (radStep e acc gi wi).2 = true) : acc.2 = true ∧ gi.ok = true ∧ wi.ok = true := by
  unfold radStep at h
  dsimp only at h
  split_ifs at h <;> simp only [Bool.and_eq_true] at h <;> tauto

theorem radStep_spec {e : α} (he : isFin e = true) (he8 : (1 : ℝ) / 8 ≤ val e)
    {acc : α × Bool} {gi wi : Ival α} {s c : ℝ}
    (hacc : isFin acc.1 = true) (hs : s ≤ val acc.1)
    (hg : isFin gi.lo = true ∧ isFin gi.hi = true ∧ val gi.lo ≤ val gi.hi)
    (hw : Encl wi c) (hc : 0 ≤ c) (h : (radStep e acc gi wi).2 = true) :
    isFin (radStep e acc gi wi).1 = true ∧
      s + (val gi.hi - val gi.lo) * c / 8 ≤ val (radStep e acc gi wi).1 := by
  obtain ⟨gl, gh, gle⟩ := hg
  unfold radStep at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hd
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, -⟩, h4⟩ := h
    refine ⟨hacc, ?_⟩
    have h5 := le_subUp gi.hi gi.lo gh gl h4
    have h6 := (isNonpos_sound hd).2
    have : (val gi.hi - val gi.lo) * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hc
    linarith
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hwo⟩, hfd⟩, hm1⟩, hm2⟩, hacc'⟩ := h
    refine ⟨hacc', ?_⟩
    have hd' := le_subUp gi.hi gi.lo gh gl hfd
    have hwh := hw.le_hi hwo
    have fwh := hw.fin_hi hwo
    have k1 := le_mulUp_of_le hfd fwh hm1 (sub_nonneg.2 gle) hc hd' hwh
    have k2 := le_mulUp_of_le hm1 he hm2 (mul_nonneg (sub_nonneg.2 gle) hc) (by norm_num) k1 he8
    have k3 := le_addUp_of_le hacc hm2 hacc' hs k2
    linarith

theorem l12Rad_spec {J : Jet α} {w : T3 (Ival α)} {c : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hw : ∀ i, Encl (w.get i) (c i))
    (hg : ∀ i, (J.g.get i).ok = true → isFin (J.g.get i).lo = true ∧
      isFin (J.g.get i).hi = true ∧ val (J.g.get i).lo ≤ val (J.g.get i).hi)
    (h : (l12Rad J w).2 = true) :
    (∀ i, (J.g.get i).ok = true) ∧ isFin (l12Rad J w).1 = true ∧
      ∑ i, (val (J.g.get i).hi - val (J.g.get i).lo) * c i / 8 ≤ val (l12Rad J w).1 := by
  unfold l12Rad at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h3, hz⟩, he⟩ := h
  obtain ⟨fz, vz⟩ := isNonneg_sound hz
  have he8 : (1 : ℝ) / 8 ≤ val (ofDyadicUp 1 3 : α) := by
    have := le_ofDyadicUp (α := α) 1 3 he
    norm_num at this ⊢
    exact this
  obtain ⟨h2, go2, -⟩ := radStep_flag h3
  obtain ⟨h1, go1, -⟩ := radStep_flag h2
  obtain ⟨-, go0, -⟩ := radStep_flag h1
  have ok : ∀ i, (J.g.get i).ok = true := by
    intro i; fin_cases i
    · exact go0
    · exact go1
    · exact go2
  refine ⟨ok, ?_⟩
  obtain ⟨f1, v1⟩ := radStep_spec he he8 (s := 0) fz vz (hg 0 go0) (hw 0) (hc 0) h1
  obtain ⟨f2, v2⟩ := radStep_spec he he8 f1 v1 (hg 1 go1) (hw 1) (hc 1) h2
  obtain ⟨f3, v3⟩ := radStep_spec he he8 f2 v2 (hg 2 go2) (hw 2) (hc 2) h3
  refine ⟨f3, ?_⟩
  rw [Fin.sum_univ_three]
  refine le_of_eq_of_le ?_ v3
  ring

/-! ## The Peano terms -/

omit [DirArithModel α] in
theorem peStep_flag {acc : (α × α) × Bool} {wi Fi : Ival α} (h : (peStep acc wi Fi).2 = true) :
    acc.2 = true := by
  unfold peStep at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem peStep_spec {acc : (α × α) × Bool} {wi Fi : Ival α} {sl su c : ℝ}
    (hl : isFin acc.1.1 = true) (hu : isFin acc.1.2 = true) (hsl : val acc.1.1 ≤ sl)
    (hsu : su ≤ val acc.1.2) (hw : Encl wi c) (hc : 0 ≤ c) (h : (peStep acc wi Fi).2 = true) :
    isFin (peStep acc wi Fi).1.1 = true ∧ isFin (peStep acc wi Fi).1.2 = true ∧
      val (peStep acc wi Fi).1.1 ≤ sl + c ^ 2 / 24 * val Fi.lo ∧
      su + c ^ 2 / 24 * val Fi.hi ≤ val (peStep acc wi Fi).1.2 := by
  unfold peStep at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hao⟩, hbo⟩, hlo'⟩, hhi'⟩ := h
  have hh : Encl (Ival.mkChk (divDn (mulDn wi.lo wi.lo) (ofIntUp 24))
      (divUp (mulUp wi.hi wi.hi) (ofIntDn 24)) (wi.ok && isNonneg wi.lo &&
      isFin (mulDn wi.lo wi.lo) && isFin (mulUp wi.hi wi.hi) &&
      isPos (ofIntUp (α := α) 24) && isPos (ofIntDn (α := α) 24))) (c ^ 2 / 24) := by
    apply Encl.mkChk
    intro hok f0 f1
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨hwo, hwl⟩, fs0⟩, fs1⟩, hp24⟩, hp24'⟩ := hok
    obtain ⟨fwl, fwh, wl, wh⟩ := hw hwo
    obtain ⟨fwl', vwl⟩ := isNonneg_sound hwl
    obtain ⟨f24, v24⟩ := isPos_sound hp24
    obtain ⟨f24', v24'⟩ := isPos_sound hp24'
    have u24 := le_val_ofIntUp (α := α) 24 f24
    have d24 := val_ofIntDn_le (α := α) 24 f24'
    push_cast at u24 d24
    constructor
    · have k1 := divDn_le _ _ fs0 f24 v24 f0
      have k2 := mulDn_le_of_le fwl fwl fs0 vwl vwl wl wl
      calc val (divDn (mulDn wi.lo wi.lo) (ofIntUp 24 : α))
          ≤ val (mulDn wi.lo wi.lo) / val (ofIntUp 24 : α) := k1
        _ ≤ (c * c) / val (ofIntUp 24 : α) := div_le_div_of_nonneg_right k2 v24.le
        _ ≤ (c * c) / 24 := div_le_div_of_nonneg_left (mul_nonneg hc hc) (by norm_num) u24
        _ = c ^ 2 / 24 := by ring
    · have k1 := le_divUp _ _ fs1 f24' v24' f1
      have k2 := le_mulUp_of_le fwh fwh fs1 hc hc wh wh
      calc c ^ 2 / 24 = (c * c) / 24 := by ring
        _ ≤ (c * c) / val (ofIntDn 24 : α) :=
          div_le_div_of_nonneg_left (mul_nonneg hc hc) v24' d24
        _ ≤ val (mulUp wi.hi wi.hi) / val (ofIntDn 24 : α) :=
          div_le_div_of_nonneg_right k2 v24'.le
        _ ≤ _ := k1
  have ea := hh.mul (Encl.point Fi.lo)
  have eb := hh.mul (Encl.point Fi.hi)
  obtain ⟨fal, -, al, -⟩ := ea hao
  obtain ⟨-, fbh, -, bh⟩ := eb hbo
  exact ⟨hlo', hhi', addDn_le_of_le hl fal hlo' hsl al, le_addUp_of_le hu fbh hhi' hsu bh⟩

theorem l12Peano_spec {fc : Ival α} {J : Jet α} {w : T3 (Ival α)} {c : Fin 3 → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, Encl (w.get i) (c i)) (hfl : isFin fc.lo = true)
    (hfh : isFin fc.hi = true) (h : (l12Peano fc J w).2 = true) :
    isFin (l12Peano fc J w).1.1 = true ∧ isFin (l12Peano fc J w).1.2 = true ∧
      val (l12Peano fc J w).1.1 ≤ val fc.lo + ∑ i, c i ^ 2 / 24 * val (J.h.get i).lo ∧
      val fc.hi + ∑ i, c i ^ 2 / 24 * val (J.h.get i).hi ≤ val (l12Peano fc J w).1.2 := by
  unfold l12Peano at h ⊢
  have h2 := peStep_flag h
  have h1 := peStep_flag h2
  obtain ⟨a1, b1, c1, d1⟩ := peStep_spec (sl := val fc.lo) (su := val fc.hi) hfl hfh le_rfl le_rfl
    (hw 0) (hc 0) h1
  obtain ⟨a2, b2, c2, d2⟩ := peStep_spec a1 b1 c1 d1 (hw 1) (hc 1) h2
  obtain ⟨a3, b3, c3, d3⟩ := peStep_spec a2 b2 c2 d2 (hw 2) (hc 2) h
  refine ⟨a3, b3, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    have e : val fc.lo + (c 0 ^ 2 / 24 * val (J.h.get 0).lo + c 1 ^ 2 / 24 * val (J.h.get 1).lo +
        c 2 ^ 2 / 24 * val (J.h.get 2).lo) = val fc.lo + c 0 ^ 2 / 24 * val J.h.x.lo +
        c 1 ^ 2 / 24 * val J.h.y.lo + c 2 ^ 2 / 24 * val J.h.z.lo := by
      simp only [T3.get]; ring
    rw [e]; exact c3
  · rw [Fin.sum_univ_three]
    have e : val fc.hi + (c 0 ^ 2 / 24 * val (J.h.get 0).hi + c 1 ^ 2 / 24 * val (J.h.get 1).hi +
        c 2 ^ 2 / 24 * val (J.h.get 2).hi) = val fc.hi + c 0 ^ 2 / 24 * val J.h.x.hi +
        c 1 ^ 2 / 24 * val J.h.y.hi + c 2 ^ 2 / 24 * val J.h.z.hi := by
      simp only [T3.get]; ring
    rw [e]; exact d3

/-! ## The mean value and the integral -/

theorem vol_nonneg' {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) : 0 ≤ vol a b := by
  unfold vol
  exact mul_nonneg (mul_nonneg (by linarith [hab 0]) (by linarith [hab 1])) (by linarith [hab 2])

omit [DirArithModel α] in
theorem hOk_all {J : Jet α} (hx : J.h.x.ok = true) (hy : J.h.y.ok = true) (hz : J.h.z.ok = true) :
    ∀ i, (J.h.get i).ok = true := by
  intro i; fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- **Lower end of `l12Mean`**: `vol · p ≤ ∫ F`. -/
theorem l12Mean_lo {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : T3 (Ival α)} {pe : Bool}
    (hfc : Encl fc (F (ctr a b))) (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : JSlopes J F a b) (hP : pe = true → (∀ i, a i < b i) ∧ JLine2 J F a b)
    (h : (l12Mean fc J w pe).1.2 = true) (hf : isFin (l12Mean fc J w pe).1.1 = true) :
    vol a b * val (l12Mean fc J w pe).1.1 ≤ ∫ q in cbox a b, F q := by
  have hv := vol_nonneg' hab
  have hc : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.2 (hab i)
  have h0 : (fc.ok && (l12Rad J w).2) = true := by
    by_contra hn
    simp only [Bool.not_eq_true] at hn
    simp [l12Mean, hn] at h
  simp only [Bool.and_eq_true] at h0
  obtain ⟨hfo, hr⟩ := h0
  obtain ⟨fl, fh, vl, vh⟩ := hfc hfo
  obtain ⟨gok, fr, vr⟩ := l12Rad_spec hc hw (fun i => hS.row hab i) hr
  have G := grad_rule_of_slopes_lo hab (hS.slopes gok) (le_refl (F (ctr a b)))
  have gradL : isFin (subDn fc.lo (l12Rad J w).1) = true →
      vol a b * val (subDn fc.lo (l12Rad J w).1) ≤ ∫ q in cbox a b, F q := fun hf => by
    have k := subDn_le_of_le fl fr hf le_rfl le_rfl
    have : val fc.lo - val (l12Rad J w).1 ≤ F (ctr a b) -
        ∑ i, (val (J.g.get i).hi - val (J.g.get i).lo) * (b i - a i) / 8 := by linarith
    exact (mul_le_mul_of_nonneg_left (k.trans this) hv).trans G
  unfold l12Mean at hf ⊢
  simp only [hfo, hr, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  by_cases h1 : (pe && J.h.x.ok && J.h.y.ok && J.h.z.ok) = true
  · by_cases h2 : (l12Peano fc J w).2 = true
    · by_cases h3 : le (subDn fc.lo (l12Rad J w).1) (l12Peano fc J w).1.1 = true
      · simp only [h1, h2, h3, ↓reduceIte] at hf ⊢
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨⟨hpe, hx⟩, hy⟩, hz⟩ := h1
        obtain ⟨hlt, hL⟩ := hP hpe
        obtain ⟨-, -, pl, -⟩ := l12Peano_spec hc hw fl fh h2
        have P := peano_lo' hlt (continuousOn_of_slopes (hS.slopes gok))
          (fun i => hL i (hOk_all hx hy hz i)) vl
        exact (mul_le_mul_of_nonneg_left pl hv).trans P
      · simp only [Bool.not_eq_true] at h3
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact gradL hf
    · simp only [Bool.not_eq_true] at h2
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact gradL hf
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact gradL hf

/-- **Upper end of `l12Mean`**: `∫ F ≤ vol · p`. -/
theorem l12Mean_hi {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : T3 (Ival α)} {pe : Bool}
    (hfc : Encl fc (F (ctr a b))) (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : JSlopes J F a b) (hP : pe = true → (∀ i, a i < b i) ∧ JLine2 J F a b)
    (h : (l12Mean fc J w pe).2.2 = true) (hf : isFin (l12Mean fc J w pe).2.1 = true) :
    ∫ q in cbox a b, F q ≤ vol a b * val (l12Mean fc J w pe).2.1 := by
  have hv := vol_nonneg' hab
  have hc : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.2 (hab i)
  have h0 : (fc.ok && (l12Rad J w).2) = true := by
    by_contra hn
    simp only [Bool.not_eq_true] at hn
    simp [l12Mean, hn] at h
  simp only [Bool.and_eq_true] at h0
  obtain ⟨hfo, hr⟩ := h0
  obtain ⟨fl, fh, vl, vh⟩ := hfc hfo
  obtain ⟨gok, fr, vr⟩ := l12Rad_spec hc hw (fun i => hS.row hab i) hr
  have G := grad_rule_of_slopes_hi hab (hS.slopes gok) (le_refl (F (ctr a b)))
  have gradU : isFin (addUp fc.hi (l12Rad J w).1) = true →
      ∫ q in cbox a b, F q ≤ vol a b * val (addUp fc.hi (l12Rad J w).1) := fun hf => by
    have k := le_addUp_of_le fh fr hf le_rfl le_rfl
    have : F (ctr a b) + ∑ i, (val (J.g.get i).hi - val (J.g.get i).lo) * (b i - a i) / 8 ≤
        val fc.hi + val (l12Rad J w).1 := by linarith
    exact G.trans (mul_le_mul_of_nonneg_left (this.trans k) hv)
  unfold l12Mean at hf ⊢
  simp only [hfo, hr, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  by_cases h1 : (pe && J.h.x.ok && J.h.y.ok && J.h.z.ok) = true
  · by_cases h2 : (l12Peano fc J w).2 = true
    · by_cases h3 : le (l12Peano fc J w).1.2 (addUp fc.hi (l12Rad J w).1) = true
      · simp only [h1, h2, h3, ↓reduceIte] at hf ⊢
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨⟨hpe, hx⟩, hy⟩, hz⟩ := h1
        obtain ⟨hlt, hL⟩ := hP hpe
        obtain ⟨-, -, -, pu⟩ := l12Peano_spec hc hw fl fh h2
        have P := peano_hi' hlt (continuousOn_of_slopes (hS.slopes gok))
          (fun i => hL i (hOk_all hx hy hz i)) vh
        exact P.trans (mul_le_mul_of_nonneg_left pu hv)
      · simp only [Bool.not_eq_true] at h3
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact gradU hf
    · simp only [Bool.not_eq_true] at h2
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact gradU hf
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact gradU hf

/-! ## `l12Bounds` -/

theorem vol_encl {a b : Fin 3 → ℝ} {w : T3 (Ival α)} (hw : ∀ i, Encl (w.get i) (b i - a i)) :
    Encl ((w.x.mul w.y).mul w.z) (vol a b) :=
  ((hw 0).mul (hw 1)).mul (hw 2)

/-- **`l12Bounds`, lower end**: a certified lower end bounds `∫_{[a,b]} F` from below. -/
theorem l12Bounds_lo {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : T3 (Ival α)} {pe : Bool}
    (hfc : Encl fc (F (ctr a b))) (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : JSlopes J F a b) (hP : pe = true → (∀ i, a i < b i) ∧ JLine2 J F a b)
    (h : (l12Bounds fc J w pe).1.2 = true) :
    val (l12Bounds fc J w pe).1.1 ≤ ∫ q in cbox a b, F q := by
  unfold l12Bounds at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hL, hp⟩, hfp⟩ := h
  have M := l12Mean_lo hab hfc hw hS hP hp hfp
  have E := (vol_encl hw).mul (Encl.point (l12Mean fc J w pe).1.1)
  exact (E hL).2.2.1.trans M

/-- **`l12Bounds`, upper end**: a certified upper end bounds `∫_{[a,b]} F` from above. -/
theorem l12Bounds_hi {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : T3 (Ival α)} {pe : Bool}
    (hfc : Encl fc (F (ctr a b))) (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : JSlopes J F a b) (hP : pe = true → (∀ i, a i < b i) ∧ JLine2 J F a b)
    (h : (l12Bounds fc J w pe).2.2 = true) :
    ∫ q in cbox a b, F q ≤ val (l12Bounds fc J w pe).2.1 := by
  unfold l12Bounds at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hU, hp⟩, hfp⟩ := h
  have M := l12Mean_hi hab hfc hw hS hP hp hfp
  have E := (vol_encl hw).mul (Encl.point (l12Mean fc J w pe).2.1)
  exact M.trans (E hU).2.2.2

end MainCell

end

end Gap2

end TSPConstantL2
