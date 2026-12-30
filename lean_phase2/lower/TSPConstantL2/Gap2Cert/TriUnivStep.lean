/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivSound

/-!
# G12 (iii), code 5: the interval steps of `_core_univ` and **`univG_sound`**

* `arcL_eq`: `L = max(0, min(a + b - |Δₘ|, 2 min(a, b)))`;
* `univStep_sound`: one interval `m` of the arc set (length and `2 sin(L/2) R(μ) u`);
* `univCirc_sound`: the three intervals `m = -1, 0, 1`;
* **`univG_sound`**: every entry of `univG B` encloses the partial derivative `gradT x i c` of the
  area at every configuration `x` of the box.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 ltC clampIv clampLo pairB allPairB allPairG wOf uOf delOf nxt prv
  univStep univD univCirc univG boxOk tSinIv tCosIv two halfIv twoPiIv badI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The length of an interval -/

theorem arc_width (E a b : ℝ) :
    min (E + a) b - max (E - a) (-b) = min (a + b - |E|) (2 * min a b) := by
  rw [abs_eq_max_neg]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem arcL_eq (Δ a b : ℝ) (m : ℤ) :
    arcL Δ a b m = max 0 (min (a + b - |Δ + 2 * Real.pi * m|) (2 * min a b)) := by
  unfold arcL
  rw [← max_sub_sub_right, sub_self]
  congr 1
  unfold arcLo arcHi
  exact arc_width _ _ _

theorem arcL_nonneg (Δ a b : ℝ) (m : ℤ) : 0 ≤ arcL Δ a b m := by
  rw [arcL_eq]; exact le_max_left _ _

theorem arcL_le {Δ a b : ℝ} (m : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    arcL Δ a b m ≤ 2 * min a b := by
  rw [arcL_eq]
  exact max_le (by positivity) (min_le_right _ _)

/-- An empty interval has length `0`, a nonempty one its midpoint inside `[-b, b]`. -/
theorem arcMu_mem {Δ a b : ℝ} (m : ℤ) (h : arcLo Δ a b m ≤ arcHi Δ a b m) :
    arcMu Δ a b m = (arcLo Δ a b m + arcHi Δ a b m) / 2 ∧ -b ≤ arcMu Δ a b m ∧
      arcMu Δ a b m ≤ b := by
  unfold arcMu
  rw [max_eq_right h]
  have h1 : -b ≤ arcLo Δ a b m := le_max_right _ _
  have h2 : arcHi Δ a b m ≤ b := min_le_right _ _
  exact ⟨rfl, by linarith, by linarith⟩

theorem arcL_zero {Δ a b : ℝ} (m : ℤ) (h : arcHi Δ a b m ≤ arcLo Δ a b m) : arcL Δ a b m = 0 := by
  unfold arcL; rw [max_eq_left h, sub_self]

theorem arcV_zero {Δ a b ux uy : ℝ} {m : ℤ} (h : arcL Δ a b m = 0) (c : Fin 3) :
    arcV Δ a b ux uy c m = 0 := by
  unfold arcV; rw [h]; split_ifs <;> simp

/-! ## Helpers -/

theorem encl_halfIv : Encl (halfIv : Ival α) (1 / 2) :=
  (Encl.ofDyadic (α := α) 1 1).congr (by norm_num)

theorem tCosIv_lo (lo hi : α) : Encl (tCosIv lo hi) (Real.cos (val lo)) := by
  by_cases h : val lo ≤ val hi
  · exact tCosIv_sound le_rfl h
  · unfold tCosIv
    rw [if_pos]
    · exact tPm1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _)
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      right
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact h (leFin_sound hc).2.2

theorem tSinIv_lo (lo hi : α) : Encl (tSinIv lo hi) (Real.sin (val lo)) := by
  by_cases h : val lo ≤ val hi
  · exact tSinIv_sound le_rfl h
  · unfold tSinIv
    rw [if_pos]
    · exact tPm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      right
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact h (leFin_sound hc).2.2

/-! ## One interval -/

/-- **One interval of the arc set.** -/
theorem univStep_sound {D a b ux uy : Ival α} {Δ A Bv Ux Uy : ℝ} (hD : Encl D Δ) (ha : Encl a A)
    (hb : Encl b Bv) (hux : Encl ux Ux) (huy : Encl uy Uy) (hA0 : 0 ≤ A) (hAp : A ≤ Real.pi)
    (hB0 : 0 ≤ Bv) (hBp : Bv ≤ Real.pi)
    {acc : Ival α × Ival α × Ival α} {s0 s1 s2 : ℝ} (h0 : Encl acc.1 s0) (h1 : Encl acc.2.1 s1)
    (h2 : Encl acc.2.2 s2) (m : ℤ) :
    Encl (univStep D a b ux uy acc m).1 (s0 + arcV Δ A Bv Ux Uy 2 m) ∧
      Encl (univStep D a b ux uy acc m).2.1 (s1 + arcV Δ A Bv Ux Uy 0 m) ∧
      Encl (univStep D a b ux uy acc m).2.2 (s2 + arcV Δ A Bv Ux Uy 1 m) := by
  have hp := Real.pi_pos
  have hE : Encl (if m = 0 then D else D.add ((Ival.ofInt m).mul twoPiIv))
      (Δ + 2 * Real.pi * m) := by
    split_ifs with hm
    · subst hm; exact hD.congr (by simp)
    · exact (hD.add ((Encl.ofInt (α := α) m).mul twoPiIv_encl)).congr (by ring)
  have hL0 := arcL_nonneg Δ A Bv m
  have hL2 := arcL_le (Δ := Δ) m hA0 hB0
  have v2 : arcV Δ A Bv Ux Uy 2 m = arcL Δ A Bv m := by unfold arcV; simp
  unfold univStep
  dsimp only
  generalize (if m = 0 then D else D.add ((Ival.ofInt m).mul twoPiIv)) = E at hE ⊢
  have hs := (ha.add hb).sub hE.abs
  have hc : Encl (Ival.max Ival.zero (Ival.min ((a.add b).sub E.abs) (two.mul (Ival.min a b))))
      (arcL Δ A Bv m) :=
    (Encl.zero.max (hs.min (encl_two.mul (ha.min hb)))).congr (arcL_eq Δ A Bv m).symm
  generalize Ival.max Ival.zero (Ival.min ((a.add b).sub E.abs) (two.mul (Ival.min a b))) = c at hc ⊢
  by_cases hskip : (c.ok && isNonpos c.hi) = true
  · rw [if_pos hskip]
    simp only [Bool.and_eq_true] at hskip
    have hz : arcL Δ A Bv m = 0 := by
      have := hc.le_hi hskip.1
      linarith [(isNonpos_sound hskip.2).2]
    rw [arcV_zero hz, arcV_zero hz, arcV_zero hz, add_zero, add_zero, add_zero]
    exact ⟨h0, h1, h2⟩
  rw [if_neg hskip]
  have hb0 : Encl (Ival.max (E.sub a) b.neg) (arcLo Δ A Bv m) := (hE.sub ha).max hb.neg
  have hb1 : Encl (Ival.min (E.add a) b) (arcHi Δ A Bv m) := (hE.add ha).min hb
  have hmid := (hb0.add hb1).mul (encl_halfIv (α := α))
  set mu := clampIv (((Ival.max (E.sub a) b.neg).add (Ival.min (E.add a) b)).mul halfIv)
    (neg b.hi) b.hi with hmudef
  by_cases hok : (mu.ok && c.ok && b.ok) = true
  swap
  · rw [if_pos (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hok)]
    exact ⟨h0.add (hc.congr v2.symm), Encl.of_not_ok rfl, Encl.of_not_ok rfl⟩
  rw [if_neg (by rw [hok]; decide)]
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hmuo, hco⟩, hbo⟩ := hok
  -- the midpoint of a nonempty interval lies in `mu`
  have hmu : arcLo Δ A Bv m ≤ arcHi Δ A Bv m → Encl mu (arcMu Δ A Bv m) := by
    intro hne
    obtain ⟨e, l1, l2⟩ := arcMu_mem m hne
    rw [hmudef]
    refine clampIv_encl (hmid.congr (by rw [e]; ring)) (fun hf => ?_) (fun _ => ?_)
    · rw [(val_neg _ (hb.fin_hi hbo)).2]; linarith [hb.le_hi hbo]
    · linarith [hb.le_hi hbo]
  by_cases hlt : ltC mu.hi mu.lo = true
  · rw [if_pos hlt]
    have hz : arcL Δ A Bv m = 0 := by
      rcases le_or_gt (arcLo Δ A Bv m) (arcHi Δ A Bv m) with hne | hne
      · exfalso
        obtain ⟨-, -, l1, l2⟩ := hmu hne hmuo
        linarith [(ltC_sound hlt).2.2]
      · exact arcL_zero m hne.le
    rw [arcV_zero hz 0, arcV_zero hz 1, add_zero, add_zero]
    exact ⟨h0.add (hc.congr v2.symm), h1, h2⟩
  rw [if_neg hlt]
  dsimp only
  -- `sin (L/2)`
  have hch : Encl (c.mul halfIv) (arcL Δ A Bv m / 2) := (hc.mul encl_halfIv).congr (by ring)
  have hs2 : Encl (if (c.mul halfIv).ok then clampLo (tSinIv (c.mul halfIv).lo (c.mul halfIv).hi) zeroDn
      else badI) (Real.sin (arcL Δ A Bv m / 2)) := by
    split_ifs with hcho
    · refine clampLo_encl (tSinIv_sound (hch.lo_le hcho) (hch.le_hi hcho)) fun hf => ?_
      exact (val_zeroDn_le hf).trans
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [min_le_left A Bv]))
    · exact Encl.of_not_ok rfl
  have hf := encl_two.mul hs2
  -- the angle of the cosine and sine enclosures
  set μ : ℝ := if arcLo Δ A Bv m ≤ arcHi Δ A Bv m then arcMu Δ A Bv m else val mu.lo with hμ
  have hcm : Encl (tCosIv mu.lo mu.hi) (Real.cos μ) := by
    rw [hμ]; split_ifs with hne
    · obtain ⟨-, -, l1, l2⟩ := hmu hne hmuo
      exact tCosIv_sound l1 l2
    · exact tCosIv_lo _ _
  have hsm : Encl (tSinIv mu.lo mu.hi) (Real.sin μ) := by
    rw [hμ]; split_ifs with hne
    · obtain ⟨-, -, l1, l2⟩ := hmu hne hmuo
      exact tSinIv_sound l1 l2
    · exact tSinIv_lo _ _
  have hvx := (hcm.mul hux).sub (hsm.mul huy)
  have hvy := (hcm.mul huy).add (hsm.mul hux)
  have key : ∀ c : Fin 3, c.val ≠ 2 →
      arcV Δ A Bv Ux Uy c m = 2 * Real.sin (arcL Δ A Bv m / 2) *
        (if c.val = 0 then Real.cos μ * Ux - Real.sin μ * Uy else Real.cos μ * Uy + Real.sin μ * Ux) := by
    intro c hc2
    rcases le_or_gt (arcLo Δ A Bv m) (arcHi Δ A Bv m) with hne | hne
    · have : μ = arcMu Δ A Bv m := by rw [hμ, if_pos hne]
      rw [this]
      unfold arcV
      split_ifs with e0 e1
      · ring
      · ring
      · exfalso; have := c.isLt; omega
    · have hz := arcL_zero m hne.le
      rw [arcV_zero hz, hz]; simp
  refine ⟨h0.add (hc.congr v2.symm), ?_, ?_⟩
  · refine (h1.add (hf.mul hvx)).congr ?_
    rw [key 0 (by decide)]; simp only [Fin.val_zero, if_true]
  · refine (h2.add (hf.mul hvy)).congr ?_
    rw [key 1 (by decide)]; simp

/-- **The three intervals of circle `i`.** -/
theorem univCirc_sound {D a b ux uy : Ival α} {Δ A Bv Ux Uy : ℝ} (hD : Encl D Δ) (ha : Encl a A)
    (hb : Encl b Bv) (hux : Encl ux Ux) (huy : Encl uy Uy) (hA0 : 0 ≤ A) (hAp : A ≤ Real.pi)
    (hB0 : 0 ≤ Bv) (hBp : Bv ≤ Real.pi) :
    let R := [-1, 0, 1].foldl (univStep D a b ux uy) (Ival.zero, Ival.zero, Ival.zero)
    Encl R.1 (arcV Δ A Bv Ux Uy 2 (-1) + arcV Δ A Bv Ux Uy 2 0 + arcV Δ A Bv Ux Uy 2 1) ∧
      Encl R.2.1 (arcV Δ A Bv Ux Uy 0 (-1) + arcV Δ A Bv Ux Uy 0 0 + arcV Δ A Bv Ux Uy 0 1) ∧
      Encl R.2.2 (arcV Δ A Bv Ux Uy 1 (-1) + arcV Δ A Bv Ux Uy 1 0 + arcV Δ A Bv Ux Uy 1 1) := by
  intro R
  simp only [R, List.foldl_cons, List.foldl_nil]
  have st := fun {acc : Ival α × Ival α × Ival α} {s0 s1 s2 : ℝ} (h0 : Encl acc.1 s0)
      (h1 : Encl acc.2.1 s1) (h2 : Encl acc.2.2 s2) (m : ℤ) =>
    univStep_sound hD ha hb hux huy hA0 hAp hB0 hBp h0 h1 h2 m
  obtain ⟨p0, p1, p2⟩ := st (acc := (Ival.zero, Ival.zero, Ival.zero)) Encl.zero Encl.zero
    Encl.zero (-1)
  obtain ⟨q0, q1, q2⟩ := st (acc := univStep D a b ux uy (Ival.zero, Ival.zero, Ival.zero) (-1))
    p0 p1 p2 0
  obtain ⟨r0, r1, r2⟩ := st (acc := univStep D a b ux uy
    (univStep D a b ux uy (Ival.zero, Ival.zero, Ival.zero) (-1)) 0) q0 q1 q2 1
  exact ⟨r0.congr (by ring), r1.congr (by ring), r2.congr (by ring)⟩

/-! ## `univG` -/

/-- The component `c` of the arc data `(L, nₓ, n_y)`. -/
def uc (c : Fin 3) (A : Ival α × Ival α × Ival α) : Ival α :=
  if c.val = 0 then A.2.1 else if c.val = 1 then A.2.2 else A.1

/-- **One circle of `univG`.** -/
theorem univI_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (hU : UnivOk B)
    (hpos : ∀ i j : Fin 3, i ≠ j → 0 < cdist x i j) (i : Fin 3)
    (hD : (univD (allPairB B) i).ok = true) (c : Fin 3) :
    Encl ((B.rr i).mul (uc c (univCirc (allPairG B (allPairB B)) i (univD (allPairB B) i))))
      (gradT x i c) := by
  have hdj := hpos i (nxt i) (Ne.symm (nxt_ne i))
  have hdk := hpos i (prv i) (Ne.symm (prv_ne i))
  obtain ⟨Δ, hΔe, hΔ, hcos, hsin⟩ := univD_sound hx hU i hdj hdk hD
  obtain ⟨-, -, -, -, ej⟩ := orEnclU_of hx hU (Ne.symm (nxt_ne i))
  obtain ⟨-, -, hux, huy, ek⟩ := orEnclU_of hx hU (Ne.symm (prv_ne i))
  obtain ⟨r0, r1, r2⟩ := univCirc_sound hΔe ej ek hux huy (Real.arccos_nonneg _)
    (Real.arccos_le_pi _) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have rpos : ∀ k, 0 < x.rr k := fun k => (hU.2.1 k).trans_le ((hx k 2).lo_le (hU.1 k 2))
  rw [gradT_eq_arc x i c (rpos i) hdj hdk (rpos _).le (rpos _).le hΔ hcos hsin]
  unfold uc univCirc
  fin_cases c
  · exact (hx i 2).mul r1
  · exact (hx i 2).mul r2
  · exact (hx i 2).mul r0

/-- **`univG` encloses the partial derivatives of the area** at every configuration of the box. -/
theorem univG_sound {B G : V9 (Ival α)} (hG : univG B = some G) {x : V9 ℝ} (hx : InBox B x)
    (i c : Fin 3) : Encl (G.ent i c) (gradT x i c) := by
  unfold univG at hG
  dsimp only at hG
  split_ifs at hG with h1 h2 h3 h4 h5
  simp only [Option.some.injEq] at hG
  subst hG
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1 h2 h3 h4 h5
  have hok : ∀ i c : Fin 3, (B.ent i c).ok = true := by
    intro i c
    unfold boxOk at h2
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at h2
    exact h2 i c
  have hr : ∀ i : Fin 3, 0 < val (B.rr i).lo := by
    intro i
    obtain ⟨⟨a0, a1⟩, a2⟩ := h1
    fin_cases i
    · exact (isPos_sound a0).2
    · exact (isPos_sound a1).2
    · exact (isPos_sound a2).2
  have hU : UnivOk B := by
    refine ⟨hok, hr, fun i j hij => ?_⟩
    obtain ⟨⟨d0, d1⟩, d2⟩ := h3
    obtain ⟨⟨o0, o1⟩, o2⟩ := h4
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨o0, (isPos_sound d0).2⟩
    · exact ⟨o1, (isPos_sound d1).2⟩
    · exact ⟨o2, (isPos_sound d2).2⟩
  have hpos : ∀ i j : Fin 3, i ≠ j → 0 < cdist x i j := by
    have lt : ∀ i j : Fin 3, i < j → 0 < cdist x i j := fun i j hij =>
      (hU.2.2 i j hij).2.trans_le ((pairB_sound hx i j).2.2.lo_le (hU.2.2 i j hij).1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt i j h
    · rw [cdist_comm]; exact lt j i h
  obtain ⟨⟨D0, D1⟩, D2⟩ := h5
  rw [ent_ofFn9]
  have e : ∀ i : Fin 3, (univD (allPairB B) i).ok = true := by
    intro i; fin_cases i
    · exact D0
    · exact D1
    · exact D2
  have := univI_sound hx hU hpos i (e i) c
  fin_cases i <;> fin_cases c <;> exact this

end T3

end Gap2

end

end TSPConstantL2
