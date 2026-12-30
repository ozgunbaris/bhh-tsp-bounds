/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivShift
import TSPConstantL2.Gap2Cert.TriUnivTrig
import TSPConstantL2.Gap2Cert.TriGradCert

/-!
# G12 (iii), code 5: soundness of `univG` (`_core_univ`)

* `gamBox_sound_pos`, `orEnclU_of`: the unit vectors and half-angles of the pairs on a box with
  positive radii and distances (no crossing needed);
* `atan2Iv_sound_rng`: `atan2Iv` encloses a polar angle in `(-π, 3π/2)`;
* `univD_sound`: `Δᵢ` with `cos Δ = uₖ·uⱼ`, `sin Δ = uₖ × uⱼ`;
* `univStep_sound`, `univCirc_sound`: the three intervals of the arc set (`arcV`);
* **`univG_sound`**: on a box with `univG B = some G`, every entry encloses `gradT x i c`, the partial
  derivative of the area (`hasDerivAt_triArea_coord`, `gradT_eq_arc`).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 ltC cornerIv clampIv clampLo clampHi minA maxA sgnI unitComp
  gamBox aBox hBox PairB PairG pairB pairG allPairB allPairG wOf uOf delOf nxt prv atanIv quotIv
  atan2Iv univStep univD univCirc univG boxOk tSinIv tCosIv two halfIv twoPiIv halfPiIv badI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Pair data on a box of positive radii and distances -/

/-- Valid intervals with positive lower ends. -/
def BoxPos (d ri rj : Ival α) : Prop :=
  d.ok = true ∧ ri.ok = true ∧ rj.ok = true ∧ 0 < val d.lo ∧ 0 < val ri.lo ∧ 0 < val rj.lo

theorem BoxPos.symm {d ri rj : Ival α} (h : BoxPos d ri rj) : BoxPos d rj ri :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- **The corner rule for `γ`** on a box of positive values. -/
theorem gamBox_sound_pos {d ri rj : Ival α} {sB sC : Int} (hc : BoxPos d ri rj)
    (hs3 : sB = 1 ∨ sB = -1 ∨ sB = 0) (ht3 : sC = 1 ∨ sC = -1 ∨ sC = 0)
    (hB : SignOn sB (fun x y z => x ^ 2 + z ^ 2 - y ^ 2) d ri rj)
    (hC : SignOn sC (fun x y z => y ^ 2 + z ^ 2 - x ^ 2) d ri rj)
    {D R S : ℝ} (hD : Encl d D) (hR : Encl ri R) (hS : Encl rj S) :
    Encl (gamBox d ri rj sB sC) (trGam D R S) := by
  obtain ⟨hdo, hro, hso, hdl, hrl0, hsl0⟩ := hc
  unfold gamBox
  by_cases hz : (sB != 0 && sC != 0) = true
  swap
  · rw [if_neg hz]; exact gamIv_encl hD hR hS
  rw [if_pos hz]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hDi := iin_of_encl hD hdo
  have hRi := iin_of_encl hR hro
  have hSi := iin_of_encl hS hso
  have dl := iin_lo hD hdo
  have dh := iin_hi hD hdo
  have rl := iin_lo hR hro
  have rh := iin_hi hR hro
  have sl := iin_lo hS hso
  have sh := iin_hi hS hso
  have pD : 0 < D := hdl.trans_le hDi.1
  have pR : 0 < R := hrl0.trans_le hRi.1
  have pS : 0 < S := hsl0.trans_le hSi.1
  have pdl : 0 < val d.lo := hdl
  have pdh : 0 < val d.hi := hdl.trans_le dh.1
  have prl : 0 < val ri.lo := hrl0
  have psl : 0 < val rj.lo := hsl0
  refine cornerIv_encl (gamIv_encl (encl_pt _) (encl_pt _) (encl_pt _))
    (gamIv_encl (encl_pt _) (encl_pt _) (encl_pt _)) ?_ ?_
  · have e1 : trGam D R (val rj.hi) ≤ trGam D R S := trGam_anti_rj pD pR pS.le hSi.2
    rcases hs3 with h | h | h
    · rcases ht3 with h' | h' | h'
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true]
        have e2 := trGam_mono_d pdl hDi.1 pR (hB.1 h _ _ _ dl hRi sh)
        have e3 := trGam_mono_ri pdl prl hRi.1 (hC.1 h' _ _ _ dl rl sh)
        linarith
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true, Int.reduceNeg, Left.neg_pos_iff,
          Int.reduceLT, if_false]
        have e2 := trGam_mono_d pdl hDi.1 pR (hB.1 h _ _ _ dl hRi sh)
        have e3 := trGam_anti_ri pdl pR hRi.2 (hC.2 h' _ _ _ dl rh sh)
        linarith
      · exact absurd h' hz2
    · rcases ht3 with h' | h' | h'
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true, Int.reduceNeg, Left.neg_pos_iff,
          Int.reduceLT, if_false]
        have e2 := trGam_anti_d pD hDi.2 pR (hB.2 h _ _ _ dh hRi sh)
        have e3 := trGam_mono_ri pdh prl hRi.1 (hC.1 h' _ _ _ dh rl sh)
        linarith
      · simp only [h, h', Int.reduceNeg, Int.reduceLT, if_false, gt_iff_lt]
        have e2 := trGam_anti_d pD hDi.2 pR (hB.2 h _ _ _ dh hRi sh)
        have e3 := trGam_anti_ri pdh pR hRi.2 (hC.2 h' _ _ _ dh rh sh)
        linarith
      · exact absurd h' hz2
    · exact absurd h hz1
  · have e1 : trGam D R S ≤ trGam D R (val rj.lo) := trGam_anti_rj pD pR psl.le hSi.1
    rcases hs3 with h | h | h
    · rcases ht3 with h' | h' | h'
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true]
        have e2 := trGam_mono_d pD hDi.2 pR (hB.1 h _ _ _ hDi hRi sl)
        have e3 := trGam_mono_ri pdh pR hRi.2 (hC.1 h' _ _ _ dh hRi sl)
        linarith
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true, Int.reduceNeg, Left.neg_pos_iff,
          Int.reduceLT, if_false]
        have e2 := trGam_mono_d pD hDi.2 pR (hB.1 h _ _ _ hDi hRi sl)
        have e3 := trGam_anti_ri pdh prl hRi.1 (hC.2 h' _ _ _ dh hRi sl)
        linarith
      · exact absurd h' hz2
    · rcases ht3 with h' | h' | h'
      · simp only [h, h', gt_iff_lt, zero_lt_one, if_true, Int.reduceNeg, Left.neg_pos_iff,
          Int.reduceLT, if_false]
        have e2 := trGam_anti_d pdl hDi.1 pR (hB.2 h _ _ _ hDi hRi sl)
        have e3 := trGam_mono_ri pdl pR hRi.2 (hC.1 h' _ _ _ dl hRi sl)
        linarith
      · simp only [h, h', Int.reduceNeg, Int.reduceLT, if_false, gt_iff_lt]
        have e2 := trGam_anti_d pdl hDi.1 pR (hB.2 h _ _ _ hDi hRi sl)
        have e3 := trGam_anti_ri pdl prl hRi.1 (hC.2 h' _ _ _ dl hRi sl)
        linarith
      · exact absurd h' hz2
    · exact absurd h hz1

/-- The half-angles of a pair on a box of positive values. -/
theorem pairG_del_pos {ri rj : Ival α} {P : PairB α} (hc : BoxPos P.d ri rj) {D R S : ℝ}
    (hD : Encl P.d D) (hR : Encl ri R) (hS : Encl rj S) :
    Encl (pairG ri rj P).dij (Real.arccos (trGam D R S)) ∧
      Encl (pairG ri rj P).dji (Real.arccos (trGam D S R)) := by
  have ed : ∀ x, IIn P.d x → Encl P.d x := fun x h => encl_of_iin hD fun _ => h
  have er : ∀ y, IIn ri y → Encl ri y := fun y h => encl_of_iin hR fun _ => h
  have es : ∀ z, IIn rj z → Encl rj z := fun z h => encl_of_iin hS fun _ => h
  have sA := signOn_of (F := ((P.d.sqr.add ri.sqr).sub rj.sqr)) (d := P.d) (ri := ri) (rj := rj)
    (f := fun x y z => x ^ 2 + y ^ 2 - z ^ 2)
    fun x y z hx hy hz => (((ed x hx).sqr.add (er y hy).sqr).sub (es z hz).sqr)
  have sB := signOn_of (F := ((P.d.sqr.add rj.sqr).sub ri.sqr)) (d := P.d) (ri := ri) (rj := rj)
    (f := fun x y z => x ^ 2 + z ^ 2 - y ^ 2)
    fun x y z hx hy hz => (((ed x hx).sqr.add (es z hz).sqr).sub (er y hy).sqr)
  have sC := signOn_of (F := ((ri.sqr.add rj.sqr).sub P.d.sqr)) (d := P.d) (ri := ri) (rj := rj)
    (f := fun x y z => y ^ 2 + z ^ 2 - x ^ 2)
    fun x y z hx hy hz => (((er y hy).sqr.add (es z hz).sqr).sub (ed x hx).sqr)
  have sA' : SignOn (sgnI ((P.d.sqr.add ri.sqr).sub rj.sqr)) (fun x y z => x ^ 2 + z ^ 2 - y ^ 2)
      P.d rj ri :=
    ⟨fun h x y z hx hy hz => sA.1 h x z y hx hz hy, fun h x y z hx hy hz => sA.2 h x z y hx hz hy⟩
  have sC' : SignOn (sgnI ((ri.sqr.add rj.sqr).sub P.d.sqr)) (fun x y z => y ^ 2 + z ^ 2 - x ^ 2)
      P.d rj ri :=
    ⟨fun h x y z hx hy hz => by have := sC.1 h x z y hx hz hy; simp only at this ⊢; linarith,
      fun h x y z hx hy hz => by have := sC.2 h x z y hx hz hy; simp only at this ⊢; linarith⟩
  constructor
  · have h := Lens.acosIv_sound .both
      (gamBox_sound_pos hc (sgnI_cases _) (sgnI_cases _) sB sC hD hR hS)
    rw [← AF.acosIvF_eq] at h
    exact h
  · have h := Lens.acosIv_sound .both
      (gamBox_sound_pos hc.symm (sgnI_cases _) (sgnI_cases _) sA' sC' hD hS hR)
    rw [← AF.acosIvF_eq] at h
    exact h

/-- The oriented data of the pair `(i, j)` used by code 5. -/
def OrEnclU (B : V9 (Ival α)) (x : V9 ℝ) (i j : Fin 3) : Prop :=
  Encl (wOf (allPairB B) i j).1 (x.cx j - x.cx i) ∧ Encl (wOf (allPairB B) i j).2 (x.cy j - x.cy i) ∧
    Encl (uOf (allPairG B (allPairB B)) i j).1 (uX x i j) ∧
    Encl (uOf (allPairG B (allPairB B)) i j).2 (uY x i j) ∧
    Encl (delOf (allPairG B (allPairB B)) i j) (Real.arccos (gamT x i j))

theorem orEnclU_fwd {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (h : BoxPos (pairB B i j).d (B.rr i) (B.rr j))
    (hw : (wOf (allPairB B) i j) = ((pairB B i j).wx, (pairB B i j).wy))
    (hu : (uOf (allPairG B (allPairB B)) i j) =
      ((pairG (B.rr i) (B.rr j) (pairB B i j)).ux, (pairG (B.rr i) (B.rr j) (pairB B i j)).uy))
    (hd : delOf (allPairG B (allPairB B)) i j = (pairG (B.rr i) (B.rr j) (pairB B i j)).dij) :
    OrEnclU B x i j := by
  obtain ⟨w1, w2, w3⟩ := pairB_sound hx i j
  have e1 := pairG_del_pos h w3 (hx i 2) (hx j 2)
  unfold OrEnclU uX uY gamT; rw [hw, hu, hd]
  refine ⟨w1, w2, ?_, ?_, e1.1⟩
  · exact unitComp_sound w1 w2
  · have := unitComp_sound w2 w1
    rwa [add_comm ((x.cy j - x.cy i) ^ 2)] at this

theorem orEnclU_bwd {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i j : Fin 3}
    (h : BoxPos (pairB B j i).d (B.rr j) (B.rr i))
    (hw : (wOf (allPairB B) i j) = ((pairB B j i).wx.neg, (pairB B j i).wy.neg))
    (hu : (uOf (allPairG B (allPairB B)) i j) =
      ((pairG (B.rr j) (B.rr i) (pairB B j i)).ux.neg, (pairG (B.rr j) (B.rr i) (pairB B j i)).uy.neg))
    (hd : delOf (allPairG B (allPairB B)) i j = (pairG (B.rr j) (B.rr i) (pairB B j i)).dji) :
    OrEnclU B x i j := by
  obtain ⟨w1, w2, w3⟩ := pairB_sound hx j i
  have e1 := pairG_del_pos h w3 (hx j 2) (hx i 2)
  unfold OrEnclU uX uY gamT; rw [hw, hu, hd]
  rw [cdist_comm x i j]
  refine ⟨w1.neg.congr (by ring), w2.neg.congr (by ring), ?_, ?_, e1.2⟩
  · exact (unitComp_sound w1 w2).neg.congr (by unfold cdist; ring)
  · have := unitComp_sound w2 w1
    rw [add_comm ((x.cy i - x.cy j) ^ 2)] at this
    exact this.neg.congr (by unfold cdist; ring)

/-- The checks of `univG` on the box. -/
def UnivOk (B : V9 (Ival α)) : Prop :=
  (∀ i c, (B.ent i c).ok = true) ∧ (∀ i, 0 < val (B.rr i).lo) ∧
    (∀ i j : Fin 3, i < j → (pairB B i j).d.ok = true ∧ 0 < val (pairB B i j).d.lo)

theorem orEnclU_of {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (hU : UnivOk B) {i j : Fin 3}
    (hij : i ≠ j) : OrEnclU B x i j := by
  obtain ⟨hok, hpos, hd⟩ := hU
  have bp : ∀ i j : Fin 3, i < j → BoxPos (pairB B i j).d (B.rr i) (B.rr j) := fun i j h =>
    ⟨(hd i j h).1, hok i 2, hok j 2, (hd i j h).2, hpos i, hpos j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply orEnclU_fwd hx (bp _ _ (by decide)) <;> rfl)
    | (apply orEnclU_bwd hx (bp _ _ (by decide)) <;> rfl)

/-! ## The angle `Δ` -/

/-- **`atan2Iv` encloses a polar angle in `(-π, 3π/2)`.** -/
theorem atan2Iv_sound_rng {Y X : Ival α} {y x : ℝ} (hY : Encl Y y) (hX : Encl X x)
    (hok : (atan2Iv Y X).ok = true) :
    0 < x ^ 2 + y ^ 2 ∧ ∃ θ : ℝ, Encl (atan2Iv Y X) θ ∧ |θ| ≤ 2 * Real.pi ∧
      x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  have hp := Real.pi_pos
  have ar : ∀ t : ℝ, |Real.arctan t| ≤ Real.pi / 2 := fun t =>
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  unfold atan2Iv at hok ⊢
  split_ifs at hok ⊢ with h0 h1 h2 h3 h4
  · simp [TSPCheckL2.Gap2.Tri.badI] at hok
  all_goals
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h0
    obtain ⟨hXo, hYo⟩ := h0
  · have hx : 0 < x := (isPos_sound h1).2.trans_le (hX.lo_le hXo)
    refine ⟨by positivity, _, atanIv_sound (quotIv_encl hY hX), ?_, polar_of_pos hx⟩
    linarith [ar (y / x)]
  · have hp' := (isPos_sound h2).2
    rw [(val_neg _ (hX.fin_hi hXo)).2] at hp'
    have hx : 0 < -x := by linarith [hX.le_hi hXo]
    refine ⟨by nlinarith, _, (atanIv_sound (quotIv_encl hY hX)).add Lens.piIv_sound, ?_, ?_⟩
    · have := ar (y / x)
      rw [abs_le] at this ⊢; constructor <;> linarith
    obtain ⟨e1, e2⟩ := polar_of_pos (y := -y) hx
    rw [neg_div_neg_eq, neg_sq, neg_sq] at e1 e2
    rw [Real.cos_add_pi, Real.sin_add_pi]
    constructor <;> linarith
  · have hy : 0 < y := (isPos_sound h3).2.trans_le (hY.lo_le hYo)
    refine ⟨by positivity, _, halfPiIv_encl.sub (atanIv_sound (quotIv_encl hX hY)), ?_, ?_⟩
    · have := ar (x / y)
      rw [abs_le] at this ⊢; constructor <;> linarith
    obtain ⟨e1, e2⟩ := polar_of_pos (y := x) hy
    rw [add_comm (y ^ 2)] at e1 e2
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨e2, e1⟩
  · have hp' := (isPos_sound h4).2
    rw [(val_neg _ (hY.fin_hi hYo)).2] at hp'
    have hy : 0 < -y := by linarith [hY.le_hi hYo]
    refine ⟨by nlinarith, _, halfPiIv_encl.neg.sub (atanIv_sound (quotIv_encl hX hY)), ?_, ?_⟩
    · have := ar (x / y)
      rw [abs_le] at this ⊢; constructor <;> linarith
    obtain ⟨e1, e2⟩ := polar_of_pos (y := -x) hy
    rw [neg_div_neg_eq, neg_sq, neg_sq, add_comm (y ^ 2)] at e1 e2
    have c1 : Real.cos (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.sin (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.cos_neg, add_comm, Real.cos_add_pi_div_two]
    have c2 : Real.sin (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.cos (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.sin_neg, add_comm, Real.sin_add_pi_div_two]
    rw [c1, c2]
    constructor <;> linarith
  · simp [TSPCheckL2.Gap2.Tri.badI] at hok

/-- **`Δᵢ`**: an angle enclosed by `univD` with `cos Δ = uₖ·uⱼ`, `sin Δ = uₖ × uⱼ`. -/
theorem univD_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (hU : UnivOk B) (i : Fin 3)
    (hdj : 0 < cdist x i (nxt i)) (hdk : 0 < cdist x i (prv i))
    (hok : (univD (allPairB B) i).ok = true) :
    ∃ Δ, Encl (univD (allPairB B) i) Δ ∧ |Δ| ≤ 2 * Real.pi ∧
      Real.cos Δ = uX x i (prv i) * uX x i (nxt i) + uY x i (prv i) * uY x i (nxt i) ∧
      Real.sin Δ = uX x i (prv i) * uY x i (nxt i) - uY x i (prv i) * uX x i (nxt i) := by
  obtain ⟨j1, j2, -⟩ := orEnclU_of hx hU (Ne.symm (nxt_ne i))
  obtain ⟨k1, k2, -⟩ := orEnclU_of hx hU (Ne.symm (prv_ne i))
  set wjx := x.cx (nxt i) - x.cx i
  set wjy := x.cy (nxt i) - x.cy i
  set wkx := x.cx (prv i) - x.cx i
  set wky := x.cy (prv i) - x.cy i
  have hY : Encl (((wOf (allPairB B) i (prv i)).1.mul (wOf (allPairB B) i (nxt i)).2).sub
      ((wOf (allPairB B) i (prv i)).2.mul (wOf (allPairB B) i (nxt i)).1)) (wkx * wjy - wky * wjx) :=
    (k1.mul j2).sub (k2.mul j1)
  have hX : Encl (((wOf (allPairB B) i (prv i)).1.mul (wOf (allPairB B) i (nxt i)).1).add
      ((wOf (allPairB B) i (prv i)).2.mul (wOf (allPairB B) i (nxt i)).2)) (wkx * wjx + wky * wjy) :=
    (k1.mul j1).add (k2.mul j2)
  unfold univD at hok ⊢
  obtain ⟨-, θ, hθ, hr, e1, e2⟩ := atan2Iv_sound_rng hY hX hok
  refine ⟨θ, hθ, hr, ?_, ?_⟩
  all_goals
    have hdj2 : cdist x i (nxt i) ^ 2 = wjx ^ 2 + wjy ^ 2 := Real.sq_sqrt (by positivity)
    have hdk2 : cdist x i (prv i) ^ 2 = wkx ^ 2 + wky ^ 2 := Real.sq_sqrt (by positivity)
    have hs : √((wkx * wjx + wky * wjy) ^ 2 + (wkx * wjy - wky * wjx) ^ 2) =
        cdist x i (prv i) * cdist x i (nxt i) := by
      rw [show (wkx * wjx + wky * wjy) ^ 2 + (wkx * wjy - wky * wjx) ^ 2 =
          (cdist x i (prv i) * cdist x i (nxt i)) ^ 2 by rw [mul_pow, hdj2, hdk2]; ring,
        Real.sqrt_sq (by positivity)]
    rw [hs] at e1 e2
    unfold uX uY
    have hpos : 0 < cdist x i (prv i) * cdist x i (nxt i) := by positivity
  · field_simp
    linarith
  · field_simp
    linarith

end T3

end Gap2

end

end TSPConstantL2
