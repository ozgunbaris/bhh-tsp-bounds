/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriPairReal
import TSPCheckL2.Gap2.TriGeom
import TSPConstant.Num.IntervalSound
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Geom.Lens
import TSPConstantL2.Gap2Cert.AtanFastEq

/-!
# Soundness of the pair data of `TSPCheckL2/Gap2/TriGeom.lean`

* helpers: `ltC_sound`, `cornerIv_encl`, `clampIv_encl`, `minA_eq`, `maxA_eq`, the sign classes
  `sgnI`;
* `gamIv_encl`, `aIv_encl`, `hIv_encl`: the interval forms of `trGam`, `trA`, `trH`;
* `unitComp_sound`: `unitComp A B` encloses `a/√(a² + b²)`;
* `gamBox_sound`, `aBox_sound`, `hBox_sound`: the corner rules of `_pair_geom`, on a box of
  crossing triples (`BoxCross`) with the certified signs (`SignOn`);
* **`pairB_sound`**, **`pairB_rel`**: the centre difference and the distance of a configuration
  of the box, and the meaning of the relations (apart, inside, crossing on the whole box);
* **`pairG_sound`**: for a crossing pair, `u`, `h`, `aᵢⱼ`, `aⱼᵢ`, `δᵢⱼ = arccos γᵢⱼ`, `δⱼᵢ`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 ltC cornerIv clampIv clampLo clampHi minA maxA sgnI qAt unitComp widenTiny
  gamBox aBox hBox PairB PairG pairB pairG relUnc relSep relInIJ relInJI relCross)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Helpers -/

/-- `x` lies in the interval of `I`. -/
def IIn (I : Ival α) (x : ℝ) : Prop := val I.lo ≤ x ∧ x ≤ val I.hi

theorem encl_of_iin {I : Ival α} {x y : ℝ} (h : Encl I x) (hy : I.ok = true → IIn I y) :
    Encl I y := fun hok => ⟨h.fin_lo hok, h.fin_hi hok, (hy hok).1, (hy hok).2⟩

theorem iin_of_encl {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : IIn I x :=
  ⟨h.lo_le hok, h.le_hi hok⟩

theorem ltC_sound {a b : α} (h : ltC a b = true) :
    isFin a = true ∧ isFin b = true ∧ val a < val b := by
  simp only [ltC, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hp⟩ := h
  obtain ⟨hf, hpos⟩ := isPos_sound hp
  have := subDn_le b a hb ha hf
  exact ⟨ha, hb, by linarith⟩

theorem encl_two : Encl (TSPCheckL2.Gap2.Tri.two : Ival α) 2 :=
  (Encl.ofInt 2).congr (by norm_num)

theorem encl_pt (x : α) : Encl (TSPCheckL2.Gap2.Tri.pt x) (val x) := Encl.point x

theorem cornerIv_encl {L H : Ival α} {a b y : ℝ} (hL : Encl L a) (hH : Encl H b) (ha : a ≤ y)
    (hb : y ≤ b) : Encl (cornerIv L H) y :=
  Encl.mkChk fun hok _ _ => by
    simp only [Bool.and_eq_true] at hok
    exact ⟨(hL.lo_le hok.1).trans ha, hb.trans (hH.le_hi hok.2)⟩

theorem clampIv_encl {I : Ival α} {l h : α} {x : ℝ} (hI : Encl I x)
    (hl : isFin l = true → val l ≤ x) (hh : isFin h = true → x ≤ val h) :
    Encl (clampIv I l h) x := by
  unfold clampIv
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hIo, hlf⟩, hhf⟩ := hok
  constructor
  · split_ifs
    · exact hI.lo_le hIo
    · exact hl hlf
  · split_ifs
    · exact hI.le_hi hIo
    · exact hh hhf

theorem clampLo_encl {I : Ival α} {l : α} {x : ℝ} (hI : Encl I x)
    (hl : isFin l = true → val l ≤ x) : Encl (clampLo I l) x := by
  unfold clampLo
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hIo, hlf⟩ := hok
  refine ⟨?_, hI.le_hi hIo⟩
  split_ifs
  · exact hI.lo_le hIo
  · exact hl hlf

theorem clampHi_encl {I : Ival α} {h : α} {x : ℝ} (hI : Encl I x)
    (hh : isFin h = true → x ≤ val h) : Encl (clampHi I h) x := by
  unfold clampHi
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hIo, hhf⟩ := hok
  refine ⟨hI.lo_le hIo, ?_⟩
  split_ifs
  · exact hI.le_hi hIo
  · exact hh hhf

theorem minA_eq (a b : α) : minA a b = a ∨ minA a b = b := by
  unfold minA; split_ifs <;> simp

theorem maxA_eq (a b : α) : maxA a b = a ∨ maxA a b = b := by
  unfold maxA; split_ifs <;> simp

theorem sgnI_cases (I : Ival α) : sgnI I = 1 ∨ sgnI I = -1 ∨ sgnI I = 0 := by
  unfold sgnI; split_ifs <;> simp

theorem sgnI_pos {I : Ival α} {x : ℝ} (hI : Encl I x) (h : sgnI I = 1) : 0 < x := by
  unfold sgnI at h
  split_ifs at h with h1 h2
  all_goals (try exact absurd h (by decide))
  simp only [Bool.and_eq_true] at h1
  exact (isPos_sound h1.2).2.trans_le (hI.lo_le h1.1)

theorem sgnI_neg {I : Ival α} {x : ℝ} (hI : Encl I x) (h : sgnI I = -1) : x < 0 := by
  unfold sgnI at h
  split_ifs at h with h1 h2
  all_goals (try exact absurd h (by decide))
  simp only [Bool.and_eq_true] at h2
  obtain ⟨hf, hp⟩ := isPos_sound h2.2
  obtain ⟨hf', hv⟩ := val_neg _ (hI.fin_hi h2.1)
  rw [hv] at hp
  linarith [hI.le_hi h2.1]

/-! ## The interval forms of the pair quantities -/

theorem gamIv_encl {d ri rj : Ival α} {D R S : ℝ} (hd : Encl d D) (hr : Encl ri R)
    (hs : Encl rj S) : Encl (TSPCheckL2.Gap2.Tri.gamIv d ri rj) (trGam D R S) :=
  (((hd.sqr.add hr.sqr).sub hs.sqr).div (encl_two.mul (hd.mul hr))).congr (by unfold trGam; ring)

theorem aIv_encl {d ri rj : Ival α} {D R S : ℝ} (hd : Encl d D) (hr : Encl ri R)
    (hs : Encl rj S) : Encl (TSPCheckL2.Gap2.Tri.aIv d ri rj) (trA D R S) :=
  (((hd.sqr.add hr.sqr).sub hs.sqr).div (encl_two.mul hd)).congr (by unfold trA; ring)

theorem hIv_encl {d ri rj : Ival α} {D R S : ℝ} (hd : Encl d D) (hr : Encl ri R)
    (hs : Encl rj S) : Encl (TSPCheckL2.Gap2.Tri.hIv d ri rj) (trH D R S) :=
  ((((((Encl.zero.max ((hd.add hr).sub hs)).mul (Encl.zero.max ((hd.sub hr).add hs))).mul
    (Encl.zero.max ((hr.add hs).sub hd))).mul ((hr.add hs).add hd)).sqrt).div
    (encl_two.mul hd)).congr (by unfold trH trK; rfl)

theorem widenTiny_encl {I : Ival α} {x : ℝ} (h : Encl I x) : Encl (widenTiny I) x := by
  unfold widenTiny
  refine Encl.mkChk fun hok hl hh => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hIo, ht⟩ := hok
  obtain ⟨fl, fh, l1, l2⟩ := h hIo
  obtain ⟨fnt, vnt⟩ := val_neg _ ht
  constructor
  · split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      rw [vnt]
      have := le_sound _ _ fnt fl hc.1
      rw [vnt] at this
      linarith
    · exact l1
  · split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      have := le_sound _ _ fh ht hc.2
      linarith
    · exact l2

theorem qAt_encl (a b : α) : Encl (qAt a b) (val a / √(val a ^ 2 + val b ^ 2)) :=
  (widenTiny_encl (Encl.point a)).div (((Encl.point a).sqr.add (Encl.point b).sqr).sqrt)

/-! ## Unit vectors -/

/-- The value of `a/√(a² + b²)` at a point. -/
theorem bMax_spec {B : Ival α} {b : ℝ} (hB : Encl B b) (hBo : B.ok = true)
    (h : (TSPCheckL2.Gap2.Tri.bMax B).2 = true) :
    isFin (TSPCheckL2.Gap2.Tri.bMax B).1 = true ∧ b ^ 2 ≤ val (TSPCheckL2.Gap2.Tri.bMax B).1 ^ 2 := by
  unfold TSPCheckL2.Gap2.Tri.bMax at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, f1, e1⟩ := leFin_sound h.1
  obtain ⟨-, -, e2⟩ := leFin_sound h.2
  rw [(val_neg _ (hB.fin_lo hBo)).2] at e1
  refine ⟨f1, ?_⟩
  have := hB.lo_le hBo
  have := hB.le_hi hBo
  have : |b| ≤ val (maxA (neg B.lo) B.hi) := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg b, sq_abs b]

theorem bMin_spec {B : Ival α} {b : ℝ} (hB : Encl B b) (hBo : B.ok = true)
    (h : (TSPCheckL2.Gap2.Tri.bMin B).2 = true) :
    isFin (TSPCheckL2.Gap2.Tri.bMin B).1 = true ∧ val (TSPCheckL2.Gap2.Tri.bMin B).1 ^ 2 ≤ b ^ 2 := by
  unfold TSPCheckL2.Gap2.Tri.bMin at h ⊢
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨f, p⟩ := isPos_sound h1
    exact ⟨f, by nlinarith [hB.lo_le hBo]⟩
  · obtain ⟨f, p⟩ := isPos_sound h2
    rw [(val_neg _ (hB.fin_hi hBo)).2] at p ⊢
    refine ⟨f, by nlinarith [hB.le_hi hBo]⟩

theorem unitHi_sound {A B : Ival α} {a b : ℝ} (hA : Encl A a) (hB : Encl B b) (hAo : A.ok = true)
    (hBo : B.ok = true) (h : (TSPCheckL2.Gap2.Tri.unitHi A B).2 = true) :
    isFin (TSPCheckL2.Gap2.Tri.unitHi A B).1 = true ∧
      a / √(a ^ 2 + b ^ 2) ≤ val (TSPCheckL2.Gap2.Tri.unitHi A B).1 := by
  have hah := hA.le_hi hAo
  have habs := abs_div_sqrt_le a (b ^ 2) (sq_nonneg b)
  unfold TSPCheckL2.Gap2.Tri.unitHi at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4
  · -- `a_hi ≥ 0`, certified `bmin`
    have hp := (isNonneg_sound h1).2
    obtain ⟨-, hm⟩ := bMin_spec hB hBo h2
    have hq := (qAt_encl A.hi (TSPCheckL2.Gap2.Tri.bMin B).1).le_hi h3
    refine ⟨(qAt_encl _ _).fin_hi h3, ?_⟩
    calc a / √(a ^ 2 + b ^ 2) ≤ val A.hi / √(val A.hi ^ 2 + b ^ 2) :=
          div_sqrt_mono (sq_nonneg b) hah
      _ ≤ _ := div_sqrt_anti_nonneg hp (sq_nonneg _) hm
      _ ≤ _ := hq
  · exact ⟨h, (abs_le.mp habs).2.trans (one_le_val_oneUp h)⟩
  · exact ⟨h, (abs_le.mp habs).2.trans (one_le_val_oneUp h)⟩
  · -- `a_hi ≤ 0`
    simp only [Bool.and_eq_true] at h
    obtain ⟨hqo, hmo⟩ := h
    obtain ⟨-, hm⟩ := bMax_spec hB hBo hmo
    have hp := (isNonpos_sound h4).2
    have hq := (qAt_encl A.hi (TSPCheckL2.Gap2.Tri.bMax B).1).le_hi hqo
    refine ⟨(qAt_encl _ _).fin_hi hqo, ?_⟩
    calc a / √(a ^ 2 + b ^ 2) ≤ val A.hi / √(val A.hi ^ 2 + b ^ 2) :=
          div_sqrt_mono (sq_nonneg b) hah
      _ ≤ _ := div_sqrt_mono_nonpos hp (sq_nonneg _) hm
      _ ≤ _ := hq

theorem unitLo_sound {A B : Ival α} {a b : ℝ} (hA : Encl A a) (hB : Encl B b) (hAo : A.ok = true)
    (hBo : B.ok = true) (h : (TSPCheckL2.Gap2.Tri.unitLo A B).2 = true) :
    isFin (TSPCheckL2.Gap2.Tri.unitLo A B).1 = true ∧
      val (TSPCheckL2.Gap2.Tri.unitLo A B).1 ≤ a / √(a ^ 2 + b ^ 2) := by
  have hal := hA.lo_le hAo
  have habs := abs_div_sqrt_le a (b ^ 2) (sq_nonneg b)
  unfold TSPCheckL2.Gap2.Tri.unitLo at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4
  · -- `a_lo ≥ 0`
    simp only [Bool.and_eq_true] at h
    obtain ⟨hqo, hmo⟩ := h
    obtain ⟨-, hm⟩ := bMax_spec hB hBo hmo
    have hp := (isNonneg_sound h1).2
    have hq := (qAt_encl A.lo (TSPCheckL2.Gap2.Tri.bMax B).1).lo_le hqo
    refine ⟨(qAt_encl _ _).fin_lo hqo, ?_⟩
    calc _ ≤ _ := hq
      _ ≤ val A.lo / √(val A.lo ^ 2 + b ^ 2) := div_sqrt_anti_nonneg hp (sq_nonneg _) hm
      _ ≤ a / √(a ^ 2 + b ^ 2) := div_sqrt_mono (sq_nonneg b) hal
  · -- `a_lo ≤ 0`, certified `bmin`
    have hp := (isNonpos_sound h2).2
    obtain ⟨-, hm⟩ := bMin_spec hB hBo h3
    have hq := (qAt_encl A.lo (TSPCheckL2.Gap2.Tri.bMin B).1).lo_le h4
    refine ⟨(qAt_encl _ _).fin_lo h4, ?_⟩
    calc _ ≤ _ := hq
      _ ≤ val A.lo / √(val A.lo ^ 2 + b ^ 2) := div_sqrt_mono_nonpos hp (sq_nonneg _) hm
      _ ≤ a / √(a ^ 2 + b ^ 2) := div_sqrt_mono (sq_nonneg b) hal
  · obtain ⟨f, v⟩ := val_neg (oneUp : α) h
    refine ⟨f, ?_⟩
    rw [v]; linarith [(abs_le.mp habs).1, one_le_val_oneUp (α := α) h]
  · obtain ⟨f, v⟩ := val_neg (oneUp : α) h
    refine ⟨f, ?_⟩
    rw [v]; linarith [(abs_le.mp habs).1, one_le_val_oneUp (α := α) h]

/-- **`unitComp` encloses `a/√(a² + b²)`.** -/
theorem unitComp_sound {A B : Ival α} {a b : ℝ} (hA : Encl A a) (hB : Encl B b) :
    Encl (unitComp A B) (a / √(a ^ 2 + b ^ 2)) := by
  unfold unitComp
  dsimp only
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hAo, hBo⟩, hho⟩, hlo⟩, hone⟩ := hok
  have habs := abs_div_sqrt_le a (b ^ 2) (sq_nonneg b)
  obtain ⟨-, hH⟩ := unitHi_sound hA hB hAo hBo hho
  obtain ⟨-, hL⟩ := unitLo_sound hA hB hAo hBo hlo
  obtain ⟨-, vn⟩ := val_neg (oneUp : α) hone
  have h1 := one_le_val_oneUp (α := α) hone
  constructor
  · rcases maxA_eq (TSPCheckL2.Gap2.Tri.unitLo A B).1 (neg oneUp) with e | e <;> rw [e]
    · exact hL
    · rw [vn]; linarith [(abs_le.mp habs).1]
  · rcases minA_eq (TSPCheckL2.Gap2.Tri.unitHi A B).1 oneUp with e | e <;> rw [e]
    · exact hH
    · linarith [(abs_le.mp habs).2]

/-! ## Corner rules -/

/-- Every triple `(d, rᵢ, rⱼ)` of the box crosses. -/
def BoxCross (d ri rj : Ival α) : Prop :=
  d.ok = true ∧ ri.ok = true ∧ rj.ok = true ∧ 0 < val d.lo ∧
    ∀ x y z, IIn d x → IIn ri y → IIn rj z → Cross x y z

/-- The sign `s` (`1`, `-1`, or `0` for no information) of `f` on the box. -/
def SignOn (s : Int) (f : ℝ → ℝ → ℝ → ℝ) (d ri rj : Ival α) : Prop :=
  (s = 1 → ∀ x y z, IIn d x → IIn ri y → IIn rj z → 0 < f x y z) ∧
    (s = -1 → ∀ x y z, IIn d x → IIn ri y → IIn rj z → f x y z < 0)

theorem BoxCross.symm {d ri rj : Ival α} (h : BoxCross d ri rj) : BoxCross d rj ri :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, fun x y z hx hy hz => (h.2.2.2.2 x z y hx hz hy).symm⟩

theorem iin_lo {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : IIn I (val I.lo) :=
  ⟨le_rfl, h.lo_le_hi hok⟩

theorem iin_hi {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : IIn I (val I.hi) :=
  ⟨h.lo_le_hi hok, le_rfl⟩

theorem iin_ite {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) (c : Prop) [Decidable c] :
    IIn I (val (if c then I.lo else I.hi)) := by
  split_ifs
  · exact iin_lo h hok
  · exact iin_hi h hok

/-- **The corner rule for `γ`.** -/
theorem gamBox_sound {d ri rj : Ival α} {sB sC : Int} (hc : BoxCross d ri rj)
    (hs3 : sB = 1 ∨ sB = -1 ∨ sB = 0) (ht3 : sC = 1 ∨ sC = -1 ∨ sC = 0)
    (hB : SignOn sB (fun x y z => x ^ 2 + z ^ 2 - y ^ 2) d ri rj)
    (hC : SignOn sC (fun x y z => y ^ 2 + z ^ 2 - x ^ 2) d ri rj)
    {D R S : ℝ} (hD : Encl d D) (hR : Encl ri R) (hS : Encl rj S) :
    Encl (gamBox d ri rj sB sC) (trGam D R S) := by
  obtain ⟨hdo, hro, hso, hdl, hX⟩ := hc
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
  have cr := hX
  have pD : 0 < D := (cr _ _ _ hDi hRi hSi).1
  have pR : 0 < R := (cr _ _ _ hDi hRi hSi).ri_pos
  have pS : 0 < S := (cr _ _ _ hDi hRi hSi).rj_pos
  have pdl : 0 < val d.lo := hdl
  have pdh : 0 < val d.hi := (cr _ _ _ dh hRi hSi).1
  have prl : 0 < val ri.lo := (cr _ _ _ hDi rl hSi).ri_pos
  have psl : 0 < val rj.lo := (cr _ _ _ hDi hRi sl).rj_pos
  refine cornerIv_encl (gamIv_encl (encl_pt _) (encl_pt _) (encl_pt _))
    (gamIv_encl (encl_pt _) (encl_pt _) (encl_pt _)) ?_ ?_
  · -- lower: rⱼ to its upper end, then `d`, then `rᵢ`
    have e1 : trGam D R (val rj.hi) ≤ trGam D R S := trGam_anti_rj pD pR pS.le hSi.2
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
  · -- upper: rⱼ to its lower end, then `d`, then `rᵢ`
    have e1 : trGam D R S ≤ trGam D R (val rj.lo) := trGam_anti_rj pD pR psl.le hSi.1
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

/-- Box facts used by the corner rules. -/
theorem box_facts {d ri rj : Ival α} (hc : BoxCross d ri rj) {D R S : ℝ} (hD : Encl d D)
    (hR : Encl ri R) (hS : Encl rj S) :
    IIn d D ∧ IIn ri R ∧ IIn rj S ∧ IIn d (val d.lo) ∧ IIn d (val d.hi) ∧ IIn ri (val ri.lo) ∧
      IIn ri (val ri.hi) ∧ IIn rj (val rj.lo) ∧ IIn rj (val rj.hi) := by
  obtain ⟨hdo, hro, hso, -, -⟩ := hc
  exact ⟨iin_of_encl hD hdo, iin_of_encl hR hro, iin_of_encl hS hso, iin_lo hD hdo, iin_hi hD hdo,
    iin_lo hR hro, iin_hi hR hro, iin_lo hS hso, iin_hi hS hso⟩

/-- **The corner rule for `a`.** -/
theorem aBox_sound {d ri rj : Ival α} {sB : Int} (hc : BoxCross d ri rj)
    (hs3 : sB = 1 ∨ sB = -1 ∨ sB = 0)
    (hB : SignOn sB (fun x y z => x ^ 2 + z ^ 2 - y ^ 2) d ri rj)
    {D R S : ℝ} (hD : Encl d D) (hR : Encl ri R) (hS : Encl rj S) :
    Encl (aBox d ri rj sB) (trA D R S) := by
  unfold aBox
  by_cases hz : (sB != 0) = true
  swap
  · rw [if_neg hz]; exact aIv_encl hD hR hS
  rw [if_pos hz]
  simp only [bne_iff_ne, ne_eq] at hz
  obtain ⟨hDi, hRi, hSi, dl, dh, rl, rh, sl, sh⟩ := box_facts hc hD hR hS
  have cr := hc.2.2.2.2
  have pD : 0 < D := (cr _ _ _ hDi hRi hSi).1
  have pdl : 0 < val d.lo := hc.2.2.2.1
  have prl : 0 < val ri.lo := (cr _ _ _ hDi rl hSi).ri_pos
  have pR : 0 < R := (cr _ _ _ hDi hRi hSi).ri_pos
  have psl : 0 < val rj.lo := (cr _ _ _ hDi hRi sl).rj_pos
  have pS : 0 < S := (cr _ _ _ hDi hRi hSi).rj_pos
  refine cornerIv_encl (aIv_encl (encl_pt _) (encl_pt _) (encl_pt _))
    (aIv_encl (encl_pt _) (encl_pt _) (encl_pt _)) ?_ ?_
  · have e1 := trA_anti_rj (ri := R) pD pS.le hSi.2
    have e2 := trA_mono_ri (rj := val rj.hi) pD prl.le hRi.1
    rcases hs3 with h | h | h
    · simp only [h, gt_iff_lt, zero_lt_one, ↓reduceIte]
      have e3 := trA_mono_d pdl hDi.1 (hB.1 h _ _ _ dl rl sh)
      linarith
    · simp only [h, Int.reduceNeg, Int.reduceLT, gt_iff_lt, ↓reduceIte]
      have e3 := trA_anti_d pD hDi.2 (hB.2 h _ _ _ dh rl sh)
      linarith
    · exact absurd h hz
  · have e1 := trA_anti_rj (ri := R) pD psl.le hSi.1
    have e2 := trA_mono_ri (rj := val rj.lo) pD pR.le hRi.2
    rcases hs3 with h | h | h
    · simp only [h, gt_iff_lt, zero_lt_one, ↓reduceIte]
      have e3 := trA_mono_d pD hDi.2 (hB.1 h _ _ _ hDi rh sl)
      linarith
    · simp only [h, Int.reduceNeg, Int.reduceLT, gt_iff_lt, ↓reduceIte]
      have e3 := trA_anti_d pdl hDi.1 (hB.2 h _ _ _ hDi rh sl)
      linarith
    · exact absurd h hz

/-- **The corner rule for the half chord.** -/
theorem hBox_sound {d ri rj : Ival α} {sA sB : Int} (hc : BoxCross d ri rj)
    (hs3 : sA = 1 ∨ sA = -1 ∨ sA = 0) (ht3 : sB = 1 ∨ sB = -1 ∨ sB = 0)
    (hA : SignOn sA (fun x y z => x ^ 2 + y ^ 2 - z ^ 2) d ri rj)
    (hB : SignOn sB (fun x y z => x ^ 2 + z ^ 2 - y ^ 2) d ri rj)
    {D R S : ℝ} (hD : Encl d D) (hR : Encl ri R) (hS : Encl rj S) :
    Encl (hBox d ri rj sA sB) (trH D R S) := by
  unfold hBox
  by_cases hz : (sA != 0 && sB != 0) = true
  swap
  · rw [if_neg hz]; exact hIv_encl hD hR hS
  rw [if_pos hz]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hDi, hRi, hSi, dl, dh, rl, rh, sl, sh⟩ := box_facts hc hD hR hS
  have cr := hc.2.2.2.2
  have pD : 0 < D := (cr _ _ _ hDi hRi hSi).1
  have pdl : 0 < val d.lo := hc.2.2.2.1
  have pR : 0 < R := (cr _ _ _ hDi hRi hSi).ri_pos
  have pS : 0 < S := (cr _ _ _ hDi hRi hSi).rj_pos
  have prl : 0 < val ri.lo := (cr _ _ _ hDi rl hSi).ri_pos
  have psl : 0 < val rj.lo := (cr _ _ _ hDi hRi sl).rj_pos
  -- the step in `rᵢ` (from `R` to the corner `y`, at `(D, ·, S)`)
  have stepR : ∀ y, IIn ri y → (sB = 1 → y ≤ R) → (sB = -1 → R ≤ y) →
      trH D y S ≤ trH D R S := by
    intro y hy h1 h2
    refine trH_le_of (cr _ _ _ hDi hy hSi) (cr _ _ _ hDi hRi hSi) ?_
    rcases ht3 with h | h | h
    · exact trQ_mono_ri pD (cr _ _ _ hDi hy hSi).ri_pos.le (h1 h) (hB.1 h _ _ _ hDi hy hSi)
        (hB.1 h _ _ _ hDi hRi hSi)
    · exact trQ_anti_ri pD pR.le (h2 h) (hB.2 h _ _ _ hDi hRi hSi) (hB.2 h _ _ _ hDi hy hSi)
    · exact absurd h hz2
  have stepR' : ∀ y, IIn ri y → (sB = 1 → R ≤ y) → (sB = -1 → y ≤ R) →
      trH D R S ≤ trH D y S := by
    intro y hy h1 h2
    refine trH_le_of (cr _ _ _ hDi hRi hSi) (cr _ _ _ hDi hy hSi) ?_
    rcases ht3 with h | h | h
    · exact trQ_mono_ri pD pR.le (h1 h) (hB.1 h _ _ _ hDi hRi hSi) (hB.1 h _ _ _ hDi hy hSi)
    · exact trQ_anti_ri pD (cr _ _ _ hDi hy hSi).ri_pos.le (h2 h) (hB.2 h _ _ _ hDi hy hSi)
        (hB.2 h _ _ _ hDi hRi hSi)
    · exact absurd h hz2
  -- the step in `rⱼ` (at `(D, y, ·)`)
  have stepS : ∀ y z, IIn ri y → IIn rj z → (sA = 1 → z ≤ S) → (sA = -1 → S ≤ z) →
      trH D y z ≤ trH D y S := by
    intro y z hy hz h1 h2
    refine trH_le_of (cr _ _ _ hDi hy hz) (cr _ _ _ hDi hy hSi) ?_
    rcases hs3 with h | h | h
    · exact trQ_mono_rj pD (cr _ _ _ hDi hy hz).rj_pos.le (h1 h) (hA.1 h _ _ _ hDi hy hz)
        (hA.1 h _ _ _ hDi hy hSi)
    · exact trQ_anti_rj pD pS.le (h2 h) (hA.2 h _ _ _ hDi hy hSi) (hA.2 h _ _ _ hDi hy hz)
    · exact absurd h hz1
  have stepS' : ∀ y z, IIn ri y → IIn rj z → (sA = 1 → S ≤ z) → (sA = -1 → z ≤ S) →
      trH D y S ≤ trH D y z := by
    intro y z hy hz h1 h2
    refine trH_le_of (cr _ _ _ hDi hy hSi) (cr _ _ _ hDi hy hz) ?_
    rcases hs3 with h | h | h
    · exact trQ_mono_rj pD pS.le (h1 h) (hA.1 h _ _ _ hDi hy hSi) (hA.1 h _ _ _ hDi hy hz)
    · exact trQ_anti_rj pD (cr _ _ _ hDi hy hz).rj_pos.le (h2 h) (hA.2 h _ _ _ hDi hy hz)
        (hA.2 h _ _ _ hDi hy hSi)
    · exact absurd h hz1
  -- the sign of the product at a point of the box
  have prodP : sA * sB > 0 → ∀ x y z, IIn d x → IIn ri y → IIn rj z →
      0 < (x ^ 2 + y ^ 2 - z ^ 2) * (x ^ 2 + z ^ 2 - y ^ 2) := by
    intro hp x y z hx hy hz
    rcases hs3 with h | h | h <;> rcases ht3 with h' | h' | h' <;>
      simp only [h, h', Int.reduceMul, Int.reduceNeg, gt_iff_lt, Int.reduceLT] at hp hz1 hz2 <;>
      first
      | exact mul_pos (hA.1 h _ _ _ hx hy hz) (hB.1 h' _ _ _ hx hy hz)
      | exact mul_pos_of_neg_of_neg (hA.2 h _ _ _ hx hy hz) (hB.2 h' _ _ _ hx hy hz)
      | exact absurd rfl hz1
      | exact absurd rfl hz2
      | exact (hz1 trivial).elim
      | exact (hz2 trivial).elim
      | simp at hp
  have prodN : ¬ sA * sB > 0 → ∀ x y z, IIn d x → IIn ri y → IIn rj z →
      (x ^ 2 + y ^ 2 - z ^ 2) * (x ^ 2 + z ^ 2 - y ^ 2) < 0 := by
    intro hp x y z hx hy hz
    rcases hs3 with h | h | h <;> rcases ht3 with h' | h' | h' <;>
      simp only [h, h', Int.reduceMul, Int.reduceNeg, gt_iff_lt, Int.reduceLT] at hp hz1 hz2 <;>
      first
      | exact mul_neg_of_pos_of_neg (hA.1 h _ _ _ hx hy hz) (hB.2 h' _ _ _ hx hy hz)
      | exact mul_neg_of_neg_of_pos (hA.2 h _ _ _ hx hy hz) (hB.1 h' _ _ _ hx hy hz)
      | exact absurd rfl hz1
      | exact absurd rfl hz2
      | exact (hz1 trivial).elim
      | exact (hz2 trivial).elim
      | simp at hp
  -- the step in `d` (at `(·, y, z)`)
  have stepD : ∀ x y z, IIn d x → IIn ri y → IIn rj z → (sA * sB > 0 → D ≤ x) →
      (¬ sA * sB > 0 → x ≤ D) → trH x y z ≤ trH D y z := by
    intro x y z hx hy hz h1 h2
    refine trH_le_of (cr _ _ _ hx hy hz) (cr _ _ _ hDi hy hz) ?_
    by_cases hp : sA * sB > 0
    · exact trQ_anti_d pD (h1 hp) (prodP hp _ _ _ hDi hy hz) (prodP hp _ _ _ hx hy hz)
    · exact trQ_mono_d (cr _ _ _ hx hy hz).1 (h2 hp) (prodN hp _ _ _ hx hy hz)
        (prodN hp _ _ _ hDi hy hz)
  have stepD' : ∀ x y z, IIn d x → IIn ri y → IIn rj z → (sA * sB > 0 → x ≤ D) →
      (¬ sA * sB > 0 → D ≤ x) → trH D y z ≤ trH x y z := by
    intro x y z hx hy hz h1 h2
    refine trH_le_of (cr _ _ _ hDi hy hz) (cr _ _ _ hx hy hz) ?_
    by_cases hp : sA * sB > 0
    · exact trQ_anti_d (cr _ _ _ hx hy hz).1 (h1 hp) (prodP hp _ _ _ hx hy hz)
        (prodP hp _ _ _ hDi hy hz)
    · exact trQ_mono_d pD (h2 hp) (prodN hp _ _ _ hDi hy hz) (prodN hp _ _ _ hx hy hz)
  refine cornerIv_encl (hIv_encl (encl_pt _) (encl_pt _) (encl_pt _))
    (hIv_encl (encl_pt _) (encl_pt _) (encl_pt _)) ?_ ?_
  · have iy : IIn ri (val (if sB > 0 then ri.lo else ri.hi)) := iin_ite hR hc.2.1 _
    have iz : IIn rj (val (if sA > 0 then rj.lo else rj.hi)) := iin_ite hS hc.2.2.1 _
    have ix : IIn d (val (if sA * sB > 0 then d.hi else d.lo)) := by
      split_ifs
      · exact dh
      · exact dl
    have e1 := stepD _ _ _ ix iy iz (fun hp => by rw [if_pos hp]; exact hDi.2)
      (fun hp => by rw [if_neg hp]; exact hDi.1)
    have e2 := stepS _ _ iy iz (fun h => by rw [if_pos (by rw [h]; decide)]; exact hSi.1)
      (fun h => by rw [if_neg (by rw [h]; decide)]; exact hSi.2)
    have e3 := stepR _ iy (fun h => by rw [if_pos (by rw [h]; decide)]; exact hRi.1)
      (fun h => by rw [if_neg (by rw [h]; decide)]; exact hRi.2)
    linarith
  · have iy : IIn ri (val (if sB > 0 then ri.hi else ri.lo)) := by
      split_ifs
      · exact rh
      · exact rl
    have iz : IIn rj (val (if sA > 0 then rj.hi else rj.lo)) := by
      split_ifs
      · exact sh
      · exact sl
    have ix : IIn d (val (if sA * sB > 0 then d.lo else d.hi)) := iin_ite hD hc.1 _
    have e1 := stepD' _ _ _ ix iy iz (fun hp => by rw [if_pos hp]; exact hDi.1)
      (fun hp => by rw [if_neg hp]; exact hDi.2)
    have e2 := stepS' _ _ iy iz (fun h => by rw [if_pos (by rw [h]; decide)]; exact hSi.2)
      (fun h => by rw [if_neg (by rw [h]; decide)]; exact hSi.1)
    have e3 := stepR' _ iy (fun h => by rw [if_pos (by rw [h]; decide)]; exact hRi.2)
      (fun h => by rw [if_neg (by rw [h]; decide)]; exact hRi.1)
    linarith

/-! ## Configurations and the pair relation -/

/-- A configuration `x` lies in the box `B`: every entry is enclosed. -/
def InBox (B : V9 (Ival α)) (x : V9 ℝ) : Prop := ∀ i c : Fin 3, Encl (B.ent i c) (x.ent i c)

/-- The distance of the centres `i`, `j`. -/
def cdist (x : V9 ℝ) (i j : Fin 3) : ℝ :=
  √((x.cx j - x.cx i) ^ 2 + (x.cy j - x.cy i) ^ 2)

/-- **The pair data enclose the centre difference and the distance.** -/
theorem pairB_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (i j : Fin 3) :
    Encl (pairB B i j).wx (x.cx j - x.cx i) ∧ Encl (pairB B i j).wy (x.cy j - x.cy i) ∧
      Encl (pairB B i j).d (cdist x i j) := by
  have h1 : Encl (pairB B i j).wx (x.cx j - x.cx i) := (hx j 0).sub (hx i 0)
  have h2 : Encl (pairB B i j).wy (x.cy j - x.cy i) := (hx j 1).sub (hx i 1)
  exact ⟨h1, h2, (h1.sqr.add h2.sqr).sqrt⟩

theorem pairB_ok {B : V9 (Ival α)} {i j : Fin 3} (h : (pairB B i j).rel ≠ relUnc) :
    (pairB B i j).d.ok = true ∧ (B.rr i).ok = true ∧ (B.rr j).ok = true := by
  simp only [pairB] at h
  split_ifs at h with h0
  all_goals first
    | exact absurd rfl h
    | (simp only [Bool.not_eq_true'] at h0
       have h0' := Bool.eq_true_of_not_eq_false h0
       simp only [Bool.and_eq_true] at h0'
       exact ⟨h0'.1.1, h0'.1.2, h0'.2⟩)

/-- **Crossing on the whole box.** -/
theorem pairB_cross {B : V9 (Ival α)} {i j : Fin 3} (h : (pairB B i j).rel = relCross)
    {x : V9 ℝ} (hx : InBox B x) : BoxCross (pairB B i j).d (B.rr i) (B.rr j) := by
  obtain ⟨hdo, hro, hso⟩ := pairB_ok (i := i) (j := j) (B := B) (by rw [h]; decide)
  have hD := (pairB_sound hx i j).2.2
  have hR : Encl (B.rr i) (x.rr i) := hx i 2
  have hS : Encl (B.rr j) (x.rr j) := hx j 2
  simp only [pairB] at h hdo ⊢
  split_ifs at h with h0 h1 h2 h3 h4
  all_goals try exact absurd h (by decide)
  simp only [Bool.and_eq_true] at h4
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h4
  obtain ⟨-, -, e1⟩ := ltC_sound c1
  obtain ⟨-, -, e2⟩ := ltC_sound c2
  obtain ⟨-, -, e3⟩ := ltC_sound c3
  have p4 := (isPos_sound c4).2
  have fdl := hD.fin_lo hdo
  have fdh := hD.fin_hi hdo
  have frl := hR.fin_lo hro
  have frh := hR.fin_hi hro
  have fsl := hS.fin_lo hso
  have fsh := hS.fin_hi hso
  refine ⟨hdo, hro, hso, p4, fun X Y Z hX hY hZ => ⟨p4.trans_le hX.1, ?_, ?_, ?_⟩⟩
  · have := le_subUp_of_le frh fsl (ltC_sound c2).1 hY.2 hZ.1
    linarith [hX.1]
  · have := le_subUp_of_le fsh frl (ltC_sound c3).1 hZ.2 hY.1
    linarith [hX.1]
  · have := addDn_le_of_le frl fsl (ltC_sound c1).2.1 hY.1 hZ.1
    linarith [hX.2]

/-- **Separated discs on the whole box.** -/
theorem pairB_sep {B : V9 (Ival α)} {i j : Fin 3} (h : (pairB B i j).rel = relSep)
    {x : V9 ℝ} (hx : InBox B x) : x.rr i + x.rr j ≤ cdist x i j := by
  obtain ⟨hdo, hro, hso⟩ := pairB_ok (i := i) (j := j) (B := B) (by rw [h]; decide)
  have hD := (pairB_sound hx i j).2.2
  have hR : Encl (B.rr i) (x.rr i) := hx i 2
  have hS : Encl (B.rr j) (x.rr j) := hx j 2
  simp only [pairB] at h hdo hD ⊢
  split_ifs at h with h0 h1
  all_goals try exact absurd h (by decide)
  obtain ⟨f1, -, e1⟩ := leFin_sound h1
  have := le_addUp_of_le (hR.fin_hi hro) (hS.fin_hi hso) f1 (hR.le_hi hro) (hS.le_hi hso)
  linarith [hD.lo_le hdo]

/-- **Disc `i` inside disc `j` on the whole box.** -/
theorem pairB_inIJ {B : V9 (Ival α)} {i j : Fin 3} (h : (pairB B i j).rel = relInIJ)
    {x : V9 ℝ} (hx : InBox B x) : cdist x i j + x.rr i ≤ x.rr j := by
  obtain ⟨hdo, hro, hso⟩ := pairB_ok (i := i) (j := j) (B := B) (by rw [h]; decide)
  have hD := (pairB_sound hx i j).2.2
  have hR : Encl (B.rr i) (x.rr i) := hx i 2
  have hS : Encl (B.rr j) (x.rr j) := hx j 2
  simp only [pairB] at h hdo hD ⊢
  split_ifs at h with h0 h1 h2
  all_goals try exact absurd h (by decide)
  obtain ⟨f1, -, e1⟩ := leFin_sound h2
  have := le_addUp_of_le (hD.fin_hi hdo) (hR.fin_hi hro) f1 (hD.le_hi hdo) (hR.le_hi hro)
  linarith [hS.lo_le hso]

/-- **Disc `j` inside disc `i` on the whole box.** -/
theorem pairB_inJI {B : V9 (Ival α)} {i j : Fin 3} (h : (pairB B i j).rel = relInJI)
    {x : V9 ℝ} (hx : InBox B x) : cdist x i j + x.rr j ≤ x.rr i := by
  obtain ⟨hdo, hro, hso⟩ := pairB_ok (i := i) (j := j) (B := B) (by rw [h]; decide)
  have hD := (pairB_sound hx i j).2.2
  have hR : Encl (B.rr i) (x.rr i) := hx i 2
  have hS : Encl (B.rr j) (x.rr j) := hx j 2
  simp only [pairB] at h hdo hD ⊢
  split_ifs at h with h0 h1 h2 h3
  all_goals try exact absurd h (by decide)
  obtain ⟨f1, -, e1⟩ := leFin_sound h3
  have := le_addUp_of_le (hD.fin_hi hdo) (hS.fin_hi hso) f1 (hD.le_hi hdo) (hS.le_hi hso)
  linarith [hR.lo_le hro]

/-! ## The pair geometry -/

theorem signOn_of {F : Ival α} {f : ℝ → ℝ → ℝ → ℝ} {d ri rj : Ival α}
    (hF : ∀ x y z, IIn d x → IIn ri y → IIn rj z → Encl F (f x y z)) :
    SignOn (sgnI F) f d ri rj :=
  ⟨fun h x y z hx hy hz => sgnI_pos (hF x y z hx hy hz) h,
    fun h x y z hx hy hz => sgnI_neg (hF x y z hx hy hz) h⟩

/-- **The geometry of a crossing pair** (`_pair_geom`): for `w = (wx, wy)` with `|w| = D` and radii
`R`, `S` of a box on which every triple crosses, the unit vector `w/D`, the half chord, the signed
distances `aᵢⱼ`, `aⱼᵢ` and the half-angles `δᵢⱼ = arccos γᵢⱼ`, `δⱼᵢ`. -/
theorem pairG_sound' {ri rj : Ival α} {P : PairB α} (hc : BoxCross P.d ri rj) {wx wy R S : ℝ}
    (hwx : Encl P.wx wx) (hwy : Encl P.wy wy) (hD : Encl P.d (√(wx ^ 2 + wy ^ 2)))
    (hR : Encl ri R) (hS : Encl rj S) :
    Encl (pairG ri rj P).ux (wx / √(wx ^ 2 + wy ^ 2)) ∧
      Encl (pairG ri rj P).uy (wy / √(wx ^ 2 + wy ^ 2)) ∧
      Encl (pairG ri rj P).h (trH (√(wx ^ 2 + wy ^ 2)) R S) ∧
      Encl (pairG ri rj P).aij (trA (√(wx ^ 2 + wy ^ 2)) R S) ∧
      Encl (pairG ri rj P).aji (trA (√(wx ^ 2 + wy ^ 2)) S R) ∧
      Encl (pairG ri rj P).dij (Real.arccos (trGam (√(wx ^ 2 + wy ^ 2)) R S)) ∧
      Encl (pairG ri rj P).dji (Real.arccos (trGam (√(wx ^ 2 + wy ^ 2)) S R)) := by
  set D := √(wx ^ 2 + wy ^ 2) with hDdef
  obtain ⟨hdo, hro, hso, hdl, hX⟩ := hc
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
  -- the swapped forms
  have sA' : SignOn (sgnI ((P.d.sqr.add ri.sqr).sub rj.sqr)) (fun x y z => x ^ 2 + z ^ 2 - y ^ 2)
      P.d rj ri :=
    ⟨fun h x y z hx hy hz => sA.1 h x z y hx hz hy, fun h x y z hx hy hz => sA.2 h x z y hx hz hy⟩
  have sB' : SignOn (sgnI ((P.d.sqr.add rj.sqr).sub ri.sqr)) (fun x y z => x ^ 2 + y ^ 2 - z ^ 2)
      P.d rj ri :=
    ⟨fun h x y z hx hy hz => sB.1 h x z y hx hz hy, fun h x y z hx hy hz => sB.2 h x z y hx hz hy⟩
  have sC' : SignOn (sgnI ((ri.sqr.add rj.sqr).sub P.d.sqr)) (fun x y z => y ^ 2 + z ^ 2 - x ^ 2)
      P.d rj ri :=
    ⟨fun h x y z hx hy hz => by have := sC.1 h x z y hx hz hy; simp only at this ⊢; linarith,
      fun h x y z hx hy hz => by have := sC.2 h x z y hx hz hy; simp only at this ⊢; linarith⟩
  have hc : BoxCross P.d ri rj := ⟨hdo, hro, hso, hdl, hX⟩
  have hcs := hc.symm
  have cr := hX _ _ _ (iin_of_encl hD hdo) (iin_of_encl hR hro) (iin_of_encl hS hso)
  have fri := hR.fin_hi hro
  have fsi := hS.fin_hi hso
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact unitComp_sound hwx hwy
  · have := unitComp_sound hwy hwx
    rwa [add_comm (wy ^ 2)] at this
  · refine clampIv_encl (hBox_sound hc (sgnI_cases _) (sgnI_cases _) sA sB hD hR hS)
      (fun hz => (val_zeroDn_le hz).trans (trH_nonneg _ _ _ (Real.sqrt_nonneg _))) fun _ => ?_
    rcases minA_eq ri.hi rj.hi with e | e <;> rw [e]
    · exact (trH_le_left cr).trans (hR.le_hi hro)
    · exact (trH_le_right cr).trans (hS.le_hi hso)
  · refine clampIv_encl (aBox_sound hc (sgnI_cases _) sB hD hR hS) (fun _ => ?_) fun _ => ?_
    · rw [(val_neg _ fri).2]
      linarith [(abs_le.mp (abs_trA_le cr)).1, hR.le_hi hro]
    · linarith [(abs_le.mp (abs_trA_le cr)).2, hR.le_hi hro]
  · refine clampIv_encl (aBox_sound hcs (sgnI_cases _) sA' hD hS hR) (fun _ => ?_) fun _ => ?_
    · rw [(val_neg _ fsi).2]
      linarith [(abs_le.mp (abs_trA_le cr.symm)).1, hS.le_hi hso]
    · linarith [(abs_le.mp (abs_trA_le cr.symm)).2, hS.le_hi hso]
  · have h := Lens.acosIv_sound .both
      (gamBox_sound hc (sgnI_cases _) (sgnI_cases _) sB sC hD hR hS)
    rw [← AF.acosIvF_eq] at h
    exact h
  · have h := Lens.acosIv_sound .both
      (gamBox_sound hcs (sgnI_cases _) (sgnI_cases _) sA' sC' hD hS hR)
    rw [← AF.acosIvF_eq] at h
    exact h

end T3

end Gap2

end

end TSPConstantL2
