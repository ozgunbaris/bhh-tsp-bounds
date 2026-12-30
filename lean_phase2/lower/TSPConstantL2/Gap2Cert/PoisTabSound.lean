/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.PoisJReal
import TSPCheckL2.Gap2.PoisTab
import TSPConstant.Num.ElemSound.Exp
import TSPConstant.Num.IntervalSound

/-!
# Soundness of the Poisson factor tables (`TSPCheckL2/Gap2/PoisTab.lean`)

* `ptTab_encl`: the point rows enclose `pw x k` and `ptail k x` at every `x ≥ 0` that the input
  interval encloses.
* `pBox_encl`, `dBox_encl`, `d2Box_encl`: the box rules of `pois_tab_iv` (unimodality of `pw` and
  the mode bound, `dpw_succ_eq`, `d2pw_add_two_eq`).
* `mTab_spec`: for every `x ≥ 0` in `[val L, val H]` the box rows of `mTab L H` enclose the four
  factors at `x`, and with the flag set the point rows enclose them at two nonnegative ends
  `x_l ≤ x ≤ x_h` (`MSpec`).
* `ivGs_encl`, `ivT10_encl`, `ivT01_encl`, `ivT11_encl`: the sums of interval products enclose
  `Gs`, `T10`, `T01`, `T11`.
* **`ivJF_encl`**, **`ivvT_encl`**: the enclosures of `J`, its nine partial derivatives in the
  means, and of the Möbius coefficients (masses `v_ab`) of all of them, for every point of the box
  of means; `vexp_encl` and `mob_encl` state them for `vexp` and the `mob` expressions of
  `hasDerivAt_vexp_comp`, `hasDerivAt_vexp_comp_two`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2 (badIv unitIv Row4 FTab expNegIv natFact tPowIv pwIv ptailIv ptTab pBox dBox d2Box
  MTab mTab facP facT ivGs ivT10 ivT01 ivT11 ivT3 jVal clipU ivJF clipV ivvT)
open TSPConstant.DirArithModel (val)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Basic enclosures -/

theorem encl_bad (x : ℝ) : Encl (badIv : Ival α) x := Encl.of_not_ok rfl

theorem encl_unit {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Encl (unitIv : Ival α) y :=
  Encl.mkChk fun _ hl hh =>
    ⟨(DirArithModel.val_zeroDn_le hl).trans h0, h1.trans (DirArithModel.one_le_val_oneUp hh)⟩

theorem row4_ofFn_encl {f : ℕ → Ival α} {g : ℕ → ℝ} (h : ∀ j, j < 4 → Encl (f j) (g j))
    (j : ℕ) : Encl ((Row4.ofFn f).get j) (g j) := by
  match j with
  | 0 => exact h 0 (by norm_num)
  | 1 => exact h 1 (by norm_num)
  | 2 => exact h 2 (by norm_num)
  | 3 => exact h 3 (by norm_num)
  | _ + 4 => exact encl_bad _

theorem row4_bad_encl (j : ℕ) (x : ℝ) : Encl ((Row4.bad : Row4 α).get j) x := by
  match j with
  | 0 => exact encl_bad x
  | 1 => exact encl_bad x
  | 2 => exact encl_bad x
  | 3 => exact encl_bad x
  | _ + 4 => exact encl_bad x

/-- The four rows of a factor table enclose `pw`, `dpw`, `d2pw`, `ptail` at `x`. -/
def FEncl (T : FTab α) (x : ℝ) : Prop :=
  ∀ j, Encl (T.P.get j) (pw x j) ∧ Encl (T.D.get j) (dpw j x) ∧ Encl (T.D2.get j) (d2pw j x) ∧
    Encl (T.S.get j) (ptail j x)

theorem expNegIv_encl {X : Ival α} {x : ℝ} (hX : Encl X x) (hx : 0 ≤ x) :
    Encl (expNegIv X) (Real.exp (-x)) := by
  unfold expNegIv
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  have hl : Hi (X.hi, X.ok) x := fun h => ⟨hX.fin_hi h, hX.le_hi h⟩
  have hh : Lo (X.lo, X.ok) x := fun h => ⟨hX.fin_lo h, hX.lo_le h⟩
  exact ⟨(expNegLo_sound hl hok.1).2, (expNegHi_sound hh hx hok.2).2⟩

theorem natFact_eq : ∀ k : ℕ, natFact k = k.factorial
  | 0 => rfl
  | k + 1 => by rw [natFact, Nat.factorial_succ, natFact_eq k]

theorem tPowIv_encl {X : Ival α} {x : ℝ} (hX : Encl X x) (k : ℕ) :
    Encl (tPowIv X k) (x ^ k / (k.factorial : ℝ)) :=
  ((hX.npow k).div (Encl.ofNat _)).congr (by rw [natFact_eq])

theorem pwIv_encl {E X : Ival α} {x : ℝ} (hE : Encl E (Real.exp (-x))) (hX : Encl X x)
    (hx : 0 ≤ x) (k : ℕ) : Encl (pwIv E X k) (pw x k) := by
  unfold pwIv
  refine Encl.meet ?_ (encl_unit (pw_nonneg hx k) (pw_le_one hx k))
  exact (hE.mul (tPowIv_encl hX k)).congr (by unfold pw; ring)

theorem ptailIv_encl {E X : Ival α} {x : ℝ} (hE : Encl E (Real.exp (-x))) (hX : Encl X x)
    (hx : 0 ≤ x) (m : ℕ) : Encl (ptailIv E X m) (ptail m x) := by
  unfold ptailIv
  split_ifs with hm
  · subst hm; exact Encl.one.congr (ptail_zero x).symm
  · refine Encl.meet ?_ (encl_unit (ptail_nonneg' hx m) (ptail_le_one hx m))
    have hs := Encl.sum (tPowIv X) (fun j => x ^ j / (j.factorial : ℝ)) 0 m
      (fun j _ _ => tPowIv_encl hX j)
    refine (Encl.one.sub (hE.mul hs)).congr ?_
    unfold ptail pw
    rw [Finset.mul_sum]
    simp only [zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem ptTab_encl {X : Ival α} {x : ℝ} (hX : Encl X x) (hx : 0 ≤ x) : FEncl (ptTab X) x := by
  have hE := expNegIv_encl hX hx
  intro j
  exact ⟨row4_ofFn_encl (fun j _ => pwIv_encl hE hX hx j) j, row4_bad_encl j _,
    row4_bad_encl j _, row4_ofFn_encl (fun j _ => ptailIv_encl hE hX hx j) j⟩

/-! ## Box rules -/

theorem pBox_encl {L H : α} {PL PH : Row4 α} {k : ℕ} {x : ℝ} (hL0 : 0 ≤ val L)
    (hx : x ∈ Icc (val L) (val H)) (hPL : Encl (PL.get k) (pw (val L) k))
    (hPH : Encl (PH.get k) (pw (val H) k)) : Encl (pBox L H PL PH k) (pw x k) := by
  have x0 : 0 ≤ x := hL0.trans hx.1
  have H0 : 0 ≤ val H := x0.trans hx.2
  unfold pBox
  dsimp only
  split_ifs with h1 h2
  · obtain ⟨-, hf, hle⟩ := DirArithModel.leFin_sound h1
    have hk := DirArithModel.val_ofIntDn_le (α := α) (k : ℤ) hf
    push_cast at hk
    have hHk : val H ≤ k := hle.trans hk
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    have m := pw_mono_low k
    exact ⟨(hPL.lo_le hok.1).trans (m ⟨hL0, hx.1.trans (hx.2.trans hHk)⟩ ⟨x0, hx.2.trans hHk⟩ hx.1),
      (m ⟨x0, hx.2.trans hHk⟩ ⟨H0, hHk⟩ hx.2).trans (hPH.le_hi hok.2)⟩
  · obtain ⟨hf, -, hle⟩ := DirArithModel.leFin_sound h2
    have hk := DirArithModel.le_val_ofIntUp (α := α) (k : ℤ) hf
    push_cast at hk
    have hkL : (k : ℝ) ≤ val L := hk.trans hle
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    have m := pw_anti_high k
    exact ⟨(hPH.lo_le hok.2).trans (m (mem_Ici.2 (hkL.trans hx.1))
        (mem_Ici.2 (hkL.trans (hx.1.trans hx.2))) hx.2),
      (m (mem_Ici.2 hkL) (mem_Ici.2 (hkL.trans hx.1)) hx.1).trans (hPL.le_hi hok.1)⟩
  · have hK : Encl (Ival.ofNat k : Ival α) (k : ℝ) := Encl.ofNat k
    have hM := pwIv_encl (expNegIv_encl hK (Nat.cast_nonneg k)) hK (Nat.cast_nonneg k) k
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨ha, hb⟩, hMo⟩, hl⟩ := hok
    obtain ⟨-, -, -, hmin⟩ := DirArithModel.minChk_spec hl
    refine ⟨?_, (pw_le_mode x0 k).trans (hM.le_hi hMo)⟩
    rw [hmin]
    rcases le_total x k with hxk | hxk
    · exact (min_le_left _ _).trans ((hPL.lo_le ha).trans
        (pw_mono_low k ⟨hL0, hx.1.trans hxk⟩ ⟨x0, hxk⟩ hx.1))
    · exact (min_le_right _ _).trans ((hPH.lo_le hb).trans
        (pw_anti_high k (mem_Ici.2 hxk) (mem_Ici.2 (hxk.trans hx.2)) hx.2))

theorem dBox_encl {X : Ival α} {Pb : ℕ → Ival α} {x : ℝ} (hX : Encl X x)
    (hP : ∀ j, Encl (Pb j) (pw x j)) (k : ℕ) : Encl (dBox X Pb k) (dpw k x) := by
  cases k with
  | zero => exact (hP 0).neg.congr (by simp [dpw])
  | succ k =>
    refine ((hP k).mul (((Encl.ofNat (k + 1)).sub hX).div (Encl.ofNat (k + 1)))).congr ?_
    rw [dpw_succ_eq]
    push_cast
    ring

theorem d2Box_encl {X : Ival α} {Pb : ℕ → Ival α} {x : ℝ} (hX : Encl X x)
    (hP : ∀ j, Encl (Pb j) (pw x j)) (k : ℕ) : Encl (d2Box X Pb k) (d2pw k x) := by
  match k with
  | 0 => exact (hP 0).congr (d2pw_zero_eq x).symm
  | 1 =>
    refine ((hP 0).mul (hX.sub (Encl.ofNat 2))).congr ?_
    rw [d2pw_one_eq]
    push_cast
    ring
  | k + 2 =>
    refine ((hP k).mul ((((hX.sub (Encl.ofNat (k + 2))).sqr).sub (Encl.ofNat (k + 2))).div
      (Encl.ofNat ((k + 2) * (k + 1))))).congr ?_
    rw [d2pw_add_two_eq]
    push_cast
    ring

/-! ## The tables of one mean interval -/

/-- The box rows enclose the factors at `x`; with the flag, the point rows enclose them at two
nonnegative ends around `x`. -/
structure MSpec (T : MTab α) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  box : FEncl T.box x
  corners : T.ok = true →
    ∃ xl xh, 0 ≤ xl ∧ xl ≤ x ∧ x ≤ xh ∧ FEncl T.lo xl ∧ FEncl T.hi xh

theorem mTab_bad_spec {x : ℝ} (hx : 0 ≤ x) : MSpec (MTab.bad : MTab α) x :=
  ⟨hx, fun j => ⟨row4_bad_encl j _, row4_bad_encl j _, row4_bad_encl j _, row4_bad_encl j _⟩,
    fun h => by simp [MTab.bad] at h⟩

/-- **`mTab L H`** is valid at every `x ≥ 0` in `[val L, val H]`. -/
theorem mTab_spec {L H : α} {x : ℝ} (hx : x ∈ Icc (val L) (val H)) (hx0 : 0 ≤ x) :
    MSpec (mTab L H) x := by
  unfold mTab
  have hLx : val (if isNonneg L = true then L else zeroDn) ≤ x ∨
      isNonneg (if isNonneg L = true then L else zeroDn) = false := by
    split_ifs with hn
    · exact Or.inl hx.1
    · by_cases hz : isNonneg (zeroDn : α) = true
      · exact Or.inl ((DirArithModel.val_zeroDn_le (DirArithModel.isNonneg_sound hz).1).trans hx0)
      · exact Or.inr (by simpa using hz)
  generalize (if isNonneg L = true then L else zeroDn) = L' at hLx ⊢
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨hn, hle⟩ := hok
    have hL0 : 0 ≤ val L' := (DirArithModel.isNonneg_sound hn).2
    have hLx' : val L' ≤ x := hLx.resolve_right (by simp [hn])
    have hx' : x ∈ Icc (val L') (val H) := ⟨hLx', hx.2⟩
    have hX : Encl (Ival.mkChk L' H true) x := Encl.mkChk fun _ _ _ => hx'
    have H0 : 0 ≤ val H := hx0.trans hx.2
    have htl := ptTab_encl (Encl.point L') hL0
    have hth := ptTab_encl (Encl.point H) H0
    have hPb : ∀ j, Encl ((Row4.ofFn (pBox L' H (ptTab (Ival.point L')).P
        (ptTab (Ival.point H)).P)).get j) (pw x j) :=
      row4_ofFn_encl fun j _ => pBox_encl hL0 hx' (htl j).1 (hth j).1
    refine ⟨hx0, fun j => ⟨hPb j, ?_, ?_, ?_⟩,
      fun _ => ⟨val L', val H, hL0, hLx', hx.2, htl, hth⟩⟩
    · exact row4_ofFn_encl (fun k _ => dBox_encl hX hPb k) j
    · exact row4_ofFn_encl (fun k _ => d2Box_encl hX hPb k) j
    · refine row4_ofFn_encl (g := fun m => ptail m x)
        (fun m _ => Encl.mkChk (α := α) fun hok _ _ => ?_) j
      simp only [Bool.and_eq_true] at hok
      exact ⟨((htl m).2.2.2.lo_le hok.1).trans (ptail_mono m (mem_Ici.2 hL0) (mem_Ici.2 hx0) hLx'),
        (ptail_mono m (mem_Ici.2 hx0) (mem_Ici.2 H0) hx.2).trans ((hth m).2.2.2.le_hi hok.2)⟩
  · exact mTab_bad_spec hx0

/-! ## Factors and sums -/

theorem facP_encl {T : FTab α} {x : ℝ} (hT : FEncl T x) (i j : ℕ) :
    Encl (facP T i j) (ptF i j x) := by
  match i with
  | 0 => exact (hT j).1
  | 1 => exact (hT j).2.1
  | _ + 2 => exact (hT j).2.2.1

theorem facT_encl {T : FTab α} {x : ℝ} (hT : FEncl T x) (i j : ℕ) :
    Encl (facT T i j) (tlF i j x) := by
  match i, j with
  | 0, j => exact (hT j).2.2.2
  | 1, 0 => exact Encl.zero.congr (by simp [tlF, dtail])
  | _ + 2, 0 => exact Encl.zero.congr (by simp [tlF, d2tail])
  | 1, j + 1 => exact (hT j).1
  | _ + 2, j + 1 => exact (hT j).2.1

variable {Ta Tb TU : FTab α} {a b U : ℝ}

theorem ivGs_encl (ha : FEncl Ta a) (hb : FEncl Tb b) (hU : FEncl TU U) (iU ia ib N m2 m3 : ℕ) :
    Encl (ivGs Ta Tb TU iU ia ib N m2 m3) (Gs iU ia ib N m2 m3 a b U) := by
  unfold ivGs Gs
  refine Encl.add ?_ ?_
  · refine (Encl.sum _ (fun k => ptF iU k U * tlF ia (m2 - k) a * tlF ib (m3 - k) b) 0 N
      fun k _ _ => ?_).congr (by simp only [zero_add])
    exact ((facP_encl hU iU k).mul (facT_encl ha ia _)).mul (facT_encl hb ib _)
  · split_ifs
    · exact facT_encl hU iU N
    · exact Encl.zero

theorem ivT10_encl (ha : FEncl Ta a) (hb : FEncl Tb b) (hU : FEncl TU U) (iU ia ib m2 m3 : ℕ) :
    Encl (ivT10 Ta Tb TU iU ia ib m2 m3) (T10 iU ia ib m2 m3 a b U) := by
  unfold ivT10 T10
  refine (Encl.sum _ (fun k => ptF iU k U * ptF ia (m2 - 1 - k) a * tlF ib (m3 - k) b) 0 m2
    fun k _ _ => ?_).congr (by simp only [zero_add])
  exact ((facP_encl hU iU k).mul (facP_encl ha ia _)).mul (facT_encl hb ib _)

theorem ivT01_encl (ha : FEncl Ta a) (hb : FEncl Tb b) (hU : FEncl TU U) (iU ia ib m2 m3 : ℕ) :
    Encl (ivT01 Ta Tb TU iU ia ib m2 m3) (T01 iU ia ib m2 m3 a b U) := by
  unfold ivT01 T01
  refine (Encl.sum _ (fun k => ptF iU k U * tlF ia (m2 - k) a * ptF ib (m3 - 1 - k) b) 0 m3
    fun k _ _ => ?_).congr (by simp only [zero_add])
  exact ((facP_encl hU iU k).mul (facT_encl ha ia _)).mul (facP_encl hb ib _)

theorem ivT11_encl (ha : FEncl Ta a) (hb : FEncl Tb b) (hU : FEncl TU U) (iU ia ib m2 m3 : ℕ) :
    Encl (ivT11 Ta Tb TU iU ia ib m2 m3) (T11 iU ia ib m2 m3 a b U) := by
  unfold ivT11 T11
  refine (Encl.sum _ (fun k => ptF iU k U * ptF ia (m2 - 1 - k) a * ptF ib (m3 - 1 - k) b) 0
    (min m2 m3) fun k _ _ => ?_).congr (by simp only [zero_add])
  exact ((facP_encl hU iU k).mul (facP_encl ha ia _)).mul (facP_encl hb ib _)

theorem ivT3_encl (ha : FEncl Ta a) (hb : FEncl Tb b) (hU : FEncl TU U) (iU ia ib m2 m3 : ℕ) :
    Encl (ivT3 Ta Tb TU iU ia ib m2 m3) (T3 iU ia ib m2 m3 a b U) :=
  ((ivT10_encl ha hb hU iU ia ib m2 m3).add (ivT01_encl ha hb hU iU ia ib m2 m3)).add
    (ivT11_encl ha hb hU iU ia ib m2 m3)

/-! ## `J`, its derivatives and the masses over a box of means -/

variable {A B Uc : MTab α}

/-- **`J_tabs`**: the corner rule. -/
theorem jVal_encl (hA : MSpec A a) (hB : MSpec B b) (hU : MSpec Uc U) (m2 m3 : ℕ) :
    Encl (jVal A B Uc m2 m3) (Jexp m2 m3 a b U) := by
  unfold jVal
  refine Encl.mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hAo, hBo⟩, hUo⟩, hl⟩, hh⟩ := hok
  obtain ⟨al, ah, al0, hal, hah, hAl, hAh⟩ := hA.corners hAo
  obtain ⟨bl, bh, bl0, hbl, hbh, hBl, hBh⟩ := hB.corners hBo
  obtain ⟨ul, uh, ul0, hul, huh, hUl, hUh⟩ := hU.corners hUo
  have hbox := Jexp_box m2 m3 al0 bl0 ul0 ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hul, huh⟩
  have e : ∀ x y z, Jexp m2 m3 x y z = Gs 0 0 0 (max m2 m3) m2 m3 x y z :=
    fun x y z => Jexp_eq_JF m2 m3 x y z
  rw [e, e, e] at hbox
  exact ⟨((ivGs_encl hAl hBl hUl 0 0 0 (max m2 m3) m2 m3).lo_le hl).trans (by rw [e]; exact hbox.1),
    (by rw [e]; exact hbox.2.trans ((ivGs_encl hAh hBh hUh 0 0 0 (max m2 m3) m2 m3).le_hi hh))⟩

theorem clipU_encl {I : Ival α} {y : ℝ} (h : Encl I y) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Encl (clipU I) y :=
  h.meet (encl_unit h0 h1)

/-- **`J` and its partial derivatives in the means** over the box: `ivJF A B U iU ia ib m₂ m₃`
encloses `JF iU ia ib m₂ m₃ a b U` (`= Jexp`, `Jda`, …, `JUU` by `Jexp_eq_JF`, …,
`JUU_eq_JF`). -/
theorem ivJF_encl (hA : MSpec A a) (hB : MSpec B b) (hU : MSpec Uc U) (iU ia ib m2 m3 : ℕ) :
    Encl (ivJF A B Uc iU ia ib m2 m3) (JF iU ia ib m2 m3 a b U) := by
  have ha := hA.box
  have hb := hB.box
  have hu := hU.box
  have a0 := hA.nonneg
  have b0 := hB.nonneg
  have u0 := hU.nonneg
  unfold ivJF
  split
  · rw [← Jexp_eq_JF]
    exact clipU_encl (jVal_encl hA hB hU _ _) (Jexp_nonneg a0 b0 u0 _ _) (Jexp_le_one a0 b0 u0 _ _)
  · rw [JF_010]
    exact clipU_encl (ivT10_encl ha hb hu _ _ _ _ _) (T10_nonneg a0 b0 u0) (T10_le_one a0 b0 u0 _ _)
  · rw [JF_001]
    exact clipU_encl (ivT01_encl ha hb hu _ _ _ _ _) (T01_nonneg a0 b0 u0) (T01_le_one a0 b0 u0 _ _)
  · rw [JF_100]
    refine clipU_encl (ivT3_encl ha hb hu _ _ _ _ _) ?_ (T3_le_one a0 b0 u0 _ _)
    unfold T3
    linarith [T10_nonneg (m2 := m2) (m3 := m3) a0 b0 u0, T01_nonneg (m2 := m2) (m3 := m3) a0 b0 u0,
      T11_nonneg (m2 := m2) (m3 := m3) a0 b0 u0]
  · rw [JF_020]; exact ivT10_encl ha hb hu _ _ _ _ _
  · rw [JF_002]; exact ivT01_encl ha hb hu _ _ _ _ _
  · rw [JF_011]
    exact clipU_encl (ivT11_encl ha hb hu _ _ _ _ _) (T11_nonneg a0 b0 u0) (T11_le_one a0 b0 u0 _ _)
  · rw [JF_110]; exact ivT10_encl ha hb hu _ _ _ _ _
  · rw [JF_101]; exact ivT01_encl ha hb hu _ _ _ _ _
  · rw [JF_200]; exact ivT3_encl ha hb hu _ _ _ _ _
  · exact ivGs_encl ha hb hu _ _ _ _ _ _

theorem clipV_encl {iU ia ib : ℕ} {I : Ival α} {y : ℝ} (h : Encl I y)
    (hb : iU = 0 ∧ ia = 0 ∧ ib = 0 → 0 ≤ y ∧ y ≤ 1) : Encl (clipV iU ia ib I) y := by
  unfold clipV
  split_ifs with hc
  · exact clipU_encl h (hb hc).1 (hb hc).2
  · exact h

/-- **The Möbius coefficients** of `JF iU ia ib` (the masses `v_ab` and their derivatives). -/
theorem ivvT_encl (hA : MSpec A a) (hB : MSpec B b) (hU : MSpec Uc U) (iU ia ib : ℕ)
    (e2 e3 : Bool) (m2 m3 : ℕ) :
    Encl (ivvT A B Uc iU ia ib e2 e3 m2 m3) (vT iU ia ib e2 e3 m2 m3 a b U) := by
  have a0 := hA.nonneg
  have b0 := hB.nonneg
  have u0 := hU.nonneg
  cases e2 <;> cases e3
  · exact ivJF_encl hA hB hU iU ia ib m2 m3
  · refine clipV_encl (ivT01_encl hA.box hB.box hU.box iU ia ib m2 m3) ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact ⟨T01_nonneg a0 b0 u0, T01_le_one a0 b0 u0 _ _⟩
  · refine clipV_encl (ivT10_encl hA.box hB.box hU.box iU ia ib m2 m3) ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact ⟨T10_nonneg a0 b0 u0, T10_le_one a0 b0 u0 _ _⟩
  · refine clipV_encl (ivT11_encl hA.box hB.box hU.box iU ia ib m2 m3) ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact ⟨T11_nonneg a0 b0 u0, T11_le_one a0 b0 u0 _ _⟩

/-- `v_ab = vexp` over the box. -/
theorem vexp_encl (hA : MSpec A a) (hB : MSpec B b) (hU : MSpec Uc U) (n2 n3 : ℕ)
    (e2 e3 : Bool) :
    Encl (ivvT A B Uc 0 0 0 e2 e3 (3 - n2) (3 - n3)) (vexp n2 n3 a b U e2 e3) :=
  (ivvT_encl hA hB hU 0 0 0 e2 e3 _ _).congr (vexp_eq_vT n2 n3 e2 e3 a b U).symm

/-- A Möbius coefficient at the counts `n₂, n₃` of any function equal to `JF iU ia ib` (for
example `Jda`, …, `JUU` at the thresholds `3 - n`), as in `hasDerivAt_vexp_comp`. -/
theorem mob_encl (hA : MSpec A a) (hB : MSpec B b) (hU : MSpec Uc U) {iU ia ib : ℕ}
    {F : ℕ → ℕ → ℝ} (hF : ∀ m2 m3, F m2 m3 = JF iU ia ib m2 m3 a b U) (n2 n3 : ℕ)
    (e2 e3 : Bool) :
    Encl (ivvT A B Uc iU ia ib e2 e3 (3 - n2) (3 - n3))
      (mob (fun n2 n3 => F (3 - n2) (3 - n3)) n2 n3 e2 e3) := by
  have h := mob_JF iU ia ib n2 n3 e2 e3 a b U
  simp only [← hF] at h
  exact (ivvT_encl hA hB hU iU ia ib e2 e3 _ _).congr h.symm

end Gap2

end

end TSPConstantL2
