/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivSlope

/-!
# G12 (iii): slopes of codes 1 (area `0`) and 2 (one disc), and of invalid gradients

* `triArea_zero_of_rr`, `triArea_zero_of_sep`: a radius `≤ 0` or a separated pair gives area `0`;
* `slopes_of_zero`, `slopes_of_bad`: `TriSlopes` for a gradient containing `0` where the area is `0`,
  and for a gradient whose entries are invalid;
* `actStep_sub`: the discs removed by `actStep` contain the intersection of the remaining ones;
* **`slopes_disc`**: code 2 (`discG`): the area is `π rᵢ²` on the box and `discG` gives slopes.
-/

open Set MeasureTheory

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB actStep relInIJ relInJI relSep discG zeroG twoPiIv badI core
  coreLow Core codeDisc coreEmpty coreNone codeEmpty codeNone codeLens actNum actIdx1)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Area `0` -/

theorem euclid_csOf (x : V9 ℝ) (i j : Fin 3) : euclidDist (csOf x i) (csOf x j) = cdist x i j := by
  unfold euclidDist BHHBounds.sqDist cdist csOf
  congr 1; ring

theorem volume_cdisk_null {p : Pt} {r : ℝ} (hr : r ≤ 0) : volume (cdisk p r) = 0 := by
  refine measure_mono_null (fun z hz => ?_) (measure_singleton p)
  have h1 : euclidDist z p ≤ 0 := le_trans hz hr
  have h0 : euclidDist z p = 0 := le_antisymm h1 (BHHBounds.euclidDist_nonneg z p)
  unfold euclidDist BHHBounds.sqDist at h0
  rw [Real.sqrt_eq_zero (by positivity)] at h0
  have a : z.1 = p.1 := by nlinarith [sq_nonneg (z.1 - p.1), sq_nonneg (z.2 - p.2)]
  have b : z.2 = p.2 := by nlinarith [sq_nonneg (z.1 - p.1), sq_nonneg (z.2 - p.2)]
  exact Set.mem_singleton_iff.mpr (Prod.ext a b)

theorem tri_sub_disc (x : V9 ℝ) (i : Fin 3) :
    cdisk (csOf x 0) (x.rr 0) ∩ cdisk (csOf x 1) (x.rr 1) ∩ cdisk (csOf x 2) (x.rr 2) ⊆
      cdisk (csOf x i) (x.rr i) := by
  fin_cases i
  · exact inter_subset_left.trans inter_subset_left
  · exact inter_subset_left.trans inter_subset_right
  · exact inter_subset_right

/-- A radius `≤ 0` gives area `0`. -/
theorem triArea_zero_of_rr (x : V9 ℝ) (i : Fin 3) (h : x.rr i ≤ 0) : triArea x = 0 := by
  unfold triArea tri3 area
  rw [measure_mono_null (tri_sub_disc x i) (volume_cdisk_null h), ENNReal.toReal_zero]

/-- A separated pair gives area `0`. -/
theorem triArea_zero_of_sep (x : V9 ℝ) {i j : Fin 3} (hij : i < j)
    (h : x.rr i + x.rr j ≤ cdist x i j) : triArea x = 0 := by
  unfold triArea
  fin_cases i <;> fin_cases j <;> simp at hij
  · rw [← euclid_csOf] at h; exact tri3_eq_zero_of_far h _ _
  · rw [← euclid_csOf] at h; rw [tri3_comm23]; exact tri3_eq_zero_of_far h _ _
  · rw [← euclid_csOf] at h; rw [tri3_comm12, tri3_comm23]; exact tri3_eq_zero_of_far h _ _

/-- Slopes where the area is `0` on the box. -/
theorem slopes_of_zero {B G : V9 (Ival α)} (hz : ∀ x, InBox B x → triArea x = 0)
    (hG : ∀ i c, Encl (G.ent i c) 0) : TriSlopes B G :=
  fun x hx i c t ht => ⟨0, hG i c, by rw [hz _ ht, hz _ hx]; ring⟩

/-- Slopes of a gradient with invalid entries. -/
theorem slopes_of_bad {B G : V9 (Ival α)} (hG : ∀ i c, (G.ent i c).ok = false) : TriSlopes B G := by
  intro x hx i c t ht
  rcases eq_or_ne t 0 with rfl | h0
  · exact ⟨0, Encl.of_not_ok (hG i c), by rw [addE_zero]; ring⟩
  · exact ⟨(triArea (addE x i c t) - triArea x) / t, Encl.of_not_ok (hG i c), by field_simp⟩

theorem zeroG_encl (i c : Fin 3) : Encl ((zeroG : V9 (Ival α)).ent i c) 0 := by
  unfold zeroG; rw [ent_ofFn9]; exact Encl.zero

/-! ## Removal of containing discs -/

/-- `true` if `p` lies in the discs that are active in `a`. -/
def InAct (x : V9 ℝ) (a : Bool × Bool × Bool) (p : Pt) : Prop :=
  (a.1 = true → p ∈ cdisk (csOf x 0) (x.rr 0)) ∧ (a.2.1 = true → p ∈ cdisk (csOf x 1) (x.rr 1)) ∧
    (a.2.2 = true → p ∈ cdisk (csOf x 2) (x.rr 2))

/-- The relations used by `actStep` hold at `x`. -/
def RelOk (x : V9 ℝ) (i j : Fin 3) (r : Nat) : Prop :=
  (r = relInIJ → cdisk (csOf x i) (x.rr i) ⊆ cdisk (csOf x j) (x.rr j)) ∧
    (r = relInJI → cdisk (csOf x j) (x.rr j) ⊆ cdisk (csOf x i) (x.rr i))

theorem relOk_of_box {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (i j : Fin 3) :
    RelOk x i j (pairB B i j).rel := by
  constructor
  · intro h
    have := pairB_inIJ h hx
    exact cdisk_subset_cdisk (by rw [euclid_csOf]; exact this)
  · intro h
    have := pairB_inJI h hx
    exact cdisk_subset_cdisk (by rw [euclid_csOf, cdist_comm]; exact this)

/-- One removal step on a pair, as in `actStep`. -/
def stp (r : Nat) (ai aj : Bool) : Bool × Bool :=
  if ai && aj then (if r == relInIJ then (ai, false) else if r == relInJI then (false, aj) else (ai, aj))
  else (ai, aj)

theorem actStep_eq (r01 r02 r12 : Nat) (a0 a1 a2 : Bool) :
    actStep r01 r02 r12 (a0, a1, a2) =
      ((stp r02 (stp r01 a0 a1).1 a2).1,
        (stp r12 (stp r01 a0 a1).2 (stp r02 (stp r01 a0 a1).1 a2).2).1,
        (stp r12 (stp r01 a0 a1).2 (stp r02 (stp r01 a0 a1).1 a2).2).2) := by
  unfold actStep stp; rfl

theorem stp_sem {r : Nat} {ai aj : Bool} {P Q : Prop} (hu : r = relInIJ → P → Q)
    (hv : r = relInJI → Q → P) (h1 : (stp r ai aj).1 = true → P) (h2 : (stp r ai aj).2 = true → Q) :
    (ai = true → P) ∧ (aj = true → Q) := by
  unfold stp at h1 h2
  by_cases e1 : r = relInIJ
  · subst e1
    cases ai <;> cases aj <;> simp_all
  · by_cases e2 : r = relInJI
    · subst e2
      cases ai <;> cases aj <;> simp_all [relInIJ, relInJI]
    · cases ai <;> cases aj <;> simp_all

/-- **The discs removed by `actStep` contain the intersection of the remaining ones.** -/
theorem actStep_sub {x : V9 ℝ} {r01 r02 r12 : Nat} (h01 : RelOk x 0 1 r01) (h02 : RelOk x 0 2 r02)
    (h12 : RelOk x 1 2 r12) (a : Bool × Bool × Bool)
    (hI : ∀ p, InAct x a p → InAct x (true, true, true) p) :
    ∀ p, InAct x (actStep r01 r02 r12 a) p → InAct x (true, true, true) p := by
  obtain ⟨a0, a1, a2⟩ := a
  intro p hp
  apply hI
  rw [actStep_eq] at hp
  obtain ⟨p0, p1, p2⟩ := hp
  obtain ⟨q1, q2⟩ := stp_sem (fun e h => h12.1 e h) (fun e h => h12.2 e h) p1 p2
  obtain ⟨q0, q2'⟩ := stp_sem (fun e h => h02.1 e h) (fun e h => h02.2 e h) p0 q2
  obtain ⟨q0', q1'⟩ := stp_sem (fun e h => h01.1 e h) (fun e h => h01.2 e h) q0 q1
  exact ⟨q0', q1', q2'⟩

/-! ## Code 2: one disc -/

theorem triArea_disc {x : V9 ℝ} {i : Fin 3}
    (h : ∀ p, p ∈ cdisk (csOf x i) (x.rr i) → InAct x (true, true, true) p) (hr : 0 ≤ x.rr i) :
    triArea x = Real.pi * x.rr i ^ 2 := by
  unfold triArea tri3 area
  have e : cdisk (csOf x 0) (x.rr 0) ∩ cdisk (csOf x 1) (x.rr 1) ∩ cdisk (csOf x 2) (x.rr 2) =
      cdisk (csOf x i) (x.rr i) := by
    apply Subset.antisymm (tri_sub_disc x i)
    intro p hp
    obtain ⟨h0, h1, h2⟩ := h p hp
    exact ⟨⟨h0 rfl, h1 rfl⟩, h2 rfl⟩
  rw [e, volume_cdisk _ hr, ENNReal.toReal_ofReal (by positivity)]

/-- **Slopes of one disc**: where the area is `π rᵢ²` on the box, `discG B i` gives slopes. -/
theorem slopes_disc {B : V9 (Ival α)} {i : Fin 3}
    (hA : ∀ x, InBox B x → triArea x = Real.pi * x.rr i ^ 2) : TriSlopes B (discG B i) := by
  intro x hx i' c t ht
  unfold discG
  rw [ent_ofFn9]
  by_cases hc : i' = i ∧ c = 2
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [decide_true, Fin.isValue, Fin.val_two, Bool.and_self, if_true]
    have hr : (addE x i' 2 t).rr i' = x.rr i' + t := by
      show (addE x i' 2 t).ent i' 2 = x.ent i' 2 + t
      rw [ent_addE]; simp
    refine ⟨Real.pi * (x.rr i' + (addE x i' 2 t).rr i'), ?_, ?_⟩
    · have hm : Encl (B.rr i') ((x.rr i' + (addE x i' 2 t).rr i') / 2) := by
        have e1 : Encl (B.rr i') (x.rr i') := hx i' 2
        have e2 : Encl (B.rr i') ((addE x i' 2 t).rr i') := ht i' 2
        rcases le_total (x.rr i') ((addE x i' 2 t).rr i') with h | h
        · exact encl_between e1 e2 (by linarith) (by linarith)
        · exact encl_between e2 e1 (by linarith) (by linarith)
      exact (twoPiIv_encl.mul hm).congr (by ring)
    · rw [hA _ ht, hA _ hx, hr]; ring
  · have hne : ¬ (decide (i' = i) && decide (c.val = 2)) = true := by
      intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact hc ⟨e.1, Fin.ext e.2⟩
    rw [if_neg hne]
    refine ⟨0, Encl.zero, ?_⟩
    have hr : (addE x i' c t).rr i = x.rr i := by
      show (addE x i' c t).ent i 2 = x.ent i 2
      rw [ent_addE, if_neg]
      rintro ⟨e1, e2⟩
      exact hc ⟨e1.symm, e2.symm⟩
    rw [hA _ ht, hA _ hx, hr]; ring

theorem inAct_one {x : V9 ℝ} {a : Bool × Bool × Bool} {p : Pt}
    (hI : ∀ p, InAct x a p → InAct x (true, true, true) p) (h1 : actNum a = 1)
    (hp : p ∈ cdisk (csOf x (actIdx1 a)) (x.rr (actIdx1 a))) : InAct x (true, true, true) p := by
  apply hI
  obtain ⟨a0, a1, a2⟩ := a
  unfold actNum at h1
  unfold actIdx1 at hp
  cases a0 <;> cases a1 <;> cases a2 <;> simp_all [InAct]

/-- **Code 2 gives slopes.** -/
theorem slopes_coreLow_disc {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeDisc) : TriSlopes B C.G := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
    Bool.and_eq_true] at c2
  generalize hact : actStep _ _ _ (actStep _ _ _ (actStep _ _ _ (true, true, true))) = a at c4 ⊢
  apply slopes_disc
  intro x hx
  have r01 := relOk_of_box hx 0 1
  have r02 := relOk_of_box hx 0 2
  have r12 := relOk_of_box hx 1 2
  have hI : ∀ p, InAct x a p → InAct x (true, true, true) p := by
    rw [← hact]
    exact actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _
      fun p h => h))
  have hn : actNum a = 1 := by simpa using c4
  refine triArea_disc (fun p hp => inAct_one hI hn hp) ?_
  generalize actIdx1 a = i
  have hpi : 0 < val (B.rr i).lo := by
    obtain ⟨⟨p0, p1⟩, p2⟩ := c2
    fin_cases i
    · exact (isPos_sound p0).2
    · exact (isPos_sound p1).2
    · exact (isPos_sound p2).2
  exact (hpi.trans_le ((hx i 2).lo_le (hok i 2))).le

end T3

end Gap2

end

end TSPConstantL2
