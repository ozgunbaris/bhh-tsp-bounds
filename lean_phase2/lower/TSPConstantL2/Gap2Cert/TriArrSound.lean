/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriAngleSound
import TSPConstantL2.Gap2Cert.TriArrReal

/-!
# Soundness of the arrangement certificate `arrCert`

**`arrCert_sound`**: if `arrCert B = some D`, then for every configuration `x` of the box `B`, the
configuration turned by `D.q` quarter turns (`rotRQ`) satisfies `Arrangement` of
`TSPConstantL2/Gap2/TriDeriv.lean` with the point `z = (D.zx, D.zy)`, `n = D.brk.length + 1`
pieces, the breakpoints `brkFun` (the directions from `z` of the crossings `D.brk`) and the discs
`D.idx`. The proof checks the hypotheses of `arrangement_of_cond` stage by stage:
`crossX_sound` (crossing points), `atan2P_sound` and `dirArg_of_polar` (directions),
`mem_brkList` and `sortedOk_spec` (breakpoints), `testDir_sound`, `radIv_sound`, `minIdx_sound`
(tests).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 ltC PairB PairG Pairs pairB pairG allPairB allPairG relCross atanIv
  quotIv halfPiIv badI rot1 rotQ crPair crSign crThird crossIv radIv minIdx ArrData inThird zPoint
  insSorted sortedOk atan2P crossX dirT insideOk outsideOk inRangeOk isBrk brkList testDir
  idxOf arrCertQ arrCert qAt pt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Configurations -/

/-- The centres of a configuration. -/
def csOf (x : V9 ℝ) : Fin 3 → Pt := fun i => (x.cx i, x.cy i)

/-- The quarter turn `(x, y) ↦ (-y, x)` of every centre. -/
def rotR1 (x : V9 ℝ) : V9 ℝ :=
  ⟨-x.y0, x.x0, x.r0, -x.y1, x.x1, x.r1, -x.y2, x.x2, x.r2⟩

/-- `q` quarter turns. -/
def rotRQ : ℕ → V9 ℝ → V9 ℝ
  | 0, x => x
  | q + 1, x => rotR1 (rotRQ q x)

theorem inBox_rot1 {B : V9 (Ival α)} {x : V9 ℝ} (h : InBox B x) : InBox (rot1 B) (rotR1 x) := by
  intro i c
  have e := fun i c => h i c
  fin_cases i <;> fin_cases c <;>
    simp only [V9.ent, rot1, rotR1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      if_true, if_false, zero_ne_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.reduceEqDiff] at e ⊢
  all_goals first
    | exact (e 0 1).neg | exact (e 1 1).neg | exact (e 2 1).neg
    | exact e 0 0 | exact e 1 0 | exact e 2 0 | exact e 0 2 | exact e 1 2 | exact e 2 2
    | simp_all

theorem inBox_rotQ {B : V9 (Ival α)} {x : V9 ℝ} (h : InBox B x) : ∀ q, InBox (rotQ q B) (rotRQ q x)
  | 0 => h
  | q + 1 => inBox_rot1 (inBox_rotQ h q)

/-! ## Crossing points over the box -/

/-- The sign of the crossing `c` as a real number. -/
def sgnOf (c : Fin 6) : ℝ := if crSign c then 1 else -1

theorem sgnOf_cases (c : Fin 6) : sgnOf c = 1 ∨ sgnOf c = -1 := by
  unfold sgnOf; split_ifs <;> simp

/-- The crossing point `c` of the configuration `x`. -/
def crossOf (x : V9 ℝ) (c : Fin 6) : Pt :=
  crossPt (csOf x (crPair c).1) (csOf x (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2)
    (sgnOf c)

theorem pairG_get (B : V9 (Ival α)) (c : Fin 6) :
    (allPairG B (allPairB B)).get (crPair c).1 (crPair c).2 =
      pairG (B.rr (crPair c).1) (B.rr (crPair c).2) (pairB B (crPair c).1 (crPair c).2) := by
  fin_cases c <;> rfl

theorem crPair_lt (c : Fin 6) : (crPair c).1 < (crPair c).2 := by
  fin_cases c <;> decide

/-- **The crossing points are enclosed.** -/
theorem crossX_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {c : Fin 6}
    (hcr : (pairB B (crPair c).1 (crPair c).2).rel = relCross) :
    Encl (crossX B (allPairG B (allPairB B)) c).1 (crossOf x c).1 ∧
      Encl (crossX B (allPairG B (allPairB B)) c).2 (crossOf x c).2 := by
  obtain ⟨hux, huy, hh, ha, -, -, -⟩ := pairG_sound hx hcr
  have ea : Encl (B.cx (crPair c).1) (x.cx (crPair c).1) := hx _ 0
  have eb : Encl (B.cy (crPair c).1) (x.cy (crPair c).1) := hx _ 1
  unfold crossX crossIv
  dsimp only
  rw [pairG_get]
  have e1 : (crossOf x c).1 = x.cx (crPair c).1 +
      trA (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) *
        ((x.cx (crPair c).2 - x.cx (crPair c).1) / cdist x (crPair c).1 (crPair c).2) -
      sgnOf c * (trH (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) *
        ((x.cy (crPair c).2 - x.cy (crPair c).1) / cdist x (crPair c).1 (crPair c).2)) := by
    unfold crossOf crossPt csOf pdist cdist; ring
  have e2 : (crossOf x c).2 = x.cy (crPair c).1 +
      trA (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) *
        ((x.cy (crPair c).2 - x.cy (crPair c).1) / cdist x (crPair c).1 (crPair c).2) +
      sgnOf c * (trH (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) *
        ((x.cx (crPair c).2 - x.cx (crPair c).1) / cdist x (crPair c).1 (crPair c).2)) := by
    unfold crossOf crossPt csOf pdist cdist; ring
  rw [e1, e2]
  unfold sgnOf
  split_ifs
  · exact ⟨((ea.add (ha.mul hux)).sub (hh.mul huy)).congr (by ring),
      ((eb.add (ha.mul huy)).add (hh.mul hux)).congr (by ring)⟩
  · exact ⟨((ea.add (ha.mul hux)).sub (hh.mul huy).neg).congr (by ring),
      ((eb.add (ha.mul huy)).add (hh.mul hux).neg).congr (by ring)⟩

/-! ## Principal directions -/

/-- **`atan2P` encloses the principal polar angle**, in the polar form. -/
theorem atan2P_sound {Y X : Ival α} {y x : ℝ} (hY : Encl Y y) (hX : Encl X x)
    (hok : (atan2P Y X).ok = true) :
    0 < x ^ 2 + y ^ 2 ∧ ∃ θ : ℝ, Encl (atan2P Y X) θ ∧
      x = √(x ^ 2 + y ^ 2) * Real.cos θ ∧ y = √(x ^ 2 + y ^ 2) * Real.sin θ := by
  unfold atan2P at hok ⊢
  split_ifs at hok ⊢ with h0 h1 h3 h4
  · simp [badI] at hok
  all_goals
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h0
    obtain ⟨hXo, hYo⟩ := h0
  · have hx : 0 < x := (isPos_sound h1).2.trans_le (hX.lo_le hXo)
    exact ⟨by positivity, _, atanIv_sound (quotIv_encl hY hX), polar_of_pos hx⟩
  · have hy : 0 < y := (isPos_sound h3).2.trans_le (hY.lo_le hYo)
    refine ⟨by positivity, _, halfPiIv_encl.sub (atanIv_sound (quotIv_encl hX hY)), ?_⟩
    obtain ⟨e1, e2⟩ := polar_of_pos (y := x) hy
    rw [add_comm (y ^ 2)] at e1 e2
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨e2, e1⟩
  · have hp := (isPos_sound h4).2
    rw [(val_neg _ (hY.fin_hi hYo)).2] at hp
    have hy : 0 < -y := by linarith [hY.le_hi hYo]
    refine ⟨by nlinarith, _, halfPiIv_encl.neg.sub (atanIv_sound (quotIv_encl hX hY)), ?_⟩
    obtain ⟨e1, e2⟩ := polar_of_pos (y := -x) hy
    rw [neg_div_neg_eq, neg_sq, neg_sq, add_comm (y ^ 2)] at e1 e2
    have c1 : Real.cos (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.sin (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.cos_neg, add_comm, Real.cos_add_pi_div_two]
    have c2 : Real.sin (-(Real.pi / 2) - Real.arctan (x / y)) = -Real.cos (Real.arctan (x / y)) := by
      rw [sub_eq_add_neg, ← neg_add, Real.sin_neg, add_comm, Real.sin_add_pi_div_two]
    rw [c1, c2]
    constructor <;> linarith
  · simp [badI] at hok

/-- A point in the polar form around `z` with angle `θ ∈ (-π, π]` has direction `θ`. -/
theorem dirArg_of_polar {z X : Pt} {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hpos : 0 < (X.1 - z.1) ^ 2 + (X.2 - z.2) ^ 2)
    (h1 : X.1 - z.1 = √((X.1 - z.1) ^ 2 + (X.2 - z.2) ^ 2) * Real.cos θ)
    (h2 : X.2 - z.2 = √((X.1 - z.1) ^ 2 + (X.2 - z.2) ^ 2) * Real.sin θ) : dirArg z X = θ := by
  have hX : X = rayPt z (√((X.1 - z.1) ^ 2 + (X.2 - z.2) ^ 2)) θ := by
    unfold rayPt; ext <;> simp only <;> linarith
  rw [hX]
  exact dirArg_rayPt z (Real.sqrt_pos.mpr hpos) hθ

theorem piIv_lo_le (h : (TSPCheck.Lens.piIv : Ival α).ok = true) :
    val (TSPCheck.Lens.piIv : Ival α).lo ≤ Real.pi :=
  Lens.piIv_sound.lo_le h

/-- **The direction of a certified crossing**: in `(-π, π)` and enclosed by `dirT`. -/
theorem dirT_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {c : Fin 6}
    (hcr : (pairB B (crPair c).1 (crPair c).2).rel = relCross) {zx zy : α}
    (hr : inRangeOk B (allPairG B (allPairB B)) zx zy c = true) :
    -Real.pi < dirArg (val zx, val zy) (crossOf x c) ∧
      dirArg (val zx, val zy) (crossOf x c) < Real.pi ∧
      IIn (dirT B (allPairG B (allPairB B)) zx zy c) (dirArg (val zx, val zy) (crossOf x c)) := by
  unfold inRangeOk at hr
  dsimp only at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hpo, hTo⟩, hl⟩, hh⟩ := hr
  obtain ⟨cx, cy⟩ := crossX_sound hx hcr (c := c)
  have hY := cy.sub (encl_pt zy)
  have hX := cx.sub (encl_pt zx)
  obtain ⟨hpos, θ, hθ, e1, e2⟩ := atan2P_sound hY hX hTo
  change Encl (dirT B (allPairG B (allPairB B)) zx zy c) θ at hθ
  have hpi := piIv_lo_le (α := α) hpo
  obtain ⟨f1, -, l1⟩ := ltC_sound hl
  obtain ⟨-, -, l2⟩ := ltC_sound hh
  have fpi : isFin (TSPCheck.Lens.piIv : Ival α).lo = true := (Lens.piIv_sound (α := α)).fin_lo hpo
  rw [(val_neg _ fpi).2] at l1
  have t1 := hθ.lo_le hTo
  have t2 := hθ.le_hi hTo
  have hθr : θ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hd : dirArg (val zx, val zy) (crossOf x c) = θ :=
    dirArg_of_polar ⟨hθr.1, hθr.2.le⟩ hpos e1 e2
  rw [hd]
  exact ⟨hθr.1, hθr.2, t1, t2⟩

/-! ## The breakpoint list -/

theorem mem_insSorted (T : Fin 6 → Ival α) (c c' : Fin 6) :
    ∀ l : List (Fin 6), c' ∈ insSorted T c l ↔ c' = c ∨ c' ∈ l
  | [] => by simp [insSorted]
  | d :: l => by
    unfold insSorted
    split_ifs
    · simp
    · rw [List.mem_cons, mem_insSorted T c c' l, List.mem_cons]; tauto

theorem mem_foldl_ins (T : Fin 6 → Ival α) (c' : Fin 6) :
    ∀ (L acc : List (Fin 6)),
      c' ∈ L.foldl (fun l c => insSorted T c l) acc ↔ c' ∈ L ∨ c' ∈ acc
  | [], acc => by simp
  | c :: L, acc => by
    rw [List.foldl_cons, mem_foldl_ins T c' L, mem_insSorted, List.mem_cons]; tauto

theorem mem_brkList {B : V9 (Ival α)} {PG : Pairs (PairG α)} {zx zy : α} {c : Fin 6} :
    c ∈ brkList B PG zx zy ↔ isBrk B PG c = true := by
  unfold brkList
  rw [mem_foldl_ins]
  simp

theorem sortedOk_spec (T : Fin 6 → Ival α) :
    ∀ (l : List (Fin 6)), sortedOk T l = true → ∀ m (h : m + 1 < l.length),
      ltC (T (l[m]'(by omega))).hi (T (l[m + 1]'h)).lo = true
  | [], _, m, h => by simp at h
  | [_], _, m, h => by simp at h
  | a :: b :: l, hs, m, h => by
    unfold sortedOk at hs
    simp only [Bool.and_eq_true] at hs
    cases m with
    | zero => simpa using hs.1
    | succ m =>
      have := sortedOk_spec T (b :: l) hs.2 m (by simp at h ⊢; omega)
      simpa using this

/-! ## Tests -/

/-- The exit distance over the box. -/
theorem radIv_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) (zx zy : α) (i : Fin 3)
    {C S : Ival α} {t : ℝ} (hC : Encl C (Real.cos t)) (hS : Encl S (Real.sin t)) :
    Encl (radIv B zx zy i C S) (radOf (val zx, val zy) (csOf x i) (x.rr i) t) := by
  have w1 : Encl ((pt zx).sub (B.cx i)) (val zx - x.cx i) := (encl_pt zx).sub (hx i 0)
  have w2 : Encl ((pt zy).sub (B.cy i)) (val zy - x.cy i) := (encl_pt zy).sub (hx i 1)
  have hr : Encl (B.rr i) (x.rr i) := hx i 2
  unfold radIv
  dsimp only
  refine (((w1.mul hC).add (w2.mul hS)).neg.add
    ((hr.sqr.sub ((w1.mul hS).sub (w2.mul hC)).sqr).sqrt)).congr ?_
  simp only [radOf, radR, rayP, rayS, csOf]

/-- `minIdx` certifies the strict minimum. -/
theorem minIdx_sound {R : Fin 3 → Ival α} {v : Fin 3 → ℝ} (hR : ∀ i, Encl (R i) (v i)) {I : Fin 3}
    (h : minIdx R = some I) : ∀ j, j ≠ I → v I < v j := by
  have key : ∀ I' : Fin 3, ((R I').ok && (List.finRange 3).all fun j =>
      j == I' || ((R j).ok && ltC (R I').hi (R j).lo)) = true → ∀ j, j ≠ I' → v I' < v j := by
    intro I' hok j hj
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨hIo, hall⟩ := hok
    rcases hall j with e | ⟨hjo, hlt⟩
    · exact absurd e hj
    · obtain ⟨-, -, e⟩ := ltC_sound hlt
      linarith [(hR I').le_hi hIo, (hR j).lo_le hjo]
  unfold minIdx at h
  dsimp only at h
  split_ifs at h with h0 h1 h2
  · cases h; exact key 0 h0
  · cases h; exact key 1 h1
  · cases h; exact key 2 h2

/-- A certified direction vector `(a, b)` strictly between two angles gives a test angle with
enclosed cosine and sine. -/
theorem test_of_atan2P {a b : α} {lo hi : ℝ} (hok : (atan2P (pt b) (pt a)).ok = true)
    (h1 : lo < val (atan2P (pt b) (pt a)).lo) (h2 : val (atan2P (pt b) (pt a)).hi < hi) :
    ∃ t, lo < t ∧ t < hi ∧ Encl (qAt a b) (Real.cos t) ∧ Encl (qAt b a) (Real.sin t) := by
  obtain ⟨hpos, θ, hθ, e1, e2⟩ := atan2P_sound (encl_pt b) (encl_pt a) hok
  have hs : 0 < √(val a ^ 2 + val b ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨θ, by linarith [hθ.lo_le hok], by linarith [hθ.le_hi hok], ?_, ?_⟩
  · have : Real.cos θ = val a / √(val a ^ 2 + val b ^ 2) := by
      field_simp; linarith
    rw [this]; exact qAt_encl a b
  · have : Real.sin θ = val b / √(val b ^ 2 + val a ^ 2) := by
      rw [add_comm]; field_simp; linarith
    rw [this]; exact qAt_encl b a

/-- The breakpoint function: `-π`, the directions of the crossings `brk`, `π`. -/
def brkFun (x : V9 ℝ) (z : Pt) (brk : List (Fin 6)) (k : ℕ) : ℝ :=
  if k = 0 then -Real.pi else if k ≤ brk.length then dirArg z (crossOf x (brk.getD (k - 1) 0))
  else Real.pi

theorem brkFun_ge {x : V9 ℝ} {z : Pt} {brk : List (Fin 6)}
    (dirs : ∀ m, m < brk.length → -Real.pi < dirArg z (crossOf x (brk.getD m 0)) ∧
      dirArg z (crossOf x (brk.getD m 0)) < Real.pi) (k : ℕ) : -Real.pi ≤ brkFun x z brk k := by
  unfold brkFun
  split_ifs with h1 h2
  · exact le_rfl
  · exact (dirs (k - 1) (by omega)).1.le
  · linarith [Real.pi_pos]

theorem brkFun_le {x : V9 ℝ} {z : Pt} {brk : List (Fin 6)}
    (dirs : ∀ m, m < brk.length → -Real.pi < dirArg z (crossOf x (brk.getD m 0)) ∧
      dirArg z (crossOf x (brk.getD m 0)) < Real.pi) (k : ℕ) : brkFun x z brk k ≤ Real.pi := by
  unfold brkFun
  split_ifs with h1 h2
  · linarith [Real.pi_pos]
  · exact (dirs (k - 1) (by omega)).2.le
  · exact le_rfl

theorem getD_mem {l : List (Fin 6)} {m : ℕ} (h : m < l.length) : l.getD m 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **The test angle of a piece.** -/
theorem testDir_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x)
    (hcr : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross) {zx zy : α}
    {brk : List (Fin 6)} (hbr : ∀ c ∈ brk, inRangeOk B (allPairG B (allPairB B)) zx zy c = true)
    {k : ℕ} (hk : k ≤ brk.length) {C S : Ival α}
    (h : testDir B (allPairG B (allPairB B)) zx zy brk k = some (C, S)) :
    ∃ t ∈ Icc (brkFun x (val zx, val zy) brk k) (brkFun x (val zx, val zy) brk (k + 1)),
      Encl C (Real.cos t) ∧ Encl S (Real.sin t) := by
  have dir : ∀ m, m < brk.length →
      -Real.pi < dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) ∧
        dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) < Real.pi ∧
        IIn (dirT B (allPairG B (allPairB B)) zx zy (brk.getD m 0))
          (dirArg (val zx, val zy) (crossOf x (brk.getD m 0))) :=
    fun m hm => dirT_sound hx (hcr _) (hbr _ (getD_mem hm))
  unfold testDir at h
  by_cases hk0 : k = 0 ∨ k = brk.length
  · rw [if_pos hk0] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have dirs : ∀ m, m < brk.length → -Real.pi < dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) ∧
        dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) < Real.pi :=
      fun m hm => ⟨(dir m hm).1, (dir m hm).2.1⟩
    rcases hk0 with rfl | rfl
    · exact ⟨-Real.pi, ⟨by simp [brkFun], brkFun_ge dirs 1⟩, (Encl.ofInt (-1)).congr (by simp),
        Encl.zero.congr (by simp)⟩
    · refine ⟨Real.pi, ⟨brkFun_le dirs _, by simp [brkFun]⟩, (Encl.ofInt (-1)).congr (by simp),
        Encl.zero.congr (by simp)⟩
  · rw [if_neg hk0] at h
    dsimp only at h
    set T := dirT B (allPairG B (allPairB B)) zx zy with hT
    have key : ∀ a b : α, (if ((atan2P (pt b) (pt a)).ok &&
        ltC (T (brk.getD (k - 1) 0)).hi (atan2P (pt b) (pt a)).lo &&
        ltC (atan2P (pt b) (pt a)).hi (T (brk.getD k 0)).lo) = true
        then some (qAt a b, qAt b a) else none) = some (C, S) →
        ∃ t ∈ Icc (brkFun x (val zx, val zy) brk k) (brkFun x (val zx, val zy) brk (k + 1)),
          Encl C (Real.cos t) ∧ Encl S (Real.sin t) := by
      intro a b hab
      split_ifs at hab with hc
      cases hab
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hok, hlo⟩, hhi⟩ := hc
      obtain ⟨-, -, e1⟩ := ltC_sound hlo
      obtain ⟨-, -, e2⟩ := ltC_sound hhi
      obtain ⟨t, ht1, ht2, hC, hS⟩ := test_of_atan2P hok e1 e2
      refine ⟨t, ⟨?_, ?_⟩, hC, hS⟩
      · unfold brkFun
        rw [if_neg (by omega), if_pos (by omega)]
        have := (dir (k - 1) (by omega)).2.2.2
        linarith
      · unfold brkFun
        rw [if_neg (by omega), if_pos (by omega), show k + 1 - 1 = k by omega]
        have := (dir k (by omega)).2.2.1
        linarith
    exact key _ _ h

theorem insideOk_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {zx zy : α} {i : Fin 3}
    (h : insideOk B zx zy i = true) :
    (val zx - x.cx i) ^ 2 + (val zy - x.cy i) ^ 2 < x.rr i ^ 2 := by
  unfold insideOk at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨he, hr⟩, hl⟩ := h
  have E : Encl (((pt zx).sub (B.cx i)).sqr.add ((pt zy).sub (B.cy i)).sqr)
      ((val zx - x.cx i) ^ 2 + (val zy - x.cy i) ^ 2) :=
    ((encl_pt zx).sub (hx i 0)).sqr.add ((encl_pt zy).sub (hx i 1)).sqr
  have R : Encl (B.rr i).sqr (x.rr i ^ 2) := (hx i 2).sqr
  obtain ⟨-, -, e⟩ := ltC_sound hl
  linarith [E.le_hi he, R.lo_le hr]

theorem outsideOk_sound {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {c : Fin 6}
    (hcr : (pairB B (crPair c).1 (crPair c).2).rel = relCross)
    (h : outsideOk B (allPairG B (allPairB B)) c = true) :
    x.rr (crThird c) ^ 2 < ((crossOf x c).1 - x.cx (crThird c)) ^ 2 +
      ((crossOf x c).2 - x.cy (crThird c)) ^ 2 := by
  unfold outsideOk at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨he, hr⟩, hl⟩ := h
  obtain ⟨cx, cy⟩ := crossX_sound hx hcr (c := c)
  have E : Encl (((crossX B (allPairG B (allPairB B)) c).1.sub (B.cx (crThird c))).sqr.add
      ((crossX B (allPairG B (allPairB B)) c).2.sub (B.cy (crThird c))).sqr)
      (((crossOf x c).1 - x.cx (crThird c)) ^ 2 + ((crossOf x c).2 - x.cy (crThird c)) ^ 2) :=
    (cx.sub (hx (crThird c) 0)).sqr.add (cy.sub (hx (crThird c) 1)).sqr
  have R : Encl (B.rr (crThird c)).sqr (x.rr (crThird c) ^ 2) := (hx (crThird c) 2).sqr
  obtain ⟨-, -, e⟩ := ltC_sound hl
  linarith [E.lo_le he, R.le_hi hr]

theorem exists_cr : ∀ a b l : Fin 3, a < b → l ≠ a → l ≠ b → ∀ sb : Bool,
    ∃ c : Fin 6, crPair c = (a, b) ∧ crSign c = sb ∧ crThird c = l := by decide

/-- The breakpoints increase strictly when the directions do. -/
theorem brkFun_strict {x : V9 ℝ} {z : Pt} {brk : List (Fin 6)}
    (dirs : ∀ m, m < brk.length → -Real.pi < dirArg z (crossOf x (brk.getD m 0)) ∧
      dirArg z (crossOf x (brk.getD m 0)) < Real.pi)
    (step : ∀ m, m + 1 < brk.length →
      dirArg z (crossOf x (brk.getD m 0)) < dirArg z (crossOf x (brk.getD (m + 1) 0))) :
    ∀ k < brk.length + 1, brkFun x z brk k < brkFun x z brk (k + 1) := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have e0 : brkFun x z brk 0 = -Real.pi := by simp [brkFun]
    rw [e0]
    unfold brkFun
    rw [if_neg (by omega)]
    split_ifs with h1
    · simpa using (dirs 0 (by omega)).1
    · linarith [Real.pi_pos]
  · have e1 : brkFun x z brk k = dirArg z (crossOf x (brk.getD (k - 1) 0)) := by
      unfold brkFun; rw [if_neg (by omega), if_pos (by omega)]
    rw [e1]
    unfold brkFun
    rw [if_neg (by omega)]
    split_ifs with h1
    · rw [show k + 1 - 1 = k by omega]
      have := step (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    · exact (dirs (k - 1) (by omega)).2

/-! ## The certificate -/

/-- Crossing on the whole box for the three pairs gives `Cross` at every configuration. -/
theorem cross_of_rel {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {a b : Fin 3}
    (h : (pairB B a b).rel = relCross) : Cross (pdist (csOf x a) (csOf x b)) (x.rr a) (x.rr b) := by
  have hc := pairB_cross h hx
  obtain ⟨hdo, hro, hso, -, hX⟩ := hc
  exact hX _ _ _ (iin_of_encl (pairB_sound hx a b).2.2 hdo) (iin_of_encl (hx a 2) hro)
    (iin_of_encl (hx b 2) hso)

/-- **Soundness of the certificate for one quarter turn.** -/
theorem arrCertQ_sound {B0 : V9 (Ival α)} {q : ℕ} {D : ArrData α} (h : arrCertQ B0 q = some D)
    {x : V9 ℝ} (hx : InBox (rotQ q B0) x) :
    Arrangement (csOf x) (fun i => x.rr i) (val D.zx, val D.zy) (D.brk.length + 1)
      (brkFun x (val D.zx, val D.zy) D.brk) (fun k => D.idx.getD k 0) := by
  unfold arrCertQ at h
  dsimp only at h
  generalize rotQ q B0 = B at h hx
  split_ifs at h with h1 h2 h3 h4 h5
  all_goals try simp at h
  cases h
  dsimp only
  -- the three pairs cross
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
    Bool.and_eq_false_iff, not_or] at h1
  have r01 : (pairB B 0 1).rel = relCross := by simp_all [allPairB]
  have r02 : (pairB B 0 2).rel = relCross := by simp_all [allPairB]
  have r12 : (pairB B 1 2).rel = relCross := by simp_all [allPairB]
  have hcr : ∀ c : Fin 6, (pairB B (crPair c).1 (crPair c).2).rel = relCross := by
    intro c; fin_cases c <;> assumption
  have hcab : ∀ a b : Fin 3, a < b → (pairB B a b).rel = relCross := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | assumption | exact absurd hab (by decide)
  generalize zPoint B (crossX B (allPairG B (allPairB B))) = zp at *
  obtain ⟨zx, zy⟩ := zp
  dsimp only at h2 h3 h4 h5 ⊢
  generalize hbrk : brkList B (allPairG B (allPairB B)) zx zy = brk at h4 h5 ⊢
  -- the checks
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h2 h3 h4
  obtain ⟨⟨i0, i1⟩, i2⟩ := h2
  have hin : ∀ i : Fin 3, insideOk B zx zy i = true := by
    intro i; fin_cases i <;> assumption
  have hrange : ∀ c ∈ brk, inRangeOk B (allPairG B (allPairB B)) zx zy c = true := by
    intro c hc
    rw [← hbrk, mem_brkList] at hc
    have := List.all_eq_true.mp h3 c (List.mem_finRange c)
    rwa [if_pos hc] at this
  have dir : ∀ m, m < brk.length →
      -Real.pi < dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) ∧
        dirArg (val zx, val zy) (crossOf x (brk.getD m 0)) < Real.pi ∧
        IIn (dirT B (allPairG B (allPairB B)) zx zy (brk.getD m 0))
          (dirArg (val zx, val zy) (crossOf x (brk.getD m 0))) :=
    fun m hm => dirT_sound hx (hcr _) (hrange _ (getD_mem hm))
  have hsort := sortedOk_spec _ brk h4
  have hsome : ∀ k, k < brk.length + 1 →
      (idxOf B (allPairG B (allPairB B)) zx zy brk k).isSome = true := by
    intro k hk
    exact List.all_eq_true.mp h5 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  apply arrangement_of_cond
  · -- radii
    intro i
    fin_cases i
    · exact (cross_of_rel hx r01).ri_pos
    · exact (cross_of_rel hx r01).rj_pos
    · exact (cross_of_rel hx r02).rj_pos
  · intro i; exact insideOk_sound hx (hin i)
  · intro a b hab; exact cross_of_rel hx (hcab a b hab)
  · simp [brkFun]
  · simp [brkFun]
  · -- strictly increasing breakpoints
    refine brkFun_strict (fun m hm => ⟨(dir m hm).1, (dir m hm).2.1⟩) ?_
    intro m hm
    have hlt := hsort m hm
    have a1 := (dir m (by omega)).2.2.2
    have a2 := (dir (m + 1) hm).2.2.1
    rw [List.getD_eq_getElem _ _ (by omega)] at a1 ⊢
    rw [List.getD_eq_getElem _ _ hm] at a2 ⊢
    obtain ⟨-, -, e⟩ := ltC_sound hlt
    linarith
  · -- every crossing is outside its third disc or a breakpoint
    intro a b l hab hla hlb sr hs
    obtain ⟨c, hcp, hcs, hct⟩ := exists_cr a b l hab hla hlb (decide (sr = 1))
    have hsr : sgnOf c = sr := by
      unfold sgnOf; rw [hcs]
      rcases hs with rfl | rfl <;> norm_num
    have hX : crossOf x c = crossPt (csOf x a) (csOf x b) (x.rr a) (x.rr b) sr := by
      unfold crossOf; rw [hcp, hsr]
    rw [← hX]
    by_cases hb : isBrk B (allPairG B (allPairB B)) c = true
    · right
      have hm : c ∈ brk := by rw [← hbrk, mem_brkList]; exact hb
      obtain ⟨m, hm1, hm2⟩ := List.mem_iff_getElem.mp hm
      refine ⟨m + 1, by omega, by omega, ?_⟩
      unfold brkFun
      rw [if_neg (by omega), if_pos (by omega), show m + 1 - 1 = m by omega,
        List.getD_eq_getElem _ _ hm1, hm2]
    · left
      have ho : outsideOk B (allPairG B (allPairB B)) c = true := by
        unfold isBrk at hb
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hb
        simpa using hb.2
      have := outsideOk_sound hx (hcr c) ho
      rw [hct] at this
      exact this
  · -- the tests
    intro k hk
    have hs := hsome k hk
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp hs
    have hidx : (List.map ((fun o => o.getD 0) ∘ idxOf B (allPairG B (allPairB B)) zx zy brk)
        (List.range (brk.length + 1))).getD k 0 = I := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp [hI]
    rw [hidx]
    unfold idxOf at hI
    split at hI
    · simp at hI
    · rename_i C S hT
      obtain ⟨t, ht, hC, hS⟩ := testDir_sound hx hcr hrange (by omega) hT
      refine ⟨t, ht, ?_⟩
      exact minIdx_sound (fun i => radIv_sound hx zx zy i hC hS) hI

theorem arrCertQ_q {B0 : V9 (Ival α)} {q : ℕ} {D : ArrData α} (h : arrCertQ B0 q = some D) :
    D.q = q := by
  unfold arrCertQ at h
  dsimp only at h
  split_ifs at h
  all_goals try simp at h
  cases h; rfl

theorem arrCert_eq {B : V9 (Ival α)} {D : ArrData α} (h : arrCert B = some D) :
    ∃ q, arrCertQ B q = some D := by
  unfold arrCert at h
  split at h
  · rename_i D' h0; cases h; exact ⟨0, h0⟩
  · split at h
    · rename_i D' h1; cases h; exact ⟨1, h1⟩
    · split at h
      · rename_i D' h2; cases h; exact ⟨2, h2⟩
      · exact ⟨3, h⟩

/-- **Soundness of the arrangement certificate**: for every configuration `x` of the box, the
configuration turned by `D.q` quarter turns has the arrangement given by `D`. -/
theorem arrCert_sound {B : V9 (Ival α)} {D : ArrData α} (h : arrCert B = some D) {x : V9 ℝ}
    (hx : InBox B x) :
    Arrangement (csOf (rotRQ D.q x)) (fun i => (rotRQ D.q x).rr i) (val D.zx, val D.zy)
      (D.brk.length + 1) (brkFun (rotRQ D.q x) (val D.zx, val D.zy) D.brk)
      (fun k => D.idx.getD k 0) := by
  obtain ⟨q, hq⟩ := arrCert_eq h
  rw [arrCertQ_q hq]
  exact arrCertQ_sound hq (inBox_rotQ hx q)

/-- The checks behind a certificate: the three pairs cross on the turned box, every breakpoint has a
certified direction, `z` is strictly inside the three discs. -/
theorem arrCertQ_facts {B0 : V9 (Ival α)} {q : ℕ} {D : ArrData α} (h : arrCertQ B0 q = some D) :
    (∀ c : Fin 6, (pairB (rotQ q B0) (crPair c).1 (crPair c).2).rel = relCross) ∧
      (∀ c ∈ D.brk, inRangeOk (rotQ q B0) (allPairG (rotQ q B0) (allPairB (rotQ q B0))) D.zx D.zy c
        = true) ∧
      ∀ i, insideOk (rotQ q B0) D.zx D.zy i = true := by
  unfold arrCertQ at h
  dsimp only at h
  generalize rotQ q B0 = B at h ⊢
  split_ifs at h with h1 h2 h3 h4 h5
  all_goals try simp at h
  cases h
  dsimp only
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
    Bool.and_eq_false_iff, not_or] at h1
  have r01 : (pairB B 0 1).rel = relCross := by simp_all [allPairB]
  have r02 : (pairB B 0 2).rel = relCross := by simp_all [allPairB]
  have r12 : (pairB B 1 2).rel = relCross := by simp_all [allPairB]
  refine ⟨fun c => by fin_cases c <;> assumption, ?_, ?_⟩
  · intro c hc
    rw [mem_brkList] at hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at h3
    have := List.all_eq_true.mp h3 c (List.mem_finRange c)
    rwa [if_pos hc] at this
  · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h2
    intro i; fin_cases i
    · exact h2.1.1
    · exact h2.1.2
    · exact h2.2

/-- **The directions of the breakpoints and the crossing of the three pairs**, for every
configuration of a certified box (after `D.q` quarter turns). -/
theorem arrCert_facts {B : V9 (Ival α)} {D : ArrData α} (h : arrCert B = some D) {x : V9 ℝ}
    (hx : InBox B x) :
    (∀ a b : Fin 3, a < b → Cross (pdist (csOf (rotRQ D.q x) a) (csOf (rotRQ D.q x) b))
        ((rotRQ D.q x).rr a) ((rotRQ D.q x).rr b)) ∧
      ∀ c ∈ D.brk, -Real.pi < dirArg (val D.zx, val D.zy) (crossOf (rotRQ D.q x) c) ∧
        dirArg (val D.zx, val D.zy) (crossOf (rotRQ D.q x) c) < Real.pi := by
  obtain ⟨q, hq⟩ := arrCert_eq h
  have hD := arrCertQ_q hq
  subst hD
  obtain ⟨hcr, hrange, -⟩ := arrCertQ_facts hq
  have hx' := inBox_rotQ hx D.q
  refine ⟨fun a b hab => ?_, fun c hc => ?_⟩
  · apply cross_of_rel hx'
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hab (by decide) | exact hcr 0 | exact hcr 2 | exact hcr 4
  · obtain ⟨h1, h2, -⟩ := dirT_sound hx' (hcr c) (hrange c hc)
    exact ⟨h1, h2⟩

end T3

end Gap2

end

end TSPConstantL2
