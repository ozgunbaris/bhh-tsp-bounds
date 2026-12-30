/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FarSweepSound

/-!
# Soundness of the angular sweep, part 2: one piece and the sums of one step and bin

For a configuration `(r₃, s, φ)` (`p₂ = pt2 r₃ s φ`, `p₃ = pt3 r₃`) and a step `ρa < |x| ≤ ρb` with
`ρa ≥ r₃`:

* `ArcsOK X …`: the twelve interval lists are sure or possible lists of the six families;
  `StepOK S …`: the Poisson data bound `Q` and `dQ` over the area interval `[aL, aH]` of the step and
  the counts of `o`.
* `piece_upper`: on a piece `(p, q)` every class point has `Q(k₀, A_x) ≤ cU`, the constant of the
  checker (`0` when the piece is excluded); `piece_lower`: if the lower constant `cL` is positive,
  every point of the piece with `ρa < |x| < ρb` is a class point with `cL ≤ dQ_{k₀}(A_x)`.
* `sweepPieces_upper`, `sweepPieces_lower`: the rounded sums of `sweepPieces` bound the sums
  `Σ c (v_{i+1} - v_i)` over consecutive breakpoints.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (Hw AI ArcSets PInfo pinfo StepQ Acc8 addU addL pieceStep sweepPieces minLo
  inside outside aPiL aPiH angOk)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Semantic conditions -/

/-- The twelve lists are sure and possible lists of the families. -/
structure ArcsOK (X : ArcSets α) (κ c t r3 s φ ρa ρb : ℝ) : Prop where
  sR3 : SureL X.sR3 (famMem κ c t r3 s φ .R3) ρa ρb
  sG3 : SureL X.sG3 (famMem κ c t r3 s φ .G3) ρa ρb
  sB3 : SureL X.sB3 (famMem κ c t r3 s φ .B3) ρa ρb
  pR3 : PossL X.pR3 (famMem κ c t r3 s φ .R3) ρa ρb
  pG3 : PossL X.pG3 (famMem κ c t r3 s φ .G3) ρa ρb
  pB3 : PossL X.pB3 (famMem κ c t r3 s φ .B3) ρa ρb
  sR2 : SureL X.sR2 (famMem κ c t r3 s φ .R2) ρa ρb
  sG2 : SureL X.sG2 (famMem κ c t r3 s φ .G2) ρa ρb
  sB2 : SureL X.sB2 (famMem κ c t r3 s φ .B2) ρa ρb
  pR2 : PossL X.pR2 (famMem κ c t r3 s φ .R2) ρa ρb
  pG2 : PossL X.pG2 (famMem κ c t r3 s φ .G2) ρa ρb
  pB2 : PossL X.pB2 (famMem κ c t r3 s φ .B2) ρa ρb

/-- The Poisson data of the step: `qAt k ≥ Q(k, aL)` with `aL ≤ A_x` on the step, `dAt k ≤ dQ_k(A_x)`
on the step, and `kom ≤ 1{o ∈ X} ≤ kop`. -/
structure StepOK (S : StepQ α) (κ c t r3 ρa ρb aL : ℝ) : Prop where
  aL0 : 0 ≤ aL
  q : ∀ k, Hi (S.qAt k) (Qf k aL)
  area : ∀ x, InStep ρa ρb x → aL ≤ Ax κ c t (pt3 r3) x
  d : ∀ x, InStep ρa ρb x → ∀ k, Lo (S.dAt k) (dQf k (Ax κ c t (pt3 r3) x))
  ko : ∀ x, InStep ρa ρb x →
    S.kom ≤ bit (gdisk κ c t r3 x) (0, 0) ∧ bit (gdisk κ c t r3 x) (0, 0) ≤ S.kop

/-! ## Counts and classes -/

open Classical in
theorem bit_eq_ite (B : Set Pt) (p : Pt) : bit B p = if p ∈ B then 1 else 0 := by
  unfold bit; rw [known_singleton]

theorem k0x_cfg (κ c t r3 s φ : ℝ) (hr3 : 0 ≤ r3) (x : Pt) :
    k0x κ c t (pt2 r3 s φ) (pt3 r3) x = bit (gdisk κ c t r3 x) (0, 0) +
      bit (gdisk κ c t r3 x) (pt2 r3 s φ) + bit (gdisk κ c t r3 x) (pt3 r3) := by
  rw [k0x_eq, nrm_pt3' hr3]

/-- `x ∈ B_p` and `|p| ≤ |x|` give `p ∈ X` (`κ > 0`). -/
theorem mem_gdisk_swap {κ c t r3 : ℝ} (hκ : 0 < κ) {p x : Pt} (hpx : nrm p ≤ nrm x)
    (h : x ∈ gdisk κ c t r3 p) : p ∈ gdisk κ c t r3 x := by
  show euclidDist p x ≤ wR κ c t (nrm x) r3
  have h' : euclidDist x p ≤ wR κ c t (nrm p) r3 := h
  rw [BHHBounds.euclidDist_symm]
  refine h'.trans ?_
  unfold wR
  have : (nrm p - c - t) / κ ≤ (nrm x - c - t) / κ := div_le_div_of_nonneg_right (by linarith) hκ.le
  linarith

theorem mem_cls_cfg {κ c t r3 s φ : ℝ} (hr3 : 0 ≤ r3) (a b : Bool) (x : Pt) :
    x ∈ cls κ c t (pt2 r3 s φ) (pt3 r3) a b ↔
      r3 < nrm x ∧ ¬ famMem κ c t r3 s φ .R2 x ∧ ¬ famMem κ c t r3 s φ .R3 x ∧
        (a = true → famMem κ c t r3 s φ .B2 x) ∧ (b = true → famMem κ c t r3 s φ .B3 x) := by
  have h3 := nrm_pt3' hr3
  simp only [cls, Set.mem_ofPred_eq, famMem, h3]

/-! ## `dqm` -/

theorem minLo_sound {a b : α × Bool} {y : ℝ} (h : Lo a y ∨ Lo b y) : Lo (minLo a b) y := by
  intro hf
  simp only [minLo, Bool.and_eq_true] at hf
  obtain ⟨⟨fa, fb⟩, fm⟩ := hf
  obtain ⟨-, -, f3, v⟩ := minChk_spec fm
  refine ⟨f3, ?_⟩
  show val (minChk a.1 b.1).1 ≤ y
  rw [v]
  rcases h with h | h
  · exact (min_le_left _ _).trans (h fa).2
  · exact (min_le_right _ _).trans (h fb).2

theorem dqAux_sound {S : StepQ α} {y : ℕ → ℝ} (hd : ∀ k, Lo (S.dAt k) (y k)) :
    ∀ n k j, k ≤ j → j ≤ k + n → Lo (S.dqAux n k) (y j)
  | 0, k, j, h1, h2 => by
    obtain rfl : j = k := by omega
    exact hd j
  | n + 1, k, j, h1, h2 => by
    show Lo (minLo (S.dAt k) (S.dqAux n (k + 1))) (y j)
    refine minLo_sound ?_
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact Or.inl (hd k)
    · exact Or.inr (dqAux_sound hd n (k + 1) j h (by omega))

theorem dqm_sound {S : StepQ α} {y : ℕ → ℝ} (hd : ∀ k, Lo (S.dAt k) (y k)) {klo khi k : ℕ}
    (h1 : klo ≤ k) (h2 : k ≤ khi) : Lo (S.dqm klo khi) (y k) := by
  unfold StepQ.dqm
  rw [if_pos (h1.trans h2)]
  exact dqAux_sound hd _ _ _ h1 (by omega)

/-! ## One piece -/

variable {X : ArcSets α} {S : StepQ α} {κ c t r3 s φ ρa ρb aL : ℝ}

theorem toNat_le_bit {β : Bool} {B : Set Pt} {p : Pt} (h : β = true → p ∈ B) :
    β.toNat ≤ bit B p := by
  cases β
  · simp
  · simpa using one_le_bit (h rfl)

theorem bit_le_toNat {β : Bool} {B : Set Pt} {p : Pt} (h : β = false → p ∉ B) :
    bit B p ≤ β.toNat := by
  cases β
  · rw [bit_eq_ite, if_neg (h rfl)]; simp
  · simpa using bit_le_one B p

/-- The lower count of the checker is at most `k₀`. -/
theorem klo_le_k0x (hκ : 0 < κ) (hX : ArcsOK X κ c t r3 s φ ρa ρb) (hS : StepOK S κ c t r3 ρa ρb aL)
    (hr3 : 0 < r3) (hr2 : 0 < r3 - s) (hs : 0 ≤ s) (a b : Bool) {p q : α} {x : Pt}
    (hx : InStep ρa ρb x) (hρa : r3 ≤ ρa) (h1 : val p < argPt x) (h2 : argPt x < val q)
    (ha : a = true → famMem κ c t r3 s φ .B2 x) (hb : b = true → famMem κ c t r3 s φ .B3 x) :
    (pinfo X p q).klo S.kom a b ≤ k0x κ c t (pt2 r3 s φ) (pt3 r3) x := by
  rw [k0x_cfg κ c t r3 s φ hr3.le x]
  have hko := (hS.ko x hx).1
  have hx3 : r3 < nrm x := lt_of_le_of_lt hρa hx.1
  have e2 : (if a then 1 else (pinfo X p q).sG2.toNat) ≤ bit (gdisk κ c t r3 x) (pt2 r3 s φ) := by
    cases a
    · refine toNat_le_bit fun h => ?_
      exact inside_sound (P := famMem κ c t r3 s φ .G2) h hX.sG2 hx h1 h2
    · simp only [↓reduceIte]
      refine one_le_bit (mem_gdisk_swap hκ ?_ (ha rfl))
      rw [nrm_pt2' hr2.le]; linarith
  have e3 : (if b then 1 else (pinfo X p q).sG3.toNat) ≤ bit (gdisk κ c t r3 x) (pt3 r3) := by
    cases b
    · refine toNat_le_bit fun h => ?_
      exact inside_sound (P := famMem κ c t r3 s φ .G3) h hX.sG3 hx h1 h2
    · simp only [↓reduceIte]
      refine one_le_bit (mem_gdisk_swap hκ ?_ (hb rfl))
      rw [nrm_pt3' hr3.le]; linarith
  unfold PInfo.klo
  omega

/-- `k₀` is at most the upper count of the checker. -/
theorem k0x_le_khi (hX : ArcsOK X κ c t r3 s φ ρa ρb) (hS : StepOK S κ c t r3 ρa ρb aL)
    (hr3 : 0 < r3) (a b : Bool) {p q : α} {x : Pt} (hx : InStep ρa ρb x)
    (h1 : val p < argPt x) (h2 : argPt x < val q) :
    k0x κ c t (pt2 r3 s φ) (pt3 r3) x ≤ (pinfo X p q).khi S.kop a b := by
  rw [k0x_cfg κ c t r3 s φ hr3.le x]
  have hko := (hS.ko x hx).2
  have e2 : bit (gdisk κ c t r3 x) (pt2 r3 s φ) ≤ (if a then 1 else (pinfo X p q).pG2.toNat) := by
    cases a
    · refine bit_le_toNat fun h hm => ?_
      have ho : outside X.pG2 p q = true := by
        simpa [pinfo] using h
      exact outside_sound (P := famMem κ c t r3 s φ .G2) ho hX.pG2 hx h1 h2 hm
    · simpa using bit_le_one _ _
  have e3 : bit (gdisk κ c t r3 x) (pt3 r3) ≤ (if b then 1 else (pinfo X p q).pG3.toNat) := by
    cases b
    · refine bit_le_toNat fun h hm => ?_
      have ho : outside X.pG3 p q = true := by
        simpa [pinfo] using h
      exact outside_sound (P := famMem κ c t r3 s φ .G3) ho hX.pG3 hx h1 h2 hm
    · simpa using bit_le_one _ _
  unfold PInfo.khi
  omega

theorem useU_false {I : PInfo} {a b : Bool} (h : I.useU a b = false) :
    I.domU = false ∨ I.exU = true ∨ (a = true ∧ I.mB2 = false) ∨ (b = true ∧ I.mB3 = false) := by
  obtain ⟨domU, exU, sG3, sG2, mB2, mB3, domL, exL, pG3, pG2, sB2, sB3⟩ := I
  unfold PInfo.useU at h
  cases a <;> cases b <;> cases domU <;> cases exU <;> cases mB2 <;> cases mB3 <;> simp_all

theorem useL_true {I : PInfo} {a b : Bool} (h : I.useL a b = true) :
    I.domL = true ∧ I.exL = false ∧ (a = true → I.sB2 = true) ∧ (b = true → I.sB3 = true) := by
  obtain ⟨domU, exU, sG3, sG2, mB2, mB3, domL, exL, pG3, pG2, sB2, sB3⟩ := I
  unfold PInfo.useL at h
  cases a <;> cases b <;> cases domL <;> cases exL <;> cases sB2 <;> cases sB3 <;> simp_all

/-- The upper constant of a piece. -/
def cU (S : StepQ α) (X : ArcSets α) (a b : Bool) (p q : α) : ℝ :=
  if (pinfo X p q).useU a b then val (S.qAt ((pinfo X p q).klo S.kom a b)).1 else 0

/-- The lower constant of a piece. -/
def cL (S : StepQ α) (X : ArcSets α) (a b : Bool) (p q : α) : ℝ :=
  let I := pinfo X p q
  let d := S.dqm (I.klo S.kom a b) (I.khi S.kop a b)
  if I.useL a b && d.2 && isNonneg d.1 then val d.1 else 0

theorem cL_nonneg (a b : Bool) (p q : α) : 0 ≤ cL S X a b p q := by
  unfold cL
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact (isNonneg_sound h.2).2
  · exact le_rfl

/-- **Upper constant of a piece.** -/
theorem piece_upper (hκ : 0 < κ) (hX : ArcsOK X κ c t r3 s φ ρa ρb)
    (hS : StepOK S κ c t r3 ρa ρb aL) (hA : angOk (α := α) = true) (hr3 : 0 < r3)
    (hr2 : 0 < r3 - s) (hs : 0 ≤ s) (hρa : r3 ≤ ρa) (a b : Bool) {p q : α}
    (hflag : (pinfo X p q).useU a b = true → (S.qAt ((pinfo X p q).klo S.kom a b)).2 = true)
    {x : Pt} (hx : InStep ρa ρb x) (h1 : val p < argPt x) (h2 : argPt x < val q)
    (hcls : x ∈ cls κ c t (pt2 r3 s φ) (pt3 r3) a b) :
    Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤ cU S X a b p q := by
  rw [mem_cls_cfg hr3.le] at hcls
  obtain ⟨-, hnR2, hnR3, ha, hb⟩ := hcls
  obtain ⟨-, f2, -, -, -, v2, -, -⟩ := angOk_spec hA
  unfold cU
  split_ifs with hu
  · have hk := klo_le_k0x hκ hX hS hr3 hr2 hs a b hx hρa h1 h2 ha hb
    have hq := (hS.q ((pinfo X p q).klo S.kom a b) (hflag hu)).2
    exact (Qx_le hk (hS.area x hx)).trans hq
  · exfalso
    have hu' : (pinfo X p q).useU a b = false := by simpa using hu
    rcases useU_false hu' with hd | he | ⟨ha', hm⟩ | ⟨hb', hm⟩
    · have hd0 : (!(leFin q (DirArith.neg aPiH) || leFin aPiH p)) = false := hd
      have hd' : (leFin q (DirArith.neg aPiH) || leFin aPiH p) = true := by
        revert hd0; cases (leFin q (DirArith.neg aPiH) || leFin aPiH p) <;> simp
      simp only [Bool.or_eq_true] at hd'
      rcases hd' with hd' | hd'
      · obtain ⟨-, -, v⟩ := leFin_sound hd'
        rw [(val_neg _ f2).2] at v
        linarith [neg_pi_lt_argPt x]
      · obtain ⟨-, -, v⟩ := leFin_sound hd'
        linarith [argPt_le_pi x]
    · have he' : (inside X.sR3 p q || inside X.sR2 p q) = true := he
      simp only [Bool.or_eq_true] at he'
      rcases he' with he' | he'
      · exact hnR3 (inside_sound he' hX.sR3 hx h1 h2)
      · exact hnR2 (inside_sound he' hX.sR2 hx h1 h2)
    · have ho : outside X.pB2 p q = true := by simpa [pinfo] using hm
      exact outside_sound ho hX.pB2 hx h1 h2 (ha ha')
    · have ho : outside X.pB3 p q = true := by simpa [pinfo] using hm
      exact outside_sound ho hX.pB3 hx h1 h2 (hb hb')

/-- **Lower constant of a piece.** -/
theorem piece_lower (hκ : 0 < κ) (hX : ArcsOK X κ c t r3 s φ ρa ρb)
    (hS : StepOK S κ c t r3 ρa ρb aL) (hr3 : 0 < r3) (hr2 : 0 < r3 - s) (hs : 0 ≤ s)
    (hρa : r3 ≤ ρa) (a b : Bool) {p q : α} (hpos : 0 < cL S X a b p q) {x : Pt} (hx : InStep ρa ρb x)
    (h1 : val p < argPt x) (h2 : argPt x < val q) :
    x ∈ cls κ c t (pt2 r3 s φ) (pt3 r3) a b ∧
      cL S X a b p q ≤ dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) := by
  unfold cL at hpos ⊢
  dsimp only at hpos ⊢
  split_ifs at hpos ⊢ with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hu, hd⟩, -⟩ := hc
    obtain ⟨-, hexL, hsa, hsb⟩ := useL_true hu
    have hexL' : (!outside X.pR3 p q || !outside X.pR2 p q) = false := hexL
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hexL'
    have hnR3 := outside_sound hexL'.1 hX.pR3 hx h1 h2
    have hnR2 := outside_sound hexL'.2 hX.pR2 hx h1 h2
    have ha : a = true → famMem κ c t r3 s φ .B2 x := fun h =>
      inside_sound (hsa h) hX.sB2 hx h1 h2
    have hb : b = true → famMem κ c t r3 s φ .B3 x := fun h =>
      inside_sound (hsb h) hX.sB3 hx h1 h2
    refine ⟨(mem_cls_cfg hr3.le a b x).2 ⟨lt_of_le_of_lt hρa hx.1, hnR2, hnR3, ha, hb⟩, ?_⟩
    have hlo := klo_le_k0x hκ hX hS hr3 hr2 hs a b hx hρa h1 h2 ha hb
    have hhi := k0x_le_khi hX hS hr3 a b hx h1 h2
    have hm := dqm_sound (y := fun k => dQf k (Ax κ c t (pt3 r3) x)) (hS.d x hx) hlo hhi
    exact (hm hd).2
  · exact absurd hpos (lt_irrefl 0)

/-! ## The sums of one step and bin -/

theorem addU_sound {acc d : α} {c : α × Bool} {use : Bool} (h : (addU acc d c use).2 = true)
    {y : ℝ} (hd : isFin d = true → y ≤ val d) (hy : 0 ≤ y)
    (hc : use = true → c.2 = true → 0 ≤ val c.1) :
    val acc + (if use then val c.1 else 0) * y ≤ val (addU acc d c use).1 := by
  unfold addU at h ⊢
  split_ifs at h ⊢ with hu
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hc2, fa⟩, fd⟩, fc⟩, fm⟩, fs⟩ := h
    have v1 := le_mulUp d c.1 fd fc fm
    have v2 := le_addUp acc (mulUp d c.1) fa fm fs
    have hc0 := hc hu hc2
    have := mul_le_mul_of_nonneg_left (hd fd) hc0
    nlinarith
  · simp

theorem addL_sound {acc d : α} {c : α × Bool} {use : Bool} (h : (addL acc d c use).2 = true)
    {y : ℝ} (hd : isFin d = true → val d ≤ y) (hy : 0 ≤ y) :
    val (addL acc d c use).1 ≤
      val acc + (if use && c.2 && isNonneg c.1 then val c.1 else 0) * y := by
  unfold addL at h ⊢
  split_ifs at h ⊢ with hu
  · simp only [Bool.and_eq_true] at h hu
    obtain ⟨⟨⟨fa, fd⟩, fm⟩, fs⟩ := h
    obtain ⟨fc, hc0⟩ := isNonneg_sound hu.2
    have v1 := mulDn_le d c.1 fd fc fm
    have v2 := addDn_le acc (mulDn d c.1) fa fm fs
    have := mul_le_mul_of_nonneg_right (hd fd) hc0
    nlinarith
  · simp

theorem pieceStep_ok {A : Acc8 α} {p q : α} (h : (pieceStep S X A p q).ok = true) :
    A.ok = true ∧ isFin p = true ∧ isFin q = true := by
  simp only [pieceStep, Bool.and_eq_true] at h
  tauto

theorem pieceStep_upper (hS : StepOK S κ c t r3 ρa ρb aL) (a b : Bool) {A : Acc8 α} {p q : α}
    (h : (pieceStep S X A p q).ok = true) (hpq : val p ≤ val q) :
    val (A.u a b) + cU S X a b p q * (val q - val p) ≤ val ((pieceStep S X A p q).u a b) := by
  have hc : ∀ k, (S.qAt k).2 = true → 0 ≤ val (S.qAt k).1 := fun k hk =>
    (Qf_nonneg k aL).trans (hS.q k hk).2
  simp only [pieceStep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h00⟩, h10⟩, h01⟩, h11⟩, -⟩, -⟩, -⟩, -⟩, fp⟩, fq⟩, -⟩, -⟩ := h
  have hd : isFin (subUp q p) = true → val q - val p ≤ val (subUp q p) := fun fd =>
    le_subUp q p fq fp fd
  have hy : 0 ≤ val q - val p := by linarith
  cases a <;> cases b
  · exact addU_sound h00 hd hy fun _ => hc _
  · exact addU_sound h01 hd hy fun _ => hc _
  · exact addU_sound h10 hd hy fun _ => hc _
  · exact addU_sound h11 hd hy fun _ => hc _

theorem pieceStep_lower (a b : Bool) {A : Acc8 α} {p q : α} (h : (pieceStep S X A p q).ok = true)
    (hpq : val p ≤ val q) :
    val ((pieceStep S X A p q).l a b) ≤ val (A.l a b) + cL S X a b p q * (val q - val p) := by
  simp only [pieceStep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, s00⟩, s10⟩, s01⟩, s11⟩, fp⟩, fq⟩, -⟩, -⟩ := h
  have hd : isFin (subDn q p) = true → val (subDn q p) ≤ val q - val p := fun fd =>
    subDn_le q p fq fp fd
  have hy : 0 ≤ val q - val p := by linarith
  cases a <;> cases b
  · exact addL_sound s00 hd hy
  · exact addL_sound s01 hd hy
  · exact addL_sound s10 hd hy
  · exact addL_sound s11 hd hy

theorem sweepPieces_ok : ∀ (rest : List α) (p : α) (A : Acc8 α),
    (sweepPieces S X p rest A).ok = true → A.ok = true
  | [], _, _, h => h
  | q :: rest, p, A, h => (pieceStep_ok (sweepPieces_ok rest q _ h)).1

theorem sweepPieces_upper (hS : StepOK S κ c t r3 ρa ρb aL) (a b : Bool) :
    ∀ (rest : List α) (p : α) (A : Acc8 α), (sweepPieces S X p rest A).ok = true →
      PairAll (fun p q : α => val p ≤ val q) (p :: rest) →
      val (A.u a b) + pairSum (fun p q => cU S X a b p q * (val q - val p)) (p :: rest) ≤
        val ((sweepPieces S X p rest A).u a b)
  | [], _, _, _, _ => by simp [pairSum, sweepPieces]
  | q :: rest, p, A, h, hs => by
    simp only [sweepPieces, pairSum] at h ⊢
    have h1 := sweepPieces_ok rest q _ h
    have e1 := pieceStep_upper hS a b h1 hs.1
    have e2 := sweepPieces_upper hS a b rest q _ h hs.2
    linarith

theorem sweepPieces_lower (a b : Bool) :
    ∀ (rest : List α) (p : α) (A : Acc8 α), (sweepPieces S X p rest A).ok = true →
      PairAll (fun p q : α => val p ≤ val q) (p :: rest) →
      val ((sweepPieces S X p rest A).l a b) ≤
        val (A.l a b) + pairSum (fun p q => cL S X a b p q * (val q - val p)) (p :: rest)
  | [], _, _, _, _ => by simp [pairSum, sweepPieces]
  | q :: rest, p, A, h, hs => by
    simp only [sweepPieces, pairSum] at h ⊢
    have h1 := sweepPieces_ok rest q _ h
    have e1 := pieceStep_lower (S := S) (X := X) a b h1 hs.1
    have e2 := sweepPieces_lower a b rest q _ h hs.2
    linarith

end Gap2

end

end TSPConstantL2
