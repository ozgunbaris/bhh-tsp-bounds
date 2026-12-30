/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Claim.Core
import TSPConstant.Cert.MbarQuickSound
import TSPConstantL2.Limit.Claim

/-!
# Soundness of the claim checker: one site of a box

The radii and limits that `TSPCheckL2.Claim.siteC` computes for one site `j` of a box in a class
`A`, `O`, `Cl` or `M` satisfy the conditions of `ClaimBox.Admissible` at that site (steps 1 to 5 of
the proof of Proposition 5.12 of the proof note), at every point of the cell, from real bounds
of the quantities of the site:

* `p = ξ_j` lies within `δ_j = val dl` of the centre `a = a_j`;
* `ρ = |ξ_j|` (the known point `o`), `dA`, `dB` (the two other known points) with the bounds
  `rl ≤ ρ ≤ rh`, `llA ≤ dA ≤ lhA`, `llB ≤ dB ≤ lhB`, and `μ̲ ≤ μ ≤ μ̄` for `μ = μ_j`, where `ρ ≤ μ`
  and at least two known points lie within `μ` (`two_le_cLe_mu`);
* the interval `sj` encloses a number at least `σ_j`, and the partner end `U` encloses a number at
  which the partner condition `Q` holds (`Q` is closed downward; without a partner `Q` holds
  everywhere).

The conclusion `SiteAdm` is stated with the counts `cLe`, `cLt` of the three known points; the
box-level theorem identifies them with `ClaimBox.nLe`, `ClaimBox.nLt`.
-/

open MeasureTheory Set
open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt euclidDist euclidDist_triangle euclidDist_symm euclidDist_nonneg)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

open Classical in
/-- The number of the known points at the distances `d0`, `dA`, `dB` within the closed distance
`r`. -/
def cLe (d0 dA dB r : ℝ) : ℕ :=
  (if d0 ≤ r then 1 else 0) + (if dA ≤ r then 1 else 0) + (if dB ≤ r then 1 else 0)

open Classical in
/-- The number of the known points at the distances `d0`, `dA`, `dB` strictly within `r`. -/
def cLt (d0 dA dB r : ℝ) : ℕ :=
  (if d0 < r then 1 else 0) + (if dA < r then 1 else 0) + (if dB < r then 1 else 0)

theorem cLe_le_three (d0 dA dB r : ℝ) : cLe d0 dA dB r ≤ 3 := by
  unfold cLe; split_ifs <;> omega

theorem cLe_three {d0 dA dB r : ℝ} (h0 : d0 ≤ r) (hA : dA ≤ r) (hB : dB ≤ r) :
    cLe d0 dA dB r = 3 := by
  simp [cLe, h0, hA, hB]

/-- The class of a code of the checker. -/
def clsOf (c : ℕ) : CClass :=
  if c = cA then .A else if c = cB then .B else if c = cO then .O else if c = cCl then .Cl
  else .M

/-- The lower end of a class: `σ` for `A`, `max(σ, μ)` for `Cl`, `max(σ, ρ)` otherwise (the form of
`ClaimBox.lowEnd`). -/
def lowR (c : ℕ) (σ ρ μ : ℝ) : ℝ :=
  if c = cA then σ else if c = cCl then max σ μ else max σ ρ

/-- The conditions of `ClaimBox.Admissible` at one site, with the counts `cLe`, `cLt`. -/
structure SiteAdm (c : ℕ) (p a : Pt) (ρ dA dB μ L : ℝ) (Q : ℝ → Prop) (rLow rUp : ℝ)
    (kLow : ℕ) (kUp : ℤ) : Prop where
  low : (rLow ≤ 0 → L ≤ 0 ∧ kLow = 2) ∧
    (0 < rLow → cdisk p L ⊆ cdisk a rLow ∧ cLe ρ dA dB L + kLow ≤ 2)
  up : ∃ H : ℝ, Q H ∧
    (c = cA → H ≤ ρ ∧ cdisk a rUp ⊆ ClaimBox.odisk p H ∧ 2 ≤ (cLt ρ dA dB H : ℤ) + kUp) ∧
    (c = cO → H ≤ μ) ∧
    (c ≠ cA → cdisk a rUp ⊆ cdisk p H ∧ 2 ≤ (cLe ρ dA dB H : ℤ) + kUp)
  nest : rLow ≤ rUp ∧ -1 ≤ kUp ∧ 0 < rUp

/-! ## The parts of `siteC` -/

section Parts

variable {α : Type} [DirArith α]

/-- The interval of the lower end. -/
def lowEC (sj : Ival α) (rh mub : α) (c : ℕ) : Ival α :=
  if c == cA || c == cP then sj
  else if c == cCl then Ival.max sj (pt mub) else Ival.max sj (pt rh)

/-- The upper end: radius, count of the known points surely within it, flag. -/
def upC (dl rl rh lhA lhB mub mul : α) (c : ℕ) (U : Option (Ival α)) (pres : Bool) (rlo : α) :
    α × ℤ × Bool :=
  if c == cA then
    let Hc := match U with
      | some u => Ival.min (pt rl) u
      | none => pt rl
    let rupI := Hc.sub (pt dl)
    let t := rupI.lo
    let rup := subDn t tiny
    ((rup, (if isPos (subDn rup rh) then 1 else 0) + (if leFin lhA rup then 1 else 0) +
      (if leFin lhB rup then 1 else 0), rupI.ok && isPos (subDn t rup)))
  else if c == cO then
    let muRule := match U with
      | some u => u.ok && leFin mub u.lo
      | none => true
    if muRule then
      let rupI := (pt mul).sub (pt dl)
      (rupI.lo, 2, rupI.ok)
    else
      let Hc := match U with
        | some u => Ival.min (pt mul) u
        | none => pt mul
      let rupI := Hc.sub (pt dl)
      let rup := rupI.lo
      (rup, (if leFin rh rup then 1 else 0) + (if leFin lhA rup then 1 else 0) +
        (if leFin lhB rup then 1 else 0), rupI.ok)
  else
    match U with
    | some u =>
      let rupI := u.sub (pt dl)
      let rup := rupI.lo
      (rup, (if leFin rh rup then 1 else 0) + (if leFin lhA rup then 1 else 0) +
        (if leFin lhB rup then 1 else 0), rupI.ok)
    | none => (if pres then rlo else ofDyadicDn 1 0, 3, true)

/-- The lower disk is present. -/
def presC (lowE : Ival α) : Bool := !(isNonpos lowE.hi)

/-- The lower radius. -/
def rloC (lowE : Ival α) (dl : α) : α :=
  if presC lowE then (lowE.add (pt dl)).hi else ofDyadicDn (-1) 0

/-- The count of the known points that may lie within the lower radius. -/
def cntLC (lowE : Ival α) (dl rl llA llB : α) : ℤ :=
  if presC lowE then
    (if ((pt rl).sub (pt (rloC lowE dl))).certPos then 0 else 1) +
      (if ((pt llA).sub (pt (rloC lowE dl))).certPos then 0 else 1) +
      (if ((pt llB).sub (pt (rloC lowE dl))).certPos then 0 else 1)
  else 0

/-- The flag of a site. -/
def okC (lowE : Ival α) (dl : α) (up : α × ℤ × Bool) (kl : ℤ) : Bool :=
  lowE.ok && up.2.2 && isPos up.1 &&
    (!presC lowE || ((lowE.add (pt dl)).ok && isPos (rloC lowE dl) && leFin (rloC lowE dl) up.1)) &&
    decide (0 ≤ kl)

/-- `siteC` written with its parts. -/
theorem siteC_eq (sj : Ival α) (rh dl rl llA llB lhA lhB mub mul : α) (c : ℕ)
    (U : Option (Ival α)) :
    siteC sj rh dl rl llA llB lhA lhB mub mul c U =
      ⟨presC (lowEC sj rh mub c), rloC (lowEC sj rh mub c) dl,
        (upC dl rl rh lhA lhB mub mul c U (presC (lowEC sj rh mub c))
          (rloC (lowEC sj rh mub c) dl)).1,
        2 - cntLC (lowEC sj rh mub c) dl rl llA llB,
        2 - (upC dl rl rh lhA lhB mub mul c U (presC (lowEC sj rh mub c))
          (rloC (lowEC sj rh mub c) dl)).2.1,
        okC (lowEC sj rh mub c) dl
          (upC dl rl rh lhA lhB mub mul c U (presC (lowEC sj rh mub c))
            (rloC (lowEC sj rh mub c) dl))
          (2 - cntLC (lowEC sj rh mub c) dl rl llA llB)⟩ := rfl

end Parts

/-! ## Soundness of the parts -/

variable {α : Type} [DirArith α] [DirArithModel α]

theorem encl_pt (x : α) : Encl (pt x) (val x) := Encl.point x

/-- One known point within the lower end is counted by the lower limit: unless the lower bound
`b` of its distance is certified above the radius `rlo`, it counts. -/
theorem le_far {b r : α} {d L : ℝ} (hb : val b ≤ d) (hd : d ≤ L) (hr : L ≤ val r) :
    ((pt b).sub (pt r)).certPos = false := by
  by_contra h
  simp only [Bool.not_eq_false] at h
  have := Encl.pos_of_certPos ((encl_pt b).sub (encl_pt r)) h
  linarith

open Classical in
theorem ite_le_ite_far {b r : α} {d L : ℝ} (hb : val b ≤ d) (hr : L ≤ val r) :
    ((if d ≤ L then 1 else 0 : ℕ) : ℤ) ≤
      (if ((pt b).sub (pt r)).certPos then 0 else 1 : ℤ) := by
  by_cases hd : d ≤ L
  · simp only [hd, ↓reduceIte, le_far hb hd hr]; simp
  · simp only [hd, ↓reduceIte]; split_ifs <;> simp

/-- **The lower end of a site.** -/
theorem low_sound {lowE : Ival α} {dl rl llA llB : α} {L ρ dA dB : ℝ} {p a : Pt}
    (hL : ∃ L', Encl lowE L' ∧ L ≤ L') (hokL : lowE.ok = true)
    (hokR : presC lowE = true → (lowE.add (pt dl)).ok = true ∧ isPos (rloC lowE dl) = true)
    (hpa : euclidDist p a ≤ val dl) (hrl : val rl ≤ ρ) (hllA : val llA ≤ dA)
    (hllB : val llB ≤ dB) (hkl : 0 ≤ 2 - cntLC lowE dl rl llA llB) :
    ((if presC lowE then val (rloC lowE dl) else -1) ≤ 0 →
        L ≤ 0 ∧ (2 - cntLC lowE dl rl llA llB).toNat = 2) ∧
      (0 < (if presC lowE then val (rloC lowE dl) else -1) →
        cdisk p L ⊆ cdisk a (if presC lowE then val (rloC lowE dl) else -1) ∧
        cLe ρ dA dB L + (2 - cntLC lowE dl rl llA llB).toNat ≤ 2) := by
  obtain ⟨L', hL', hLL⟩ := hL
  by_cases hp : presC lowE = true
  · -- the lower disk is present
    obtain ⟨hokR', hpos⟩ := hokR hp
    have hrlo : L' + val dl ≤ val (rloC lowE dl) := by
      have h := ((hL'.add (encl_pt dl)).le_hi hokR')
      simp only [rloC, hp, ↓reduceIte]
      exact h
    have hrpos : 0 < val (rloC lowE dl) := (isPos_sound hpos).2
    simp only [hp, ↓reduceIte]
    refine ⟨fun h => absurd h (not_le.mpr hrpos), fun _ => ⟨?_, ?_⟩⟩
    · intro q hq
      simp only [cdisk, mem_ofPred_eq] at hq ⊢
      have := euclidDist_triangle q p a
      linarith
    · have hc : (cLe ρ dA dB L : ℤ) ≤ cntLC lowE dl rl llA llB := by
        simp only [cntLC, hp, ↓reduceIte, cLe]
        push_cast
        have hr : L ≤ val (rloC lowE dl) := by linarith [euclidDist_nonneg p a]
        have h1 := ite_le_ite_far (d := ρ) hrl hr
        have h2 := ite_le_ite_far (d := dA) hllA hr
        have h3 := ite_le_ite_far (d := dB) hllB hr
        push_cast at h1 h2 h3
        linarith
      have : ((cLe ρ dA dB L + (2 - cntLC lowE dl rl llA llB).toNat : ℕ) : ℤ) ≤ 2 := by
        push_cast
        rw [Int.toNat_of_nonneg hkl]
        linarith
      exact_mod_cast this
  · -- no lower disk
    have hp' : presC lowE = false := by simpa using hp
    have hnp : isNonpos lowE.hi = true := by simpa [presC] using hp'
    simp only [hp', Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => ?_⟩
    · have h1 := hL'.le_hi hokL
      have h2 := (isNonpos_sound hnp).2
      linarith
    · simp [cntLC, hp']
    · norm_num at h

/-! ## The upper end -/

theorem dist_le_of_cdisk {q p a : Pt} {r δ : ℝ} (hq : euclidDist q a ≤ r)
    (hpa : euclidDist p a ≤ δ) : euclidDist q p ≤ r + δ := by
  have := euclidDist_triangle q a p
  rw [euclidDist_symm a p] at this
  linarith

open Classical in
theorem ite_le_of_imp {b : Bool} {P : Prop} (h : b = true → P) :
    (if b = true then (1 : ℤ) else 0) ≤ ((if P then 1 else 0 : ℕ) : ℤ) := by
  by_cases hb : b = true
  · simp [hb, h hb]
  · have hb' : b = false := by simpa using hb
    rw [hb']
    simp only [Bool.false_eq_true, ↓reduceIte]
    positivity

/-- The count of the upper end in the strict form (class `A`). -/
theorem cntA_le {rup rh lhA lhB : α} {ρ dA dB H : ℝ} (hfrh : isFin rh = true)
    (hfrup : isFin rup = true) (hrh : ρ ≤ val rh) (hlhA : dA ≤ val lhA) (hlhB : dB ≤ val lhB)
    (hH : val rup < H) :
    (if isPos (subDn rup rh) then 1 else 0 : ℤ) + (if leFin lhA rup then 1 else 0) +
      (if leFin lhB rup then 1 else 0) ≤ (cLt ρ dA dB H : ℤ) := by
  have h0 := ite_le_of_imp (b := isPos (subDn rup rh)) (P := ρ < H) fun h => by
    obtain ⟨hf, hp⟩ := isPos_sound h
    have := subDn_le rup rh hfrup hfrh hf
    linarith
  have h1 := ite_le_of_imp (b := leFin lhA rup) (P := dA < H) fun h => by
    have := (leFin_sound h).2.2; linarith
  have h2 := ite_le_of_imp (b := leFin lhB rup) (P := dB < H) fun h => by
    have := (leFin_sound h).2.2; linarith
  simp only [cLt]
  push_cast
  simpa using add_le_add (add_le_add h0 h1) h2

/-- The count of the upper end in the closed form (classes `O`, `Cl`, `M`). -/
theorem cntLe_le {rup rh lhA lhB : α} {ρ dA dB H : ℝ} (hrh : ρ ≤ val rh) (hlhA : dA ≤ val lhA)
    (hlhB : dB ≤ val lhB) (hH : val rup ≤ H) :
    (if leFin rh rup then 1 else 0 : ℤ) + (if leFin lhA rup then 1 else 0) +
      (if leFin lhB rup then 1 else 0) ≤ (cLe ρ dA dB H : ℤ) := by
  have h0 := ite_le_of_imp (b := leFin rh rup) (P := ρ ≤ H) fun h => by
    have := (leFin_sound h).2.2; linarith
  have h1 := ite_le_of_imp (b := leFin lhA rup) (P := dA ≤ H) fun h => by
    have := (leFin_sound h).2.2; linarith
  have h2 := ite_le_of_imp (b := leFin lhB rup) (P := dB ≤ H) fun h => by
    have := (leFin_sound h).2.2; linarith
  simp only [cLe]
  push_cast
  simpa using add_le_add (add_le_add h0 h1) h2

/-- The partner end and its condition `Q`. -/
structure UOk (U : Option (Ival α)) (Q : ℝ → Prop) : Prop where
  mono : ∀ x y, Q x → y ≤ x → Q y
  some : ∀ u, U = some u → ∃ x, Encl u x ∧ Q x
  none : U = none → ∀ y, Q y

/-- The facts of a site that the upper end uses. -/
structure SiteR (p a : Pt) (ρ dA dB μ : ℝ) (dl rl rh lhA lhB mub mul : α) : Prop where
  pa : euclidDist p a ≤ val dl
  frh : isFin rh = true
  rl : val rl ≤ ρ
  rh : ρ ≤ val rh
  lhA : dA ≤ val lhA
  lhB : dB ≤ val lhB
  mub : μ ≤ val mub
  mul : val mul ≤ μ
  mu2 : 2 ≤ cLe ρ dA dB μ

/-- `min(ρ̲, U)` as `upC` encloses it for class `A`. -/
def hcA (rl : α) (U : Option (Ival α)) : Ival α :=
  match U with
  | some u => Ival.min (pt rl) u
  | none => pt rl

theorem hcA_encl {rl : α} {U : Option (Ival α)} {Q : ℝ → Prop} {ρ : ℝ} (hU : UOk U Q)
    (hrl : val rl ≤ ρ) : ∃ h', Encl (hcA rl U) h' ∧ Q h' ∧ h' ≤ ρ := by
  cases hu : U with
  | none => exact ⟨val rl, encl_pt rl, hU.none hu _, hrl⟩
  | some u =>
    obtain ⟨x, hx, hQx⟩ := hU.some u hu
    exact ⟨min (val rl) x, (encl_pt rl).min hx, hU.mono _ _ hQx (min_le_right _ _),
      (min_le_left _ _).trans hrl⟩

theorem upC_A (dl rl rh lhA lhB mub mul : α) (U : Option (Ival α)) (pres : Bool) (rlo : α) :
    upC dl rl rh lhA lhB mub mul cA U pres rlo =
      (subDn ((hcA rl U).sub (pt dl)).lo tiny,
        (if isPos (subDn (subDn ((hcA rl U).sub (pt dl)).lo tiny) rh) then 1 else 0) +
          (if leFin lhA (subDn ((hcA rl U).sub (pt dl)).lo tiny) then 1 else 0) +
          (if leFin lhB (subDn ((hcA rl U).sub (pt dl)).lo tiny) then 1 else 0),
        ((hcA rl U).sub (pt dl)).ok &&
          isPos (subDn ((hcA rl U).sub (pt dl)).lo (subDn ((hcA rl U).sub (pt dl)).lo tiny))) := by
  cases U <;> rfl

/-- **The upper end of a site in class `A`.** -/
theorem upA_sound {dl rl rh lhA lhB mub mul : α} {U : Option (Ival α)} {pres : Bool} {rlo : α}
    {p a : Pt} {ρ dA dB μ : ℝ} {Q : ℝ → Prop} (hS : SiteR p a ρ dA dB μ dl rl rh lhA lhB mub mul)
    (hU : UOk U Q)
    (hok : (upC dl rl rh lhA lhB mub mul cA U pres rlo).2.2 = true)
    (hpos : isPos (upC dl rl rh lhA lhB mub mul cA U pres rlo).1 = true) :
    ∃ H, Q H ∧ H ≤ ρ ∧ cdisk a (val (upC dl rl rh lhA lhB mub mul cA U pres rlo).1) ⊆
      ClaimBox.odisk p H ∧
      2 ≤ (cLt ρ dA dB H : ℤ) + (2 - (upC dl rl rh lhA lhB mub mul cA U pres rlo).2.1) := by
  obtain ⟨h', hH', hQ', hρ'⟩ := hcA_encl hU hS.rl
  rw [upC_A] at hok hpos ⊢
  dsimp only at hok hpos ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  set t := ((hcA rl U).sub (pt dl)).lo with ht
  set rup := subDn t tiny with hrup
  have hft : isFin t = true := (hH'.sub (encl_pt dl)).fin_lo hok1
  have htv : val t ≤ h' - val dl := (hH'.sub (encl_pt dl)).lo_le hok1
  obtain ⟨hfr, -⟩ := isPos_sound hpos
  obtain ⟨hfg, hg⟩ := isPos_sound hok2
  have hlt : val rup < val t := by
    have := subDn_le t rup hft hfr hfg
    linarith
  have hδ : 0 ≤ val dl := (euclidDist_nonneg _ _).trans hS.pa
  refine ⟨h', hQ', hρ', fun q hq => ?_, ?_⟩
  · simp only [cdisk, ClaimBox.odisk, mem_ofPred_eq] at hq ⊢
    have := dist_le_of_cdisk hq hS.pa
    linarith
  · have := cntA_le (H := h') hS.frh hfr hS.rh hS.lhA hS.lhB (by linarith)
    linarith

/-- The `μ` rule of class `O`: `U ≥ μ̄` or no partner. -/
def muRuleC (mub : α) (U : Option (Ival α)) : Bool :=
  match U with
  | some u => u.ok && leFin mub u.lo
  | none => true

/-- `min(μ̲, U)` as `upC` encloses it for class `O`. -/
def hcO (mul : α) (U : Option (Ival α)) : Ival α :=
  match U with
  | some u => Ival.min (pt mul) u
  | none => pt mul

theorem upC_O (dl rl rh lhA lhB mub mul : α) (U : Option (Ival α)) (pres : Bool) (rlo : α) :
    upC dl rl rh lhA lhB mub mul cO U pres rlo =
      if muRuleC mub U then (((pt mul).sub (pt dl)).lo, 2, ((pt mul).sub (pt dl)).ok)
      else (((hcO mul U).sub (pt dl)).lo,
        (if leFin rh ((hcO mul U).sub (pt dl)).lo then 1 else 0) +
          (if leFin lhA ((hcO mul U).sub (pt dl)).lo then 1 else 0) +
          (if leFin lhB ((hcO mul U).sub (pt dl)).lo then 1 else 0),
        ((hcO mul U).sub (pt dl)).ok) := by
  cases U <;> rfl

theorem upC_U {c : ℕ} (hA : c ≠ cA) (hO : c ≠ cO) (dl rl rh lhA lhB mub mul : α)
    (U : Option (Ival α)) (pres : Bool) (rlo : α) :
    upC dl rl rh lhA lhB mub mul c U pres rlo =
      match U with
      | some u => ((u.sub (pt dl)).lo,
          (if leFin rh (u.sub (pt dl)).lo then 1 else 0) +
            (if leFin lhA (u.sub (pt dl)).lo then 1 else 0) +
            (if leFin lhB (u.sub (pt dl)).lo then 1 else 0), (u.sub (pt dl)).ok)
      | none => (if pres then rlo else ofDyadicDn 1 0, 3, true) := by
  have hA' : (c == cA) = false := by simpa using hA
  have hO' : (c == cO) = false := by simpa using hO
  cases U <;> simp [upC, hA', hO']

/-- **The upper end of a site in class `O`.** -/
theorem upO_sound {dl rl rh lhA lhB mub mul : α} {U : Option (Ival α)} {pres : Bool} {rlo : α}
    {p a : Pt} {ρ dA dB μ : ℝ} {Q : ℝ → Prop} (hS : SiteR p a ρ dA dB μ dl rl rh lhA lhB mub mul)
    (hU : UOk U Q)
    (hok : (upC dl rl rh lhA lhB mub mul cO U pres rlo).2.2 = true)
    (hpos : isPos (upC dl rl rh lhA lhB mub mul cO U pres rlo).1 = true) :
    ∃ H, Q H ∧ H ≤ μ ∧ cdisk a (val (upC dl rl rh lhA lhB mub mul cO U pres rlo).1) ⊆
      cdisk p H ∧
      2 ≤ (cLe ρ dA dB H : ℤ) + (2 - (upC dl rl rh lhA lhB mub mul cO U pres rlo).2.1) := by
  have hδ : 0 ≤ val dl := (euclidDist_nonneg _ _).trans hS.pa
  rw [upC_O] at hok hpos ⊢
  by_cases hm : muRuleC mub U = true
  · simp only [hm, ↓reduceIte] at hok hpos ⊢
    have hr := ((encl_pt mul).sub (encl_pt dl)).lo_le hok
    have hQ : Q μ := by
      cases hu : U with
      | none => exact hU.none hu _
      | some u =>
        rw [hu] at hm
        simp only [muRuleC, Bool.and_eq_true] at hm
        obtain ⟨x, hx, hQx⟩ := hU.some u hu
        have h1 := hx.lo_le hm.1
        have h2 := (leFin_sound hm.2).2.2
        exact hU.mono _ _ hQx (by linarith [hS.mub])
    refine ⟨μ, hQ, le_rfl, fun q hq => ?_, ?_⟩
    · simp only [cdisk, mem_ofPred_eq] at hq ⊢
      have := dist_le_of_cdisk hq hS.pa
      linarith [hS.mul]
    · have := hS.mu2
      have : (2 : ℤ) ≤ (cLe ρ dA dB μ : ℤ) := by exact_mod_cast this
      linarith
  · have hm' : muRuleC mub U = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte] at hok hpos ⊢
    cases hu : U with
    | none => rw [hu] at hm'; simp [muRuleC] at hm'
    | some u =>
      obtain ⟨x, hx, hQx⟩ := hU.some u hu
      have hH : Encl (hcO mul (some u)) (min (val mul) x) := (encl_pt mul).min hx
      have hok' : ((hcO mul (some u)).sub (pt dl)).ok = true := by simpa [hu] using hok
      have hr := (hH.sub (encl_pt dl)).lo_le hok'
      refine ⟨min (val mul) x, hU.mono _ _ hQx (min_le_right _ _),
        (min_le_left _ _).trans hS.mul, fun q hq => ?_, ?_⟩
      · simp only [cdisk, mem_ofPred_eq] at hq ⊢
        have := dist_le_of_cdisk hq hS.pa
        linarith
      · have := cntLe_le (H := min (val mul) x) (rup := ((hcO mul (some u)).sub (pt dl)).lo)
          hS.rh hS.lhA hS.lhB (by linarith)
        linarith

/-- **The upper end of a site in class `Cl` or `M`.** -/
theorem upU_sound {c : ℕ} (hA : c ≠ cA) (hO : c ≠ cO) {dl rl rh lhA lhB mub mul : α}
    {U : Option (Ival α)} {pres : Bool} {rlo : α}
    {p a : Pt} {ρ dA dB μ : ℝ} {Q : ℝ → Prop} (hS : SiteR p a ρ dA dB μ dl rl rh lhA lhB mub mul)
    (hU : UOk U Q)
    (hok : (upC dl rl rh lhA lhB mub mul c U pres rlo).2.2 = true)
    (hpos : isPos (upC dl rl rh lhA lhB mub mul c U pres rlo).1 = true) :
    ∃ H, Q H ∧ cdisk a (val (upC dl rl rh lhA lhB mub mul c U pres rlo).1) ⊆ cdisk p H ∧
      2 ≤ (cLe ρ dA dB H : ℤ) + (2 - (upC dl rl rh lhA lhB mub mul c U pres rlo).2.1) := by
  have hδ : 0 ≤ val dl := (euclidDist_nonneg _ _).trans hS.pa
  rw [upC_U hA hO] at hok hpos ⊢
  cases hu : U with
  | some u =>
    rw [hu] at hok hpos
    dsimp only at hok hpos ⊢
    obtain ⟨x, hx, hQx⟩ := hU.some u hu
    have hr := (hx.sub (encl_pt dl)).lo_le hok
    refine ⟨x, hQx, fun q hq => ?_, ?_⟩
    · simp only [cdisk, mem_ofPred_eq] at hq ⊢
      have := dist_le_of_cdisk hq hS.pa
      linarith
    · have := cntLe_le (H := x) (rup := (u.sub (pt dl)).lo) hS.rh hS.lhA hS.lhB (by linarith)
      linarith
  | none =>
    dsimp only at hok hpos ⊢
    set r := (if pres then rlo else ofDyadicDn 1 0 : α)
    set H := max (val r + val dl) (max ρ (max dA dB))
    refine ⟨H, hU.none hu _, fun q hq => ?_, ?_⟩
    · simp only [cdisk, mem_ofPred_eq] at hq ⊢
      have := dist_le_of_cdisk hq hS.pa
      exact this.trans (le_max_left _ _)
    · have h3 : cLe ρ dA dB H = 3 := cLe_three
        ((le_max_left _ _).trans (le_max_right _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      rw [h3]; norm_num

/-- The count of an upper end is at most `3`. -/
theorem upC_cnt_le (dl rl rh lhA lhB mub mul : α) (c : ℕ) (U : Option (Ival α)) (pres : Bool)
    (rlo : α) : (upC dl rl rh lhA lhB mub mul c U pres rlo).2.1 ≤ 3 := by
  by_cases hA : c = cA
  · subst hA; rw [upC_A]; dsimp only; split_ifs <;> norm_num
  by_cases hO : c = cO
  · subst hO; rw [upC_O]; split_ifs <;> dsimp only <;> (try split_ifs) <;> norm_num
  rw [upC_U hA hO]
  cases U <;> dsimp only <;> (try split_ifs) <;> norm_num

/-! ## One site -/

/-- The classes that `siteC` handles. -/
def IsC (c : ℕ) : Prop := c = cA ∨ c = cO ∨ c = cCl ∨ c = cM

theorem lowEC_encl {sj : Ival α} {rh mub : α} {c : ℕ} (hc : IsC c) {s σ ρ μ : ℝ}
    (hs : Encl sj s) (hσ : σ ≤ s) (hρ : ρ ≤ val rh) (hμ : μ ≤ val mub) :
    ∃ L', Encl (lowEC sj rh mub c) L' ∧ lowR c σ ρ μ ≤ L' := by
  rcases hc with h | h | h | h <;> subst h
  · exact ⟨s, by simpa [lowEC] using hs, by simpa [lowR] using hσ⟩
  · refine ⟨max s (val rh), by simpa [lowEC, cA, cO, cP, cCl] using hs.max (encl_pt rh), ?_⟩
    have e : lowR cO σ ρ μ = max σ ρ := by simp [lowR, cA, cO, cCl]
    rw [e]; exact max_le_max hσ hρ
  · refine ⟨max s (val mub), by simpa [lowEC, cA, cP, cCl] using hs.max (encl_pt mub), ?_⟩
    have e : lowR cCl σ ρ μ = max σ μ := by simp [lowR, cA, cCl]
    rw [e]; exact max_le_max hσ hμ
  · refine ⟨max s (val rh), by simpa [lowEC, cA, cM, cP, cCl] using hs.max (encl_pt rh), ?_⟩
    have e : lowR cM σ ρ μ = max σ ρ := by simp [lowR, cA, cM, cCl]
    rw [e]; exact max_le_max hσ hρ

/-- **Soundness of one site** (`siteC`, classes `A`, `O`, `Cl`, `M`): a site with `ok` gives the
conditions `SiteAdm` with the lower end `lowR c σ ρ μ`, for every `σ` below a number that `sj`
encloses. -/
theorem siteC_sound {sj : Ival α} {rh dl rl llA llB lhA lhB mub mul : α} {c : ℕ} (hc : IsC c)
    {U : Option (Ival α)} {p a : Pt} {ρ dA dB μ s σ : ℝ} {Q : ℝ → Prop}
    (hS : SiteR p a ρ dA dB μ dl rl rh lhA lhB mub mul) (hllA : val llA ≤ dA)
    (hllB : val llB ≤ dB) (hs : Encl sj s) (hσ : σ ≤ s) (hU : UOk U Q)
    (hok : (siteC sj rh dl rl llA llB lhA lhB mub mul c U).ok = true) :
    0 ≤ (siteC sj rh dl rl llA llB lhA lhB mub mul c U).kl ∧
      SiteAdm c p a ρ dA dB μ (lowR c σ ρ μ) Q
        (if (siteC sj rh dl rl llA llB lhA lhB mub mul c U).pres then
          val (siteC sj rh dl rl llA llB lhA lhB mub mul c U).rlo else -1)
        (val (siteC sj rh dl rl llA llB lhA lhB mub mul c U).rup)
        (siteC sj rh dl rl llA llB lhA lhB mub mul c U).kl.toNat
        (siteC sj rh dl rl llA llB lhA lhB mub mul c U).ku := by
  rw [siteC_eq] at hok ⊢
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hokL, hokU⟩, hpos⟩, hpr⟩, hkl⟩ := hok
  refine ⟨hkl, ⟨?_, ?_, ?_⟩⟩
  · -- the lower end
    have hL := lowEC_encl hc hs hσ hS.rh hS.mub
    exact low_sound hL hokL
      (fun hp => by
        rcases hpr with h | h
        · rw [hp] at h; exact absurd h (by decide)
        · exact ⟨h.1.1, h.1.2⟩)
      hS.pa hS.rl hllA hllB hkl
  · -- the upper end
    rcases hc with h | h | h | h
    · subst h
      obtain ⟨H, hQ, hA⟩ := upA_sound hS hU hokU hpos
      refine ⟨H, hQ, fun _ => hA, fun h => absurd h (by decide), fun h => absurd rfl h⟩
    · subst h
      obtain ⟨H, hQ, hμ, hsub, hcnt⟩ := upO_sound hS hU hokU hpos
      exact ⟨H, hQ, fun h => absurd h (by decide), fun _ => hμ, fun _ => ⟨hsub, hcnt⟩⟩
    · subst h
      obtain ⟨H, hQ, hsub, hcnt⟩ := upU_sound (c := cCl) (by decide) (by decide) hS hU hokU hpos
      exact ⟨H, hQ, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨hsub, hcnt⟩⟩
    · subst h
      obtain ⟨H, hQ, hsub, hcnt⟩ := upU_sound (c := cM) (by decide) (by decide) hS hU hokU hpos
      exact ⟨H, hQ, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨hsub, hcnt⟩⟩
  · -- nesting
    have hr := (isPos_sound hpos).2
    refine ⟨?_, ?_, hr⟩
    · have h2 := hr
      revert hpr h2
      generalize (upC dl rl rh lhA lhB mub mul c U (presC (lowEC sj rh mub c))
        (rloC (lowEC sj rh mub c) dl)).1 = r
      intro hpr h2
      by_cases hp : presC (lowEC sj rh mub c) = true
      · rcases hpr with h | h
        · rw [hp] at h; exact absurd h (by decide)
        · simp only [hp, ↓reduceIte]
          exact (leFin_sound h.2).2.2
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        linarith
    · have := upC_cnt_le dl rl rh lhA lhB mub mul c U (presC (lowEC sj rh mub c))
        (rloC (lowEC sj rh mub c) dl)
      linarith

end

end ClaimCert

end TSPConstantL2
