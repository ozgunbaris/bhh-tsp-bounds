/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.WFast

/-!
# The check of the group term `W_C` on `Float` (W1 to W4)

The checker of `lean_lower2/PLAN.md` Section 3.5: the phase-1 fast check of `W`
(`TSPCheck.WFast`, Proposition 8.47 of the phase-1 paper) with the bound of the reduced term of a
fine cell changed from `(Δ̲ - M̂*)₊` to the claim bound of `mft/impl/group/README.md` Section 3
(`delta_c_lo`, `cdeg_hi` of `mft/impl/group/verified_g4c.py`, rule 1 = Mfc.5t):

`Δ*_C ≥ min over f ∈ Φ_v × Φ_z of [Δ̲_{𝒯(f)} - Σ_x Ĉ_x(f)]`,

where `f = (f(v), f(z))` runs over the candidates of the farthest points (`W.Far`; `f(o) = e₁`,
`f(e₁) = o`), `𝒯(f)` is the set of triples `S_q` with at least two vertices `y` with `f(y) = q`
(the set `t` of `WFast.dT`), the share of `p` in the claim of `x` is
`s_x(p) = 1/2 + ([f(x) = p] - [f(p) = x])/2`, `p'` is a partner of `p` at `x` when `S_q ∈ 𝒯(f)` or
`f(x) = q` (`q` the fourth point), and
`Ĉ_x(f) = min_{p ≠ x} s_x(p) U_x(p)`, `U_x(p) = min over partners p' of (w̄_xp - w̲_pp')₊`
(`w̄_xp` without partner).

The fine records, the area bound, the size intervals, the table of size integrals and the sums are
those of `WFast` (phase 1), unchanged. Mode `0` uses the phase-1 bound `WFast.fineLF` and
reproduces `WFast.rangeVal` bit for bit; mode `1` is the claim bound. Soundness of mode `1`:
`TSPConstantL2/WCCert/` (`RECORD_S4_wc.md`).

Two rules of mode `1` were rewritten on 17 December 2026 for the soundness proof, with the same
result on every finite input (checked bit for bit on two grids, `RECORD_S4_wc.md`): `addC` skips a
term by the bit-pattern order `le` instead of the comparison `0 < c`, so a `NaN` term is added (and makes
the sum non-finite) instead of skipped; `minC` ends with `some zero` instead of `some acc'` when the
running minimum is at most `0`.
-/

namespace TSPCheckL2

namespace WC

open TSPCheck TSPCheck.FloatDir TSPCheck.Group4 TSPCheck.WFast

/-! ## The claims on a closed group with given farthest points -/

/-- `f(x)` for the combination `(fv, fz)`: `f(o) = e₁`, `f(e₁) = o`, `f(v) = o, e₁, z` for
`fv = 0, 1, 2`, `f(z) = o, e₁, v` for `fz = 0, 1, 2` (points `0 = o`, `1 = e₁`, `2 = v`,
`3 = z`). -/
@[inline] def farOf (fv fz x : Nat) : Nat :=
  if x == 0 then 1 else if x == 1 then 0
  else if x == 2 then (if fv == 0 then 0 else if fv == 1 then 1 else 3)
  else (if fz == 0 then 0 else if fz == 1 then 1 else 2)

/-- `S_q = G \ {q}` is a triple of `𝓕⁺`: at least two vertices `y` of `S_q` have `f(y) = q`. -/
@[inline] def inF (fv fz q : Nat) : Bool :=
  ((if q != 0 && farOf fv fz 0 == q then 1 else 0) + (if q != 1 && farOf fv fz 1 == q then 1 else 0) +
    (if q != 2 && farOf fv fz 2 == q then 1 else 0) +
    (if q != 3 && farOf fv fz 3 == q then 1 else 0) : Nat) ≥ 2

/-- The pair index of `{a, b}` (`01, 02, 03, 12, 13, 23` are `0, …, 5`). -/
@[inline] def pid (a b : Nat) : Nat :=
  let x := min a b
  let y := max a b
  if x == 0 then y - 1 else if x == 1 then y + 1 else 5

/-- Twice the share of `p` in the claim of `x` (Mfc.5t): `1 + [f(x) = p] - [f(p) = x]`. -/
@[inline] def share2 (fv fz x p : Nat) : Nat :=
  1 + (if farOf fv fz x == p then 1 else 0) - (if farOf fv fz p == x then 1 else 0)

/-- `p'` is a partner of `p` at `x`: `S_q ∈ 𝒯(f)` or `f(x) = q`, `q = 6 - x - p - p'`. -/
@[inline] def isPartner (fv fz x p p' : Nat) : Bool :=
  let q := 6 - x - p - p'
  farOf fv fz x == q || inF fv fz q

/-- The two points other than `x` and `p` (in increasing order). -/
@[inline] def rest2 (x p : Nat) : Nat × Nat :=
  let l := [0, 1, 2, 3].filter fun y => y != x && y != p
  (l.headD 0, l.getD 1 0)

/-- An upper bound of `U_x(p)`: the smallest `(w̄_xp - w̲_pp')₊` over the partners, `w̄_xp` without
partner. -/
@[inline] def uHat (w u : F6) (fv fz x p : Nat) : Float :=
  let r := rest2 x p
  let e := pid x p
  let a := isPartner fv fz x p r.1
  let b := isPartner fv fz x p r.2
  let da := subUp (u.get e) (w.get (pid p r.1))
  let db := subUp (u.get e) (w.get (pid p r.2))
  if a then (if b then posHi (min2 da db) else posHi da)
  else (if b then posHi db else u.get e)

/-- An upper bound of `s_x(p) U_x(p)`. -/
@[inline] def sHat (w u : F6) (fv fz x p : Nat) : Float :=
  let h := share2 fv fz x p
  if h == 0 then zero
  else
    let v := uHat w u fv fz x p
    if h == 1 then mulUp v half else v

/-- An upper bound of `Ĉ_x(f)`: the smallest `s_x(p) U_x(p)` over the three `p ≠ x` (plain
comparisons choose one of them). -/
@[inline] def cHat (w u : F6) (fv fz x : Nat) : Float :=
  let ps := [0, 1, 2, 3].filter fun y => y != x
  let p0 := ps.headD 0
  let p1 := ps.getD 1 0
  let p2 := ps.getD 2 0
  min2 (sHat w u fv fz x p0) (min2 (sHat w u fv fz x p1) (sHat w u fv fz x p2))

/-- One step of `cdegC`: a term that is finite and at most `0` (bit-pattern order `le`) is skipped, every
other term is added with upward rounding (a non-finite term makes the sum non-finite). On finite
terms this is the rule `cx > 0` of `cdeg_hi`. -/
@[inline] def addC (acc c : Float) : Float := if isFin c && FloatDir.le c zero then acc else addUp acc c

/-- An upper bound of `Σ_x Ĉ_x(f)` (`cdeg_hi`): the positive terms added with upward rounding. -/
def cdegC (w u : F6) (fv fz : Nat) : Float :=
  let add := addC
  add (add (add (add zero (cHat w u fv fz 0)) (cHat w u fv fz 1)) (cHat w u fv fz 2))
    (cHat w u fv fz 3)

/-- The set of triples of `𝒯(f)` as the index of `WFast.dT`: `1` for `S₀` (`o` is `f(v)` or
`f(z)`), `2` for `S₁`, `3` for both. -/
@[inline] def tIdx (fv fz : Nat) : Nat :=
  (if fv == 0 || fz == 0 then 1 else 0) + (if fv == 1 || fz == 1 then 2 else 0)

/-! ## The reduced term on a fine cell -/

/-- A fine record with the candidates of the farthest points. -/
structure FRecC where
  nu : Float
  lo : F6
  hi : F6
  v0 : Bool
  v1 : Bool
  vz : Bool
  z0 : Bool
  z1 : Bool
  zv : Bool

/-- The unboxed form of a fine record of `W.fineRec`. -/
def ofRecC (R : W.FineRec Float) : FRecC :=
  { nu := ofDyadicDn R.nu 0
    lo := ⟨ent R.alo.e0, ent R.alo.e1, ent R.alo.e2, ent R.alo.e3, ent R.alo.e4, ent R.alo.e5⟩
    hi := ⟨ent R.ahi.e0, ent R.ahi.e1, ent R.ahi.e2, ent R.ahi.e3, ent R.ahi.e4, ent R.ahi.e5⟩
    v0 := R.F.v0, v1 := R.F.v1, vz := R.F.vz, z0 := R.F.z0, z1 := R.F.z1, zv := R.F.zv }

/-- The candidate flag of `f(v)`. -/
@[inline] def FRecC.fvOk (R : FRecC) (fv : Nat) : Bool :=
  if fv == 0 then R.v0 else if fv == 1 then R.v1 else R.vz

/-- The candidate flag of `f(z)`. -/
@[inline] def FRecC.fzOk (R : FRecC) (fz : Nat) : Bool :=
  if fz == 0 then R.z0 else if fz == 1 then R.z1 else R.zv

/-- The combinations `(fv, fz)` in the order of `delta_c_lo`. -/
def combos : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- The minimum over the candidate combinations of `Δ̲_{𝒯(f)} - Σ_x Ĉ_x(f)` (rounded down), with
the four values of `Δ̲` computed on first use; `none` when no combination is a candidate. A
nonpositive `Δ̲` or a nonpositive running minimum ends the loop with `some zero` (the bound is then
`0`; `posLo` of a nonpositive minimum is `zero` as well, so the value is unchanged). -/
def minC (R : FRecC) (w u : F6) (D : Array (Thunk Float)) :
    List (Nat × Nat) → Option Float → Option Float
  | [], acc => acc
  | (fv, fz) :: l, acc =>
    if R.fvOk fv && R.fzOk fz then
      let dt := (D.getD (tIdx fv fz) (Thunk.pure zero)).get
      if dt ≤ zero then some zero
      else
        let d := subDn dt (cdegC w u fv fz)
        let acc' := match acc with
          | none => d
          | some a => minS a d
        if acc' ≤ zero then some zero else minC R w u D l (some acc')
    else minC R w u D l acc

/-- **The claim bound of a fine cell** (`delta_c_lo`, rule 1): a lower bound
`(min_f [Δ̲_{𝒯(f)} - Σ_x Ĉ_x(f)])₊` of `χ₄^C / r` on the fine cell of `R` for the size interval
with the levels `sp ≥ -c/r` and `sm ≤ -c/r`; `0` when fewer than three `a̲_e` exceed `sp`. -/
def fineLFC (R : FRecC) (sp sm : Float) : Float :=
  if (if R.lo.a0 ≤ sp then 0 else 1) + (if R.lo.a1 ≤ sp then 0 else 1) +
      (if R.lo.a2 ≤ sp then 0 else 1) + (if R.lo.a3 ≤ sp then 0 else 1) +
      (if R.lo.a4 ≤ sp then 0 else 1) + (if R.lo.a5 ≤ sp then 0 else 1) < 3 then zero
  else
    let w : F6 := ⟨posLo (subDn R.lo.a0 sp), posLo (subDn R.lo.a1 sp), posLo (subDn R.lo.a2 sp),
      posLo (subDn R.lo.a3 sp), posLo (subDn R.lo.a4 sp), posLo (subDn R.lo.a5 sp)⟩
    let u : F6 := ⟨posHi (subUp R.hi.a0 sm), posHi (subUp R.hi.a1 sm), posHi (subUp R.hi.a2 sm),
      posHi (subUp R.hi.a3 sm), posHi (subUp R.hi.a4 sm), posHi (subUp R.hi.a5 sm)⟩
    let D : Array (Thunk Float) := #[Thunk.mk fun _ => dT0 w u, Thunk.mk fun _ => dT1 w u,
      Thunk.mk fun _ => dT2 w u, Thunk.mk fun _ => dT3 w u]
    match minC R w u D combos none with
    | some m => posLo m
    | none => zero

/-! ## The sum (the loops of `WFast`) -/

/-- A fine record of either mode. -/
inductive Rec where
  | p1 : FRec → Rec
  | cl : FRecC → Rec

/-- The count `ν` of a record. -/
@[inline] def Rec.nu : Rec → Float
  | .p1 R => R.nu
  | .cl R => R.nu

/-- The bound of a record: `WFast.fineLF` (mode `0`) or `fineLFC` (mode `1`). -/
@[inline] def Rec.val (sp sm : Float) : Rec → Float
  | .p1 R => fineLF R sp sm
  | .cl R => fineLFC R sp sm

/-- `∑_R ν_R L_{R,τ}` over the fine records, rounded down (`WFast.recSum`). -/
def recSum (sp sm : Float) : List Rec → Float
  | [] => zero
  | R :: l => addDn (mulDn R.nu (R.val sp sm)) (recSum sp sm l)

/-- The value of a coarse cell without the factor `|Σ C| (π/4) (n q s)⁻⁴` (`WFast.cellBins`). -/
def cellBins (recs : List Rec) (d : Float) : List BinRow → Float
  | [] => zero
  | b :: l => addDn (mulDn (posLo (recSum b.sp b.sm recs)) (addDn b.t7 (mulDn d b.t9)))
      (cellBins recs d l)

/-- The value of the coarse cell `C` (`WFast.cellF`). -/
def cellF (mode : Nat) (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx) : Float :=
  let raw := W.fineRecs kappa0Float g C
  let recs : List Rec := if mode == 0 then raw.map fun R => .p1 (ofRec R)
    else raw.map fun R => .cl (ofRecC R)
  if recs.isEmpty then zero
  else
    let U := W.areaHi g.n C
    if U.2 then
      match findRow rows U.1 with
      | some r => cellBins recs (posLo (subDn r.1 U.1)) r.2
      | none => zero
    else zero

/-- The contribution of the cells whose first square has the index `t` (`WFast.vsquareF`). -/
def vsquareF (mode : Nat) (g : WGrid) (rows : Array (Float × List BinRow)) (t : Nat) : Float :=
  let n := g.n
  let i : Int := (t / (2 * n) : Nat)
  let j : Int := ((t % (2 * n) : Nat) : Int) - n
  if decide (i < n) && W.nearLens n i j then
    sumNA (fun u =>
      let k : Int := (u / (2 * n) : Nat)
      let l : Int := ((u % (2 * n) : Nat) : Int) - n
      let C : Idx := (i, j, k, l)
      if W.nearLens n k l && W.nearPair n i j k l && isRep n C then
        mulDn (ofDyadicDn (mult n C) 0) (posLo (cellF mode g rows C))
      else zero) 0 zero (2 * n * n)
  else zero

/-- The bound of the first squares `k₀ ≤ t < k₁` and its flag (`WFast.rangeVal`). -/
def rangeValM (mode : Nat) (g : WGrid) (k₀ k₁ : Nat) : Float × Bool :=
  let bs := W.bins c0Float g
  let rows := mkRows bs
  let tot := sumNA (vsquareF mode g rows) k₀ zero (k₁ - k₀)
  let N4 := (g.n * g.q * g.s) ^ 4
  let v := Elem.divNatLo (Elem.divNatLo (Elem.mulLo Elem.piHalfLo (Elem.chk (posLo tot))) 2) N4
  (v.1, v.2 && decide (0 < g.n) && decide (0 < g.q) && decide (0 < g.s) && isFin kappa0Float &&
    isFin c0Float && Elem.pos (Ival.ofRat g.r0 : Ival Float).lo && W.binsOk bs)

/-- **The check of `W_C`** on the first squares `k₀ ≤ t < k₁`: `true` only if the part of the
sum (8.32) with the claim bound (mode `1`) from these cells is at least `b`. -/
def rangeFloat (g : WGrid) (k₀ k₁ : Nat) (b : Float) : Bool :=
  let r := rangeValM 1 g k₀ k₁
  r.2 && Elem.leC b r.1

end WC

end TSPCheckL2
