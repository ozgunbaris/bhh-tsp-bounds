/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Tail

/-!
# Gap term: the bonus tables `Ψ_X⁻` (`bonus_tables` of `gap2/verified_proto/vp_tables.py`)

For a box and the `φ` bins, lower bounds of `Ψ_ab = (π r₂²)⁻¹ ∫_{D₁} P(E₁ | F) 1{p₁ ∈ X_ab} dp₁`
(`X_00` = all of `D₁`, `X_10 = B₂`, `X_01 = B₃`, `X_11 = B₂ ∩ B₃`). Steps `[a, b]` of `r₁ = |p₁|`
of length `h₁` from `a₀ = max(κ r₃^{hi} + c + t, h₁)` (below it `w₁ ≤ 0`) to `r₂^{lo}`; on a step
`P(E₁ | F) ≥ P(Poisson(A₁⁻) + k₁⁻ ≥ 3)` with `A₁⁻ = A(r₃^{hi})` at `r₁ = a` and the sure counts of
`o, p₃, p₂ ∈ B(p₁', w₁)` at the point `p₁'` of radius `a` on the ray of `p₁` (monotone along rays);
the sure arcs of `p₁ ∈ B₃, B₂` hold over `[a, b]` because `γ(ρ) ≤ max(γ(a), γ(b))`.
Departures from the Python code: the start `a₀` is computed from the enclosure of `1/κ`; the sure
half-width of `p₁ ∈ B₂, B₃` uses `max(γ_max(a), γ_max(b))` in one `ha_minus` (equal up to rounding);
a step whose sum is not certified `≥ 0` adds nothing. Soundness in
`TSPConstantL2/Gap2Cert/BonusSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- `ρ = a` fixed. -/
def bonP (a : α) : AffIv α := ⟨Ival.point a, Ival.ofInt 0, Ival.ofInt 0⟩

/-- `R = w₁ = (a - c - t)/κ - r₃`. -/
def bonRG (L : LevelC α) (a : α) : AffIv α :=
  ⟨((Ival.point a).add L.ct).mul L.ik, Ival.ofInt (-1), Ival.ofInt 0⟩

/-- Sure half-width of `p₃ ∈ B(p₁', w₁)` (`Q = famQ3`) or `p₂ ∈ B(p₁', w₁)` (`famQ2`), `|p₁'| = a`. -/
def bonusP (L : LevelC α) (B : Box α) (a : α) (Q : AffIv α) : Hw α :=
  hwS (gboxIv (bonP a) Q (bonRG L a) B.r3lo B.r3hi B.slo B.shi)

/-- Sure half-width of `p₁ ∈ B₃` (`famQ3`, `famRB3`) or `p₁ ∈ B₂` (`famQ2`, `famRB2`) for
`|p₁| ∈ [a, b]`. -/
def bonusX (B : Box α) (a b : α) (Q R : AffIv α) : Hw α :=
  let ga := gboxIv (bonP a) Q R B.r3lo B.r3hi B.slo B.shi
  let gb := gboxIv (bonP b) Q R B.r3lo B.r3hi B.slo B.shi
  if ga.ok && gb.ok then
    if leFin ga.gmax gb.gmax then haMinus gb.gmax ga.Rmin
    else if leFin gb.gmax ga.gmax then haMinus ga.gmax ga.Rmin else .empty
  else .empty

/-- `w₁ = (a - c - t)/κ - r₃^{hi}`. -/
def bonW (L : LevelC α) (B : Box α) (a : α) : Ival α :=
  (((Ival.point a).add L.ct).mul L.ik).sub (Ival.point B.r3hi)

/-- Lower bound of `A₁ = |B(p₁', w₁) \ B(o, r₃)|` at `|p₁'| = a`, `r₃ = r₃^{hi}`. -/
def bonA (L : LevelC α) (B : Box α) (a : α) : α × Bool :=
  areaLo (AF.diffLoF ((bonW L B a).lo, (bonW L B a).ok) (B.r3hi, isFin B.r3hi) (a, isFin a))

/-- The lower bounds `P(Poisson(A₁⁻) + k ≥ 3)`, `k = 0, 1, 2, 3`, and the sure count of `o`. -/
structure BQ (α : Type) where
  p0 : α × Bool
  p1 : α × Bool
  p2 : α × Bool
  p3 : α × Bool
  ko : Nat

def BQ.at (Q : BQ α) : Nat → α × Bool
  | 0 => Q.p0
  | 1 => Q.p1
  | 2 => Q.p2
  | _ => Q.p3

def bq (L : LevelC α) (B : Box α) (a : α) : BQ α :=
  let A := bonA L B a
  { p0 := withFlag A.2 (pgeLo A.1 0), p1 := withFlag A.2 (pgeLo A.1 1),
    p2 := withFlag A.2 (pgeLo A.1 2), p3 := withFlag A.2 (pgeLo A.1 3),
    ko := ((bonW L B a).sub (Ival.point a)).certNonneg.toNat }

/-- The four arc lists of a step and bin. -/
structure BArcs (α : Type) where
  sP3 : List (AI α)
  sX3 : List (AI α)
  sP2 : List (AI α)
  sX2 : List (AI α)

/-- The four lower sums `00, 10, 01, 11`. -/
structure Acc4 (α : Type) where
  l00 : α
  l10 : α
  l01 : α
  l11 : α
  ok : Bool

def Acc4.l (A : Acc4 α) : Bool → Bool → α
  | false, false => A.l00
  | true, false => A.l10
  | false, true => A.l01
  | true, true => A.l11

/-- The constant of the piece `(p, q)` for the class `ab`, and whether it counts. -/
def bconst (Q : BQ α) (X : BArcs α) (a b : Bool) (p q : α) : α × Bool :=
  let c := Q.at (Q.ko + (inside X.sP3 p q).toNat + (inside X.sP2 p q).toNat)
  (c.1, leFin (neg aPiL) p && leFin q aPiL && (!a || inside X.sX2 p q) &&
    (!b || inside X.sX3 p q) && c.2 && isNonneg c.1)

/-- `acc + d c` rounded down when `c` counts. -/
def bAdd (acc d : α) (c : α × Bool) : α × Bool :=
  if c.2 then
    let m := mulDn d c.1
    let s := addDn acc m
    (s, isFin acc && isFin d && isFin m && isFin s)
  else (acc, isFin acc)

def bPiece (Q : BQ α) (X : BArcs α) (A : Acc4 α) (p q : α) : Acc4 α :=
  let d := subDn q p
  let r00 := bAdd A.l00 d (bconst Q X false false p q)
  let r10 := bAdd A.l10 d (bconst Q X true false p q)
  let r01 := bAdd A.l01 d (bconst Q X false true p q)
  let r11 := bAdd A.l11 d (bconst Q X true true p q)
  { l00 := r00.1, l10 := r10.1, l01 := r01.1, l11 := r11.1,
    ok := A.ok && r00.2 && r10.2 && r01.2 && r11.2 && isFin p && isFin q && isFin d }

def bSweep (Q : BQ α) (X : BArcs α) : α → List α → Acc4 α → Acc4 α
  | _, [], A => A
  | p, q :: rest, A => bSweep Q X q rest (bPiece Q X A p q)

@[inline] def bacc0 : Acc4 α :=
  let z : α := ofDyadicDn 0 0
  ⟨z, z, z, z, isFin z⟩

/-- The four angular lower sums over a sorted breakpoint list. -/
def bSweepL (Q : BQ α) (X : BArcs α) : List α → Acc4 α
  | [] => { bacc0 with ok := false }
  | p :: rest =>
    let A := bSweep Q X p rest bacc0
    { A with ok := A.ok && angOk (α := α) && sortedChk (p :: rest) }

/-! ## The sweep in the compiled form (same values as `bSweepL`)

`bSweepLF Q X E` equals `bSweepL Q X E` on every input and for every instance
(`TSPConstantL2/Gap2Cert/FarFastEq.lean`: `bSweepLF_eq`), with the device of `farSweepLF`: the four
sums and the flag are loop arguments, the additions are in continuation form (`bAddK`), and when
the interval ends, `±π_lo` and the piece ends are finite (`finB`, `bconstsN`) the tests are made
without the finiteness tests of `leFin`, the counts of `p₃, p₂` only when the piece lies in
`[-π_lo, π_lo]`, and each arc test once per piece. -/

/-- Every interval end of the four arc lists and the constants `±π_lo` are finite. -/
def finB (X : BArcs α) : Bool :=
  isFin (neg (aPiL : α)) && isFin (aPiL : α) && finL X.sP3 && finL X.sX3 && finL X.sP2 &&
    finL X.sX2

/-- `bAdd` in continuation form: `k` receives the value and the flag of `bAdd acc d c`. -/
@[inline] def bAddK {β : Type} (acc d : α) (c : α × Bool) (k : α → Bool → β) : β :=
  if c.2 then
    let m := mulDn d c.1
    let s := addDn acc m
    k s (isFin acc && isFin d && isFin m && isFin s)
  else k acc (isFin acc)

/-- The constant of the piece and the four flags `00, 10, 01, 11` of `bconst` for finite `p`,
`q` and `finB X` (the constant counts only where its flag is `true`). -/
@[inline] def bconstsN (Q : BQ α) (X : BArcs α) (p q : α) : α × Bool × Bool × Bool × Bool :=
  let dom := le (neg aPiL) p && le q aPiL
  let c : α × Bool :=
    if dom then Q.at (Q.ko + (insideN p q X.sP3).toNat + (insideN p q X.sP2).toNat) else Q.p0
  let base := dom && c.2 && isNonneg c.1
  let x2 := base && insideN p q X.sX2
  let x3 := base && insideN p q X.sX3
  (c.1, base, x2, x3, x2 && x3)

/-- `bSweep` with the sums and the flag as loop arguments, the additions in continuation form and,
when `fast` (meant to be `finB X`) and the piece ends are finite, `bconstsN`. -/
def bSweepF (Q : BQ α) (X : BArcs α) (fast : Bool) :
    α → List α → α → α → α → α → Bool → Acc4 α
  | _, [], l00, l10, l01, l11, ok => ⟨l00, l10, l01, l11, ok⟩
  | p, q :: rest, l00, l10, l01, l11, ok =>
    let d := subDn q p
    if fast && isFin p && isFin q then
      let C := bconstsN Q X p q
      bAddK l00 d (C.1, C.2.1) fun r00 f00 =>
      bAddK l10 d (C.1, C.2.2.1) fun r10 f10 =>
      bAddK l01 d (C.1, C.2.2.2.1) fun r01 f01 =>
      bAddK l11 d (C.1, C.2.2.2.2) fun r11 f11 =>
      bSweepF Q X fast q rest r00 r10 r01 r11
        (ok && f00 && f10 && f01 && f11 && isFin p && isFin q && isFin d)
    else
      let A := bPiece Q X ⟨l00, l10, l01, l11, ok⟩ p q
      bSweepF Q X fast q rest A.l00 A.l10 A.l01 A.l11 A.ok

/-- **`bSweepL` in the compiled form**: equal to `bSweepL Q X E` (`bSweepLF_eq`). -/
def bSweepLF (Q : BQ α) (X : BArcs α) : List α → Acc4 α
  | [] => { bacc0 with ok := false }
  | p :: rest =>
    let z : Acc4 α := bacc0
    let A := bSweepF Q X (finB X) p rest z.l00 z.l10 z.l01 z.l11 z.ok
    { A with ok := A.ok && angOk (α := α) && sortedChk (p :: rest) }

/-- The data of one `r₁` step `[a, b]`, shared by the bins. -/
structure BStep (α : Type) where
  a : α
  b : α
  use : Bool
  Q : BQ α
  sP3 : List (AI α)
  sX3 : List (AI α)
  hP2 : Hw α
  hX2 : Hw α
  E0 : List α
  fac : α × Bool

/-- `(b² - a²)/2 / (π r₂^{hi 2})` rounded down. -/
def bFac (B : Box α) (a b : α) : α × Bool :=
  let r2 := subHi (chk B.r3hi) (chk B.slo)
  divLo (mulLo (cDn 1 1) (mulLo (subLo (chk b) (chk a)) (addLo (chk a) (chk b))))
    (mulHi piHi (mulHi r2 r2))

def bStep (L : LevelC α) (B : Box α) (a b : α) : BStep α :=
  let sP3 := arc0S (bonusP L B a famQ3)
  let sX3 := arc0S (bonusX B a b famQ3 (famRB3 L))
  { a := a, b := b, use := isPos (bonW L B a).lo, Q := bq L B a, sP3 := sP3, sX3 := sX3,
    hP2 := bonusP L B a famQ2, hX2 := bonusX B a b famQ2 (famRB2 L),
    E0 := sortA ([neg aPiL, aPiL] ++ ends sP3 ++ ends sX3), fac := bFac B a b }

/-- The steps from `a` to `r₂^{lo}`, at most `n`; `false` if `n` runs out. -/
def bSteps (L : LevelC α) (B : Box α) (h1 r2lo : α) : Nat → α → List (BStep α) × Bool
  | 0, _ => ([], false)
  | n + 1, a =>
    if leFin r2lo a then ([], true)
    else
      let b := if leFin r2lo (addUp a h1) then r2lo else addUp a h1
      let r := bSteps L B h1 r2lo n b
      (bStep L B a b :: r.1, r.2 && isPos a && leFin a b && leFin b r2lo)

/-- The arcs of a step for the bin `[φ_lo, φ_hi]`. -/
def BStep.arcs (st : BStep α) (phl phh : α) : BArcs α :=
  { sP3 := st.sP3, sX3 := st.sX3, sP2 := arcSure phl phh st.hP2, sX2 := arcSure phl phh st.hX2 }

/-- `T + fac · A` rounded down, for a certified nonnegative `A`. -/
def bAddF (T : α) (f : α × Bool) (A : α) : α × Bool :=
  if f.2 && isNonneg A then
    let m := mulDn f.1 A
    let s := addDn T m
    (s, isFin T && isFin f.1 && isFin m && isFin s)
  else (T, isFin T)

def bBinStep (phl phh : α) (T : Acc4 α) (st : BStep α) : Acc4 α :=
  if st.use then
    let X := st.arcs phl phh
    let A := bSweepLF st.Q X (List.merge st.E0 (sortA (ends X.sP2 ++ ends X.sX2)) fun a b => le a b)
    let r00 := bAddF T.l00 st.fac A.l00
    let r10 := bAddF T.l10 st.fac A.l10
    let r01 := bAddF T.l01 st.fac A.l01
    let r11 := bAddF T.l11 st.fac A.l11
    { l00 := r00.1, l10 := r10.1, l01 := r01.1, l11 := r11.1,
      ok := T.ok && A.ok && r00.2 && r10.2 && r01.2 && r11.2 }
  else T

/-- The start `a₀ = max(r₃^{hi}/(1/κ)^{hi} - (-c - t)^{hi}, h₁)` (`w₁ ≤ 0` below it). -/
def bStart (L : LevelC α) (B : Box α) (h1 : α) : α :=
  let a0 := (((Ival.point B.r3hi).div L.ik).sub L.ct).lo
  if leFin h1 a0 then a0 else h1

/-- The flag of the bonus tables of a box: the steps reach `r₂^{lo}` and the box is valid. -/
def bonusOk (L : LevelC α) (B : Box α) (h1 : α) : Bool :=
  (bSteps L B h1 (subDn B.r3lo B.shi) 100000 (bStart L B h1)).2 && boxOk B [ofDyadicDn 0 0] &&
    isFin (subDn B.r3lo B.shi)

/-- The four lower sums of the bin `[φ_lo, φ_hi]`. -/
def bonusBin (L : LevelC α) (B : Box α) (h1 phl phh : α) : Acc4 α :=
  (bSteps L B h1 (subDn B.r3lo B.shi) 100000 (bStart L B h1)).1.foldl (bBinStep phl phh) bacc0

/-- **`bonus_tables`**: the box flag and the four lower sums of every bin (steps computed once). -/
def bonusTabs (L : LevelC α) (B : Box α) (h1 : α) (edges : List α) : Bool × List (Acc4 α) :=
  let S := bSteps L B h1 (subDn B.r3lo B.shi) 100000 (bStart L B h1)
  (bonusOk L B h1, (edges.zip edges.tail).map fun e => S.1.foldl (bBinStep e.1 e.2) bacc0)

end Gap2

end TSPCheckL2
