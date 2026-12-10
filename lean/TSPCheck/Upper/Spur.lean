/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.DP
import TSPCheck.Elem.Trig
import TSPCheck.Elem.Exp

/-!
# Spur tables and the check with spurs

Owned by WP-U6b (BLUEPRINT.md Sections 2.5, 4.3 and 5.7): the spur rows of (9.5), the rule with
spurs of Definition 9.15 (`ub:def:spurrule`) for the designated index `d = 2` and the extension
number `E = 1`, and the certificate check (9.3) with spurs. The soundness is in
`TSPConstant/Upper/Spur/TablesSound.lean`. The function `certify` of `TSPCheck/Upper/DP.lean`
returns `false` for `k_e > 0`; `certifySpur` is the check of the instances with spurs, with its own
soundness theorem `TSPConstant.certOp_le_of_certifySpur`.

* Class data in `Fix 64` (`SpurData`): upper bounds of the mean `μ̄_a` and the variance `σ̄²_a` of a
  gap given its class (Lemma 9.3 with `q = q_a`, `q' = q_{a+1}`, through `subMom` at the scale
  `10^19`), lower bounds of the class edges `q_a`, upper bounds of the side distances `o_b` and of
  `τ̄²_b`, and a lower bound of `h²`.
* `pieceLo`: a lower bound of the area of a piece in (9.5). For `r² ≤ h²` the set of (9.5) contains
  the region below the graph of `√(r² - (x₁ + t)²) - y₁` over `0 < t ≤ u - x₁` for every
  `u ≤ min(x₁ + q, √(r² - y₁²))`, whose area is `F(u) - F(x₁) - y₁ (u - x₁)` with the primitive
  `F(t) = (t √(r² - t²) + r² arcsin(t/r))/2` of Lemma 9.14 (`ub:lem:area`).
* `rowTable`: for every row `ρ = (e; a_1, …, a_{e+1}; b)` with `e ≤ 1` and `dir(b) ≠ 0` and every
  threshold index `J ≤ N_θ`, a lower bound `Rlo_J` of `R_J(ρ)` at the scale `2^30` and a lower
  bound of `S Δ Σ_{1 ≤ j < J} R_j(ρ)` (`S = 10^E`, `Δ` the threshold step).
* The term of a class pair (`spurTerm`): with the minima `A` (choices of `f`) and `B` (choices of
  the spur target `f̃`) of the check without spurs and `θ_J ≤ (A - B)/S`,
  `(1 - R_J) A + R_J B + Θ_J = A - R_J ((A - B) - S θ_J) - S Δ Σ_{j < J} R_j` at the scale `S`,
  because `Θ_J = R_J θ_J - Δ Σ_{j < J} R_j` for `θ_j = θ_0 + j Δ`. This bound uses only lower bounds
  of the `R_j`, and only `0 ≤ R_J ≤ 1`, so it needs no sign condition on the table (BLUEPRINT.md
  Section 5.7, the second route: the coefficient of `R_J` is chosen by the sign of `B - A`).
* `certifySpur`: integer value iteration with this term from the zero table and the check of every
  state, in tasks, as `certify` does (`TSPCheck/Upper/Par.lean`).
-/

namespace TSPCheck.Upper

open TSPCheck.Elem

/-- The arithmetic of the spur tables. -/
abbrev F64 := Fix 64

/-- The scale exponent `19` of the class means and variances of the spur tables. -/
def spurE : Nat := 19

/-! ## Class data -/

/-- Lemma 9.3 for the whole gap class `a` (one sub-class: `m = 1`, `T = 0`) at the scale
`10^19`. -/
def classMom (P : UInst) (a : Nat) : SubMom :=
  subMom P.hNum P.hExp spurE (survNum P.Ng 1 0 a 0) (survNum P.Ng 1 0 a 1) (survDen P.Ng 1 0 a)

/-- An upper bound of `n / 10^19`. -/
def hiOfScaled (n : Nat) : F64 × Bool := divHi (cUp n 0) (cDn (10 ^ spurE) 0)

/-- An upper bound of `n / 10^38`. -/
def hiOfScaled2 (n : Nat) : F64 × Bool := divHi (cUp n 0) (cDn (10 ^ (2 * spurE)) 0)

/-- An upper bound of the strip height `h = hNum / 2^hExp`. -/
def hHiOf (P : UInst) : F64 × Bool := cUp P.hNum P.hExp

/-- A lower bound of `q_a = -log(1 - a/N_g)/h`. -/
def qLoOf (P : UInst) (a : Nat) : F64 × Bool :=
  divLo (negB (logRatHi (P.Ng - a) P.Ng)) (hHiOf P)

/-- The numerator `k` of the side distance `o_b = k h / (2 N_y)` of a height class with a
direction: `2b + 1` for `b < k_e`, `2 N_y - 2b - 1` otherwise. -/
def sideNum (P : UInst) (b : Nat) : Nat := if b < P.ke then 2 * b + 1 else 2 * P.Ny - 2 * b - 1

/-- An upper bound of the side distance `o_b`. -/
def yoHiOf (P : UInst) (b : Nat) : F64 × Bool :=
  divHi (mulHi (cUp (sideNum P b) 0) (hHiOf P)) (cDn (2 * P.Ny) 0)

/-- An upper bound of `τ̄²_b = (h / N_y)² / 12`. -/
def tauHiOf (P : UInst) : F64 × Bool :=
  divHi (mulHi (hHiOf P) (hHiOf P)) (cDn (12 * P.Ny ^ 2) 0)

/-- A lower bound of `h²`. -/
def h2LoOf (P : UInst) : F64 × Bool := mulLo (cDn P.hNum P.hExp) (cDn P.hNum P.hExp)

/-- The class data of the spur tables. -/
structure SpurData where
  mu : Array F64
  var : Array F64
  q : Array F64
  yo : Array F64
  tau : F64
  h2 : F64
  ok : Bool

/-- The flags of the class data of gap class `a`. -/
def classOk (P : UInst) (a : Nat) : Bool :=
  (classMom P a).ok && (hiOfScaled (classMom P a).mu).2 && (hiOfScaled2 (classMom P a).var).2 &&
    (qLoOf P a).2

/-- The class data of an instance; `ok` collects every flag. -/
def spurData (P : UInst) : SpurData :=
  { mu := (Array.range P.Ng).map fun a => (hiOfScaled (classMom P a).mu).1
    var := (Array.range P.Ng).map fun a => (hiOfScaled2 (classMom P a).var).1
    q := (Array.range P.Ng).map fun a => (qLoOf P a).1
    yo := (Array.range P.Ny).map fun b => (yoHiOf P b).1
    tau := (tauHiOf P).1, h2 := (h2LoOf P).1
    ok := (Array.range P.Ng).all (classOk P) && (Array.range P.Ny).all (fun b => (yoHiOf P b).2) &&
      (tauHiOf P).2 && (h2LoOf P).2 }

/-! ## Areas of the pieces -/

/-- A lower bound of `F(u) = (u √(R2 - u²) + R2 arcsin(u / √R2))/2` (Lemma 9.14). -/
def bigFLo (R2 u : F64) : F64 × Bool :=
  let t1 := mulLo (chk u) (sqrtLo (subLo (chk R2) (mulHi (chk u) (chk u))))
  let t2 := mulLo (chk R2) (asinLo (divLo (chk u) (sqrtHi (chk R2))))
  divNatLo (addLo t1 t2) 2

/-- An upper bound of `F(u)`. -/
def bigFHi (R2 u : F64) : F64 × Bool :=
  let t1 := mulHi (chk u) (sqrtHi (subHi (chk R2) (mulLo (chk u) (chk u))))
  let t2 := mulHi (chk R2) (asinHi (divHi (chk u) (sqrtLo (chk R2))))
  divNatHi (addHi t1 t2) 2

/-- The end `u = min(x1 + q, v)` of the region below the graph, with `v` a lower bound of
`√(R2 - y1²)`. -/
def pieceEnd (x1 q y1 R2 : F64) : F64 × Bool :=
  let v := sqrtLo (subLo (chk R2) (mulHi (chk y1) (chk y1)))
  let w : F64 := ⟨x1.m + q.m⟩
  (if v.1.m ≤ w.m then v.1 else w, v.2)

/-- A lower bound of the area of a piece: `F(u) - F(x1) - y1 (u - x1)` when the tests pass, else
`0`. The parameters are exact: `x1` at least the mean sum `m_p`, `q` at most the class edge, `y1`
at least the side distance, `R2` at most `θ²/4 - v_p - τ̄²_b`. -/
def pieceLo (x1 q y1 R2 : F64) : F64 :=
  let u := pieceEnd x1 q y1 R2
  if u.2 && decide (0 < R2.m) && decide (0 ≤ x1.m) && decide (x1.m ≤ u.1.m) &&
      decide (0 ≤ y1.m) then
    let r := subLo (subLo (bigFLo R2 u.1) (bigFHi R2 x1))
      (mulHi (chk y1) (subHi (chk u.1) (chk x1)))
    if r.2 then r.1 else ⟨0⟩
  else ⟨0⟩

/-- A lower bound of `θ_J² / 4` for `θ_J = theta0 + J thetaStep`. -/
def thetaSqLo (P : UInst) (J : Nat) : F64 × Bool :=
  let θ : Rat := P.theta0 + J * P.thetaStep
  let t := divLo (cDn θ.num 0) (cUp θ.den 0)
  divNatLo (mulLo t t) 4

/-- A lower bound of the area of piece `p` of a row: `p = 0` has `m_0 = v_0 = 0` and the class
`a_1 = g1`, `p = 1` has `m_1 = μ̄_{g1}`, `v_1 = σ̄²_{g1}` and the class `a_2 = g2`. -/
def pieceAreaLo (sd : SpurData) (P : UInst) (p g1 g2 b J : Nat) : F64 :=
  let t4 := thetaSqLo P J
  let v : F64 := if p = 0 then ⟨0⟩ else sd.var.getD g1 ⟨0⟩
  let R2 := subLo (subLo t4 (chk v)) (chk sd.tau)
  if R2.2 && decide (R2.1.m ≤ sd.h2.m) then
    pieceLo (if p = 0 then ⟨0⟩ else sd.mu.getD g1 ⟨0⟩) (sd.q.getD (if p = 0 then g1 else g2) ⟨0⟩)
      (sd.yo.getD b ⟨0⟩) R2.1
  else ⟨0⟩

/-- The lower bound `Rlo_J` of `R_J(ρ)` at the scale `2^30` for the row `(e; g1[, g2]; b)`:
`⌊2^30 (1 - E)⌋` for an upper bound `E` of `exp(-Σ_p area_p)`. -/
def rowRlo (sd : SpurData) (P : UInst) (e g1 g2 b J : Nat) : Nat :=
  let a0 := pieceAreaLo sd P 0 g1 g2 b J
  let X : F64 := if e = 0 then a0 else ⟨a0.m + (pieceAreaLo sd P 1 g1 g2 b J).m⟩
  let E := expNegHi (chk X)
  if E.2 then (2 ^ 64 - E.1.m).toNat / 2 ^ 34 else 0

/-- `S Δ` as a fraction: numerator and denominator of `thetaStep · 10^scaleExp`. -/
def stepNumDen (P : UInst) : Nat × Nat :=
  let st : Rat := P.thetaStep * (10 ^ P.scaleExp : Nat)
  (st.num.toNat, st.den)

/-- The entries `(Rlo_J, ⌊S Δ Σ_{j < J} Rlo_j / 2^30⌋)` of a row for `J = 0, …, N_θ`
(`Rlo_0 = 0`). -/
def rowEntries (sd : SpurData) (P : UInst) (e g1 g2 b : Nat) : Array (Nat × Nat) :=
  let rl := (Array.range (P.Ntheta + 1)).map fun J => if J = 0 then 0 else rowRlo sd P e g1 g2 b J
  let st := stepNumDen P
  (Array.range (P.Ntheta + 1)).map fun J =>
    (rl.getD J 0, ((List.range J).map fun j => rl.getD j 0).sum * st.1 / (2 ^ 30 * st.2))

/-- The direction of a height class: `1` for `dir(b) = -1`, `2` for `dir(b) = +1`, `0` for none. -/
@[inline] def dirN (Ny ke b : Nat) : Nat := if b < ke then 1 else if Ny ≤ b + ke then 2 else 0

/-- The index `((e N_g + g2) N_g + g1) N_y + b` of a row. -/
@[inline] def rowCode (Ng Ny e g1 g2 b : Nat) : Nat := ((e * Ng + g2) * Ng + g1) * Ny + b

/-- The digits `(e, g1, g2, b)` of a row index. -/
def rowDigits (Ng Ny r : Nat) : Nat × Nat × Nat × Nat :=
  (r / Ny / Ng / Ng, r / Ny % Ng, r / Ny / Ng % Ng, r % Ny)

/-- The table of all rows with `e ≤ 1` (index `rowCode`); a row with `dir(b) = 0`, or with `e = 0`
and `g2 ≠ 0`, has no entries. -/
def rowTable (sd : SpurData) (P : UInst) : Array (Array (Nat × Nat)) :=
  (Array.range (2 * P.Ng * P.Ng * P.Ny)).map fun r =>
    let ds := rowDigits P.Ng P.Ny r
    if dirN P.Ny P.ke ds.2.2.2 = 0 ∨ (ds.1 = 0 ∧ ds.2.2.1 ≠ 0) then #[]
    else rowEntries sd P ds.1 ds.2.1 ds.2.2.1 ds.2.2.2

/-- `⌈θ_J S⌉` for `J = 0, …, N_θ`. -/
def thetaScaled (P : UInst) : Array Nat :=
  (Array.range (P.Ntheta + 1)).map fun (J : Nat) =>
    let x : Rat := (P.theta0 + (J : Rat) * P.thetaStep) * (10 ^ P.scaleExp : Nat)
    (ceilDivI x.num x.den).toNat

/-! ## The term of a class pair -/

/-- The loop data of an instance with spurs. The entries of row `r` of `rowTable` are
`rtR[r (N_θ + 1) + J]` and `rtC[r (N_θ + 1) + J]` (flat arrays of numbers, so that the tasks
read them without reference counts). -/
structure SInst where
  I : Inst
  spur : Array Nat
  ke : Nat
  rtR : Array Nat
  rtC : Array Nat
  thS : Array Nat
  Nth : Nat

/-- A threshold index `J` with `⌈θ_J S⌉ ≤ D` if possible (a guess; `spurTerm` tests it). -/
@[inline] def chooseJ (thS : Array Nat) (Nth D : Nat) : Nat :=
  let t0 := thS.getD 0 0
  let st := thS.getD 1 0 - t0
  if D < thS.getD 1 0 then 0 else
    let k := min Nth ((D - t0) / st)
    if thS.getD k 0 ≤ D then k else k - 1

/-- The term of a class pair with the spur row whose entries start at `base`, from the minima `A`
(state `f`) and `B` (spur target `f̃`): `A - ⌊Rlo_J (D - ⌈θ_J S⌉) / 2^30⌋ - cum_J` for `D = A - B`
and a threshold index `J` with `⌈θ_J S⌉ ≤ D`, else `A`. -/
@[inline] def spurTerm (thS : Array Nat) (Nth : Nat) (rtR rtC : Array Nat) (base A B : Nat) :
    Nat :=
  if B < A then
    let D := A - B
    let J := chooseJ thS Nth D
    let tJ := thS.getD J 0
    if 1 ≤ J ∧ J ≤ Nth ∧ tJ ≤ D then
      A - rtR.getD (base + J) 0 * (D - tJ) / 2 ^ 30 - rtC.getD (base + J) 0
    else A
  else A

/-- The row index plus one of configuration digits `dg` and the gap class `a` of the new point
(`d = 2`, `E = 1`): the row `(0; g_1; y_2)` if `dir(y_1) = dir(y_2)`, `(1; g_1, a; y_2)`
otherwise, and `0` if `dir(y_2) = 0` (paper:3590-3599). -/
def rowOfDigits (Ng Ny ke : Nat) (dg : Array Nat) (a : Nat) : Nat :=
  let y1 := dg.getD 0 0
  let g1 := dg.getD 1 0
  let y2 := dg.getD 2 0
  let d2 := dirN Ny ke y2
  if d2 = 0 then 0 else
    if dirN Ny ke y1 = d2 then rowCode Ng Ny 0 g1 0 y2 + 1 else rowCode Ng Ny 1 g1 a y2 + 1

/-- The row indices (plus one) of configuration `c` for the gap classes `a < N_g`. -/
def rowsOfCfg (S : SInst) (c : Nat) : Array Nat :=
  let dg := (decodeList c S.I.rad).toArray
  (Array.range S.I.Ng).map fun a => rowOfDigits S.I.Ng S.I.Ny S.ke dg a

/-- The term of the class pair `ab` at the state `f`. -/
@[inline] def termS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (f ab : Nat) : Nat :=
  let A := minCand S.I cf V f ab
  let t := S.spur.getD f S.I.F
  let r := rc.getD (ab / S.I.Ny) 0
  if t < S.I.F ∧ 0 < r then
    spurTerm S.thS S.Nth S.rtR S.rtC ((r - 1) * (S.Nth + 1)) A (minCand S.I cf V t ab)
  else A

/-- `acc + Σ_{ab' ∈ [ab, ab + n)} termS f ab'`. -/
def sumABS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (f : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | ab, n + 1, acc => sumABS S cf rc V f (ab + 1) n (acc + termS S cf rc V f ab)

/-- The sum over the `P` class pairs of the terms of state `f`. -/
def stateSumS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (f : Nat) : Nat :=
  sumABS S cf rc V f 0 S.I.P 0

/-! ## The check -/

/-- The inequality `stateSumS ≤ P (V(c, f) + G)` for the frontier states `f, …, f + n - 1`. -/
def checkFS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (G c : Nat) :
    Nat → Nat → Bool
  | _, 0 => true
  | f, n + 1 =>
    decide (stateSumS S cf rc V f ≤ S.I.P * (rd32 V (c * S.I.F + f) + G)) &&
      checkFS S cf rc V G c (f + 1) n

/-- The check of all states of configuration `c`. -/
def checkCfgS (S : SInst) (V : ByteArray) (G c : Nat) : Bool :=
  checkFS S (prepCfg S.I c) (rowsOfCfg S c) V G c 0 S.I.F

/-- The check of the configurations `hi NL + L` for `hi ∈ [hi, hi + n)`. -/
def checkHiS (S : SInst) (V : ByteArray) (G L : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | hi, n + 1 => checkCfgS S V G (hi * S.I.NL + L) && checkHiS S V G L (hi + 1) n

/-- The check of the low groups `L, …, L + n - 1`. -/
def checkLS (S : SInst) (V : ByteArray) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | L, n + 1 => checkHiS S V G L 0 S.I.P && checkLS S V G (L + 1) n

/-- The check in `T` tasks, one per chunk of low groups. -/
def checkParS (S : SInst) (V : ByteArray) (G T : Nat) : Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkLS S V G (chunkLo S.I.NL T t) (chunkHi S.I.NL T t - chunkLo S.I.NL T t)
  tasks.all Task.get

/-! ## Sweeps (not part of the soundness proof: only the final table enters it) -/

/-- Write the new entries of the states `(c, f)`, `f ∈ [f, f + n)`, at `base + f` of `buf`. -/
def sweepFS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (shift base : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | f, n + 1, (buf, mn) =>
    let v := newVal (stateSumS S cf rc V f) S.I.P shift
    sweepFS S cf rc V shift base (f + 1) n (wr32 buf (base + f) v, if v < mn then v else mn)

/-- The configurations `hi NL + L` of the chunk `[L0, L1)`. -/
def sweepHiS (S : SInst) (V : ByteArray) (shift L0 L1 L : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | hi, n + 1, r =>
    let c := hi * S.I.NL + L
    sweepHiS S V shift L0 L1 L (hi + 1) n
      (sweepFS S (prepCfg S.I c) (rowsOfCfg S c) V shift ((hi * (L1 - L0) + (L - L0)) * S.I.F)
        0 S.I.F r)

/-- The low groups `L, …, L + n - 1` of the chunk `[L0, L1)`. -/
def sweepLS (S : SInst) (V : ByteArray) (shift L0 L1 : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | L, n + 1, r => sweepLS S V shift L0 L1 (L + 1) n (sweepHiS S V shift L0 L1 L 0 S.I.P r)

/-- One sweep of the chunk `[L0, L1)` into a new buffer, with the smallest new entry. -/
def sweepChunkS (S : SInst) (V : ByteArray) (shift L0 L1 : Nat) : ByteArray × Nat :=
  sweepLS S V shift L0 L1 L0 (L1 - L0) (zeroBytes (4 * ((L1 - L0) * S.I.P * S.I.F)), 2 ^ 40)

/-- One sweep in `T` tasks. -/
def sweepParS (S : SInst) (V : ByteArray) (shift T : Nat) : ByteArray × Nat :=
  let T := max T 1
  let I := S.I
  if T = 1 then sweepChunkS S V shift 0 I.NL else
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepChunkS S V shift (chunkLo I.NL T t) (chunkHi I.NL T t)
  let res := tasks.map Task.get
  let W := ((List.range T).zip res).foldl (fun W tr =>
      placeRuns I (chunkLo I.NL T tr.1) (chunkHi I.NL T tr.1) tr.2.1 0 I.P W)
    (zeroBytes (4 * (I.NC * I.F)))
  (W, res.foldl (fun mn r => if r.2 < mn then r.2 else mn) (2 ^ 40))

/-- `k` sweeps from the table `V`; each sweep subtracts the smallest entry of the previous one. -/
def iterGoS (S : SInst) (T : Nat) : Nat → ByteArray → Nat → ByteArray
  | 0, V, _ => V
  | k + 1, V, shift =>
    let r := sweepParS S V shift T
    iterGoS S T k r.1 r.2

/-- Value iteration with spurs from the zero table: `sweeps` sweeps in `T` tasks. -/
def iterateS (S : SInst) (sweeps T : Nat) : ByteArray :=
  iterGoS S T sweeps (zeroBytes (4 * (S.I.NC * S.I.F))) 0

/-! ## Setup and the check -/

/-- The tests of an instance with spurs: those of `setupOk`, `d = 2`, `E = 1`, `2 k_e ≤ N_y`,
positive `theta0` and `thetaStep`, and all flags of the class data. -/
def setupSOk (P : UInst) : Bool :=
  setupOk P && decide (P.d = 2) && decide (P.E = 1) && decide (2 * P.ke ≤ P.Ny) &&
    decide (0 < P.theta0) && decide (0 < P.thetaStep) && (spurData P).ok

/-- The loop data of an instance with spurs. -/
def setupSInst (P : UInst) : SInst :=
  let rt := rowTable (spurData P) P
  let K := P.Ntheta + 1
  { I := setupInst P, spur := P.aut.spurTo, ke := P.ke
    rtR := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).1
    rtC := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).2
    thS := thetaScaled P, Nth := P.Ntheta }

/-- **The certificate check with spurs** (Theorem 9.11 with Definition 9.15 for `d = 2`, `E = 1`):
`true` only if value iteration with spurs from the zero table with `sweeps` passes (in `tasks`
tasks) yields a table `V` that satisfies (9.3) with the bound `gNum / 10^P.scaleExp` at every
state of `P`. Its meaning is fixed by `TSPConstant.certOp_le_of_certifySpur`. -/
def certifySpur (P : UInst) (sweeps tasks gNum : Nat) : Bool :=
  if setupSOk P then
    let S := setupSInst P
    checkParS S (iterateS S sweeps tasks) gNum tasks
  else false

/-! ## Diagnostics (not used by `certifySpur`) -/

/-- The largest residual `⌈(stateSumS - P V(c, f)) / P⌉` of the states `(c, f)`,
`f ∈ [f, f + n)`. -/
def residFS (S : SInst) (cf : Cfg) (rc : Array Nat) (V : ByteArray) (c : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | f, n + 1, mx =>
    let s := stateSumS S cf rc V f
    let pv := S.I.P * rd32 V (c * S.I.F + f)
    let r := if s ≤ pv then 0 else (s - pv + S.I.P - 1) / S.I.P
    residFS S cf rc V c (f + 1) n (if r > mx then r else mx)

/-- The largest residual of the configurations `c, …, c + n - 1`. -/
def residCfgsS (S : SInst) (V : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | c, n + 1, mx =>
    residCfgsS S V (c + 1) n (residFS S (prepCfg S.I c) (rowsOfCfg S c) V c 0 S.I.F mx)

/-- The smallest `G` for which the check of `V` passes. -/
def residAllS (S : SInst) (V : ByteArray) : Nat := residCfgsS S V 0 S.I.NC 0

/-! ## The instances with spurs -/

/-- The small spur instance (BLUEPRINT.md Section 7.2, row WP-U6; FEASIBILITY.md row M5b):
window 4, the late-decision automaton with the spur of the designated vertex `d = 2`, `h` the
double nearest `√5`, `3 × 8` classes, `m = 3` and `T = 24` sub-classes, `E = 1`, `k_e = 2`, the
256 thresholds `θ_j = 1/5 + j/100`, scale `10^7`; logged `0.8488231504650444`
(`PROJECT/upper/spur/logs/values.log:31`). -/
def inst08489 : UInst where
  aut := lateAutTables4
  hNum := 629397181890197
  hExp := 48
  Ng := 3
  Ny := 8
  m := 3
  T := 24
  d := 2
  E := 1
  ke := 2
  Ntheta := 256
  theta0 := 1 / 5
  thetaStep := 1 / 100
  scaleExp := 7

/-- The instance of Theorem 9.1(b): window 5, the late-decision automaton with the spur of
`d = 2`, `h` the double nearest `√5`, `6 × 8` classes, `m = 3`, `T = 12`, `E = 1`, `k_e = 2`, the
256 thresholds `θ_j = 1/10 + j/100`, scale `10^8` (6,752,305,152 states; logged `0.8355996`,
`lean_work/design/paper_upper.md` Section 2). -/
def inst08356 : UInst where
  aut := lateAutTables5
  hNum := 629397181890197
  hExp := 48
  Ng := 6
  Ny := 8
  m := 3
  T := 12
  d := 2
  E := 1
  ke := 2
  Ntheta := 256
  theta0 := 1 / 10
  thetaStep := 1 / 100
  scaleExp := 8

end TSPCheck.Upper
