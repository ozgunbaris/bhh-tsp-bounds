/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Exp
import TSPCheck.Arith.Interval

/-!
# Overlap tables, Poisson part: `D_cov` and `c_state` of `ovl_verified.py`

Lean version of the Poisson part of `gap2/overlap/code/ovl_verified.py` (variant A of the overlap
correction), over any `DirArith` instance. Every value is a lower bound `(v, ok)` of a nonnegative
quantity in the sense of `TSPCheck.Elem` (`v` counts only if `ok`); an operation whose sign or
finiteness is not confirmed falls back to `0` (`zLo`), which is a valid lower bound of every
nonnegative number, as the Python code returns `0` for "any doubt".

* `pTab L H`: the factor table of one mean interval `[max(L, 0), H]` for `k < 8` (`pois_tab_iv`
  with `need = 1`, lower rows only): `plo k` a lower bound of `min_{μ ∈ [L, H]} P(Po(μ) = k)`,
  `slo k` a lower bound of `P(Po(L) ≥ k)` (the box minimum, the tail increasing in the mean).
* `vLo w m₂ m₃ ta tb ts`: lower bound of `v₁₀` (`w = 0`), `v₀₁` (`1`), `v₁₁` (`2`) over the
  boxes of the three tables (`_vlo`: `0` for thresholds above `6`).
* `dCov K m₂ m₃ s₂ s₃ s₂₃ CT`: `D_cov` (Corollary O3 with `w' ≤ 6`);
  `cState`: `c_state` (Lemmas O2, O3, O6).

Departures from the Python code, each sound and of the size of one rounding: the box minimum of
`P_k` is always the smaller of the two end values (Python takes one end where `P_k` is monotone);
the point values of `P(Po(x) ≥ k)` for `x < 1` are `1 - e^{-x} Σ_{j<k} x^j/j!` rounded down (Python
sums the series of the tail there; the difference is below `1e-16` in absolute value); `e^{-x}`
is the phase-1 `expNegLo`, `expNegHi`.
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- `x` if `0 ≤ x` is certified with its flag, otherwise `0` (`dnp`). -/
@[inline] def lo0 (p : α × Bool) : α × Bool := if p.2 && nonneg p.1 then p else zLo

/-- Lower bound of a sum of two nonnegative numbers. -/
@[inline] def addL (a b : α × Bool) : α × Bool := lo0 (addLo a b)

/-- Lower bound of a product of two nonnegative numbers. -/
@[inline] def mulL (a b : α × Bool) : α × Bool := lo0 (mulLo a b)

/-- `true` only if `0 < a` is certified with its flag (`a > 0.0` in Python). -/
@[inline] def posB (p : α × Bool) : Bool := p.2 && pos p.1

/-- The smaller of two lower bounds of nonnegative numbers (both stay valid lower bounds of the
smaller number). -/
@[inline] def minL (a b : α × Bool) : α × Bool :=
  if a.2 && b.2 then (if le a.1 b.1 then a else if le b.1 a.1 then b else zLo) else zLo

/-! ## Point values and factor tables of one mean -/

/-- The series loop of `_series_tail` (lower end) for `0 ≤ x < 1`: after the terms
`q_0 = 1, …, q_i` (bounds `qlo`, `qhi` of `q_i = x^i m!/(m+i)!`, `ulo` a lower bound of their sum),
the term `q_{i+1} = q_i x/(m+i+1)` is added unless its upper bound is below `2^-60` or `i + 1 = 60`. -/
def serLo (x : α) (m : Nat) : Nat → Nat → (α × Bool) → (α × Bool) → (α × Bool) → α × Bool
  | 0, _, ulo, _, _ => ulo
  | fuel + 1, i, ulo, qlo, qhi =>
    let qlo' := lo0 (divNatLo (mulL qlo (chk x)) (m + (i + 1)))
    let qhi' := divNatHi (mulHi qhi (chk x)) (m + (i + 1))
    if (qhi'.2 && leC qhi'.1 (ofDyadicDn 1 60)) || 60 ≤ i + 1 then ulo
    else serLo x m fuel (i + 1) (addL ulo qlo') qlo' qhi'

/-- Lower bound of `∑_{i ≥ 0} x^i m!/(m+i)!` for `0 ≤ x < 1` (`_series_tail`, lower end). -/
def seriesLo (x : α) (m : Nat) : α × Bool := serLo x m 60 0 (cDn 1 0) (cDn 1 0) (cUp 1 0)

/-- One step of the point rows: from the bounds `(tlo, thi)` of `x^k/k!` and the upper bound `chi`
of `Σ_{j<k} x^j/j!` to those of `k + 1`. -/
@[inline] def tStep (x : α) (st : (α × Bool) × (α × Bool) × (α × Bool)) (k : Nat) :
    (α × Bool) × (α × Bool) × (α × Bool) :=
  (lo0 (divNatLo (mulL st.1 (chk x)) (k + 1)), divNatHi (mulHi st.2.1 (chk x)) (k + 1),
    addHi st.2.2 st.2.1)

/-- The bounds of `x^k/k!` and of `Σ_{j<k} x^j/j!` after `k` steps. -/
def tRow (x : α) : Nat → (α × Bool) × (α × Bool) × (α × Bool)
  | 0 => (cDn 1 0, cUp 1 0, zHi)
  | k + 1 => tStep x (tRow x k) k

/-- The states `k, k + 1, …, k + n - 1` of the point rows, each computed once. -/
def tRows (x : α) : Nat → (α × Bool) × (α × Bool) × (α × Bool) → Nat →
    List ((α × Bool) × (α × Bool) × (α × Bool))
  | 0, _, _ => []
  | n + 1, st, k => st :: tRows x n (tStep x st k) (k + 1)

/-- `S_{7-n}` from `S_7 = s7` and `S_k = S_{k+1} + P_k`. -/
def sDown (P : Array (α × Bool)) (s7 : α × Bool) : Nat → α × Bool
  | 0 => s7
  | n + 1 => addL (sDown P s7 n) (P.getD (6 - n) zLo)

/-- The point rows at `x ≥ 0` for `k < 8`: lower bounds of `P(Po(x) = k)` and of `P(Po(x) ≥ k)`
(`_point_rows`, lower rows). For `x ≥ 1`, `S_k = 1 - e^{-x} Σ_{j<k} x^j/j!`; for `x < 1`,
`S_7 = P_7 ∑_i x^i 7!/(7+i)!` and `S_k = S_{k+1} + P_k`. The entry `S_0` is not used
(`PTab.s` returns `1` for `k ≤ 0`). -/
def pRow (x : α) : Array (α × Bool) × Array (α × Bool) :=
  if nonpos x then
    ((Array.range 8).map fun k => if k = 0 then cDn 1 0 else zLo,
      (Array.range 8).map fun k => if k = 0 then cDn 1 0 else zLo)
  else
    let el := expNegLo (chk x)
    let eh := expNegHi (chk x)
    let rows := tRows x 8 (tRow x 0) 0
    let P : Array (α × Bool) := (rows.map fun r => mulL el r.1).toArray
    if leC (ofDyadicUp 1 0) x then
      (P, (rows.map fun r => lo0 (subLo (cDn 1 0) (mulHi eh r.2.2))).toArray)
    else
      let s7 := mulL (P.getD 7 zLo) (seriesLo x 7)
      (P, ((List.range 8).map fun k => sDown P s7 (7 - k)).toArray)

/-- The lower rows of the factor table of one mean interval (`pois_tab_iv` with `need = 1`). -/
structure PTab (α : Type) where
  /-- lower bounds of the box minimum of `P(Po(μ) = k)`, `k < 8` -/
  plo : Array (α × Bool)
  /-- lower bounds of `P(Po(L) ≥ k)`, `k < 8` -/
  slo : Array (α × Bool)

/-- The table with every entry `0` (a valid lower bound of every entry). -/
def PTab.zero : PTab α := ⟨(Array.range 8).map fun _ => zLo, (Array.range 8).map fun _ => zLo⟩

/-- The table of `[L, H]` with `0 ≤ L ≤ H`. -/
def pTabAt (L H : α) : PTab α :=
  let RL := pRow L
  let RH := pRow H
  { plo := (Array.range 8).map fun k => minL (RL.1.getD k zLo) (RH.1.getD k zLo)
    slo := RL.2 }

/-- The table of the mean interval `[max(L, 0), H]`; the zero table unless `H ≥ 0` is certified. -/
def pTab (L H : α) : PTab α :=
  let L' : α := if isNonneg L then L else zeroDn
  if isNonneg L' && isNonneg H then pTabAt L' H else PTab.zero

/-- `_plo`: the box minimum of `P_k`, `0` outside `0 ≤ k < 8`. -/
@[inline] def PTab.p (T : PTab α) (k : Int) : α × Bool :=
  if k < 0 then zLo else T.plo.getD k.toNat zLo

/-- The tail factor `S_k` (`1` for `k ≤ 0`, `0` beyond the table). -/
@[inline] def PTab.s (T : PTab α) (k : Int) : α × Bool :=
  if k ≤ 0 then cDn 1 0 else T.slo.getD k.toNat zLo

/-- Lower bound of `min_{μ ∈ [L, H]} P(Po(μ) = k)` (`pois_pmf_iv`, lower end). -/
def pmfBoxLo (L H : α) (k : Int) : α × Bool := (pTab L H).p k

/-! ## Pivotal masses (`_vpart`, lower end) -/

/-- Lower bound of `v₁₀` (`w = 0`), `v₀₁` (`w = 1`), `v₁₁` (`w = 2`) at thresholds `(m₂, m₃)` from
the tables of `a`, `b` and the shared mean `s` (`_vlo`: `0` for a threshold above `6`). -/
def vLo (w : Nat) (m2 m3 : Int) (ta tb ts : PTab α) : α × Bool :=
  if 6 < m2 || 6 < m3 then zLo
  else
    let Y : Int := if w = 0 then m2 else if w = 1 then m3 else min m2 m3
    let term (y : Nat) : α × Bool :=
      let fs := ts.p y
      let fa := if w = 1 then ta.s (m2 - y) else ta.p (m2 - 1 - y)
      let fb := if w = 0 then tb.s (m3 - y) else tb.p (m3 - 1 - y)
      mulL (mulL fs fa) fb
    (List.range Y.toNat).foldl (fun acc y => addL acc (term y)) zLo

/-! ## Corollary O3: `D_cov` -/

/-- The eleven factor tables of `build_cov`. -/
structure CovTabs (α : Type) where
  t2 : PTab α
  t3 : PTab α
  t23 : PTab α
  tA2 : PTab α
  tA23 : PTab α
  tA223 : PTab α
  ta2 : PTab α
  tb : PTab α
  tb3 : PTab α
  tU : PTab α
  tU23 : PTab α

/-- Interval of the private means of `(A, a₂, a₃, U)`. -/
structure MeanIv (α : Type) where
  Alo : α
  Ahi : α
  a2lo : α
  a2hi : α
  a3lo : α
  a3hi : α
  Ulo : α
  Uhi : α

/-- `build_cov`: the factor tables at the shared means `s₂, s₃, s₂₃` (points) and of the private
means minus the shared ones. -/
def buildCov (M : MeanIv α) (s2 s3 s23 : α) : CovTabs α :=
  let e0 := addUp s2 s3
  let e1 := addDn s2 s3
  let f0 := addUp e0 s23
  let f1 := addDn e1 s23
  { t2 := pTab s2 s2
    t3 := pTab s3 s3
    t23 := pTab s23 s23
    tA2 := pTab (subDn M.Alo s2) (subUp M.Ahi s2)
    tA23 := if isFin e0 && isFin e1 then pTab (subDn M.Alo e0) (subUp M.Ahi e1) else PTab.zero
    tA223 := if isFin e0 && isFin e1 && isFin f0 && isFin f1 then pTab (subDn M.Alo f0) (subUp M.Ahi f1)
      else PTab.zero
    ta2 := pTab (subDn M.a2lo s2) (subUp M.a2hi s2)
    tb := pTab M.a3lo M.a3hi
    tb3 := pTab (subDn M.a3lo s3) (subUp M.a3hi s3)
    tU := pTab M.Ulo M.Uhi
    tU23 := pTab (subDn M.Ulo s23) (subUp M.Uhi s23) }

/-- `_prange_lo`: lower bound of `P(l ≤ Po ≤ h)` over the box, the sum of the box minima. -/
def prangeL (T : PTab α) (l h : Int) : α × Bool :=
  let a : Int := if 0 < l then l else 0
  (List.range (h + 1 - a).toNat).foldl (fun acc (i : Nat) => addL acc (T.p (a + (i : Int)))) zLo

/-- Lower bound of `∑_{y ∈ [w, w')} V y`. -/
def vsum (V : Array (α × Bool)) (w wp : Nat) : α × Bool :=
  (List.range (wp - w)).foldl (fun acc i => addL acc (V.getD (w + i) zLo)) zLo

/-- The masses `V y`, `y < 6`, of one step. -/
@[inline] def vArr (f : Nat → α × Bool) : Array (α × Bool) := (Array.range 6).map f

/-- One single-atom step of `D_cov`: `∑_{w' ≤ 6} ∑_{w < w', w ≤ K'} p_w p_{w'} · P(range) · Σ V`
(the order of `stepLo` in `Overlap/HarrisLossBox.lean`; Python sums over `w` first), with the
factor `pre`, the shared table `TS`, the range table `TR`, the masses `V` and the remaining
threshold `K'`. A term whose factor is not certified positive is skipped (it is `≥ 0`). -/
def covStep (K' : Int) (pre : α × Bool) (TS TR : PTab α) (V : Array (α × Bool)) : α × Bool :=
  if K' < 0 then zLo
  else
    (List.range 7).foldl (fun acc (wp : Nat) =>
      (List.range wp).foldl (fun acc2 (w : Nat) =>
        if K' < (w : Int) then acc2
        else
          let pp := mulL (mulL pre (TS.p (w : Int))) (TS.p (wp : Int))
          if !posB pp then acc2
          else
            let px := prangeL TR (K' - (wp : Int) + 1) (K' - (w : Int))
            if !posB px then acc2
            else
              let vs := vsum V w wp
              if !posB vs then acc2
              else addL acc2 (mulL (mulL pp px) vs)) acc) zLo

/-- Step 1 of `D_cov` (the atom `σ₂`). -/
def dSt1 (K m2 m3 : Int) (s2 : α) (C : CovTabs α) : α × Bool :=
  if pos s2 then covStep K (cDn 1 0) C.t2 C.tA2 (vArr fun y => vLo 0 (m2 - y) m3 C.ta2 C.tb C.tU)
  else zLo

/-- Step 2 of `D_cov` (the atom `σ₃`). -/
def dSt2 (K m2 m3 : Int) (s3 : α) (C : CovTabs α) : α × Bool :=
  if pos s3 then
    (List.range (K.toNat + 1)).foldl (fun acc (jn : Nat) =>
      let j : Int := jn
      let pj := C.t2.p j
      if !posB pj then acc
      else addL acc (covStep (K - j) pj C.t3 C.tA23 (vArr fun y =>
        vLo 1 (m2 - j) (m3 - y) C.ta2 C.tb3 C.tU))) zLo
  else zLo

/-- Step 3 of `D_cov` (the atom `σ₂₃`). -/
def dSt3 (K m2 m3 : Int) (s23 : α) (C : CovTabs α) : α × Bool :=
  if pos s23 then
    (List.range (K.toNat + 1)).foldl (fun acc (j2n : Nat) =>
      (List.range (K.toNat + 1 - j2n)).foldl (fun acc2 (j3n : Nat) =>
        let j2 : Int := j2n
        let j3 : Int := j3n
        let pj := mulL (C.t2.p j2) (C.t3.p j3)
        if !posB pj then acc2
        else addL acc2 (covStep (K - j2 - j3) pj C.t23 C.tA223 (vArr fun y =>
          addL (addL (vLo 0 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23)
            (vLo 1 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23))
            (vLo 2 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23)))) acc) zLo
  else zLo

/-- **`D_cov`**: lower bound of `Φ(0) - Φ(s₂, s₃, s₂₃)` over the box of means (Corollary O3). -/
def dCov (K m2 m3 : Int) (s2 s3 s23 : α) (C : CovTabs α) : α × Bool :=
  if K < 0 then zLo
  else addL (addL (dSt1 K m2 m3 s2 C) (dSt2 K m2 m3 s3 C)) (dSt3 K m2 m3 s23 C)

/-! ## Lemma O6: `c_state` -/

/-- The four values of a pattern `i = (i₂, i₃)`: `00, 10, 01, 11` in the order of the Python
arrays. -/
structure Pat4 (α : Type) where
  v00 : α × Bool
  v10 : α × Bool
  v01 : α × Bool
  v11 : α × Bool

/-- The entry of a pattern index `0 … 3`. -/
@[inline] def Pat4.get (P : Pat4 α) : Nat → α × Bool
  | 0 => P.v00
  | 1 => P.v10
  | 2 => P.v01
  | _ => P.v11

/-- Upper bound of `x/y` for `0 ≤ x ≤ 1` and `y > 0`, capped at `1`. A numerator below `2^-900` is
first raised to `2^-900` (an upper bound), so that the quotient is not a subnormal number, where
directed division may fail. -/
@[inline] def ratHi1 (a b : α × Bool) : α × Bool :=
  let a' : α × Bool := if a.2 && leC a.1 (ofDyadicDn 1 900) then withFlag a.2 (cUp 1 900) else a
  let r := divHi a' b
  if r.2 && leC r.1 (ofDyadicDn 1 0) then r else cUp 1 0

/-- Lower bound of `min(1, x/y)` for `x ≥ 0`, `y > 0` (from an upper bound of `y`). -/
@[inline] def ratLo1 (a b : α × Bool) : α × Bool :=
  if posB b then
    let r := lo0 (divLo a b)
    if r.2 && leC (ofDyadicUp 1 0) r.1 then cDn 1 0 else r
  else zLo

/-- The bits `i₂`, `i₃` of the pattern index `i = i₂ + 2 i₃`. -/
@[inline] def patI2 (i : Nat) : Int := if i = 1 || i = 3 then 1 else 0

@[inline] def patI3 (i : Nat) : Int := if i = 2 || i = 3 then 1 else 0

/-- Upper bound `g⁺` of `g = P(1, i)/π_i`: `0` if `f⁺ ≤ 0`, `min(1, f⁺/π⁻)` if `π⁻ > 0`, else `1`. -/
@[inline] def gHiC (fui pl : α × Bool) : α × Bool :=
  if fui.2 && nonpos fui.1 then zHi else if posB pl then ratHi1 fui pl else cUp 1 0

/-- `true` only if `0 ≤ g ≤ 1` is certified with its flag. -/
@[inline] def unitB (g : α × Bool) : Bool := g.2 && nonneg g.1 && leC g.1 (ofDyadicDn 1 0)

/-- Lower bound of `(1 - g) D₀ + g D₁` at the point `g`. -/
@[inline] def mixC (g D0 D1 : α × Bool) : α × Bool :=
  addL (mulL (lo0 (subLo (cDn 1 0) g)) D0) (mulL g D1)

/-- Lower bound of the mixture at the smaller of its values at `g⁻` and `g⁺` (`0` unless both lie
in `[0, 1]`, which holds whenever they are computed). -/
@[inline] def mPat (gl gh D0 D1 : α × Bool) : α × Bool :=
  if unitB gl && unitB gh then minL (mixC gl D0 D1) (mixC gh D0 D1) else zLo

/-- The coupling part `γ_cpl` of `c_state`. -/
def cCpl (k0 m2e m3e : Int) (M : MeanIv α) (fl : Pat4 α) (ta tb tU : PTab α) : α × Bool :=
  if k0 ≤ 2 then
    let dq := pmfBoxLo M.Alo M.Ahi (2 - k0)
    if posB dq then
      let v10 := vLo 0 m2e m3e ta tb tU
      let v01 := vLo 1 m2e m3e ta tb tU
      let v11 := vLo 2 m2e m3e ta tb tU
      let s := addL (addL (mulL fl.v10 v10) (mulL fl.v01 v01))
        (mulL fl.v11 (addL (addL v10 v01) v11))
      if posB s then mulL dq s else zLo
    else zLo
  else zLo

/-- The value `m_i` of the pattern `i` (Lemma O6). -/
def cPatM (k0 m2e m3e : Int) (fl fu πlo πhi : Pat4 α) (s2 s3 s23 : α) (C : CovTabs α) (i : Nat) :
    α × Bool :=
  let D0 := dCov (2 - k0) (m2e - patI2 i) (m3e - patI3 i) s2 s3 s23 C
  let fui := fu.get i
  -- `D1` enters with the weight `g ≤ f⁺/π⁻`, so it is needed unless `f⁺ ≤ 0` is certified
  let D1 := if fui.2 && nonpos fui.1 then zLo
    else dCov (1 - k0) (m2e - patI2 i) (m3e - patI3 i) s2 s3 s23 C
  mPat (ratLo1 (fl.get i) (πhi.get i)) (gHiC fui (πlo.get i)) D0 D1

/-- One pattern step of `c_state` on `(Σ π⁻, Σ π⁻ m, min m, any)`; a pattern with `π⁺ ≤ 0` is
skipped, and a `π⁻` not certified `≥ 0` counts as `0`. -/
def cStep (k0 m2e m3e : Int) (fl fu πlo πhi : Pat4 α) (s2 s3 s23 : α) (C : CovTabs α)
    (st : (α × Bool) × (α × Bool) × (α × Bool) × Bool) (i : Nat) :
    (α × Bool) × (α × Bool) × (α × Bool) × Bool :=
  let ph := πhi.get i
  if ph.2 && nonpos ph.1 then st
  else
    let m := cPatM k0 m2e m3e fl fu πlo πhi s2 s3 s23 C i
    let pl := πlo.get i
    let pc := pl.2 && nonneg pl.1
    (if pc then addHi st.1 pl else st.1, if pc then addL st.2.1 (mulL pl m) else st.2.1,
      if st.2.2.2 then minL st.2.2.1 m else m, true)

/-- **`c_state`**: lower bound of `L6_x - E_{p₁} Φ_{a,i}(ν)` for one count state `(k₀, m₂ᵉ, m₃ᵉ)`
(Lemmas O2, O3, O6), with the means `M`, the bounds `fl ≤ P(1, i) ≤ fu`, `πlo ≤ π_i ≤ πhi`, the
shared areas `s₂, s₃, s₂₃` and their tables `C`, and the tables `ta, tb, tU` of `a₂, a₃, U`. -/
def cState (k0 m2e m3e : Int) (M : MeanIv α) (fl fu πlo πhi : Pat4 α) (s2 s3 s23 : α)
    (C : CovTabs α) (ta tb tU : PTab α) : α × Bool :=
  let r := [0, 1, 2, 3].foldl (cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23 C) (zHi, zLo, zLo, false)
  addL (addL (cCpl k0 m2e m3e M fl ta tb tU) r.2.1) (mulL (lo0 (subLo (cDn 1 0) r.1)) r.2.2.1)

end Ovl

end Gap2

end TSPCheckL2
