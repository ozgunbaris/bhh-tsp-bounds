/-
Lookahead package (task B1, 16 December 2026), checker module 1 of 5: the instance of the check of a
revelation schedule of the S1 family and its cost tables. Core Lean only; imports the phase-1 checker
`TSPCheck.Upper.Spur` and lean2's layout, all unchanged.

The S1 family (schedule S1 of `explore3/P1_lookahead/engine_v2/rs_engine.py`): window `w`, gaps in
their `Ng` classes at every age, heights in their `Ny` classes at the ages `0, …, w - 1`, the height
of the next point in `nLY` equal cells (each the union of `Ny / nLY` consecutive classes) one arrival
before it arrives, and the height of the leaving point (age `w`) in `r` fine cells per class (each the
union of `m_k / r` of the `m_k` height sub-intervals of the cost bound of span `k`). The cost tables
use one sub-class pair `(m_k, T_k)` per span `k` (the finer cost bound of engine_v2,
`--subspan 24,24,12,8,6 --tailspan 48,48,24,16,16`).

* `YInst`: the phase-1 instance `base` (automaton, h, classes, spur parameters, scale) and `nLY`,
  `r`, `subs`; `spanP k` is `base` with the pair of span `k`.
* `classTables`: for `1 ≤ k < w` the phase-1 rows `costRow (classData (spanP k))` (edges between
  two height classes; soundness: phase-1 `kappaBar_le_costRow` with `spanP k`).
* `fineRow`, `fineTables`: for `1 ≤ k ≤ w` the rows of the edges from a height class to a fine cell
  of the leaving height. Both ends are cut into height sub-intervals of the same width
  `h / (Ny m_k)`: the class `b` into `m_k`, the fine cell `b''` into `m_k / r`. The height part of
  the Jensen sum then depends only on the signed difference `r b - b''`, stored at the index
  `e = r b - b'' + r Ny`, and on the index difference of the two sub-intervals, which phase-1
  `hUpOf` bounds. Entry `e` is `⌈Σ_tuples wN · Σ_{u < m} Σ_{v < m/r} rr[|e (m/r) + u - (Ny m + v)|]
  / (∏ wD · m · (m/r))⌉`, with `rr` the phase-1 `rrOf` of the tuple (upper bounds of the square
  roots at the scale `S`).
-/
import TSPCheck.Upper.Spur

namespace TSPCheck3.Upper

open TSPCheck.Upper

/-- **The instance of the check of an S1-family schedule.** `base` carries the automaton, `h`, the
classes, the main sub-class pair (unused by the tables), the spur parameters and the scale;
`nLY` lookahead cells of the next height, `r` fine cells per class of the leaving height, and the
sub-class pairs `subs = [(m_1, T_1), …, (m_w, T_w)]` of the spans. -/
structure YInst where
  base : UInst
  nLY : Nat
  r : Nat
  subs : List (Nat × Nat)
  deriving Repr

/-- `(m_k, T_k)` of span `k`, `1 ≤ k ≤ w` (the main pair of `base` outside the list). -/
def YInst.subAt (Y : YInst) (k : Nat) : Nat × Nat := Y.subs.getD (k - 1) (Y.base.m, Y.base.T)

/-- The phase-1 instance of span `k`: `base` with `(m, T) := (m_k, T_k)`. -/
def YInst.spanP (Y : YInst) (k : Nat) : UInst :=
  { Y.base with m := (Y.subAt k).1, T := (Y.subAt k).2 }

/-! ## The fine table -/

/-- `acc + Σ_{v < n} rr[|x - (y0 + v)|]`. -/
def innerVF (rr : Array Nat) (x y0 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => innerVF rr x y0 n (acc + rr.getD (absDiff x (y0 + n)) 0)

/-- `acc + Σ_{u < n} Σ_{v < mr} rr[|e mr + u - (y0 + v)|]`. -/
def innerUF (rr : Array Nat) (mr e y0 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => innerUF rr mr e y0 n (innerVF rr (e * mr + n) y0 mr acc)

/-- `Σ_{u < m} Σ_{v < mr} rr[|e mr + u - (y0 + v)|]`. -/
def innerSumF (rr : Array Nat) (m mr y0 e : Nat) : Nat := innerUF rr mr e y0 m 0

/-- `acc[e] := acc[e] + wt · innerSumF rr m mr y0 e` for `e < n`. -/
def leafAddF (rr : Array Nat) (m mr y0 wt : Nat) : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | n + 1, acc => leafAddF rr m mr y0 wt n (acc.set! n (acc.getD n 0 + wt * innerSumF rr m mr y0 n))

/-- The weighted sum over the sub-class tuples of the gap classes `gs` (as phase-1 `kSum`), with the
leaf `leafAddF` over the `NE` entries of a fine row. -/
def kSumF (cd : ClassData) (Ny m mr y0 NE : Nat) :
    List Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | [], mu, var, wt, acc => leafAddF (rrOf cd.hU (Ny * m) (mu * mu + var)) m mr y0 wt NE acc
  | g :: gs, mu, var, wt, acc =>
    Nat.fold (cd.nS.getD g 0) (fun i _ acc =>
      kSumF cd Ny m mr y0 NE gs (mu + (cd.mu.getD g #[]).getD i 0)
        (var + (cd.var.getD g #[]).getD i 0) (wt * (cd.wN.getD g #[]).getD i 0) acc) acc

/-- The fine row of span `k` and gap digits `g` (`digitsOf Ng k g`): `2 r Ny` entries, entry `e`
an upper bound of `S` times the Jensen sum of an edge from a height class `b` to a fine cell `b''`
of the leaving height with `r b - b'' = e - r Ny`. -/
def fineRow (cd : ClassData) (Ng Ny m r k g : Nat) : Array Nat :=
  let mr := m / r
  let NE := 2 * r * Ny
  let ds := digitsOf Ng k g
  let acc := kSumF cd Ny m mr (r * Ny * mr) NE ds 0 0 1 (Array.replicate NE 0)
  let D := (ds.map fun a => cd.wD.getD a 0).foldl (· * ·) 1 * (m * mr)
  acc.map fun x => ceilDivN x D

/-! ## The tables of an instance -/

/-- Class tables: entry `[k][g]` is the phase-1 row `costRow` of span `k` with the sub-class pair
of span `k`, for `1 ≤ k < w`; empty otherwise. -/
def classTables (Y : YInst) : Array (Array (Array Nat)) :=
  let w := Y.base.aut.w
  (Array.range (w + 1)).map fun k =>
    if 1 ≤ k ∧ k < w then
      let P := Y.spanP k
      (Array.range (P.Ng ^ k)).map fun g => costRow (classData P) P.Ng P.Ny P.m k g
    else #[]

/-- Fine tables: entry `[k][g]` is `fineRow` of span `k` with the sub-class pair of span `k`, for
`1 ≤ k ≤ w`; empty for `k = 0`. -/
def fineTables (Y : YInst) : Array (Array (Array Nat)) :=
  let w := Y.base.aut.w
  (Array.range (w + 1)).map fun k =>
    if 1 ≤ k then
      let P := Y.spanP k
      (Array.range (P.Ng ^ k)).map fun g => fineRow (classData P) P.Ng P.Ny P.m Y.r k g
    else #[]

/-! ## The loop data -/

/-- `setupInst` of phase 1 with an empty cost table: the class table of phase 1 (one sub-class pair
for all spans) is not used by the check of this package, and building it would cost the whole
span-5 table of `base`. -/
def setupInstY (P : UInst) : Inst :=
  let A := P.aut
  let w := A.w
  let Pp := P.Ng * P.Ny
  let NL := P.Ny * Pp ^ (w - 2)
  let nch := A.chPtr.foldl max 0
  let pairs := (Array.range nch).map fun q => pairsOf A q
  { w, F := A.nF, Ng := P.Ng, Ny := P.Ny, P := Pp, NL, NC := NL * Pp, nch
    chPtr := A.chPtr, chNext := A.chNext
    rowB := pairs.map fun ps => newJOf ps * Pp
    winC := pairs.map fun ps => (ps.filter (fun p => 1 ≤ p.1)).map fun p => p.1 * (w + 1) + p.2
    tbl := #[]
    rad := radList P.Ng P.Ny w }

/-- The loop data of an instance: the phase-1 spur loop data `S` (automaton arrays, spur rows and
thresholds; its cost table empty), the counts `nLY`, `r`, `Nh = Ny / nLY` (classes per lookahead
cell), `K = r Ng Ny` (outcomes per state), and the class and fine tables. -/
structure YData where
  S : SInst
  nLY : Nat
  r : Nat
  Nh : Nat
  K : Nat
  tblC : Array (Array (Array Nat))
  tblF : Array (Array (Array Nat))

/-- The loop data of `Y`. -/
def setupY (Y : YInst) : YData :=
  let P := Y.base
  let rt := rowTable (spurData P) P
  let K := P.Ntheta + 1
  { S := { I := setupInstY P, spur := P.aut.spurTo, ke := P.ke
           rtR := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).1
           rtC := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).2
           thS := thetaScaled P, Nth := P.Ntheta }
    nLY := Y.nLY, r := Y.r, Nh := P.Ny / Y.nLY, K := Y.r * P.Ng * P.Ny
    tblC := classTables Y, tblF := fineTables Y }

/-- The tests of an instance that the soundness proof needs: those of phase-1 `setupSOk` for
`base` (window at least 2, classes and sub-classes present, enclosures valid, at most one edge of
the new point per choice, `d = 2`, `E = 1`, `2 k_e ≤ N_y`, positive thresholds, spur data valid),
window at least 3, one or two lookahead cells dividing `Ny`, `r ≥ 1`, and for every span
`1 ≤ k ≤ w` a positive `m_k` divisible by `r` and valid class data of `spanP k`. -/
def setupYOk (Y : YInst) : Bool :=
  setupSOk Y.base && decide (3 ≤ Y.base.aut.w) && (Y.nLY == 1 || Y.nLY == 2) &&
    decide (Y.base.Ny % Y.nLY = 0) && decide (1 ≤ Y.r) &&
    (List.range' 1 Y.base.aut.w).all fun k =>
      decide (0 < (Y.subAt k).1) && decide ((Y.subAt k).1 % Y.r = 0) && (classData (Y.spanP k)).ok

end TSPCheck3.Upper
