/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T2
import TSPCheck.Lower.T2Ring.Fast

/-!
# The check of `T₂` with the ring term (code)

Helper module of WP-N12a for `TSPCheck/Lower/T2Ring.lean`: the check of Proposition 8.12
(`prop:cells2`, paper:1510-1555) with item (vii), the ring term `Λ̲^ring_j I₇(Ū_j, r̄)` of
Proposition 8.9 bounded by Lemma 8.11 (`lem:ringin`, paper:1486-1505), over every instance of
`TSPCheck.DirArith`. WP-N6's check `TSPCheck.T2.range` takes this term as `0`.

The numbers (i) to (vi) are WP-N6's (`T2.kNum`, `T2.rbarOf`, `T2.stepAt`, `T2.unionK`); the free
areas of Lemma 8.10 and the ring bounds of Lemma 6.6 are those of WP-N6's `T2.freeK` and `T2.ringK`,
computed with the faster arccosine and half-angles of `TSPCheck/Lower/T2Ring/Fast.lean` (`freeKD`,
`ringKD`; soundness in `TSPConstant/Cert/T2RingSound/Fast.lean`). New are:

* `omegaLoAt`: a lower bound `ω̲_v` of the interior angle at `v = 0, 2` over a cell (the angle at
  the centre minus the margins of `TriCell.geoAt`, as the paper's program does);
* `ringInLo`, `ringInK`: the bound of Lemma 8.11 at `v_e` with `ψ''` a lower bound of
  `ψ(s_{j-1}; λ_ek, μ̲_k)`, `ψ'` an upper bound of `ψ(s_j; λ_ef, b_j)` (shared with the ring
  bound `Δ̲_j`), `ω̲_e` in the first and `ω̄_e` in the second correction (Proposition 8.12 (vii));
* `stripLoop`: a strip whose `Δ̲_j` or `Λ̲^ring_j` is confirmed positive gets the union bound
  `Ū_j`; the terms `Λ̲^ring_j I₇(Ū_j, r̄)` and `Λ̲_j (I₇(Ū_j, r̄) - I₇(Ū_j + Δ̲_j, r̄))` are added
  when confirmed positive, in this order, as the paper's routine `psi2_cell_u2`
  (`cert/verified_ext_u2.py`) does.

The rest (`kPsi`, `cellPsi`, `cellTerm`, `levelVal`, `rangeVal`, `range`) repeats WP-N6's sums with
this value of an open vertex. The code is total and imports only core Lean.
-/

namespace TSPCheck

namespace T2Ring

open DirArith

variable {α : Type} [DirArith α]

/-! ## The ring term of Lemma 8.11 -/

/-- The upper bound of `max 0 x` from an upper bound `t` of `x`. -/
@[inline] def posPartHi (t : α × Bool) : α × Bool :=
  if Elem.nonpos t.1 then Elem.withFlag t.2 Elem.zHi
  else if Elem.nonneg t.1 then t else (t.1, false)

/-- **The bound of Lemma 8.11** (`lem:ringin`): a lower bound of
`½ (s'² - s²) (2a - (a + b - ω̲)₊ - (a + b + ω̄ - 2π)₊)` for the values `a`, `b`, `ω̲`, `ω̄` of
`pa`, `pb`, `wl`, `wh`; the flag also certifies that the bound is positive. -/
def ringInLo (s s' : α) (pa pb wl wh : α × Bool) : α × Bool :=
  let ab := Elem.addHi (Elem.chk pa.1) (Elem.chk pb.1)
  let t1 := posPartHi (Elem.subHi ab (Elem.chk wl.1))
  let t2 := posPartHi (Elem.subHi (Elem.addHi ab (Elem.chk wh.1))
    (Elem.addLo Elem.piLo Elem.piLo))
  let ang := Elem.subLo (Elem.subLo (Elem.addLo (Elem.chk pa.1) (Elem.chk pa.1)) t1) t2
  let r := Elem.mulLo (Elem.mulLo (Elem.cDn 1 1)
    (Elem.subLo (Elem.mulLo (Elem.chk s') (Elem.chk s')) (Elem.mulHi (Elem.chk s) (Elem.chk s))))
    ang
  (r.1, pa.2 && pb.2 && wl.2 && wh.2 && ang.2 && Elem.pos ang.1 && r.2 && Elem.pos r.1)

/-- A lower bound of the angle between two vectors from enclosures of their coordinates: the
arccosine of an upper bound of `⟨a, b⟩ / (|a| |b|)`. -/
def angleLo (a1 a2 b1 b2 : Ival α) : α × Bool :=
  let c := ((a1.mul b1).add (a2.mul b2)).div
    ((a1.sqr.add a2.sqr).sqrt.mul (b1.sqr.add b2.sqr).sqrt)
  WP_N12a.acosLoT (c.hi, c.ok)

/-- **The lower bound `ω̲_v` of the angle at the vertex `v = 0` or `v = 2`** of the triangle
`(0, 0), (1, 0), z` for `|z - ẑ| ≤ δ` (Proposition 8.12, the angle `ω̲_e` of (vii)): the angle at
`ẑ` minus the margins of `TriCell.geoAt`, and at least `0`. For `v = 1` it is `0`. -/
def omegaLoAt (cd : TriCell.Cell α) (v : Fin 3) : α × Bool :=
  let o : Ival α := Ival.zero
  let e : Ival α := Ival.one
  let px := Ival.point cd.zx
  let py := Ival.point cd.zy
  let m0 := TriCell.marginHi cd.delta (TriCell.distIv cd.zx cd.zy o o)
  if v.val = 0 then
    Elem.maxLo (Elem.subLo (angleLo e o px py) m0) Elem.zLo
  else if v.val = 2 then
    let m1 := TriCell.marginHi cd.delta (TriCell.distIv cd.zx cd.zy e o)
    Elem.maxLo (Elem.subLo (Elem.subLo (angleLo px.neg py.neg (e.sub px) py.neg) m0) m1)
      Elem.zLo
  else Elem.zLo

/-- **The ring term `Λ̲^ring_j` of a strip** (Proposition 8.12 (vii)): the bound of Lemma 8.11 at
`v_e` for the radii `s < sp`, with `ψ''` a lower bound of `ψ(sp; λ, μ̲_k)` over the enclosure of
`λ_ek`, `ψ' = pf` an upper bound of `ψ(s; λ, b)` over the enclosure of `λ_ef`, and the angle
bounds `wl = ω̲_e`, `ω̄_e`; `0` unless `μ̲_k ≥ 0` is confirmed. -/
@[inline] def ringInK (geo : TriCell.Geo α) (k : Fin 3) (s sp mlo : α) (pf wl : α × Bool) :
    α × Bool :=
  if Elem.nonneg mlo then
    ringInLo s sp (psiLoD sp mlo (T2.sideEK geo k)) pf wl (T.omegaAt geo (T2.nearI k))
  else (Elem.zLo.1, false)

/-! ## The strips and the value of an open vertex -/

/-- The term `Λ̲^ring I₇(Ū, r̄)` of a strip from `il`, a lower bound of `I₇(Ū, r̄)`. -/
@[inline] def ringTerm (il lr : α × Bool) : α × Bool := Elem.mulLo lr il

/-- The term `Λ̲ (I₇(Ū, r̄) - I₇(Ū + Δ̲, r̄))` of a strip from `il`, a lower bound of
`I₇(Ū, r̄)`. -/
@[inline] def diffTerm (rb U L dA : α) (il : α × Bool) : α × Bool :=
  Elem.mulLo (Elem.chk L) (Elem.subLo il
    (Gamma.ipHi 7 (Elem.addLo (Elem.chk U) (Elem.chk dA)) (Elem.chk rb)))

/-- `acc + c` rounded down when `c` is confirmed positive, else `acc`. -/
@[inline] def addIfPos (acc c : α × Bool) : α × Bool :=
  if c.2 && Elem.pos c.1 then Elem.addLo acc c else acc

/-- **The strips of the open vertex `k`** (Proposition 8.12 (iii)-(vii)) from the upper end
`sp`, at most `n` of them, while `sp > Ā_e`. A strip whose ring bound `Δ̲` or ring term
`Λ̲^ring` is confirmed positive gets the union bound `Ū`; then the term `Λ̲^ring I₇(Ū, r̄)` and
the term `Λ̲ (I₇(Ū, r̄) - I₇(Ū + Δ̲, r̄))` are added to `acc` (rounded down) when they are
confirmed positive, in this order, as the paper's program does. -/
def stripLoop (cd : TriCell.Cell α) (k : Fin 3) (N : T2.KNum α) (rb d : α) (nR : Nat)
    (wl : α × Bool) : Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp N.Ae then acc
    else
      let r := T2.stepAt d N sp
      if r.ok then
        let pf := psiFD cd.geo k r.s r.b
        let dA := ringKD cd.geo k r.s sp N.muk pf
        let lr := ringInK cd.geo k r.s sp N.mlo pf wl
        let dOk := dA.2 && Elem.pos dA.1
        let lOk := lr.2 && Elem.pos lr.1
        if dOk || lOk then
          let U := T2.unionK cd k r.s r.b N.muk
          if U.2 then
            let il := Gamma.ipLo 7 (Elem.chk U.1) (Elem.chk rb)
            let acc1 := if lOk then addIfPos acc (ringTerm il lr) else acc
            let acc2 := if dOk then
                let L := freeKD cd.geo k sp r.b N.mlo nR
                if L.2 && Elem.pos L.1 then addIfPos acc1 (diffTerm rb U.1 L.1 dA.1 il)
                else acc1
              else acc1
            stripLoop cd k N rb d nR wl n r.s acc2
          else stripLoop cd k N rb d nR wl n r.s acc
        else stripLoop cd k N rb d nR wl n r.s acc
      else acc

/-- The quadrant term `Λ̲₀ I₇(Ū₀, r̄)`, `0` when `Λ̲₀` is not confirmed positive; `T2.quadTerm`
with the tables. -/
@[inline] def quadTerm (cd : TriCell.Cell α) (k : Fin 3) (N : T2.KNum α) (rb : α) (U0 : α)
    (nR : Nat) : α × Bool :=
  let L := freeKD cd.geo k N.s0 N.Af N.mlo nR
  if L.2 && Elem.pos L.1 then
    Elem.mulLo L (Gamma.ipLo 7 (Elem.chk U0) (Elem.chk rb))
  else Elem.zLo

/-- **The value `Ψ_{Z,l,k}` with the ring term** of the open vertex `k` of a cell
(Proposition 8.12 with Proposition 8.9 and Lemma 8.11), rounded down; the flag is `false` when a
number is not confirmed. -/
def kPsi (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α) (k : Fin 3) :
    α × Bool :=
  let N := T2.kNum κ zhi cd.geo k
  let rb := T2.rbarOf κ c zlo
  let U0 := T2.unionK cd k N.s0 N.Af N.muk
  if cd.ok && zlo.2 && zhi.2 && N.ok && rb.2 && U0.2 then
    stripLoop cd k N rb.1 d nR (omegaLoAt cd (T2.nearI k)) T2.stripFuel N.s0
      (quadTerm cd k N rb.1 U0.1 nR)
  else (Elem.zLo.1, false)

/-- `Ψ_{Z,l,k}` when it is confirmed nonnegative, else `0`. -/
@[inline] def kPsiNN (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : α × Bool :=
  let v := kPsi κ c d nR zlo zhi cd k
  if v.2 && Elem.nonneg v.1 then v else Elem.zLo

/-- The cell value `∑_k Ψ_{Z,l,k}`, rounded down. -/
def cellPsi (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  Elem.addLo (Elem.addLo (kPsiNN κ c d nR zlo zhi cd 0) (kPsiNN κ c d nR zlo zhi cd 1))
    (kPsiNN κ c d nR zlo zhi cd 2)

/-- The term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_{Z,l,k}` of the square `(i, j)` at the level `lev`,
rounded down; `0` for squares outside `D`. -/
@[inline] def cellTerm (κ c d : α) (g : T2Grid) (lev : T2.Level α) (i j : Nat) : α × Bool :=
  if lev.ok && TriCell.sqInD i j g.hExp then
    Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * g.hExp)) lev.w)
      (cellPsi κ c d g.nRho lev.zlo lev.zhi (TriCell.cell i j g.hExp))
  else Elem.zLo

/-- The sum of the cell terms of the level `l` over its squares, rounded down. -/
def levelVal (κ c d : α) (g : T2Grid) (l : Nat) : α × Bool :=
  let lev : T2.Level α := T2.levelAt g l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTerm κ c d g lev i j) 0 (2 ^ (g.hExp - 1))) 0
      (2 ^ g.hExp)
  else Elem.zLo

/-- The part `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of the sum of Proposition 8.12 with the ring
term over the levels `l₀ ≤ l < l₁`, rounded down, with its flag. -/
def rangeVal (κ c : α) (g : T2Grid) (l₀ l₁ : Nat) : α × Bool :=
  let d := (Ival.ofRat g.d : Ival α).hi
  let s := sumDn (fun l => levelVal κ c d g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

/-- **The check of Proposition 8.12 with the ring term** on the level cells `l₀ ≤ l < l₁`. -/
def range (κ c : α) (g : T2Grid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c g l₀ l₁
  v.2 && Elem.leC b v.1

end T2Ring

end TSPCheck
