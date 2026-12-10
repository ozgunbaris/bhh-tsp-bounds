/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Union4

/-!
# Lower bounds of the areas of unions of three disks

Owned by WP-N12b: two-sided enclosures of the area of the union of three disks and of the area of
a disk outside two other disks (Lemma A.2, `lem:union`, paper:4122-4192, in the form that the free
areas of choice (B) of Proposition 8.18 (vii) and Lemma 8.17 (`lem:freeexact`) need), over every
instance of `TSPCheck.DirArith`. The code is total and imports only core Lean through WP-N8b's
module `TSPCheck.Geom.Union4`; `TSPConstant/Geom/Union3Lo.lean` proves it sound.

The route is inclusion and exclusion with exact areas:
`|B₁ ∪ B₂ ∪ B₃| = Σ π r² - Σ |B_i ∩ B_j| + |B₁ ∩ B₂ ∩ B₃|` and
`|B_k \ (B_a ∪ B_b)| = π r_k² - |B_k ∩ B_a| - |B_k ∩ B_b| + |B_k ∩ B_a ∩ B_b|`,
with WP-N3a's lens enclosures and WP-N8b's enclosure `Union4.interIv` of the triple
intersection. In the cases (N), (C), (L), (G) of Lemma A.2 the triple intersection is a convex
set bounded by arcs, and WP-N8b's exact formula (a convex polygon of certified boundary points
plus the circular segments of its arcs, `TSPConstant.WP_N8b.volume_eq_sum`) gives its area up to
rounding; this replaces the Green formula of case (G), which needs the Jordan curve theorem.

**The case test.** `interC` returns, beside the enclosure, the flag `true` when the triple
intersection is given by an exact formula: one disk or a lens after the removal of disks that
contain another disk (case (N)), or the certified general formula (`Union4.generalIv`, which
covers the cases (C), (L) and (G) and every other configuration whose certificates pass). The
flag `false` means that only WP-N8b's fallback `[0, min lens]` is available; the enclosure is
valid in both cases. The checker of `T₃` (`TSPCheck/Lower/T3B.lean`) takes choice (B) only when
the flag is `true`, as the paper's program takes it only when a case of Lemma A.2 is proved
(paper:1975).

| Function | Result |
|---|---|
| `interC ds` | enclosure of the area of the intersection of the disks `ds` and the exactness flag |
| `sdiff2C dk da db` | enclosure of `|B_k \ (B_a ∪ B_b)|` and the exactness flag |
| `lens2S`, `sdiff2S side dk da db` | the same with the lens ends that `side` asks for |
| `union3C d1 d2 d3` | enclosure of `|B₁ ∪ B₂ ∪ B₃|` and the exactness flag |
| `exactOK` | the test that the machine numbers `0` and `1` are exact |
| `union3Lo cx cy r1 r2 r3` | lower bound of `|B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)|` |
| `union3LoHi cx cy r1 r2 r3` | the same union with both ends and the exactness flag |
-/

namespace TSPCheck

namespace Union3Lo

open DirArith Union4

variable {α : Type} [DirArith α]

/-- **The triple intersection with its exactness flag**: WP-N8b's `interIv` for three disks,
with the flag `true` when the result comes from an exact formula (a disk or a lens after the
removal of disks that contain another disk, or the certified general formula). -/
def interC (ds : List (Dk α)) : Ival α × Bool :=
  match prune ds.length ds with
  | [] => (⟨zeroDn, zeroDn, false⟩, false)
  | [d] => (diskIv d, true)
  | [d, e] => (lens2 d e, true)
  | R =>
    let g := generalIv R
    if g.ok then (g, true) else (fallbackIv ds, false)

/-- The radii of three disk records are confirmed nonnegative. -/
@[inline] def radOK (d1 d2 d3 : Dk α) : Bool := isNonneg d1.r && isNonneg d2.r && isNonneg d3.r

/-- **The area of a disk outside two other disks**: an enclosure of
`|B_k \ (B_a ∪ B_b)| = π r_k² - |B_k ∩ B_a| - |B_k ∩ B_b| + |B_k ∩ B_a ∩ B_b|` and the
exactness flag of the triple intersection. -/
def sdiff2C (dk da db : Dk α) : Ival α × Bool :=
  let I := interC [dk, da, db]
  let v := (((diskIv dk).sub (lens2 dk da)).sub (lens2 dk db)).add I.1
  (Ival.mkChk v.lo v.hi (v.ok && radOK dk da db), I.2)

/-- WP-N3a's lens enclosure of `B_d ∩ B_e` with the ends that `side` asks for (`Lens.lensSide`;
`lens2S .both` is WP-N8b's `lens2`). -/
@[inline] def lens2S (side : Lens.Side) (d e : Dk α) : Ival α :=
  Lens.lensSide side (pt d.r) (pt e.r) (d2Iv d e).sqrt

/-- **`|B_k \ (B_a ∪ B_b)|` with the lens ends that `side` asks for**: `sdiff2S .hi` has a valid
lower end and computes only the upper ends of the two lenses (half the arccosines), `sdiff2S .both`
both ends of the enclosure. -/
def sdiff2S (side : Lens.Side) (dk da db : Dk α) : Ival α × Bool :=
  let I := interC [dk, da, db]
  let v := (((diskIv dk).sub (lens2S side dk da)).sub (lens2S side dk db)).add I.1
  (Ival.mkChk v.lo v.hi (v.ok && radOK dk da db), I.2)

/-- **The area of a union of three disks**: an enclosure of
`|B₁ ∪ B₂ ∪ B₃| = Σ π r² - Σ |B_i ∩ B_j| + |B₁ ∩ B₂ ∩ B₃|` and the exactness flag of the triple
intersection. -/
def union3C (d1 d2 d3 : Dk α) : Ival α × Bool :=
  let I := interC [d1, d2, d3]
  let v := ((((((diskIv d1).add (diskIv d2)).add (diskIv d3)).sub (lens2 d1 d2)).sub
    (lens2 d1 d3)).sub (lens2 d2 d3)).add I.1
  (Ival.mkChk v.lo v.hi (v.ok && radOK d1 d2 d3), I.2)

/-- The test that the machine numbers `zeroDn` and `oneDn` are exactly `0` and `1` (true for
`Float` and `Fix p`), so that the records `⟨zeroDn, zeroDn, r⟩` and `⟨oneDn, zeroDn, r⟩` have the
centres `(0, 0)` and `(1, 0)`. -/
@[inline] def exactOK (α : Type) [DirArith α] : Bool :=
  leFin (zeroUp : α) zeroDn && leFin (oneUp : α) oneDn

/-- **The union of three disks of a triangle with the vertices `(0,0)`, `(1,0)`, `(cx,cy)`**:
both ends and the exactness flag of `union3C`; the enclosure flag also contains `exactOK`. -/
def union3LoHi (cx cy r1 r2 r3 : α) : Ival α × Bool :=
  let u := union3C ⟨zeroDn, zeroDn, r1⟩ ⟨oneDn, zeroDn, r2⟩ ⟨cx, cy, r3⟩
  (Ival.mkChk u.1.lo u.1.hi (u.1.ok && exactOK α), u.2)

/-- **Lower bound of the area of `B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)`** (Lemma A.2 in
the cases that WP-N8b's certificates prove); the flag is the enclosure flag. -/
def union3Lo (cx cy r1 r2 r3 : α) : α × Bool :=
  let u := union3LoHi cx cy r1 r2 r3
  (u.1.lo, u.1.ok)

end Union3Lo

end TSPCheck
