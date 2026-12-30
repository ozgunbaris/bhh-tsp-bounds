/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Exp
import TSPCheck.Arith.Interval

/-!
# G12: Poisson factor tables and the enclosures of `J`, the masses and their derivatives

Lean version of `pois_tab_iv`, `J_tabs`, `vab_tabs`, `J_grad_tabs`, `J_hess_tabs`,
`vab_grad_tabs` and `vab_hess_tabs` of `gap2/verified_proto/vp_poisson.py` (task A1) for thresholds
`m₂, m₃ ≤ 3`, over any `DirArith` instance; soundness in
`TSPConstantL2/Gap2Cert/PoisTabSound.lean`.

* `mTab L H`: for the mean interval `[max(L, 0), H]` the box ranges of `P_k = pw`, `D_k = dpw`,
  `D2_k = d2pw`, `S_k = ptail` (`k ≤ 3`) and the point values of `P_k`, `S_k` at both ends. Box
  rules as in `pois_tab_iv`: `S_k` by monotonicity, `P_k` by unimodality with mode `k` (upper bound
  `P(Poisson(k) = k)` when `k` is inside the interval), `D_k = P_{k-1}(k - x)/k`,
  `D2_k = P_{k-2}((x - k)² - k)/(k(k - 1))`.
* `ivGs`, `ivT10`, `ivT01`, `ivT11`: the sums `Gs`, `T10`, `T01`, `T11` of
  `TSPConstantL2/Gap2Cert/PoisJReal.lean` with interval products (`_tri_sum`).
* `jVal`: `J` from the point values at the lower and the upper corner (`J_tabs`);
  `ivJF A B U iU ia ib m₂ m₃`: the enclosure of the partial derivative `JF iU ia ib` of `J`
  (orders `iU, ia, ib` in `U, a, b`) by the sums of `J_grad_tabs` and `J_hess_tabs`;
  `ivvT`: the masses `v₁₀, v₀₁, v₁₁` and their derivatives (`_vpart`).

Departure from `vp_poisson.py`: `S_k` at a point is `1 - e^{-x} Σ_{j<k} x^j/j!` also for `x < 1`
(Python sums the series there; both are enclosures, they differ by rounding of order `1e-16`);
otherwise the same rules, with `J`, its gradient, `v₁₁ = ∂²J/∂a∂b` and the masses intersected with `[0, 1]`
as in `_clip01`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- An interval with the validity flag off (it encloses every number). -/
@[inline] def badIv : Ival α := ⟨zeroDn, zeroUp, false⟩

/-- `[0, 1]`. -/
@[inline] def unitIv : Ival α := Ival.mkChk zeroDn oneUp true

/-- Four intervals with indices `0` to `3`. -/
structure Row4 (α : Type) where
  r0 : Ival α
  r1 : Ival α
  r2 : Ival α
  r3 : Ival α

/-- The entry `j` of a row; `badIv` for `j > 3`. -/
@[inline] def Row4.get (R : Row4 α) : Nat → Ival α
  | 0 => R.r0
  | 1 => R.r1
  | 2 => R.r2
  | 3 => R.r3
  | _ + 4 => badIv

/-- The row of `f 0, …, f 3`. -/
@[inline] def Row4.ofFn (f : Nat → Ival α) : Row4 α := ⟨f 0, f 1, f 2, f 3⟩

/-- A row of invalid intervals. -/
@[inline] def Row4.bad : Row4 α := ⟨badIv, badIv, badIv, badIv⟩

/-- The factor table of one mean: rows `P_k`, `D_k`, `D2_k`, `S_k`. -/
structure FTab (α : Type) where
  P : Row4 α
  D : Row4 α
  D2 : Row4 α
  S : Row4 α

/-- `e^{-x}` from an enclosure `X` of `x ≥ 0`. -/
def expNegIv (X : Ival α) : Ival α :=
  let l := expNegLo (X.hi, X.ok)
  let h := expNegHi (X.lo, X.ok)
  Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- `k!` (the core library has no factorial). -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- `x^k/k!`. -/
def tPowIv (X : Ival α) (k : Nat) : Ival α := (X.npow k).div (Ival.ofNat (natFact k))

/-- `P(Poisson(x) = k) = e^{-x} x^k/k!` from `E ∋ e^{-x}`, `X ∋ x`, intersected with `[0, 1]`. -/
def pwIv (E X : Ival α) (k : Nat) : Ival α := (E.mul (tPowIv X k)).meet unitIv

/-- `P(Poisson(x) ≥ m) = 1 - e^{-x} Σ_{j<m} x^j/j!`, intersected with `[0, 1]`. -/
def ptailIv (E X : Ival α) (m : Nat) : Ival α :=
  if m = 0 then Ival.one else (Ival.one.sub (E.mul (Ival.sum (tPowIv X) 0 m))).meet unitIv

/-- The point table at an enclosure `X` of one mean: rows `P` and `S` (`D`, `D2` invalid). -/
def ptTab (X : Ival α) : FTab α :=
  let E := expNegIv X
  ⟨Row4.ofFn (pwIv E X), Row4.bad, Row4.bad, Row4.ofFn (ptailIv E X)⟩

/-- The box range of `P_k` over `[L, H]` from the point rows `PL`, `PH` at the ends. -/
def pBox (L H : α) (PL PH : Row4 α) (k : Nat) : Ival α :=
  let a := PL.get k
  let b := PH.get k
  if leFin H (ofIntDn k) then Ival.mkChk a.lo b.hi (a.ok && b.ok)
  else if leFin (ofIntUp k) L then Ival.mkChk b.lo a.hi (a.ok && b.ok)
  else
    let K : Ival α := Ival.ofNat k
    let M := pwIv (expNegIv K) K k
    let l := minChk a.lo b.lo
    Ival.mkChk l.1 M.hi (a.ok && b.ok && M.ok && l.2)

/-- The box range of `D_k = dpw k` from the box ranges `Pb` of `P`. -/
def dBox (X : Ival α) (Pb : Nat → Ival α) : Nat → Ival α
  | 0 => (Pb 0).neg
  | k + 1 => (Pb k).mul (((Ival.ofNat (k + 1)).sub X).div (Ival.ofNat (k + 1)))

/-- The box range of `D2_k = d2pw k` from the box ranges `Pb` of `P`. -/
def d2Box (X : Ival α) (Pb : Nat → Ival α) : Nat → Ival α
  | 0 => Pb 0
  | 1 => (Pb 0).mul (X.sub (Ival.ofNat 2))
  | k + 2 => (Pb k).mul ((((X.sub (Ival.ofNat (k + 2))).sqr).sub (Ival.ofNat (k + 2))).div
      (Ival.ofNat ((k + 2) * (k + 1))))

/-- The tables of one mean interval: box ranges, point values at both ends, a flag. -/
structure MTab (α : Type) where
  box : FTab α
  lo : FTab α
  hi : FTab α
  ok : Bool

/-- A table with every entry invalid. -/
def MTab.bad : MTab α :=
  let T : FTab α := ⟨Row4.bad, Row4.bad, Row4.bad, Row4.bad⟩
  ⟨T, T, T, false⟩

/-- **`pois_tab_iv`** for the mean interval `[max(L, 0), H]` (a mean is an area, so `≥ 0`). -/
def mTab (L H : α) : MTab α :=
  let L' := if isNonneg L then L else zeroDn
  if isNonneg L' && leFin L' H then
    let X := Ival.mkChk L' H true
    let tl := ptTab (Ival.point L')
    let th := ptTab (Ival.point H)
    let Pb := Row4.ofFn (pBox L' H tl.P th.P)
    let Sb := Row4.ofFn fun m =>
      Ival.mkChk (tl.S.get m).lo (th.S.get m).hi ((tl.S.get m).ok && (th.S.get m).ok)
    ⟨⟨Pb, Row4.ofFn (dBox X Pb.get), Row4.ofFn (d2Box X Pb.get), Sb⟩, tl, th, true⟩
  else MTab.bad

/-! ## Factors and sums -/

/-- The point factor of order `i` (`P`, `D`, `D2`) and index `j`. -/
@[inline] def facP (T : FTab α) : Nat → Nat → Ival α
  | 0, j => T.P.get j
  | 1, j => T.D.get j
  | _ + 2, j => T.D2.get j

/-- The tail factor of order `i` (`S`, `dS = P_{j-1}`, `d²S = D_{j-1}`) and index `j`. -/
@[inline] def facT (T : FTab α) : Nat → Nat → Ival α
  | 0, j => T.S.get j
  | _ + 1, 0 => Ival.zero
  | 1, j + 1 => T.P.get j
  | _ + 2, j + 1 => T.D.get j

/-- `Gs iU ia ib N m₂ m₃` (tables of `a`, `b`, `U`). -/
def ivGs (Ta Tb TU : FTab α) (iU ia ib N m2 m3 : Nat) : Ival α :=
  (Ival.sum (fun k => ((facP TU iU k).mul (facT Ta ia (m2 - k))).mul (facT Tb ib (m3 - k))) 0
    N).add (if ia = 0 ∧ ib = 0 then facT TU iU N else Ival.zero)

/-- `T10 iU ia ib m₂ m₃`. -/
def ivT10 (Ta Tb TU : FTab α) (iU ia ib m2 m3 : Nat) : Ival α :=
  Ival.sum (fun k => ((facP TU iU k).mul (facP Ta ia (m2 - 1 - k))).mul (facT Tb ib (m3 - k))) 0
    m2

/-- `T01 iU ia ib m₂ m₃`. -/
def ivT01 (Ta Tb TU : FTab α) (iU ia ib m2 m3 : Nat) : Ival α :=
  Ival.sum (fun k => ((facP TU iU k).mul (facT Ta ia (m2 - k))).mul (facP Tb ib (m3 - 1 - k))) 0
    m3

/-- `T11 iU ia ib m₂ m₃`. -/
def ivT11 (Ta Tb TU : FTab α) (iU ia ib m2 m3 : Nat) : Ival α :=
  Ival.sum (fun k => ((facP TU iU k).mul (facP Ta ia (m2 - 1 - k))).mul
    (facP Tb ib (m3 - 1 - k))) 0 (min m2 m3)

/-- `T10 + T01 + T11`. -/
def ivT3 (Ta Tb TU : FTab α) (iU ia ib m2 m3 : Nat) : Ival α :=
  ((ivT10 Ta Tb TU iU ia ib m2 m3).add (ivT01 Ta Tb TU iU ia ib m2 m3)).add
    (ivT11 Ta Tb TU iU ia ib m2 m3)

/-- **`J_tabs`**: `J(m₂, m₃)` over the box from its values at the two corners. -/
def jVal (A B U : MTab α) (m2 m3 : Nat) : Ival α :=
  let l := ivGs A.lo B.lo U.lo 0 0 0 (max m2 m3) m2 m3
  let h := ivGs A.hi B.hi U.hi 0 0 0 (max m2 m3) m2 m3
  Ival.mkChk l.lo h.hi (A.ok && B.ok && U.ok && l.ok && h.ok)

/-- `I ∩ [0, 1]` for the value and the first derivatives of `J` and the masses (`_clip01`). -/
@[inline] def clipU (I : Ival α) : Ival α := I.meet unitIv

/-- **The partial derivative `JF iU ia ib` of `J`** (orders `iU`, `ia`, `ib` in `U`, `a`, `b`)
over the box: the corner rule for the value, the sums of `J_grad_tabs` and `J_hess_tabs` for the
derivatives of order one and two (the value, the gradient and `∂²J/∂a∂b = v₁₁` intersected with
`[0, 1]` as there), the plain sum `Gs` otherwise. -/
def ivJF (A B U : MTab α) : Nat → Nat → Nat → Nat → Nat → Ival α
  | 0, 0, 0, m2, m3 => clipU (jVal A B U m2 m3)
  | 0, 1, 0, m2, m3 => clipU (ivT10 A.box B.box U.box 0 0 0 m2 m3)
  | 0, 0, 1, m2, m3 => clipU (ivT01 A.box B.box U.box 0 0 0 m2 m3)
  | 1, 0, 0, m2, m3 => clipU (ivT3 A.box B.box U.box 0 0 0 m2 m3)
  | 0, 2, 0, m2, m3 => ivT10 A.box B.box U.box 0 1 0 m2 m3
  | 0, 0, 2, m2, m3 => ivT01 A.box B.box U.box 0 0 1 m2 m3
  | 0, 1, 1, m2, m3 => clipU (ivT11 A.box B.box U.box 0 0 0 m2 m3)
  | 1, 1, 0, m2, m3 => ivT10 A.box B.box U.box 1 0 0 m2 m3
  | 1, 0, 1, m2, m3 => ivT01 A.box B.box U.box 1 0 0 m2 m3
  | 2, 0, 0, m2, m3 => ivT3 A.box B.box U.box 1 0 0 m2 m3
  | iU, ia, ib, m2, m3 => ivGs A.box B.box U.box iU ia ib (max m2 m3) m2 m3

/-- `clipU` for the masses themselves (`iU = ia = ib = 0`), the identity for their derivatives. -/
@[inline] def clipV (iU ia ib : Nat) (I : Ival α) : Ival α :=
  if iU = 0 ∧ ia = 0 ∧ ib = 0 then clipU I else I

/-- **`vab_tabs`, `vab_grad_tabs`, `vab_hess_tabs`**: the Möbius coefficient `ab` of the
derivative `JF iU ia ib` at thresholds `m₂, m₃` (`ab = 00`: `ivJF`). -/
def ivvT (A B U : MTab α) (iU ia ib : Nat) : Bool → Bool → Nat → Nat → Ival α
  | false, false, m2, m3 => ivJF A B U iU ia ib m2 m3
  | true, false, m2, m3 => clipV iU ia ib (ivT10 A.box B.box U.box iU ia ib m2 m3)
  | false, true, m2, m3 => clipV iU ia ib (ivT01 A.box B.box U.box iU ia ib m2 m3)
  | true, true, m2, m3 => clipV iU ia ib (ivT11 A.box B.box U.box iU ia ib m2 m3)

end Gap2

end TSPCheckL2
