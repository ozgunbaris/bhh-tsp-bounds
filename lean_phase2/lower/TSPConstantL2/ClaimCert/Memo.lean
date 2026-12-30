/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Range
import TSPCheckL2.Claim.Memo
import Std.Data.HashMap.Lemmas

/-!
# The claim checker with the memo has the values of the reference loops

`pairValM_eq`: for an injective `key`, the value of a pair of squares with the memo of the
intersection areas (`TSPCheckL2/Claim/Memo.lean`) equals the value of the reference loops of
`TSPCheckL2/Claim/Core.lean`, in every mode. The memo of a pair keeps, for each index, a
`Thunk` whose value is the entry `codeVal` of every box and code with that index (`MInv`): an
index fixes the code and the radii of its disks (`keyC_codeVal`), and the centres are those of
the pair. The value of a box reads its table only through the entries (`cellQ_congr`), so the
value of each box, the fold over the boxes of a cell, the bins and the levels agree with the
reference.
-/

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.WP_N8b TSPConstant.WP_N8c

namespace TSPConstantL2

namespace ClaimCert

variable {α : Type} [DirArith α]

/-! ## The value of a box reads only the entries of its table -/

theorem termQ_congr (ops : Ops α) (R : RadV α) (dlo : Ival α) (dhi : Option (Ival α))
    {T T' : Tab α} (h : ∀ c, nT T c = nT T' c) (e : ℕ) :
    termQ ops R dlo dhi T e = termQ ops R dlo dhi T' e := by
  unfold termQ
  simp only [h]

theorem cellQ_congr (ops : Ops α) (R : RadV α) (dlo : Ival α) (dhi : Option (Ival α))
    {T T' : Tab α} (h : ∀ c, (T.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      (T'.getD c (Thunk.pure (Ival.zero, Ival.zero))).get) :
    cellQ ops R dlo dhi T = cellQ ops R dlo dhi T' := by
  have hn : ∀ c, nT T c = nT T' c := fun c => by unfold nT; rw [h]
  unfold cellQ
  simp only [termQ_congr ops R dlo dhi hn]

theorem getD_toArray_get {β : Type} (l : List (Thunk β)) (c : ℕ) (d : Thunk β) :
    (l.toArray.getD c d).get = (l.map Thunk.get).getD c d.get := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases l[c]? <;> rfl

/-! ## The indices of the memo -/

omit [DirArith α] in
theorem keyC_some {key : α → UInt64} {R : RadV α} {c : ℕ} {k : MKey}
    (h : keyC key R c = some k) :
    k.1 = c ∧ kj key R c 0 = some k.2.1 ∧ kj key R c 1 = some k.2.2.1 ∧
      kj key R c 2 = some k.2.2.2 := by
  unfold keyC at h
  split at h
  · simp at h
  · split at h
    · rename_i k0 k1 k2 e0 e1 e2
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, e0, e1, e2⟩
    · simp at h

omit [DirArith α] in
theorem kj_eq {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b) {R R' : RadV α}
    {c j : ℕ} {x : UInt64} (h : kj key R c j = some x) (h' : kj key R' c j = some x) :
    ((c / 3 ^ j) % 3 = 1 → R.pres j = R'.pres j ∧ R.rlo j = R'.rlo j) ∧
    ((c / 3 ^ j) % 3 = 2 → R.rup j = R'.rup j) := by
  unfold kj at h h'
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · simp only [h1, show ((1 : ℕ) == 0) = false from rfl, show ((1 : ℕ) == 1) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at h h'
    cases hp : R.pres j <;> cases hp' : R'.pres j <;> simp only [hp, hp', Bool.false_eq_true,
      ↓reduceIte, reduceCtorEq, Option.some.injEq] at h h'
    exact ⟨rfl, hkey _ _ (h.trans h'.symm)⟩
  · simp only [h2, show ((2 : ℕ) == 0) = false from rfl, show ((2 : ℕ) == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h'
    exact hkey _ _ (h.trans h'.symm)

/-- **An index fixes the entry**: two boxes of one pair of squares whose codes have the same index
have the same entry. -/
theorem keyC_codeVal {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b) (ops : Ops α)
    (a1x a1y a2x a2y : α) {R R' : RadV α} {c c' : ℕ} (hc : c < 27) {k : MKey}
    (h : keyC key R c = some k) (h' : keyC key R' c' = some k) :
    codeVal ops (lowD a1x a1y a2x a2y R') (upD a1x a1y a2x a2y R') R'.pres c' =
      codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R) R.pres c := by
  obtain ⟨e, h0, h1, h2⟩ := keyC_some h
  obtain ⟨e', h0', h1', h2'⟩ := keyC_some h'
  have hcc : c' = c := e'.symm.trans e
  subst hcc
  have H : ∀ j < 3, ((c' / 3 ^ j) % 3 = 1 → R'.pres j = R.pres j ∧ R'.rlo j = R.rlo j) ∧
      ((c' / 3 ^ j) % 3 = 2 → R'.rup j = R.rup j) := by
    intro j hj
    interval_cases j
    · exact kj_eq hkey h0' h0
    · exact kj_eq hkey h1' h1
    · exact kj_eq hkey h2' h2
  refine codeVal_ext hc (fun j hj hd => ?_) (fun j hj hd => ?_)
  · obtain ⟨hp, hr⟩ := (H j hj).1 hd
    exact ⟨by simp only [lowD, hr], hp⟩
  · simp only [upD, (H j hj).2 hd]

/-! ## The memo -/

/-- Every thunk of the memo has the entry of every box and code with its index. -/
def MInv (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y : α) (M : MemoT α) : Prop :=
  ∀ k t, M[k]? = some t → ∀ (c : ℕ) (R : RadV α), c < 27 → keyC key R c = some k →
    t.get = codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R) R.pres c

theorem mInv_empty (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y : α) (n : ℕ) :
    MInv ops key a1x a1y a2x a2y (Std.HashMap.emptyWithCapacity n) := by
  intro k t hk
  simp at hk

section Memo

variable {ops : Ops α} {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
  {a1x a1y a2x a2y : α}

include hkey in
theorem entryM_spec {M : MemoT α} (hM : MInv ops key a1x a1y a2x a2y M) (R : RadV α) {c : ℕ}
    (hc : c < 27) :
    (entryM ops key a1x a1y a2x a2y R c M).1.get =
        codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R) R.pres c ∧
      MInv ops key a1x a1y a2x a2y (entryM ops key a1x a1y a2x a2y R c M).2 := by
  unfold entryM
  split
  · exact ⟨rfl, hM⟩
  · rename_i k hk
    split
    · rename_i t ht
      exact ⟨hM k t ht c R hc hk, hM⟩
    · rename_i ht
      refine ⟨rfl, fun k' t' hk' c' R' hc' hkey' => ?_⟩
      rw [Std.HashMap.getElem?_insert] at hk'
      split at hk'
      · rename_i e
        simp only [Option.some.injEq] at hk'
        subst hk'
        have e' : k = k' := by simpa using e
        subst e'
        exact (keyC_codeVal hkey ops a1x a1y a2x a2y hc hk hkey').symm
      · exact hM k' t' hk' c' R' hc' hkey'

include hkey in
theorem tabGo_spec (R : RadV α) :
    ∀ (cs : List ℕ) (M : MemoT α), MInv ops key a1x a1y a2x a2y M → (∀ c ∈ cs, c < 27) →
      (tabGo ops key a1x a1y a2x a2y R cs M).1.map Thunk.get =
          cs.map (codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R) R.pres) ∧
        MInv ops key a1x a1y a2x a2y (tabGo ops key a1x a1y a2x a2y R cs M).2
  | [], M, hM, _ => ⟨rfl, hM⟩
  | c :: cs, M, hM, hcs => by
    obtain ⟨e1, hM1⟩ := entryM_spec hkey hM R (hcs c List.mem_cons_self)
    obtain ⟨e2, hM2⟩ := tabGo_spec R cs _ hM1 fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    refine ⟨?_, hM2⟩
    simp only [tabGo, List.map_cons, e1, e2]

include hkey in
theorem boxValM_eq {M : MemoT α} (hM : MInv ops key a1x a1y a2x a2y M) (R : RadV α)
    (dlo : Ival α) (dhi : Option (Ival α)) :
    (boxValM ops key a1x a1y a2x a2y R dlo dhi M).1 = boxVal ops a1x a1y a2x a2y R dlo dhi ∧
      MInv ops key a1x a1y a2x a2y (boxValM ops key a1x a1y a2x a2y R dlo dhi M).2 := by
  obtain ⟨e, hM'⟩ := tabGo_spec hkey R (List.range 27) M hM fun c hc => List.mem_range.1 hc
  refine ⟨?_, hM'⟩
  unfold boxValM boxVal
  refine cellQ_congr ops R dlo dhi fun c => ?_
  rw [getD_toArray_get, e]
  unfold freshTab
  rw [getD_toArray_get, List.map_map]
  rfl

include hkey in
theorem boxStepM_eq {n0 n1 : α} {C : CGeo α} {T0 T1 T2 : Array (Thunk (WP_N8c.SiteR α))}
    {dlo : Ival α} {dhi : Option (Ival α)} {val : Bool} {M : MemoT α}
    (hM : MInv ops key a1x a1y a2x a2y M) (s : ℕ × Option (α × Bool)) (cs : ℕ × ℕ × ℕ) :
    (boxStepM ops key a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val (s, M) cs).1 =
        boxStep ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val s cs ∧
      MInv ops key a1x a1y a2x a2y
        (boxStepM ops key a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val (s, M) cs).2 := by
  obtain ⟨s0, s1⟩ := s
  obtain ⟨e, hM'⟩ := boxValM_eq hkey hM (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi
  unfold boxStepM boxStep
  dsimp only
  rw [e]
  split_ifs <;> exact ⟨rfl, by assumption⟩

include hkey in
theorem foldM_eq {n0 n1 : α} {C : CGeo α} {T0 T1 T2 : Array (Thunk (WP_N8c.SiteR α))}
    {dlo : Ival α} {dhi : Option (Ival α)} {val : Bool} :
    ∀ (bl : List (ℕ × ℕ × ℕ)) (s : ℕ × Option (α × Bool)) (M : MemoT α),
      MInv ops key a1x a1y a2x a2y M →
      (bl.foldl (boxStepM ops key a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) (s, M)).1 =
          bl.foldl (boxStep ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) s ∧
        MInv ops key a1x a1y a2x a2y
          (bl.foldl (boxStepM ops key a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) (s, M)).2
  | [], s, M, hM => ⟨rfl, hM⟩
  | cs :: bl, s, M, hM => by
    obtain ⟨e, hM'⟩ := boxStepM_eq hkey (n0 := n0) (n1 := n1) (C := C) (T0 := T0) (T1 := T1)
      (T2 := T2) (dlo := dlo) (dhi := dhi) (val := val) hM s cs
    rw [List.foldl_cons, List.foldl_cons, ← Prod.mk.eta (p := boxStepM _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _), e]
    exact foldM_eq bl _ _ hM'

include hkey in
theorem cellM_eq {n0 n1 : α} {V : GeoV α} {C : CGeo α} {W : LevU α} {bl : List (ℕ × ℕ × ℕ)}
    {sH0 sH1 sH2 sF0 sF1 sF2 dlo : Ival α} {dhi : Option (Ival α)} {val : Bool} {M : MemoT α}
    (hM : MInv ops key a1x a1y a2x a2y M) :
    (cellM ops key a1x a1y a2x a2y n0 n1 V C W bl sH0 sH1 sH2 sF0 sF1 sF2 dlo dhi val M).1 =
        cellC ops a1x a1y a2x a2y n0 n1 V C W bl sH0 sH1 sH2 sF0 sF1 sF2 dlo dhi val ∧
      MInv ops key a1x a1y a2x a2y
        (cellM ops key a1x a1y a2x a2y n0 n1 V C W bl sH0 sH1 sH2 sF0 sF1 sF2 dlo dhi val M).2 :=
  foldM_eq hkey bl (0, none) M hM

omit hkey in
/-- The cell of the bin `b` that `binLoopM` evaluates (`cellCB` with the memo). -/
def cellMB (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (bMin : ℕ)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α)
    (bl : List (ℕ × ℕ × ℕ)) (z1 z2 : Ival α) (b : ℕ) (M : MemoT α) :
    (ℕ × Option (α × Bool)) × MemoT α :=
  let sh := (Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta)
  let z2s := z2.add sh
  let z1s := z1.add sh
  let sH := fun (rk : Ival α) => (z2s.add rk).sub Ival.one
  let sF := fun (rk : Ival α) => (z1s.add rk).sub Ival.one
  let dlo := binEdge κ c g.theta b
  let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
  cellM ops key a1x a1y a2x a2y n0 n1 V C W bl (sH K.rk0) (sH K.rk1) (sH K.rk2)
    (sF K.rk0) (sF K.rk1) (sF K.rk2) dlo dhi (!decide (b < bMin)) M

omit hkey in
theorem binLoopM_succ (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (bMin : ℕ)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α)
    (bl : List (ℕ × ℕ × ℕ)) (w z1 z2 : Ival α) (f b : ℕ) (acc : α × Bool) (M : MemoT α) :
    binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 (f + 1) b acc M =
      if (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).1.1 == 0 then
        ((acc, b == 1), (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).2)
      else binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f (b + 1)
        (accAfter w acc (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).1.2)
        (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).2 :=
  rfl

include hkey in
theorem binLoopM_eq {κ c : α} {g : Cfg} {bMin : ℕ} {n0 n1 : α} {V : GeoV α} {C : CGeo α}
    {K : PairK α} {W : LevU α} {bl : List (ℕ × ℕ × ℕ)} {w z1 z2 : Ival α} :
    ∀ (f b : ℕ) (acc : α × Bool) (M : MemoT α), MInv ops key a1x a1y a2x a2y M →
      (binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f b acc M).1 =
          binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f b acc ∧
        MInv ops key a1x a1y a2x a2y
          (binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f b acc M).2
  | 0, _, _, M, hM => ⟨rfl, hM⟩
  | f + 1, b, acc, M, hM => by
    have E : (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).1 =
          cellCB κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b ∧
        MInv ops key a1x a1y a2x a2y
          (cellMB κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b M).2 :=
      cellM_eq hkey hM
    rw [binLoopM_succ, binLoopC_succ, E.1]
    by_cases h : ((cellCB κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl z1 z2 b).1 == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact ⟨rfl, E.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact binLoopM_eq f (b + 1) _ _ E.2

include hkey in
theorem levelLoopM_eq {κ c : α} {g : Cfg} {bMin : ℕ} {n0 n1 : α} {V : GeoV α} {C : CGeo α}
    {K : PairK α} {bl : List (ℕ × ℕ × ℕ)} :
    ∀ (f l : ℕ) (acc : α × Bool) (M : MemoT α), MInv ops key a1x a1y a2x a2y M →
      levelLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K bl f l acc M =
        levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K bl f l acc
  | 0, _, _, _, _ => rfl
  | f + 1, l, acc, M, hM => by
    obtain ⟨e, hM'⟩ := binLoopM_eq hkey (κ := κ) (c := c) (g := g) (bMin := bMin) (n0 := n0)
      (n1 := n1) (V := V) (C := C) (K := K)
      (W := levU K ((Ival.ofNat l).mul (Ival.ofRat g.width))
        ((Ival.ofNat (2 * l)).mul (Ival.ofRat g.width))) (bl := bl) (w := Ival.ofRat g.width)
      (z1 := (Ival.ofNat l).mul (Ival.ofRat g.width))
      (z2 := (Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)) g.nBins 1 acc M hM
    simp only [levelLoopM, levelLoopC]
    rw [e]
    split
    · rfl
    · exact levelLoopM_eq f (l + 1) _ _ hM'

end Memo

/-- **The value of a pair of squares with the memo is the value of the reference loops**, for an
injective `key` and in every mode. -/
theorem pairValM_eq {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b) (κ c : α) (g : Cfg)
    (ops : Ops α) (mode bMin : ℕ) (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) :
    pairValM κ c g ops key mode bMin ixa iya ixb iyb =
      pairValC κ c g ops mode bMin ixa iya ixb iyb := by
  unfold pairValM pairValC
  dsimp only
  split
  · exact levelLoopM_eq hkey _ _ _ _ (mInv_empty ops key _ _ _ _ _)
  · rfl

theorem rangeValM_eq {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b) (κ c : α)
    (g : Cfg) (ops : Ops α) (mode bMin k₀ k₁ : ℕ) :
    rangeValM κ c g ops key mode bMin k₀ k₁ = rangeValC κ c g ops mode bMin k₀ k₁ := by
  have e : pairValM κ c g ops key mode bMin = pairValC κ c g ops mode bMin :=
    funext fun ixa => funext fun iya => funext fun ixb => funext fun iyb =>
      pairValM_eq hkey κ c g ops mode bMin ixa iya ixb iyb
  show rangeValP κ (pairValM κ c g ops key mode bMin) g k₀ k₁ =
    rangeValP κ (pairValC κ c g ops mode bMin) g k₀ k₁
  rw [e]

end ClaimCert

end TSPConstantL2
