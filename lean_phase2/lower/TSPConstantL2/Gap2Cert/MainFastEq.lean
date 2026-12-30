/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainFast

/-!
# `cellBoundsF = cellBounds`

For every `DirArith` instance and every input, the fast checker `MainCell.Fast.cellBoundsF` of
`TSPCheckL2/Gap2/MainFast.lean` returns the same rows and type as `MainCell.cellBounds`
(**`cellBoundsF_eq`**), so `MainCell.cellBounds_valid` holds for `cellBoundsF` unchanged
(`cellBoundsF_valid` in `MainFastValid.lean`).

Method: each fast function and its original are both instances (by `rfl`) of one common form with
the differing parts as parameters (`…G` definitions below); the parameters are then shown equal.
-/

namespace TSPConstantL2

namespace Gap2

namespace MainFastEq

open TSPCheck TSPCheck.DirArith TSPCheckL2.Gap2 TSPCheckL2.Gap2.MainCell
open TSPCheckL2.Gap2.MainCell.Fast

variable {α : Type} [DirArith α]

/-! ## Value rows of the jet operations -/

theorem jMul_v (o : Nat) (a b : Jet α) : (jMul o a b).v = a.v.mul b.v := by
  unfold jMul; split
  · rfl
  · split <;> rfl

theorem jRecip_v (o : Nat) (a : Jet α) : (jRecip o a).v = Ival.one.div a.v := by
  unfold jRecip; split
  · rfl
  · split <;> rfl

theorem jSub_v (a b : Jet α) : (jSub a b).v = a.v.sub b.v := rfl
theorem jAdd_v (a b : Jet α) : (jAdd a b).v = a.v.add b.v := rfl
theorem jScale_v (c : Ival α) (a : Jet α) : (jScale c a).v = c.mul a.v := rfl
theorem jSqrt1_v (a : Jet α) : (jSqrt1 a).v = a.v.sqrt := rfl
theorem jUnit_v : (jUnit : Jet α).v = Ival.one := rfl
theorem jZero_v : (jZero : Jet α).v = Ival.zero := rfl

omit [DirArith α] in
theorem ite_fst_v (c : Bool) (p q : Jet α × Jet α) :
    ((if c = true then p else q).1).v = if c = true then p.1.v else q.1.v := by
  split <;> rfl

omit [DirArith α] in
theorem ite_snd_v (c : Bool) (p q : Jet α × Jet α) :
    ((if c = true then p else q).2).v = if c = true then p.2.v else q.2.v := by
  split <;> rfl

omit [DirArith α] in
omit [DirArith α] in
theorem ite_fst' {β γ : Type} (c : Bool) (p q : β × γ) :
    (if c = true then p else q).1 = if c = true then p.1 else q.1 := by
  split <;> rfl

omit [DirArith α] in
theorem ite_snd' {β γ : Type} (c : Bool) (p q : β × γ) :
    (if c = true then p else q).2 = if c = true then p.2 else q.2 := by
  split <;> rfl

omit [DirArith α] in
theorem ite_v (c : Bool) (a b : Jet α) : (if c = true then a else b).v = if c = true then a.v else b.v := by
  split <;> rfl

omit [DirArith α] in
theorem getD_v (l : List (Jet α)) (n : Nat) (d : Jet α) :
    (l.getD n d).v = (l.map Jet.v).getD n d.v := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-! ## Three-disc areas -/

theorem g0Of_gcData (B : Tri.V9 (Ival α)) : g0Of (gcData B) = Tri.gradCert0 B := by
  unfold g0Of gcData Tri.gradCert0
  cases Tri.arrCert B with
  | none => rfl
  | some D => dsimp only; cases Tri.gradCertQ (Tri.rotQ D.q B) D <;> rfl

theorem valCertOf_gcData (B : Tri.V9 (Ival α)) : valCertOf B (gcData B) = Tri.valCert B := by
  unfold valCertOf gcData Tri.valCert
  cases Tri.arrCert B with
  | none => rfl
  | some D => dsimp only; cases Tri.gradCertQ (Tri.rotQ D.q B) D <;> rfl

theorem hessOf_gcData (B : Tri.V9 (Ival α)) : hessOf B (gcData B) = Tri.hessCert B := by
  unfold hessOf gcData Tri.hessCert
  cases Tri.arrCert B with
  | none => rfl
  | some D => dsimp only; cases Tri.gradCertQ (Tri.rotQ D.q B) D <;> rfl


theorem areaGradF_eq (B : Tri.V9 (Ival α)) : areaGradF (Tri.gradCert B) B = Tri.triAreaGrad B :=
  rfl

omit [DirArith α] in
theorem map_ite_none {β γ : Type} (c : Bool) (x : Option β) (f : β → γ) :
    Option.map f (if c = true then none else x) = if c = true then none else Option.map f x := by
  cases c <;> rfl

omit [DirArith α] in
theorem map_ite_some {β γ : Type} (c : Bool) (x : β) (f : β → γ) :
    Option.map f (if c = true then some x else none) = if c = true then some (f x) else none := by
  cases c <;> rfl

/-- The pair data of the turned box of a certificate. -/
def pdOf (B : Tri.V9 (Ival α)) (D : Tri.ArrData α) : Tri.ArrData α × PData α :=
  (D, Tri.allPairB (Tri.rotQ D.q B), Tri.allPairG (Tri.rotQ D.q B) (Tri.allPairB (Tri.rotQ D.q B)))

/-! ### The tables of `arrCertQP` (speed round 5) -/

omit [DirArith α] in
theorem sel6_eq {β : Type} (f : Fin 6 → β) : sel6 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
  funext c
  match c with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl

omit [DirArith α] in
theorem selT6_eq {β : Type} (f : Fin 6 → β) :
    selT6 (Thunk.mk fun _ => f 0) (Thunk.mk fun _ => f 1) (Thunk.mk fun _ => f 2)
      (Thunk.mk fun _ => f 3) (Thunk.mk fun _ => f 4) (Thunk.mk fun _ => f 5) = f := by
  funext c
  match c with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl

omit [DirArith α] in
theorem sel3_eq {β : Type} (f : Fin 3 → β) : sel3 (f 0) (f 1) (f 2) = f := by
  funext c
  match c with | 0 => rfl | 1 => rfl | 2 => rfl

theorem crossX_tab (B : Tri.V9 (Ival α)) (PG : Tri.Pairs (Tri.PairG α)) :
    sel6 (Tri.crossX B PG 0) (Tri.crossX B PG 1) (Tri.crossX B PG 2) (Tri.crossX B PG 3)
      (Tri.crossX B PG 4) (Tri.crossX B PG 5) = Tri.crossX B PG :=
  sel6_eq _

theorem dirT_tab (B : Tri.V9 (Ival α)) (PG : Tri.Pairs (Tri.PairG α)) (zx zy : α) :
    selT6 (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 0)
      (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 1)
      (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 2)
      (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 3)
      (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 4)
      (Thunk.mk fun _ => dirTX (Tri.crossX B PG) zx zy 5) = Tri.dirT B PG zx zy :=
  selT6_eq (Tri.dirT B PG zx zy)

theorem idxOfT_fun (B : Tri.V9 (Ival α)) (PG : Tri.Pairs (Tri.PairG α)) (zx zy : α)
    (brk : List (Fin 6)) : idxOfT B zx zy brk (Tri.dirT B PG zx zy) = Tri.idxOf B PG zx zy brk := by
  funext k
  unfold idxOfT Tri.idxOf
  have e : testDirT (Tri.dirT B PG zx zy) brk k = Tri.testDir B PG zx zy brk k := rfl
  rw [e]
  rcases Tri.testDir B PG zx zy brk k with _ | ⟨C, S⟩
  · rfl
  · exact congrArg Tri.minIdx (sel3_eq fun i => Tri.radIv B zx zy i C S)

theorem arrCertQP_eq (B0 : Tri.V9 (Ival α)) (q : Nat) :
    arrCertQP B0 q = (Tri.arrCertQ B0 q).map (pdOf B0) := by
  unfold arrCertQP Tri.arrCertQ
  simp only [crossX_tab, dirT_tab, idxOfT_fun, map_ite_none, map_ite_some]
  rfl

theorem arrCertP_eq (B : Tri.V9 (Ival α)) : arrCertP B = (Tri.arrCert B).map (pdOf B) := by
  unfold arrCertP Tri.arrCert
  simp only [arrCertQP_eq]
  cases Tri.arrCertQ B 0 with
  | some D => rfl
  | none =>
    cases Tri.arrCertQ B 1 with
    | some D => rfl
    | none =>
      cases Tri.arrCertQ B 2 with
      | some D => rfl
      | none => rfl

omit [DirArith α] in
theorem isum_congr (f g : Nat → Int) (n : Nat) (h : ∀ m, m < n → f m = g m) :
    Tri.isum f n = Tri.isum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Tri.isum]
    rw [ih (fun m hm => h m (by omega)), h n (by omega)]

omit [DirArith α] in
theorem all_congr' {β : Type} (l : List β) (f g : β → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

/-- The shift table of `gradCertQP` at index `m < N` is `vsPair … m`. -/
theorem tab_get (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α))
    (PG : Tri.Pairs (Tri.PairG α)) (D : Tri.ArrData α) (m : Nat) (hm : m < D.brk.length) :
    ((List.range D.brk.length).toArray.map (vsPair B PB PG D)).getD m (none, none) =
      vsPair B PB PG D m := by
  simp [Array.getD, hm]

/-- `vsPair` for two different discs: the two shifts of `Tri.vShift`. -/
theorem vsPair_ne (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α))
    (PG : Tri.Pairs (Tri.PairG α)) (D : Tri.ArrData α) (m : Nat)
    (hab : ¬ D.idx.getD m 0 = D.idx.getD (m + 1) 0) :
    vsPair B PB PG D m = (Tri.vShift B PB PG D m (D.idx.getD m 0),
      Tri.vShift B PB PG D m (D.idx.getD (m + 1) 0)) := by
  unfold vsPair
  rw [if_neg hab]
  rfl

theorem vOkT_eq (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α))
    (PG : Tri.Pairs (Tri.PairG α)) (D : Tri.ArrData α) (m : Nat) (hm : m < D.brk.length) :
    vOkT D (fun m => ((List.range D.brk.length).toArray.map (vsPair B PB PG D)).getD m
      (none, none)) m = Tri.vOk B PB PG D m := by
  unfold vOkT Tri.vOk
  simp only []
  rw [tab_get B PB PG D m hm]
  by_cases hab : D.idx.getD m 0 = D.idx.getD (m + 1) 0
  · have h' : (D.idx.getD m 0 == D.idx.getD (m + 1) 0) = true := by rw [hab]; exact beq_self_eq_true _
    rw [h', Bool.true_or, Bool.true_or]
  · rw [vsPair_ne B PB PG D m hab]

theorem all_vOkT (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α))
    (PG : Tri.Pairs (Tri.PairG α)) (D : Tri.ArrData α) :
    (List.range D.brk.length).all (vOkT D (fun m =>
      ((List.range D.brk.length).toArray.map (vsPair B PB PG D)).getD m (none, none))) =
      (List.range D.brk.length).all (Tri.vOk B PB PG D) :=
  all_congr' _ _ _ fun m hm => vOkT_eq B PB PG D m (List.mem_range.mp hm)

theorem cntMT_eq (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α))
    (PG : Tri.Pairs (Tri.PairG α)) (D : Tri.ArrData α) (i : Fin 3) :
    cntMT D (fun m => ((List.range D.brk.length).toArray.map (vsPair B PB PG D)).getD m
      (none, none)) D.brk.length i = Tri.cntM B PB PG D i := by
  unfold cntMT Tri.cntM
  apply isum_congr
  intro m hm
  simp only []
  rw [tab_get B PB PG D m hm]
  by_cases hc : Tri.coefI D m i = 0
  · rw [if_pos hc, hc, Int.zero_mul]
  · rw [if_neg hc]
    by_cases hab : D.idx.getD m 0 = D.idx.getD (m + 1) 0
    · exact absurd (by unfold Tri.coefI; rw [if_pos hab]) hc
    · rw [vsPair_ne B PB PG D m hab]
      by_cases hi : i = D.idx.getD m 0
      · rw [if_pos hi, hi]
      · rw [if_neg hi]
        have hi2 : i = D.idx.getD (m + 1) 0 := by
          by_cases hi2 : i = D.idx.getD (m + 1) 0
          · exact hi2
          · exact absurd (by unfold Tri.coefI; rw [if_neg hab, if_neg hi, if_neg hi2]) hc
        rw [← hi2]

theorem gradCertQP_eq (B : Tri.V9 (Ival α)) (D : Tri.ArrData α) :
    gradCertQP B D (Tri.allPairB B, Tri.allPairG B (Tri.allPairB B)) = Tri.gradCertQ B D := by
  unfold gradCertQP Tri.gradCertQ
  simp only [all_vOkT, cntMT_eq]

theorem hessCertQP_eq (B : Tri.V9 (Ival α)) (D : Tri.ArrData α) (G : Tri.V9 (Ival α)) :
    hessCertQP B D G (Tri.allPairB B, Tri.allPairG B (Tri.allPairB B)) = Tri.hessCertQ B D G := rfl

theorem valCertP_eq (B : Tri.V9 (Ival α)) : valCertP B = Tri.valCert B := by
  unfold valCertP Tri.valCert
  rw [arrCertP_eq]
  cases Tri.arrCert B with
  | none => rfl
  | some D =>
    simp only [Option.map_some, pdOf]
    rw [gradCertQP_eq]

theorem valMVF_eq (B : Tri.V9 (Ival α)) : valMVF B (Tri.gradCert0 B) = Tri.valMV B := by
  unfold valMVF
  rw [valCertP_eq]
  rfl

theorem gcDataP_eq (B : Tri.V9 (Ival α)) : dOf (gcDataP B) = gcData B := by
  unfold dOf gcDataP gcData
  rw [arrCertP_eq]
  cases Tri.arrCert B with
  | none => rfl
  | some D =>
    simp only [Option.map_some, pdOf]
    rw [gradCertQP_eq]
    cases Tri.gradCertQ (Tri.rotQ D.q B) D <;> rfl

theorem hessOfP_eq (B : Tri.V9 (Ival α)) : hessOfP B (gcDataP B) = Tri.hessCert B := by
  rw [← hessOf_gcData]
  unfold hessOfP hessOf gcDataP gcData
  rw [arrCertP_eq]
  cases Tri.arrCert B with
  | none => rfl
  | some D =>
    simp only [Option.map_some, pdOf]
    rw [gradCertQP_eq]
    cases Tri.gradCertQ (Tri.rotQ D.q B) D with
    | none => rfl
    | some G =>
      simp only []
      rw [hessCertQP_eq]

theorem certLeafF_eq (S : Tri.V9 (Ival α)) : certLeafF S = Tri.certLeaf S := by
  have h1 : Tri.gradCert0 S = g0Of (dOf (gcDataP S)) := by rw [gcDataP_eq, g0Of_gcData]
  have h2 : Tri.hessCertSym0 S = (hessOfP S (gcDataP S)).map symOf := by rw [hessOfP_eq]; rfl
  unfold certLeafF Tri.certLeaf
  rw [h1, h2]
  cases gcDataP S with
  | none => rfl
  | some r =>
    show (match hessOfP S (some r) with
      | none => none
      | some H => some (Tri.unrotQ r.1.q r.2.1, symOf H)) = _
    cases hessOfP S (some r) <;> rfl

theorem certSplitF_eq (d : Nat) (B : Tri.V9 (Ival α)) : certSplitF d B = Tri.certSplit d B := by
  induction d generalizing B with
  | zero => rfl
  | succ d ih =>
    have hl : (certLeafF : Tri.V9 (Ival α) → _) = Tri.certLeaf := funext certLeafF_eq
    have hs : (certSplitF d : Tri.V9 (Ival α) → _) = Tri.certSplit d := funext ih
    simp only [certSplitF, Tri.certSplit]
    rw [hl, hs]
    rfl

theorem splitOfF_eq (B : Tri.V9 (Ival α)) : splitOfF B = splitOf B := by
  unfold splitOfF splitOf
  rw [certSplitF_eq]

/-- `spOf`, `gcOf`, `hcOf`: the shared parts of `triJetF`. -/
def spOf (B : Tri.V9 (Ival α)) (g0 : Option (Tri.V9 (Ival α))) :
    Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α))) :=
  match g0 with
  | some _ => none
  | none => splitOfF B

def gcOf (g0 : Option (Tri.V9 (Ival α))) (sp : Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α)))) :
    Option (Tri.V9 (Ival α)) :=
  match g0 with
  | some G => some G
  | none => sp.map (·.1)

def hcOf (gC g0 : Option (Tri.V9 (Ival α))) (H : Option (Tri.V9 (Tri.V9 (Ival α))))
    (sp : Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α)))) : Option (Tri.V9 (Tri.V9 (Ival α))) :=
  match gC with
  | some _ => match g0 with
    | some _ => H.map symOf
    | none => sp.map (·.2)
  | none => none

def tiOf (gC : Option (Tri.V9 (Ival α))) (B : Tri.V9 (Ival α)) : Ival α × Nat :=
  let r := areaGradF gC B
  (r.1, r.2.2)

theorem gcOf_eq (B : Tri.V9 (Ival α)) :
    gcOf (Tri.gradCert0 B) (spOf B (Tri.gradCert0 B)) = Tri.gradCert B := by
  unfold gcOf spOf
  rw [splitOfF_eq]
  unfold Tri.gradCert splitOf
  cases Tri.gradCert0 B with
  | some G => rfl
  | none =>
    by_cases h : (Tri.core B).code == Tri.codeArcs
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]

theorem hcOf_eq (B : Tri.V9 (Ival α)) :
    hcOf (Tri.gradCert B) (Tri.gradCert0 B) (Tri.hessCert B) (spOf B (Tri.gradCert0 B)) =
      (match Tri.gradCert B with
        | some _ => Tri.hessCertSym B
        | none => none) := by
  cases hg : Tri.gradCert B with
  | none => rfl
  | some G =>
    show (match Tri.gradCert0 B with
      | some _ => (Tri.hessCert B).map symOf
      | none => (spOf B (Tri.gradCert0 B)).map (·.2)) = Tri.hessCertSym B
    unfold spOf
    rw [splitOfF_eq]
    unfold Tri.hessCertSym Tri.hessCertSym0 splitOf
    cases Tri.gradCert0 B with
    | some _ => rfl
    | none =>
      by_cases h : (Tri.core B).code == Tri.codeArcs
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_none]

theorem tiOf_eq (B : Tri.V9 (Ival α)) : tiOf (Tri.gradCert B) B = Tri.triIv B := rfl

theorem triVGF_eq (B : Tri.V9 (Ival α)) :
    triVGF B (gcData B) (Tri.gradCert0 B) (Tri.gradCert B) = triVG B := by
  unfold triVGF triVG
  rw [valMVF_eq, valCertOf_gcData, areaGradF_eq]
  rfl

/-- The common form of `triJet` and `triJetF`. -/
def triJetG (order : Nat) (X : Fin 9 → Jet α) (gc : Option (Tri.V9 (Ival α))) (vm : Option (Ival α))
    (ti : Ival α × Nat) (vg : Ival α × Tri.V9 (Ival α) × Nat)
    (hc : Option (Tri.V9 (Tri.V9 (Ival α)))) : Jet α × Nat × Bool :=
  let B := v9Of X
  if order < 1 then
    let vc : Ival α × Nat := match gc with
      | some _ => match vm with
        | some A => (A, 4)
        | none => ti
      | none => ti
    (jCompose order 9 X (raise0 vc.1) (fun _ => badIv) (fun _ _ => badIv), vc.2, true)
  else
  let r := vg
  let v := raise0 r.1
  let g : Fin 9 → Ival α := fun m => r.2.1.get m
  if order < 2 then (jCompose order 9 X v g (fun _ _ => badIv), r.2.2, true) else
  match hc with
  | some Hc => (jCompose order 9 X v g (fun m n => (Hc.get m).get n), r.2.2, true)
  | none =>
    let h := Tri.triHess B
    if h.2.2.2 then
      let H : Fin 9 → Fin 9 → Ival α := fun m n => (h.2.1.get m).get n
      (jCompose order 9 X v g H, r.2.2, true)
    else (jCompose 1 9 X v g (fun _ _ => badIv), r.2.2, false)

theorem triJet_G (order : Nat) (X : Fin 9 → Jet α) :
    triJet order X = triJetG order X (Tri.gradCert (v9Of X)) (Tri.valMV (v9Of X))
      (Tri.triIv (v9Of X)) (triVG (v9Of X))
      (match Tri.gradCert (v9Of X) with
        | some _ => Tri.hessCertSym (v9Of X)
        | none => none) := by
  unfold triJet triJetG
  rfl

theorem triJetF_G (order : Nat) (X : Fin 9 → Jet α) :
    triJetF order X = triJetG order X
      (gcOf (g0Of (dOf (gcDataP (v9Of X)))) (spOf (v9Of X) (g0Of (dOf (gcDataP (v9Of X))))))
      (valMVF (v9Of X) (g0Of (dOf (gcDataP (v9Of X)))))
      (tiOf (gcOf (g0Of (dOf (gcDataP (v9Of X)))) (spOf (v9Of X) (g0Of (dOf (gcDataP (v9Of X))))))
        (v9Of X))
      (triVGF (v9Of X) (dOf (gcDataP (v9Of X))) (g0Of (dOf (gcDataP (v9Of X))))
        (gcOf (g0Of (dOf (gcDataP (v9Of X)))) (spOf (v9Of X) (g0Of (dOf (gcDataP (v9Of X)))))))
      (hcOf (gcOf (g0Of (dOf (gcDataP (v9Of X)))) (spOf (v9Of X) (g0Of (dOf (gcDataP (v9Of X))))))
        (g0Of (dOf (gcDataP (v9Of X)))) (hessOfP (v9Of X) (gcDataP (v9Of X)))
        (spOf (v9Of X) (g0Of (dOf (gcDataP (v9Of X)))))) := by
  unfold triJetF triJetG gcOf spOf hcOf tiOf
  rfl

/-- **`triJetF = triJet`**. -/
theorem triJetF_eq (order : Nat) (X : Fin 9 → Jet α) : triJetF order X = triJet order X := by
  rw [triJetF_G, triJet_G, hessOfP_eq, gcDataP_eq, g0Of_gcData, gcOf_eq, valMVF_eq, tiOf_eq, triVGF_eq,
    hcOf_eq]

theorem triJetF_fun : (triJetF : Nat → (Fin 9 → Jet α) → Jet α × Nat × Bool) = triJet :=
  funext fun o => funext fun X => triJetF_eq o X

theorem lensGradZ_eq (dl0 dh0 al ah bl bh : α) :
    lensGradZ dl0 dh0 al ah bl bh (Thunk.mk fun _ => LensJ.hessFromAngles
      (LensJ.lensAngles (LensJ.clampLo dl0) (LensJ.clampHi dh0) al ah bl bh)) =
      LensJ.lensGradIv dl0 dh0 al ah bl bh :=
  rfl

theorem lensHessZ_eq (dl0 dh0 al ah bl bh : α) :
    lensHessZ dl0 dh0 al ah bl bh
      (Thunk.mk fun _ => LensJ.lensAngles (LensJ.clampLo dl0) (LensJ.clampHi dh0) al ah bl bh)
      (Thunk.mk fun _ => LensJ.hessFromAngles
        (LensJ.lensAngles (LensJ.clampLo dl0) (LensJ.clampHi dh0) al ah bl bh)) =
      LensJ.lensHessIv dl0 dh0 al ah bl bh :=
  rfl

theorem lensJetF_eq (order : Nat) (d a b : Jet α) : lensJetF order d a b = lensJet order d a b := by
  unfold lensJetF lensJet
  rfl

theorem lensJetF_fun : (lensJetF : Nat → Jet α → Jet α → Jet α → Jet α × Bool) = lensJet :=
  funext fun o => funext fun d => funext fun a => funext fun b => lensJetF_eq o d a b

theorem geomFromBaseF_eq (order : Nat) (C : Option (GeoC α)) (hw : T3 α) (b0 : Base α) :
    geomFromBaseF order C hw b0 = geomFromBase order C hw b0 := by
  unfold geomFromBaseF geomFromBase
  rw [triJetF_fun, lensJetF_fun]
  rfl

theorem geomFromBaseF_fun :
    (geomFromBaseF : Nat → Option (GeoC α) → T3 α → Base α → Geo α) = geomFromBase :=
  funext fun o => funext fun C => funext fun hw => funext fun b => geomFromBaseF_eq o C hw b

/-! ## Base jets, centre values, box jets -/

theorem baseJetsT_eq (L : LevelC α) (B : Box α) : baseJetsT L B (sc2 B.phlo B.phhi) = baseJets L B :=
  rfl

theorem rhoValC_eq (L : LevelC α) (B : Box α) : rhoValC L B = (baseJets L B).rho.v := by
  unfold rhoValC baseJets
  simp only [jMul_v, jScale_v]
  rfl

theorem rhoBoundsF_eq (L : LevelC α) (rho : Jet α) (R : Box α) :
    rhoBoundsF L rho R = rhoBounds L rho R := by
  unfold rhoBoundsF rhoBounds
  rw [rhoValC_eq]

theorem pointEvalG_eq (L : LevelC α) (P : Box α) (T : SC2 α) (hT : T = sc2 P.phlo P.phhi)
    (ks : List (Nat × Nat)) : pointEvalG (pointGeoF L P T) ks = pointEval L P ks := by
  subst hT
  unfold pointEvalG pointGeoF pointEval geomJets
  rw [geomFromBaseF_fun]
  rfl

theorem centreIntegrandsG_eq (L : LevelC α) (B : Box α) (D : TrigD α)
    (hD : D = trigOf B.phlo B.phhi) (ks : List (Nat × Nat)) :
    centreIntegrandsG (pointGeoF L (centreBox B) D.Tc) ks = centreIntegrands L B ks := by
  subst hD
  unfold centreIntegrandsG centreIntegrands
  rw [pointEvalG_eq L (centreBox B) (trigOf B.phlo B.phhi).Tc rfl]

theorem boxJetsF_eq (L : LevelC α) (B : Box α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (Nat × Nat)) : boxJetsF B order C S ks (baseJets L B) = boxJets L B order C S ks := by
  unfold boxJetsF boxJets geomJets
  rw [geomFromBaseF_fun]

/-! ## Singular functions -/

/-- The value rows and flags of `singJets`. -/
def vals (S : (Fin 19 → Jet α) × Bool × Bool) : (Fin 19 → Ival α) × Bool × Bool :=
  (fun f => (S.1 f).v, S.2.1, S.2.2)

/-- The value rows of the base jets read by `singJets`. -/
def vOf (X : Base α) : BaseV α := ⟨X.r3.v, X.s.v, X.r2.v, X.w2.v, X.w3.v, X.co.v, X.si.v, X.d23.v⟩

theorem singJetsV_eq (X : Base α) : singJetsV (vOf X) = vals (singJets X) := by
  unfold singJetsV vals singJets vOf
  simp only [getD_v, ite_fst', ite_snd', ite_v, jMul_v, jRecip_v, jSub_v, jAdd_v, jScale_v, jSqrt1_v,
    jUnit_v, jZero_v, List.map_cons, List.map_nil]

theorem d23Jet_v (B : Box α) (T : SC2 α) : (d23Jet B T).v = (d23sqRangeP B T).sqrt := by
  unfold d23Jet; dsimp only; split <;> rfl

theorem baseV_eq (L : LevelC α) (B : Box α) (T : SC2 α) : baseV L B T = vOf (baseJetsT L B T) := by
  unfold baseV vOf
  rw [show (baseJetsT L B T).d23.v = (d23sqRangeP B T).sqrt from d23Jet_v B T]
  rfl

theorem singJets_S (L : LevelC α) (B : Box α) (T : SC2 α) :
    singJets (baseJetsS L B T (w2Range L B) (w3Range L B) (d23sqRangeP B T).sqrt) =
      singJets (baseJetsT L B T) := rfl

theorem memRangesT_eq (L : LevelC α) (B : Box α) : memRangesT L B (sc2 B.phlo B.phhi) = memRanges L B :=
  rfl

/-- The common form of `singRanges` and `singRangesF`. -/
def singRangesG (Sb : (Fin 19 → Jet α) × Bool × Bool) (Sc : (Fin 19 → Ival α) × Bool × Bool)
    (hw : T3 α) (G : Fin 4 → Ival α) : Fin 19 → Ival α :=
  let one (f : Fin 19) : Ival α :=
    if (f.val = 13 || f.val = 14) && Sb.2.1 != Sc.2.1 then badIv
    else if (f.val = 15 || f.val = 16) && Sb.2.2 != Sc.2.2 then badIv
    else
      let F := (jTighten (Sb.1 f) (Sc.1 f) hw).v
      if h : f.val < 4 then
        let g := G ⟨f.val, h⟩
        if F.ok && g.ok then F.meet g else if g.ok then g else F
      else F
  let L : List (Ival α) := (List.finRange 19).map one
  fun f => L.getD f.val badIv

theorem singRangesF_eq (L : LevelC α) (B : Box α) (D : TrigD α) (hD : D = trigOf B.phlo B.phhi) :
    singRangesF L B D = singRanges L B := by
  subst hD
  have h1 : singRangesF L B (trigOf B.phlo B.phhi) =
      singRangesG (singJets (baseJetsS L B (sc2 B.phlo B.phhi) (w2Range L B) (w3Range L B)
          (d23sqRangeP B (sc2 B.phlo B.phhi)).sqrt))
        (singJetsV (baseV L (centreBox B) (sc2 (centreBox B).phlo (centreBox B).phhi))) (hwOf B)
        (memRangesT L B (sc2 B.phlo B.phhi)) := rfl
  have h2 : singRanges L B =
      singRangesG (singJets (baseJets L B)) (vals (singJets (baseJets L (centreBox B)))) (hwOf B)
        (memRanges L B) := rfl
  rw [h1, h2, singJets_S, baseJetsT_eq, baseV_eq, baseJetsT_eq, singJetsV_eq, memRangesT_eq]

theorem singFreeF_eq (L : LevelC α) (B : Box α) (D : TrigD α) (hD : D = trigOf B.phlo B.phhi) :
    singFreeF L B D (singRangesF L B D) = singFree L B := by
  rw [singRangesF_eq L B D hD]
  subst hD
  rfl

theorem halvesT_fst (B : Box α) (S : TrigD α × TrigD α) : (halvesT B S).map Prod.fst = halves B :=
  rfl

theorem halvesT_snd (B : Box α) :
    ∀ p ∈ halvesT B (splitTrig B.phlo B.phhi (trigOf B.phlo B.phhi)),
      p.2 = trigOf p.1.phlo p.1.phhi := by
  intro p hp
  simp only [halvesT, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem all_ext {β : Type} (l : List β) (f g : β → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem foldl_ext {β γ : Type} (l : List β) (f g : γ → β → γ) (z : γ)
    (h : ∀ a ∈ l, ∀ acc, f acc a = g acc a) : l.foldl f z = l.foldl g z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..), ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The natural test first gives the same answer (speed round 5). -/
theorem singFreeH_eq (L : LevelC α) (B : Box α) (D : TrigD α) :
    singFreeH L B D = singFreeF L B D (singRangesF L B D) := by
  have e : ∀ a b : Bool, (b || a) = if a then true else b := by decide
  exact e _ _

theorem singFreeSplitF_eq (L : LevelC α) (B : Box α) (D : TrigD α) (hD : D = trigOf B.phlo B.phhi)
    (Sp : Thunk (TrigD α × TrigD α)) (hS : Sp.get = splitTrig B.phlo B.phhi D) :
    singFreeSplitF L B D Sp (singRangesF L B D) = singFreeSplit L B := by
  unfold singFreeSplitF singFreeSplit
  rw [singFreeF_eq L B D hD, hS, hD, ← halvesT_fst B, List.all_map,
    all_ext _ _ (singFree L ∘ Prod.fst) fun p hp =>
      (singFreeH_eq L p.1 p.2).trans (singFreeF_eq L p.1 p.2 (halvesT_snd B p hp))]

/-! ## Bounds of a box, refinement, cell -/

/-- The common form of `boundsBox` and `boundsBoxF`. -/
def boundsBoxG (L : LevelC α) (B : Box α) (nreg : Nat) (rhoB : Fin 5 → (α × Bool) × (α × Bool))
    (st : List (Nat × Nat)) (sf : Bool)
    (ci0 : List (Nat × Nat) → GeoC α × List (StateC α) × List (Fin 9 → Ival α))
    (ciR : Fin 5 → List (Nat × Nat) → GeoC α × List (StateC α) × List (Fin 9 → Ival α))
    (bj : Nat → GeoC α → List (StateC α) → List (Nat × Nat) → Geo α × List (HJ α)) :
    List (MRow α) × CType :=
  let RB := regions B
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let rbA : Array ((α × Bool) × (α × Bool)) :=
    (List.finRange 5).toArray.map fun k => if k.val < nreg then rhoB k
      else ((zeroDn, false), (zeroUp, false))
  let rb : Fin 5 → (α × Bool) × (α × Bool) := fun k => rbA.getD k.val ((zeroDn, false), (zeroUp, false))
  let w2 := w2Range L B
  let w3 := w3Range L B
  let r2 := (Ival.point B.r3lo).sub (Ival.point B.shi)
  let r2le0 := !(r2.ok && isPos r2.lo)
  let DkA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if r2le0 then ((zeroDn, true), rhoMaxD (RB k)) else rb k
  let Dk : Fin 5 → (α × Bool) × (α × Bool) := fun k => DkA.getD k.val ((zeroDn, false), (zeroUp, false))
  let zeroRows := ks.map fun k => row0 (Dk k)
  if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then (zeroRows, .zero) else
  if !(isPos w2.lo && isPos w3.lo) || r2le0 || (le B.slo zeroDn && le B.phlo zeroDn) then
    (zeroRows, .trivial) else
  let ns := st.length
  if ns ≥ 3 || ns = 0 then (zeroRows, .drop3) else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sfree := ns = 1 && sf
  let order := if sfree then 2 else 1
  let C0 := ci0 kk
  let J := bj order C0.1 C0.2.1 kk
  let peano := order = 2 && J.1.hok
  let FcA : Array (List (Fin 9 → Ival α)) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then C0.2.2 else if k.val < nreg then (ciR k kk).2.2 else []
  let FJ := J.2.map (·.f)
  let rowOf (k : Fin 5) : MRow α :=
    let D := Dk k
    let Dp := D.2.1
    let W := widths (RB k)
    let fcs := FcA.getD k.val []
    let bnd : Array (Array ((α × Bool) × (α × Bool))) := ((fcs.zip FJ).map fun p =>
      (List.finRange 9).toArray.map fun q =>
        if q.val = 0 then ((zeroDn, false), (zeroUp, false)) else l12Bounds (p.1 q) (p.2 q) W peano).toArray
    let none2 : (α × Bool) × (α × Bool) := ((zeroDn, false), (zeroUp, false))
    let LB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val none2).1
    let UB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val none2).2
    let Dm := if D.1.2 then D.1.1 else zeroDn
    if ns = 1 then
      ⟨clampLo (LB 0 1), fun ab => clampLo (LB 0 ⟨2 + ab.val, by have := ab.isLt; omega⟩),
        fun v => clampV Dp (UB 0 ⟨6 + v.val, by have := v.isLt; omega⟩), Dp, Dm, D.2.2⟩
    else
      ⟨clampLo (LB 0 1), fun ab => if ab.val = 0 then clampLo (LB 0 2) else zeroDn,
        fun v =>
          let a := UB 1 ⟨6 + v.val, by have := v.isLt; omega⟩
          let b := UB 2 ⟨6 + v.val, by have := v.isLt; omega⟩
          clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, D.2.2⟩
  let rows := ks.map rowOf
  (rows, if ns = 1 then (if peano then .peano else .plain) else .count2)

theorem boundsBox_G (L : LevelC α) (B : Box α) (nreg : Nat) :
    boundsBox L B nreg = boundsBoxG L B nreg (fun k => rhoBounds L (baseJets L B).rho (regions B k))
      (countStates L B) (singFreeSplit L B) (centreIntegrands L B)
      (fun k => centreIntegrands L (regions B k)) (fun o C S ks => boxJets L B o C S ks) := by
  unfold boundsBox boundsBoxG countStates
  rfl

theorem boundsBoxF_G (L : LevelC α) (B : Box α) (nreg : Nat) (D : TrigD α)
    (Sp : Thunk (TrigD α × TrigD α)) (G0 : Thunk (Geo α × Tabs α))
    (GR : Fin 5 → Thunk (Geo α × Tabs α)) :
    boundsBoxF L B nreg D Sp G0 GR = boundsBoxG L B nreg
      (fun k => rhoBoundsF L (baseJetsT L B D.T).rho (regions B k))
      (countStatesOf fun k => singRangesF L B D ⟨k.val, by have := k.isLt; omega⟩)
      (singFreeSplitF L B D Sp (singRangesF L B D)) (centreIntegrandsG G0.get)
      (fun k => centreIntegrandsG (GR k).get)
      (fun o C S ks => boxJetsF B o C S ks (baseJetsT L B D.T)) := by
  unfold boundsBoxF boundsBoxG
  rfl

theorem regions_ph (B : Box α) (k : Fin 5) :
    (regions B k).phlo = B.phlo ∧ (regions B k).phhi = B.phhi := by
  match k with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl⟩

theorem trigOf_regions (B : Box α) (k : Fin 5) :
    trigOf (regions B k).phlo (regions B k).phhi = trigOf B.phlo B.phhi := by
  rw [(regions_ph B k).1, (regions_ph B k).2]

/-- **`boundsBoxF = boundsBox`** for the angle data of the box. -/
theorem boundsBoxF_eq (L : LevelC α) (B : Box α) (nreg : Nat) (D : TrigD α)
    (hD : D = trigOf B.phlo B.phhi) (Sp : Thunk (TrigD α × TrigD α))
    (hS : Sp.get = splitTrig B.phlo B.phhi D) (G0 : Thunk (Geo α × Tabs α))
    (hG0 : G0.get = pointGeoF L (centreBox B) D.Tc) (GR : Fin 5 → Thunk (Geo α × Tabs α))
    (hGR : ∀ k, (GR k).get = pointGeoF L (centreBox (regions B k)) D.Tc) :
    boundsBoxF L B nreg D Sp G0 GR = boundsBox L B nreg := by
  rw [boundsBoxF_G, boundsBox_G]
  have e1 : (fun k => rhoBoundsF L (baseJetsT L B D.T).rho (regions B k)) =
      (fun k => rhoBounds L (baseJets L B).rho (regions B k)) := by
    funext k; rw [rhoBoundsF_eq, hD]; rfl
  have e2 : (countStatesOf fun k => singRangesF L B D ⟨k.val, by have := k.isLt; omega⟩) =
      countStates L B := by
    unfold countStates; rw [singRangesF_eq L B D hD]
  have e3 : singFreeSplitF L B D Sp (singRangesF L B D) = singFreeSplit L B :=
    singFreeSplitF_eq L B D hD Sp hS
  have e4 : centreIntegrandsG G0.get = centreIntegrands L B := by
    rw [hG0]; exact funext fun ks => centreIntegrandsG_eq L B D hD ks
  have e5 : (fun k => centreIntegrandsG (GR k).get) = fun k => centreIntegrands L (regions B k) := by
    funext k ks
    rw [hGR k]
    exact centreIntegrandsG_eq L (regions B k) D (by rw [trigOf_regions]; exact hD) ks
  have e6 : (fun o C S ks => boxJetsF B o C S ks (baseJetsT L B D.T)) =
      (fun o C S ks => boxJets L B o C S ks) := by
    funext o C S ks; rw [hD]; exact boxJetsF_eq L B o C S ks
  rw [e1, e2, e3, e4, e5, e6]

/-- **`refineRegionF = refineRegion`** for the angle data of the box. -/
theorem refineRegionF_eq (L : LevelC α) (fuel : Nat) :
    ∀ (B : Box α) (D : TrigD α) (Sp : Thunk (TrigD α × TrigD α)) (G0 : Thunk (Geo α × Tabs α)),
      D = trigOf B.phlo B.phhi → Sp.get = splitTrig B.phlo B.phhi D →
      G0.get = pointGeoF L (centreBox B) D.Tc → refineRegionF L fuel B D Sp G0 = refineRegion L fuel B := by
  induction fuel with
  | zero =>
    intro B D Sp G0 hD hS hG
    simp only [refineRegionF, refineRegion]
    rw [boundsBoxF_eq L B 1 D hD Sp hS G0 hG _ fun k => rfl]
  | succ fuel ih =>
    intro B D Sp G0 hD hS hG
    simp only [refineRegionF, refineRegion]
    rw [boundsBoxF_eq L B 1 D hD Sp hS G0 hG _ fun k => rfl, hS, hD, ← halvesT_fst B, List.foldl_map,
      foldl_ext _ _ (fun acc p => addRow acc (refineRegion L fuel p.1)) _
        fun p hp acc => by
          rw [ih p.1 p.2 (splitT p.1 p.2) (geoT L p.1 p.2) (halvesT_snd B p hp) rfl rfl]]

/-- The common form of `cellBounds` and `cellBoundsF`. -/
def cellBoundsG (r : List (MRow α) × CType) (rr : Nat → Fin 5 → MRow α) : List (MRow α) × CType :=
  let dep : Option Nat :=
    if r.2 = .count2 || r.2 = .drop3 then some 1 else if r.2 = .plain then some 0 else none
  match dep with
  | none => r
  | some d =>
    let sub : List (MRow α) := [1, 2, 3, 4].map fun (k : Fin 5) => rr d k
    let cellRow := sub.foldl addRow zeroRow
    let refined := cellRow :: sub
    ((r.1.zip refined).map fun p => if p.2.ok then bestRow p.1 p.2 else p.1, r.2)

/-- The centre-geometry thunks of `cellBoundsF`. -/
def grOf (L : LevelC α) (B : Box α) (D : TrigD α) : Fin 5 → Thunk (Geo α × Tabs α) := fun k =>
  match k with
  | 0 => geoT L (regions B 0) D
  | 1 => geoT L (regions B 1) D
  | 2 => geoT L (regions B 2) D
  | 3 => geoT L (regions B 3) D
  | 4 => geoT L (regions B 4) D

theorem grOf_get (L : LevelC α) (B : Box α) (D : TrigD α) (k : Fin 5) :
    (grOf L B D k).get = pointGeoF L (centreBox (regions B k)) D.Tc := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl

/-- **`cellBoundsF = cellBounds`** for every instance and every input. -/
theorem cellBoundsF_eq (L : LevelC α) (B : Box α) : cellBoundsF L B = cellBounds L B := by
  have h1 : cellBoundsF L B = cellBoundsG (boundsBoxF L B 5 (trigOf B.phlo B.phhi)
      (splitT B (trigOf B.phlo B.phhi)) (geoT L B (trigOf B.phlo B.phhi))
      (grOf L B (trigOf B.phlo B.phhi)))
      (fun d k => refineRegionF L d (regions B k) (trigOf B.phlo B.phhi)
        (splitT B (trigOf B.phlo B.phhi)) (grOf L B (trigOf B.phlo B.phhi) k)) := by
    unfold cellBoundsF cellBoundsG grOf; rfl
  have h2 : cellBounds L B = cellBoundsG (boundsBox L B 5)
      (fun d k => refineRegion L d (regions B k)) := by
    unfold cellBounds cellBoundsG; rfl
  rw [h1, h2, boundsBoxF_eq L B 5 _ rfl _ rfl _ rfl _ (grOf_get L B _)]
  congr 1
  funext d k
  apply refineRegionF_eq
  · rw [trigOf_regions]
  · show splitTrig B.phlo B.phhi _ = _
    rw [(regions_ph B k).1, (regions_ph B k).2]
  · exact grOf_get L B _ k

theorem cellBoundsF_fun : (cellBoundsF : LevelC α → Box α → List (MRow α) × CType) = cellBounds :=
  funext fun L => funext fun B => cellBoundsF_eq L B

end MainFastEq

end Gap2

end TSPConstantL2
