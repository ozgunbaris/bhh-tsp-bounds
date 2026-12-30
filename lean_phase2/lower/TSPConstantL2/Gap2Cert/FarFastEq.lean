/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Bonus

/-!
# The compiled forms of the angular sweeps equal the sweeps

`farSweepLF S X E = farSweepL S X E` (`farSweepLF_eq`) and `bSweepLF Q X E = bSweepL Q X E`
(`bSweepLF_eq`) on every input and for every instance of `DirArith`
(`TSPCheckL2/Gap2/FarSweep.lean`, `TSPCheckL2/Gap2/Bonus.lean`). The steps:

* under finite piece ends and finite interval ends, `inside` and `outside` equal `insideN` and
  `outsideN` (`inside_eq_N`, `outside_eq_N`), and `pinfoN X p q = (pinfo X p q).lazy`
  (`pinfoN_eq`);
* `PInfo.lazy` gives the same sums: the same `useU`, `useL` (`useU_lazy`, `useL_lazy`) and the same
  counts where they are used (`klo_lazy`, `khi_lazy`);
* the additions in continuation form are the additions (`addUK_eq`, `addLK_eq`, `bAddK_eq`).
-/

namespace TSPConstantL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem
open TSPCheckL2.Gap2 (AI ArcSets PInfo pinfo StepQ Acc8 addU addL pieceStep sweepPieces farSweepL
  acc0 aPiL aPiH angOk sortedChk inside outside finL finX insideN outsideN pinfoN pinfoF addUK addLK
  sweepF farSweepLF BQ BArcs Acc4 bconst bAdd bPiece bSweep bacc0 bSweepL finB bAddK bconstsN
  bSweepF bSweepLF)

variable {α : Type} [DirArith α]

/-! ## Piece tests without the finiteness tests -/

theorem inside_eq_N {p q : α} (hp : isFin p = true) (hq : isFin q = true) :
    ∀ {L : List (AI α)}, finL L = true → inside L p q = insideN p q L
  | [], _ => rfl
  | I :: L, h => by
    simp only [finL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := inside_eq_N hp hq h3
    unfold inside at ih ⊢
    rw [List.any_cons, ih]
    simp only [insideN, leFin, h1, h2, hp, hq, Bool.true_and]

theorem outside_eq_N {p q : α} (hp : isFin p = true) (hq : isFin q = true) :
    ∀ {L : List (AI α)}, finL L = true → outside L p q = outsideN p q L
  | [], _ => rfl
  | I :: L, h => by
    simp only [finL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := outside_eq_N hp hq h3
    unfold outside at ih ⊢
    rw [List.all_cons, ih]
    simp only [outsideN, leFin, h1, h2, hp, hq, Bool.true_and]

theorem pinfoN_eq {X : ArcSets α} {p q : α} (hX : finX X = true) (hp : isFin p = true)
    (hq : isFin q = true) : pinfoN X p q = (pinfo X p q).lazy := by
  simp only [finX, Bool.and_eq_true] at hX
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnH, hH⟩, hnL⟩, hL⟩, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩,
    f11⟩, f12⟩ := hX
  simp only [pinfoN, TSPCheckL2.Gap2.PInfo.lazy, pinfo, ← inside_eq_N hp hq f1, ← inside_eq_N hp hq f2,
    ← inside_eq_N hp hq f3, ← outside_eq_N hp hq f4, ← outside_eq_N hp hq f5,
    ← outside_eq_N hp hq f6, ← inside_eq_N hp hq f7, ← inside_eq_N hp hq f8,
    ← inside_eq_N hp hq f9, ← outside_eq_N hp hq f10, ← outside_eq_N hp hq f11,
    ← outside_eq_N hp hq f12, leFin, hp, hq, hnH, hH, hnL, hL, Bool.true_and, Bool.and_true]

/-! ## The lazy classification gives the same sums -/

theorem useU_lazy (I : PInfo) (a b : Bool) : I.lazy.useU a b = I.useU a b := by
  rcases I with ⟨dU, eU, sG3, sG2, mB2, mB3, dL, eL, pG3, pG2, sB2, sB3⟩
  cases dU <;> cases eU <;> cases mB2 <;> cases mB3 <;> cases a <;> cases b <;> rfl

theorem useL_lazy (I : PInfo) (a b : Bool) : I.lazy.useL a b = I.useL a b := by
  rcases I with ⟨dU, eU, sG3, sG2, mB2, mB3, dL, eL, pG3, pG2, sB2, sB3⟩
  cases dL <;> cases eL <;> cases sB2 <;> cases sB3 <;> cases a <;> cases b <;> rfl

theorem uU_of_useU {I : PInfo} {a b : Bool} (h : I.useU a b = true) :
    (I.domU && !I.exU || I.domL && !I.exL) = true := by
  simp only [TSPCheckL2.Gap2.PInfo.useU, Bool.and_eq_true] at h
  simp [h.1.1.1, h.1.1.2]

theorem uL_of_useL {I : PInfo} {a b : Bool} (h : I.useL a b = true) :
    (I.domL && !I.exL) = true := by
  simp only [TSPCheckL2.Gap2.PInfo.useL, Bool.and_eq_true] at h
  simp [h.1.1.1, h.1.1.2]

theorem klo_lazy (I : PInfo) (k : Nat) (a b : Bool)
    (h : (I.domU && !I.exU || I.domL && !I.exL) = true) : I.lazy.klo k a b = I.klo k a b := by
  simp only [TSPCheckL2.Gap2.PInfo.lazy, TSPCheckL2.Gap2.PInfo.klo, h, Bool.true_and]

theorem khi_lazy (I : PInfo) (k : Nat) (a b : Bool) (h : (I.domL && !I.exL) = true) :
    I.lazy.khi k a b = I.khi k a b := by
  simp only [TSPCheckL2.Gap2.PInfo.lazy, TSPCheckL2.Gap2.PInfo.khi, h, Bool.true_and]

/-! ## The additions in continuation form -/

theorem addUK_eq {β : Type} (acc d : α) (c : α × Bool) (use : Bool) (k : α → Bool → β) :
    addUK acc d c use k = k (addU acc d c use).1 (addU acc d c use).2 := by
  unfold addUK addU; split <;> rfl

theorem addLK_eq {β : Type} (acc d : α) (c : α × Bool) (use : Bool) (k : α → Bool → β) :
    addLK acc d c use k = k (addL acc d c use).1 (addL acc d c use).2 := by
  unfold addLK addL; split <;> rfl

theorem addU_congr {acc d : α} {c c' : α × Bool} {use : Bool} (h : use = true → c = c') :
    addU acc d c use = addU acc d c' use := by
  cases use
  · rfl
  · rw [h rfl]

theorem addL_congr {acc d : α} {c c' : α × Bool} {use : Bool} (h : use = true → c = c') :
    addL acc d c use = addL acc d c' use := by
  cases use
  · simp [addL]
  · rw [h rfl]

/-- The step of `pieceStep` with a given classification `I`. -/
def pieceStepI (S : StepQ α) (I : PInfo) (A : Acc8 α) (p q : α) : Acc8 α :=
  let du := subUp q p
  let dl := subDn q p
  let r00 := addU A.u00 du (S.qAt (I.klo S.kom false false)) (I.useU false false)
  let r10 := addU A.u10 du (S.qAt (I.klo S.kom true false)) (I.useU true false)
  let r01 := addU A.u01 du (S.qAt (I.klo S.kom false true)) (I.useU false true)
  let r11 := addU A.u11 du (S.qAt (I.klo S.kom true true)) (I.useU true true)
  let s00 := addL A.l00 dl (S.dqm (I.klo S.kom false false) (I.khi S.kop false false))
    (I.useL false false)
  let s10 := addL A.l10 dl (S.dqm (I.klo S.kom true false) (I.khi S.kop true false))
    (I.useL true false)
  let s01 := addL A.l01 dl (S.dqm (I.klo S.kom false true) (I.khi S.kop false true))
    (I.useL false true)
  let s11 := addL A.l11 dl (S.dqm (I.klo S.kom true true) (I.khi S.kop true true))
    (I.useL true true)
  ⟨r00.1, r10.1, r01.1, r11.1, s00.1, s10.1, s01.1, s11.1,
    A.ok && r00.2 && r10.2 && r01.2 && r11.2 && s00.2 && s10.2 && s01.2 && s11.2 &&
      isFin p && isFin q && isFin du && isFin dl⟩

theorem pieceStep_eq_I (S : StepQ α) (X : ArcSets α) (A : Acc8 α) (p q : α) :
    pieceStep S X A p q = pieceStepI S (pinfo X p q) A p q := rfl

theorem addU_lazy (S : StepQ α) (I : PInfo) (acc d : α) (a b : Bool) :
    addU acc d (S.qAt (I.lazy.klo S.kom a b)) (I.lazy.useU a b) =
      addU acc d (S.qAt (I.klo S.kom a b)) (I.useU a b) := by
  rw [useU_lazy]
  exact addU_congr fun h => by rw [klo_lazy I _ a b (uU_of_useU h)]

theorem addL_lazy (S : StepQ α) (I : PInfo) (acc d : α) (a b : Bool) :
    addL acc d (S.dqm (I.lazy.klo S.kom a b) (I.lazy.khi S.kop a b)) (I.lazy.useL a b) =
      addL acc d (S.dqm (I.klo S.kom a b) (I.khi S.kop a b)) (I.useL a b) := by
  rw [useL_lazy]
  refine addL_congr fun h => ?_
  have hL := uL_of_useL h
  have hA : (I.domU && !I.exU || I.domL && !I.exL) = true := by simp [hL]
  rw [klo_lazy I _ a b hA, khi_lazy I _ a b hL]

theorem pieceStepI_lazy (S : StepQ α) (I : PInfo) (A : Acc8 α) (p q : α) :
    pieceStepI S I.lazy A p q = pieceStepI S I A p q := by
  simp only [pieceStepI, addU_lazy, addL_lazy]

theorem pieceStepI_pinfoF (S : StepQ α) (X : ArcSets α) {fast : Bool}
    (hf : fast = true → finX X = true) (A : Acc8 α) (p q : α) :
    pieceStepI S (pinfoF fast X p q) A p q = pieceStep S X A p q := by
  unfold pinfoF
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    rw [pinfoN_eq (hf h.1.1) h.1.2 h.2, pieceStepI_lazy]
    rfl
  · rfl

/-- One step of `sweepF`. -/
theorem sweepF_cons (S : StepQ α) (X : ArcSets α) (fast : Bool) (p q : α) (rest : List α)
    (u00 u10 u01 u11 l00 l10 l01 l11 : α) (ok : Bool) :
    sweepF S X fast p (q :: rest) u00 u10 u01 u11 l00 l10 l01 l11 ok =
      let B := pieceStepI S (pinfoF fast X p q) ⟨u00, u10, u01, u11, l00, l10, l01, l11, ok⟩ p q
      sweepF S X fast q rest B.u00 B.u10 B.u01 B.u11 B.l00 B.l10 B.l01 B.l11 B.ok := by
  rw [sweepF]
  simp only [addUK_eq, addLK_eq]
  rfl

theorem sweepF_eq (S : StepQ α) (X : ArcSets α) {fast : Bool} (hf : fast = true → finX X = true) :
    ∀ (rest : List α) (p u00 u10 u01 u11 l00 l10 l01 l11 : α) (ok : Bool),
      sweepF S X fast p rest u00 u10 u01 u11 l00 l10 l01 l11 ok =
        sweepPieces S X p rest ⟨u00, u10, u01, u11, l00, l10, l01, l11, ok⟩
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | q :: rest, p, u00, u10, u01, u11, l00, l10, l01, l11, ok => by
    rw [sweepF_cons, pieceStepI_pinfoF S X hf]
    dsimp only
    rw [sweepF_eq S X hf rest]
    rfl

/-- **The compiled far sweep equals `farSweepL`.** -/
theorem farSweepLF_eq (S : StepQ α) (X : ArcSets α) (E : List α) :
    farSweepLF S X E = farSweepL S X E := by
  cases E with
  | nil => rfl
  | cons p rest =>
    simp only [farSweepLF, farSweepL]
    rw [sweepF_eq S X id]

/-! ## The bonus sweep -/

theorem bAddK_eq {β : Type} (acc d : α) (c : α × Bool) (k : α → Bool → β) :
    bAddK acc d c k = k (bAdd acc d c).1 (bAdd acc d c).2 := by
  unfold bAddK bAdd; split <;> rfl

theorem bAdd_congr {acc d : α} {c c' : α × Bool} (h2 : c.2 = c'.2) (h1 : c.2 = true → c.1 = c'.1) :
    bAdd acc d c = bAdd acc d c' := by
  rcases c with ⟨v, f⟩
  rcases c' with ⟨v', f'⟩
  simp only at h2 h1
  subst h2
  cases f
  · rfl
  · rw [h1 rfl]

/-- The constants of `bconstsN` are those of `bconst` (under finite ends). -/
theorem bconstsN_spec {Q : BQ α} {X : BArcs α} {p q : α} (hX : finB X = true)
    (hp : isFin p = true) (hq : isFin q = true) (acc d : α) :
    bAdd acc d ((bconstsN Q X p q).1, (bconstsN Q X p q).2.1) = bAdd acc d (bconst Q X false false p q) ∧
    bAdd acc d ((bconstsN Q X p q).1, (bconstsN Q X p q).2.2.1) =
      bAdd acc d (bconst Q X true false p q) ∧
    bAdd acc d ((bconstsN Q X p q).1, (bconstsN Q X p q).2.2.2.1) =
      bAdd acc d (bconst Q X false true p q) ∧
    bAdd acc d ((bconstsN Q X p q).1, (bconstsN Q X p q).2.2.2.2) =
      bAdd acc d (bconst Q X true true p q) := by
  simp only [finB, Bool.and_eq_true] at hX
  obtain ⟨⟨⟨⟨⟨hnL, hL⟩, f1⟩, f2⟩, f3⟩, f4⟩ := hX
  simp only [bconstsN, bconst, ← inside_eq_N hp hq f1, ← inside_eq_N hp hq f2,
    ← inside_eq_N hp hq f3, ← inside_eq_N hp hq f4, leFin, hp, hq, hnL, hL, Bool.true_and,
    Bool.and_true, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or]
  generalize (le (neg (aPiL : α)) p && le q aPiL) = dom
  generalize inside X.sX2 p q = x2
  generalize inside X.sX3 p q = x3
  generalize Q.at (Q.ko + (inside X.sP3 p q).toNat + (inside X.sP2 p q).toNat) = c0
  cases dom
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> exact bAdd_congr (α := α) (by simp) (by simp)
  · simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first
      | trivial
      | (refine bAdd_congr (α := α) ?_ (fun _ => rfl)
         cases x2 <;> cases x3 <;> simp [Bool.and_comm])

theorem bSweepF_cons (Q : BQ α) (X : BArcs α) (fast : Bool) (p q : α) (rest : List α)
    (l00 l10 l01 l11 : α) (ok : Bool) (hf : fast = true → finB X = true) :
    bSweepF Q X fast p (q :: rest) l00 l10 l01 l11 ok =
      let B := bPiece Q X ⟨l00, l10, l01, l11, ok⟩ p q
      bSweepF Q X fast q rest B.l00 B.l10 B.l01 B.l11 B.ok := by
  rw [bSweepF]
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    have e := bconstsN_spec (Q := Q) (X := X) (hf h.1.1) h.1.2 h.2
    simp only [bAddK_eq, bPiece]
    rw [← (e l00 (subDn q p)).1, ← (e l10 (subDn q p)).2.1, ← (e l01 (subDn q p)).2.2.1,
      ← (e l11 (subDn q p)).2.2.2]
  · rfl

theorem bSweepF_eq (Q : BQ α) (X : BArcs α) {fast : Bool} (hf : fast = true → finB X = true) :
    ∀ (rest : List α) (p l00 l10 l01 l11 : α) (ok : Bool),
      bSweepF Q X fast p rest l00 l10 l01 l11 ok = bSweep Q X p rest ⟨l00, l10, l01, l11, ok⟩
  | [], _, _, _, _, _, _ => rfl
  | q :: rest, p, l00, l10, l01, l11, ok => by
    rw [bSweepF_cons Q X fast p q rest l00 l10 l01 l11 ok hf]
    dsimp only
    rw [bSweepF_eq Q X hf rest]
    rfl

/-- **The compiled bonus sweep equals `bSweepL`.** -/
theorem bSweepLF_eq (Q : BQ α) (X : BArcs α) (E : List α) : bSweepLF Q X E = bSweepL Q X E := by
  cases E with
  | nil => rfl
  | cons p rest =>
    simp only [bSweepLF, bSweepL]
    rw [bSweepF_eq Q X id]

end Gap2

end TSPConstantL2
