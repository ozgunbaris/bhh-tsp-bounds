/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainRowSem

/-!
# G12 (iv): the rows of `boundsBox`

`boundsBox_eq` restates `TSPCheckL2.Gap2.MainCell.boundsBox` (by `rfl`) with the row of a region
as `rowCore` of its parts: the pair `D` (`dkOf`), the widths, the centre integrands (`fcOf`), the
integrand jets of the count states and the Peano flag. On a cell `B` with `GeomBox B`:

* zero, trivial and `drop3` types: rows of value `0` (`row0_ok`);
* one count state `a` (`rowCore_one_ok`): every point of the cell has the counts `a`
  (`count_mem`), so the integrands of the jets are `ρ G`, `ρ Δ_X`, `ρ Ē v_ab` (`ident_one`);
* two count states `a, b` (`rowCore_two_ok`): the jets of the state `min(a, b)` give lower
  bounds (`Jg_mono`, `hF1_mono`, `hF2_mono`), `Ē v_ab` is at most the sum over the two states
  (`ident_two`);
* `boundsBox_sound`: every row of a region `k < nreg` satisfies `RowOK` for the closed box of the
  region.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Box baseJets centreBox widths rhoBounds rhoMaxD l12Bounds MRow
  row0 clampLo clampV regions mIdx CType w2Range w3Range countStates singFreeSplit
  centreIntegrands boxJets boundsBox geomJets raise0 patOf)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Restatement of `boundsBox` -/

/-- The bounds of the nine integrands of the count states on a region (`bnd` of `boundsBox`). -/
def bndOf (W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)) (peano : Bool) (fcs : List (Fin 9 → Ival α))
    (FJ : List (Fin 9 → Jet α)) : Array (Array ((α × Bool) × (α × Bool))) :=
  ((fcs.zip FJ).map fun p => (List.finRange 9).toArray.map fun q =>
    if q.val = 0 then ((zeroDn, false), (zeroUp, false)) else l12Bounds (p.1 q) (p.2 q) W peano).toArray

/-- `LB` of `boundsBox`. -/
def lbOf (bnd : Array (Array ((α × Bool) × (α × Bool)))) (j : Nat) (q : Fin 9) : α × Bool :=
  ((bnd.getD j #[]).getD q.val ((zeroDn, false), (zeroUp, false))).1

/-- `UB` of `boundsBox`. -/
def ubOf (bnd : Array (Array ((α × Bool) × (α × Bool)))) (j : Nat) (q : Fin 9) : α × Bool :=
  ((bnd.getD j #[]).getD q.val ((zeroDn, false), (zeroUp, false))).2

/-- The row of a region from its parts (`rowOf` of `boundsBox`). -/
def rowCore (ns : Nat) (D : (α × Bool) × (α × Bool)) (W : TSPCheckL2.Gap2.MainCell.T3 (Ival α))
    (fcs : List (Fin 9 → Ival α)) (FJ : List (Fin 9 → Jet α)) (peano : Bool) : MRow α :=
  let Dp := D.2.1
  let bnd := bndOf W peano fcs FJ
  let Dm := if D.1.2 then D.1.1 else zeroDn
  if ns = 1 then
    ⟨clampLo (lbOf bnd 0 1), fun ab => clampLo (lbOf bnd 0 ⟨2 + ab.val, by omega⟩),
      fun v => clampV Dp (ubOf bnd 0 ⟨6 + v.val, by omega⟩), Dp, Dm, D.2.2⟩
  else
    ⟨clampLo (lbOf bnd 0 1), fun ab => if ab.val = 0 then clampLo (lbOf bnd 0 2) else zeroDn,
      fun v =>
        let a := ubOf bnd 1 ⟨6 + v.val, by omega⟩
        let b := ubOf bnd 2 ⟨6 + v.val, by omega⟩
        clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, D.2.2⟩

/-- The pair `D` of region `k` (`Dk` of `boundsBox`). -/
def dkOf (L : LevelC α) (B : Box α) (nreg : Nat) (k : Fin 5) : (α × Bool) × (α × Bool) :=
  let RB := regions B
  let base := baseJets L B
  let rbA : Array ((α × Bool) × (α × Bool)) :=
    (List.finRange 5).toArray.map fun k => if k.val < nreg then rhoBounds L base.rho (RB k)
      else ((zeroDn, false), (zeroUp, false))
  let rb : Fin 5 → (α × Bool) × (α × Bool) := fun k =>
    rbA.getD k.val ((zeroDn, false), (zeroUp, false))
  let r2 := (Ival.point B.r3lo).sub (Ival.point B.shi)
  let r2le0 := !(r2.ok && isPos r2.lo)
  let DkA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if r2le0 then ((zeroDn, true), rhoMaxD (RB k)) else rb k
  DkA.getD k.val ((zeroDn, false), (zeroUp, false))

/-- The centre integrands of region `k` (`FcA` of `boundsBox`). -/
def fcOf (L : LevelC α) (B : Box α) (nreg : Nat) (kk : List (ℕ × ℕ)) (k : Fin 5) :
    List (Fin 9 → Ival α) :=
  let FcA : Array (List (Fin 9 → Ival α)) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then (centreIntegrands L B kk).2.2
    else if k.val < nreg then (centreIntegrands L (regions B k) kk).2.2 else []
  FcA.getD k.val []

/-- The count states of the integrand jets (`kk` of `boundsBox`). -/
def kkOf : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [a] => [a]
  | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
  | _ => []

omit [DirArithModel α] in
theorem boundsBox_eq (L : LevelC α) (B : Box α) (nreg : Nat) :
    boundsBox L B nreg =
      (let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
      let w2 := w2Range L B
      let w3 := w3Range L B
      let r2 := (Ival.point B.r3lo).sub (Ival.point B.shi)
      let r2le0 := !(r2.ok && isPos r2.lo)
      let zeroRows := ks.map fun k => row0 (dkOf L B nreg k)
      if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then (zeroRows, CType.zero) else
      if !(isPos w2.lo && isPos w3.lo) || r2le0 || (le B.slo zeroDn && le B.phlo zeroDn) then
        (zeroRows, CType.trivial) else
      let st := countStates L B
      let ns := st.length
      if ns ≥ 3 || ns = 0 then (zeroRows, CType.drop3) else
      let kk := kkOf st
      let sfree := ns = 1 && singFreeSplit L B
      let order := if sfree then 2 else 1
      let C0 := centreIntegrands L B kk
      let J := boxJets L B order C0.1 C0.2.1 kk
      let peano := order = 2 && J.1.hok
      (ks.map fun k => rowCore ns (dkOf L B nreg k) (widths (regions B k)) (fcOf L B nreg kk k)
        (J.2.map (·.f)) peano,
        if ns = 1 then (if peano then CType.peano else CType.plain) else CType.count2)) := rfl

/-! ## Arrays of the restatement -/

omit [DirArithModel α] in
theorem getD5 {β : Type} (f : Fin 5 → β) (d : β) (k : Fin 5) :
    ((List.finRange 5).toArray.map f).getD k.val d = f k := by
  simp [Array.getD]

theorem dkOf_ok (hz : isFin (zeroDn : α) = true) {L : LevelC α} {κ c t : ℝ} {B : Box α}
    (hB : GeomBox B) {nreg : Nat} {k : Fin 5} (hk : k.val < nreg) :
    LoB (dkOf L B nreg k).1
        (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))).2.2.2 ∧
      HiB (dkOf L B nreg k).2
        (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))).2.2.2 := by
  obtain ⟨hR, hs⟩ := regions_ok hB.ok k
  unfold dkOf
  simp only [getD5, hk, ↓reduceIte]
  split_ifs
  · have GR := hB.sub hR hs
    have h0 : 0 ≤ val (regions B k).r3lo := GR.s0.trans ((hR.le 1).trans GR.sr)
    exact ⟨fun _ => ⟨hz, (val_zeroDn_le hz).trans (colI_R_nonneg κ c t _)⟩, rhoMaxD_hi hR h0⟩
  · exact ⟨rhoB_lo hB hR hs, rhoB_hi hB hR hs⟩

omit [DirArithModel α] in
theorem fcOf_eq {L : LevelC α} {B : Box α} {nreg : Nat} (kk : List (ℕ × ℕ)) {k : Fin 5}
    (hk : k.val < nreg) : fcOf L B nreg kk k = (centreIntegrands L (regions B k) kk).2.2 := by
  unfold fcOf
  simp only [getD5]
  split_ifs with h0 h1
  · have e : k = 0 := Fin.ext h0
    subst e
    rfl
  · rfl

/-- The centre integrands of one count state on a region (`centre_fc`). -/
def fcFn (L : LevelC α) (R : Box α) (k : ℕ × ℕ) : Fin 9 → Ival α := fun j =>
  if j = 0 then (geomJets L (centreBox R) 0 none hw0).centre.rho
  else raise0 ((geomJets L (centreBox R) 0 none hw0).centre.rho.mul ((stOf L (centreBox R) k).h j))

/-- The integrand jets of one count state on a cell (`state_sem`). -/
def hjF (L : LevelC α) (B : Box α) (order : Nat) (k : ℕ × ℕ) : Fin 9 → Jet α :=
  (hjOf L B order (geomJets L (centreBox B) 0 none hw0).centre k (stOf L (centreBox B) k)).f

omit [DirArithModel α] in
theorem centreInt_one (L : LevelC α) (R : Box α) (a : ℕ × ℕ) :
    (centreIntegrands L R [a]).2.2 = [fcFn L R a] := rfl

omit [DirArithModel α] in
theorem centreInt_three (L : LevelC α) (R : Box α) (a b c : ℕ × ℕ) :
    (centreIntegrands L R [a, b, c]).2.2 = [fcFn L R a, fcFn L R b, fcFn L R c] := rfl

omit [DirArithModel α] in
theorem boxJets_one (L : LevelC α) (B : Box α) (order : Nat) (a : ℕ × ℕ) :
    (boxJets L B order (centreIntegrands L B [a]).1 (centreIntegrands L B [a]).2.1 [a]).2.map
      (·.f) = [hjF L B order a] := rfl

omit [DirArithModel α] in
theorem boxJets_three (L : LevelC α) (B : Box α) (order : Nat) (a b c : ℕ × ℕ) :
    (boxJets L B order (centreIntegrands L B [a, b, c]).1 (centreIntegrands L B [a, b, c]).2.1
      [a, b, c]).2.map (·.f) = [hjF L B order a, hjF L B order b, hjF L B order c] := rfl

omit [DirArithModel α] in
theorem bnd1_get (W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)) (pe : Bool) (f : Fin 9 → Ival α)
    (J : Fin 9 → Jet α) (q : Fin 9) (hq : q.val ≠ 0) :
    lbOf (bndOf W pe [f] [J]) 0 q = (l12Bounds (f q) (J q) W pe).1 ∧
      ubOf (bndOf W pe [f] [J]) 0 q = (l12Bounds (f q) (J q) W pe).2 := by
  have hq' : q ≠ 0 := fun h => hq (by simp [h])
  constructor <;> simp [lbOf, ubOf, bndOf, Array.getD, hq']

omit [DirArithModel α] in
theorem bnd3_get (W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)) (pe : Bool) (f0 f1 f2 : Fin 9 → Ival α)
    (J0 J1 J2 : Fin 9 → Jet α) (q : Fin 9) (hq : q.val ≠ 0) :
    lbOf (bndOf W pe [f0, f1, f2] [J0, J1, J2]) 0 q = (l12Bounds (f0 q) (J0 q) W pe).1 ∧
      ubOf (bndOf W pe [f0, f1, f2] [J0, J1, J2]) 1 q = (l12Bounds (f1 q) (J1 q) W pe).2 ∧
      ubOf (bndOf W pe [f0, f1, f2] [J0, J1, J2]) 2 q = (l12Bounds (f2 q) (J2 q) W pe).2 := by
  have hq' : q ≠ 0 := fun h => hq (by simp [h])
  refine ⟨?_, ?_, ?_⟩ <;> simp [lbOf, ubOf, bndOf, Array.getD, hq']

/-! ## Rows from their parts -/

theorem rowCore_one_ok (hz : isFin (zeroDn : α) = true) {D : (α × Bool) × (α × Bool)}
    {W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool} {fcs : List (Fin 9 → Ival α)}
    {FJ : List (Fin 9 → Jet α)} {f : Fin 9 → Ival α} {J : Fin 9 → Jet α} {I : ColI}
    {X : Fin 9 → ℝ} (hfcs : fcs = [f]) (hFJ : FJ = [J])
    (hlo : ∀ q : Fin 9, q.val ≠ 0 → LoB (l12Bounds (f q) (J q) W pe).1 (X q))
    (hhi : ∀ q : Fin 9, q.val ≠ 0 → HiB (l12Bounds (f q) (J q) W pe).2 (X q))
    (eG : I.1 = X 1) (eD : ∀ i : Fin 4, I.2.1 i = X ⟨2 + i.val, by omega⟩)
    (eE : ∀ v : Fin 3, I.2.2.1 v = X ⟨6 + v.val, by omega⟩)
    (hG : 0 ≤ I.1) (hD0 : ∀ i, 0 ≤ I.2.1 i) (hE : ∀ v, I.2.2.1 v ≤ I.2.2.2) (hR : 0 ≤ I.2.2.2)
    (hDlo : LoB D.1 I.2.2.2) (hDhi : HiB D.2 I.2.2.2) :
    RowOK (rowCore 1 D W fcs FJ pe) I := by
  subst hfcs hFJ
  intro hok
  have hok' : D.2.2 = true := hok
  obtain ⟨fDp, vDp⟩ := hDhi hok'
  have L1 : ∀ q : Fin 9, q.val ≠ 0 → ∀ y, X q ≤ y → LoB (lbOf (bndOf W pe [f] [J]) 0 q) y :=
    fun q hq y hy => by rw [(bnd1_get W pe f J q hq).1]; exact (hlo q hq).mono hy
  have U1 : ∀ q : Fin 9, q.val ≠ 0 → ∀ y, y ≤ X q → HiB (ubOf (bndOf W pe [f] [J]) 0 q) y :=
    fun q hq y hy => by rw [(bnd1_get W pe f J q hq).2]; exact (hhi q hq).mono hy
  have hM := clampLo_le hz (L1 1 (by decide) _ eG.ge) hG
  have hW := fun i : Fin 4 => clampLo_le hz
    (L1 ⟨2 + i.val, by omega⟩ (by show 2 + i.val ≠ 0; omega) _ (eD i).ge) (hD0 i)
  have hV := fun v : Fin 3 => clampV_ge ⟨fDp, (hE v).trans vDp⟩
    (U1 ⟨6 + v.val, by omega⟩ (by show 6 + v.val ≠ 0; omega) _ (eE v).le)
  have hDm : isFin (if D.1.2 = true then D.1.1 else zeroDn) = true ∧
      val (if D.1.2 = true then D.1.1 else zeroDn) ≤ I.2.2.2 := by
    split_ifs with h
    · exact hDlo h
    · exact ⟨hz, (val_zeroDn_le hz).trans hR⟩
  exact ⟨⟨hM.1, fun i => (hW i).1, fun v => (hV v).1, fDp, hDm.1⟩, hM.2, fun i => (hW i).2,
    fun v => (hV v).2, vDp, hDm.2⟩

theorem vsum_hi {a b : α × Bool} {x y z : ℝ} (ha : HiB a x) (hb : HiB b y)
    (h : a.2 = true → b.2 = true → z ≤ x + y) :
    HiB (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)) z := by
  intro hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, hs⟩ := hf
  obtain ⟨fa, va⟩ := ha h1
  obtain ⟨fb, vb⟩ := hb h2
  exact ⟨hs, (h h1 h2).trans ((add_le_add va vb).trans (le_addUp _ _ fa fb hs))⟩

theorem rowCore_two_ok (hz : isFin (zeroDn : α) = true) {D : (α × Bool) × (α × Bool)}
    {W : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool} {fcs : List (Fin 9 → Ival α)}
    {FJ : List (Fin 9 → Jet α)} {f0 f1 f2 : Fin 9 → Ival α} {J0 J1 J2 : Fin 9 → Jet α}
    {I : ColI} {X0 X1 X2 : Fin 9 → ℝ} (hfcs : fcs = [f0, f1, f2]) (hFJ : FJ = [J0, J1, J2])
    (hlo : ∀ q : Fin 9, q.val ≠ 0 → LoB (l12Bounds (f0 q) (J0 q) W pe).1 (X0 q))
    (hhi1 : ∀ q : Fin 9, q.val ≠ 0 → HiB (l12Bounds (f1 q) (J1 q) W pe).2 (X1 q))
    (hhi2 : ∀ q : Fin 9, q.val ≠ 0 → HiB (l12Bounds (f2 q) (J2 q) W pe).2 (X2 q))
    (hM : X0 1 ≤ I.1) (hW0 : X0 2 ≤ I.2.1 0)
    (hEv : ∀ v : Fin 3, (l12Bounds (f1 ⟨6 + v.val, by omega⟩) (J1 ⟨6 + v.val, by omega⟩) W pe).2.2 = true →
      (l12Bounds (f2 ⟨6 + v.val, by omega⟩) (J2 ⟨6 + v.val, by omega⟩) W pe).2.2 = true →
      I.2.2.1 v ≤ X1 ⟨6 + v.val, by omega⟩ + X2 ⟨6 + v.val, by omega⟩)
    (hG : 0 ≤ I.1) (hD0 : ∀ i, 0 ≤ I.2.1 i) (hE : ∀ v, I.2.2.1 v ≤ I.2.2.2) (hR : 0 ≤ I.2.2.2)
    (hDlo : LoB D.1 I.2.2.2) (hDhi : HiB D.2 I.2.2.2) :
    RowOK (rowCore 2 D W fcs FJ pe) I := by
  subst hfcs hFJ
  intro hok
  have hok' : D.2.2 = true := hok
  obtain ⟨fDp, vDp⟩ := hDhi hok'
  have z := val_zeroDn_le hz
  set bnd := bndOf W pe [f0, f1, f2] [J0, J1, J2] with hbnd
  have L0 : ∀ q : Fin 9, q.val ≠ 0 → ∀ y, X0 q ≤ y → LoB (lbOf bnd 0 q) y :=
    fun q hq y hy => by rw [(bnd3_get W pe f0 f1 f2 J0 J1 J2 q hq).1]; exact (hlo q hq).mono hy
  have U1 : ∀ q : Fin 9, q.val ≠ 0 → HiB (ubOf bnd 1 q) (X1 q) :=
    fun q hq => by rw [(bnd3_get W pe f0 f1 f2 J0 J1 J2 q hq).2.1]; exact hhi1 q hq
  have U2 : ∀ q : Fin 9, q.val ≠ 0 → HiB (ubOf bnd 2 q) (X2 q) :=
    fun q hq => by rw [(bnd3_get W pe f0 f1 f2 J0 J1 J2 q hq).2.2]; exact hhi2 q hq
  have hMc := clampLo_le hz (L0 1 (by decide) _ hM) hG
  have hW2 := clampLo_le hz (L0 2 (by decide) _ hW0) (hD0 0)
  have hW : ∀ i : Fin 4, isFin (if i.val = 0 then clampLo (lbOf bnd 0 2) else zeroDn) = true ∧
      val (if i.val = 0 then clampLo (lbOf bnd 0 2) else zeroDn) ≤ I.2.1 i := by
    intro i
    split_ifs with h
    · have e : i = 0 := Fin.ext h
      subst e
      exact hW2
    · exact ⟨hz, z.trans (hD0 i)⟩
  have hV := fun v : Fin 3 => clampV_ge ⟨fDp, (hE v).trans vDp⟩
    (vsum_hi (U1 ⟨6 + v.val, by omega⟩ (by show 6 + v.val ≠ 0; omega))
      (U2 ⟨6 + v.val, by omega⟩ (by show 6 + v.val ≠ 0; omega)) fun h1 h2 => by
        rw [(bnd3_get W pe f0 f1 f2 J0 J1 J2 _ (by show 6 + v.val ≠ 0; omega)).2.1] at h1
        rw [(bnd3_get W pe f0 f1 f2 J0 J1 J2 _ (by show 6 + v.val ≠ 0; omega)).2.2] at h2
        exact hEv v h1 h2)
  have hDm : isFin (if D.1.2 = true then D.1.1 else zeroDn) = true ∧
      val (if D.1.2 = true then D.1.1 else zeroDn) ≤ I.2.2.2 := by
    split_ifs with h
    · exact hDlo h
    · exact ⟨hz, z.trans hR⟩
  exact ⟨⟨hMc.1, fun i => (hW i).1, fun v => (hV v).1, fDp, hDm.1⟩, hMc.2, fun i => (hW i).2,
    fun v => (hV v).2, vDp, hDm.2⟩

/-! ## The integrand bounds of one count state on a region -/

theorem bnd_sem (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ}
    (hL : LevelValid L κ c t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {B R : Box α} (hB : GeomBox B)
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R)) (order : Nat) (k : ℕ × ℕ) (j : Fin 9)
    (pe : Bool) :
    LoB (l12Bounds (fcFn L R k j) (hjF L B order k j) (widths R) pe).1
        (∫ q in cbox (boxLo R) (boxHi R), intF κ c t k.1 k.2 j q) ∧
      HiB (l12Bounds (fcFn L R k j) (hjF L B order k j) (widths R) pe).2
        (∫ q in cbox (boxLo R) (boxHi R), intF κ c t k.1 k.2 j q) ∧
      ((l12Bounds (fcFn L R k j) (hjF L B order k j) (widths R) pe).2.2 = true →
        IntegrableOn (intF κ c t k.1 k.2 j) (cbox (boxLo R) (boxHi R))) := by
  have hS : (∀ i, boxLo R i < boxHi R i) →
      Encl (fcFn L R k j) (intF κ c t k.1 k.2 j (ctr (boxLo R) (boxHi R))) ∧
        JSlopes (hjF L B order k j) (intF κ c t k.1 k.2 j) (boxLo R) (boxHi R) ∧
        (pe = true → JLine2 (hjF L B order k j) (intF κ c t k.1 k.2 j) (boxLo R) (boxHi R)) := by
    intro hlt
    have hltB : ∀ i, boxLo B i < boxHi B i := fun i =>
      ((hs i).1.trans_lt (hlt i)).trans_le (hs i).2
    have S := state_sem hAG hH hL hκ hκ1 hB hltB hG order k j
    obtain ⟨hP, hGP⟩ := centre_geom (hB.sub hR hs) fun q hq => hG q (cbox_mono hs hq)
    exact ⟨centre_fc hAG hL hκ hκ1 hP hGP k j (centreBox_ok hR).2.1, S.1.2.mono (cbox_mono hs),
      fun _ => (S.2.mono hs).line2⟩
  exact ⟨l12_lo hR.le (widths_encl hR) hS, l12_hi hR.le (widths_encl hR) hS,
    l12_int hR.le (widths_encl hR) fun hlt => (hS hlt).2.1⟩

/-! ## Identification of the integrands -/

theorem int_obox_congr {a b : Fin 3 → ℝ} {f g : P3 → ℝ} (h : ∀ q ∈ obox a b, f q = g q) :
    ∫ q in cbox a b, f q = ∫ q in cbox a b, g q := by
  rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
  exact setIntegral_congr_fun (measurableSet_obox _ _) h

theorem hF1_mono {κ c t : ℝ} {q : P3} (G : Good κ c t q) {m2 m3 k2 k3 : ℕ} (h2 : m2 ≤ k2)
    (h3 : m3 ≤ k3) : hF κ c t m2 m3 1 q ≤ hF κ c t k2 k3 1 q := by
  simp only [hF, pSumF, fJs_eq G]
  have J := fun ii : Fin 4 => Jg_mono κ c t (cfg q).1 (cfg q).2
    (Nat.add_le_add_right h2 (patOf ii).1) (Nat.add_le_add_right h3 (patOf ii).2)
  have p := fun i => (piF_mem G i).1
  linarith [mul_le_mul_of_nonneg_left (J 0) (p 0), mul_le_mul_of_nonneg_left (J 1) (p 1),
    mul_le_mul_of_nonneg_left (J 2) (p 2), mul_le_mul_of_nonneg_left (J 3) (p 3)]

theorem hF2_mono {κ c t : ℝ} {q : P3} (G : Good κ c t q) {m2 m3 k2 k3 : ℕ} (h2 : m2 ≤ k2)
    (h3 : m3 ≤ k3) : hF κ c t m2 m3 2 q ≤ hF κ c t k2 k3 2 q := by
  simp only [hF, fJs_eq G]
  exact Jg_mono κ c t (cfg q).1 (cfg q).2 (Nat.add_le_add_right h2 _) (Nat.add_le_add_right h3 _)

theorem counts_eq {n2 n3 : ℕ} {a : ℕ × ℕ} (h : (n2, n3) = a) : n2 = a.1 ∧ n3 = a.2 := by
  subst h; exact ⟨rfl, rfl⟩

/-- **One count state**: the integrands of the jets are the column integrands. -/
theorem ident_one {κ c t : ℝ} {B R : Box α} (hB : GeomBox B) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R))
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) {a : ℕ × ℕ}
    (hk : (∀ i, boxLo B i < boxHi B i) → ∀ q ∈ cbox (boxLo B) (boxHi B),
      (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) = a) :
    (colI κ c t (cbox (boxLo R) (boxHi R))).1 =
        ∫ q in cbox (boxLo R) (boxHi R), intF κ c t a.1 a.2 1 q ∧
      (∀ i : Fin 4, (colI κ c t (cbox (boxLo R) (boxHi R))).2.1 i =
        ∫ q in cbox (boxLo R) (boxHi R), intF κ c t a.1 a.2 ⟨2 + i.val, by omega⟩ q) ∧
      (∀ v : Fin 3, (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.1 v =
        ∫ q in cbox (boxLo R) (boxHi R), intF κ c t a.1 a.2 ⟨6 + v.val, by omega⟩ q) := by
  unfold colI
  dsimp only
  by_cases hlt : ∀ i, boxLo R i < boxHi R i
  · have hltB : ∀ i, boxLo B i < boxHi B i := fun i =>
      ((hs i).1.trans_lt (hlt i)).trans_le (hs i).2
    have GR := hB.sub hR hs
    have pt : ∀ q ∈ obox (boxLo R) (boxHi R), Good κ c t q ∧ rho q.1 q.2.1 q.2.2 = rhoF q ∧
        k2c κ c t (cfg q).1 (cfg q).2 = a.1 ∧ k3c κ c t (cfg q).1 (cfg q).2 = a.2 := fun q hq =>
      have hqB := cbox_mono hs (obox_subset_cbox _ _ hq)
      ⟨hG q hqB, rho_eq_rhoF ⟨GR.s0, GR.sr, GR.p0, GR.ppi⟩ hq, counts_eq (hk hltB q hqB)⟩
    refine ⟨int_obox_congr fun q hq => ?_, fun i => int_obox_congr fun q hq => ?_,
      fun v => int_obox_congr fun q hq => ?_⟩
    · obtain ⟨G, er, e2, e3⟩ := pt q hq
      rw [er, GmQ_eq G, e2, e3]; rfl
    · obtain ⟨G, er, e2, e3⟩ := pt q hq
      rw [er, DltQ_eq G (k2c_le G) (k3c_le G) i, e2, e3]; rfl
    · obtain ⟨G, er, e2, e3⟩ := pt q hq
      rw [er, EvQ_eq G (k2c_le G) (k3c_le G) v, e2, e3]; rfl
  · obtain ⟨-, hI⟩ := degenerate hR.le hlt
    simp only [hI]
    exact ⟨trivial, fun _ => trivial, fun _ => trivial⟩

/-- **Two count states**: lower bounds from the state `min(a, b)`, `Ē v_ab` at most the sum over
the two states. -/
theorem ident_two {κ c t : ℝ} {B R : Box α} (hB : GeomBox B) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R))
    (hG : ∀ q ∈ cbox (boxLo B) (boxHi B), Good κ c t q) {a b : ℕ × ℕ}
    (hk : (∀ i, boxLo B i < boxHi B i) → ∀ q ∈ cbox (boxLo B) (boxHi B),
      (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) = a ∨
        (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) = b) :
    (∫ q in cbox (boxLo R) (boxHi R), intF κ c t (min a.1 b.1) (min a.2 b.2) 1 q) ≤
        (colI κ c t (cbox (boxLo R) (boxHi R))).1 ∧
      (∫ q in cbox (boxLo R) (boxHi R), intF κ c t (min a.1 b.1) (min a.2 b.2) 2 q) ≤
        (colI κ c t (cbox (boxLo R) (boxHi R))).2.1 0 ∧
      ∀ v : Fin 3,
        IntegrableOn (intF κ c t a.1 a.2 ⟨6 + v.val, by omega⟩) (cbox (boxLo R) (boxHi R)) →
        IntegrableOn (intF κ c t b.1 b.2 ⟨6 + v.val, by omega⟩) (cbox (boxLo R) (boxHi R)) →
        (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.1 v ≤
          (∫ q in cbox (boxLo R) (boxHi R), intF κ c t a.1 a.2 ⟨6 + v.val, by omega⟩ q) +
            ∫ q in cbox (boxLo R) (boxHi R), intF κ c t b.1 b.2 ⟨6 + v.val, by omega⟩ q := by
  unfold colI
  dsimp only
  by_cases hlt : ∀ i, boxLo R i < boxHi R i
  · have hltB : ∀ i, boxLo B i < boxHi B i := fun i =>
      ((hs i).1.trans_lt (hlt i)).trans_le (hs i).2
    have GR := hB.sub hR hs
    have pt : ∀ q ∈ obox (boxLo R) (boxHi R), Good κ c t q ∧ crd q 1 ≤ crd q 0 ∧
        rho q.1 q.2.1 q.2.2 = rhoF q ∧
        ((k2c κ c t (cfg q).1 (cfg q).2 = a.1 ∧ k3c κ c t (cfg q).1 (cfg q).2 = a.2) ∨
          (k2c κ c t (cfg q).1 (cfg q).2 = b.1 ∧ k3c κ c t (cfg q).1 (cfg q).2 = b.2)) :=
      fun q hq =>
      have hqB := cbox_mono hs (obox_subset_cbox _ _ hq)
      ⟨hG q hqB, (hB.pos q hqB).2, rho_eq_rhoF ⟨GR.s0, GR.sr, GR.p0, GR.ppi⟩ hq,
        (hk hltB q hqB).imp counts_eq counts_eq⟩
    have mins : ∀ q ∈ obox (boxLo R) (boxHi R), min a.1 b.1 ≤ k2c κ c t (cfg q).1 (cfg q).2 ∧
        min a.2 b.2 ≤ k3c κ c t (cfg q).1 (cfg q).2 := by
      intro q hq
      rcases (pt q hq).2.2.2 with ⟨e2, e3⟩ | ⟨e2, e3⟩
      · rw [e2, e3]; exact ⟨min_le_left _ _, min_le_left _ _⟩
      · rw [e2, e3]; exact ⟨min_le_right _ _, min_le_right _ _⟩
    have nn : ∀ j : Fin 9, 0 ≤ᵐ[volume.restrict (obox (boxLo R) (boxHi R))]
        intF κ c t (min a.1 b.1) (min a.2 b.2) j :=
      fun j => (ae_restrict_iff' (measurableSet_obox _ _)).2
        (Filter.Eventually.of_forall fun q hq => intF_nonneg (pt q hq).1 (pt q hq).2.1 j)
    refine ⟨?_, ?_, fun v ha hb => ?_⟩
    · rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
      refine integral_mono_of_nonneg (nn 1) (integrable_rho_GmQ κ c t).integrableOn
        ((ae_restrict_iff' (measurableSet_obox _ _)).2 (Filter.Eventually.of_forall fun q hq => ?_))
      obtain ⟨G, h1, er, -⟩ := pt q hq
      dsimp only
      rw [er, GmQ_eq G]
      exact mul_le_mul_of_nonneg_left (hF1_mono G (mins q hq).1 (mins q hq).2)
        (rhoF_nonneg G.r3 h1)
    · rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
      refine integral_mono_of_nonneg (nn 2) (integrable_rho_DltQ κ c t _ _).integrableOn
        ((ae_restrict_iff' (measurableSet_obox _ _)).2 (Filter.Eventually.of_forall fun q hq => ?_))
      obtain ⟨G, h1, er, -⟩ := pt q hq
      have e : DltQ κ c t q (wIdx 0).1 (wIdx 0).2 =
          hF κ c t (k2c κ c t (cfg q).1 (cfg q).2) (k3c κ c t (cfg q).1 (cfg q).2) 2 q :=
        DltQ_eq G (k2c_le G) (k3c_le G) 0
      dsimp only
      rw [er, e]
      exact mul_le_mul_of_nonneg_left (hF2_mono G (mins q hq).1 (mins q hq).2)
        (rhoF_nonneg G.r3 h1)
    · have ha' := ha.mono_set (obox_subset_cbox _ _)
      have hb' := hb.mono_set (obox_subset_cbox _ _)
      rw [← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox,
        ← integral_add ha' hb']
      refine setIntegral_mono_on (integrable_rho_EvQ κ c t _ _).integrableOn (ha'.add hb')
        (measurableSet_obox _ _) fun q hq => ?_
      obtain ⟨G, h1, er, hc⟩ := pt q hq
      rw [er, EvQ_eq G (k2c_le G) (k3c_le G) v]
      have r0 := rhoF_nonneg G.r3 h1
      have pa := (hF_mem G a.1 a.2 ⟨6 + v.val, by omega⟩).1
      have pb := (hF_mem G b.1 b.2 ⟨6 + v.val, by omega⟩).1
      show rhoF q * hF κ c t _ _ _ q ≤ rhoF q * hF κ c t a.1 a.2 _ q + rhoF q * hF κ c t b.1 b.2 _ q
      rcases hc with ⟨e2, e3⟩ | ⟨e2, e3⟩
      · rw [e2, e3]; nlinarith [mul_nonneg r0 pb]
      · rw [e2, e3]; nlinarith [mul_nonneg r0 pa]
  · obtain ⟨-, hI⟩ := degenerate hR.le hlt
    simp only [hI]
    exact ⟨le_rfl, le_rfl, fun _ _ _ => by norm_num⟩

/-! ## `boundsBox` -/

theorem bool_nor3 {a b c d : Bool} (h : ¬ ((!(a && b) || c || d) = true)) :
    a = true ∧ b = true ∧ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **The rows of `boundsBox`**: on a cell with `GeomBox`, the row of every region `k < nreg`
satisfies `RowOK` for the closed box of the region. -/
theorem boundsBox_sound (hz : isFin (zeroDn : α) = true) (hAG : TriAGHyp α) (hH : TriHessHyp α)
    {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1)
    {B : Box α} (hB : GeomBox B) (nreg : Nat) :
    ∃ f : Fin 5 → MRow α, (boundsBox L B nreg).1 = ((List.finRange 5).filter (·.val < nreg)).map f ∧
      ∀ k : Fin 5, k.val < nreg →
        RowOK (f k) (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) := by
  have hκ : 0 < κ := by linarith
  have zrow : ∀ k : Fin 5, k.val < nreg →
      RowOK (row0 (dkOf L B nreg k)) (colI κ c t (cbox (boxLo (regions B k)) (boxHi (regions B k)))) :=
    fun k hk => row0_ok hz (colI_G_nonneg κ c t _) (colI_D_nonneg κ c t _) (colI_E_le_R κ c t _)
      (colI_R_nonneg κ c t _) (dkOf_ok hz hB hk).1 (dkOf_ok hz hB hk).2
  rw [boundsBox_eq]
  dsimp only
  by_cases h1 : (!((w2Range L B).ok && (w3Range L B).ok) || le (w2Range L B).hi zeroDn ||
      le (w3Range L B).hi zeroDn) = true
  · rw [if_pos h1]; exact ⟨_, rfl, zrow⟩
  rw [if_neg h1]
  by_cases h2 : (!(isPos (w2Range L B).lo && isPos (w3Range L B).lo) ||
      !(((Ival.point B.r3lo).sub (Ival.point B.shi)).ok &&
        isPos ((Ival.point B.r3lo).sub (Ival.point B.shi)).lo) ||
      le B.slo zeroDn && le B.phlo zeroDn) = true
  · rw [if_pos h2]; exact ⟨_, rfl, zrow⟩
  rw [if_neg h2]
  by_cases h3 : (decide ((countStates L B).length ≥ 3) || decide ((countStates L B).length = 0)) = true
  · rw [if_pos h3]; exact ⟨_, rfl, zrow⟩
  rw [if_neg h3]
  refine ⟨_, rfl, fun k hk => ?_⟩
  -- the ranges of `w₂`, `w₃`, `r₂`
  obtain ⟨hw2, hw3, -⟩ := bool_nor3 h1
  obtain ⟨hp2, hp3, hr2⟩ := bool_nor3 h2
  simp only [Bool.not_eq_false', Bool.and_eq_true] at hr2
  have hr2' : val B.shi < val B.r3lo := by
    have E := ((Encl.point B.r3lo).sub (Encl.point B.shi)) hr2.1
    have := (isPos_sound hr2.2).2
    linarith [E.2.2.1]
  have hG := good_of_ranges hL hκ hκ1 hB hr2' hw2 (isPos_sound hp2).2.le hw3 (isPos_sound hp3).2.le
  obtain ⟨hR, hs⟩ := regions_ok hB.ok k
  have hD := dkOf_ok (κ := κ) (c := c) (t := t) hz hB (L := L) hk
  have cm := fun hlt q hq => count_mem hL hκh hκ1 hB hlt hG (q := q) hq
  have hcI := fcOf_eq (L := L) (B := B) (nreg := nreg)
  generalize hst : countStates L B = st at h3 cm ⊢
  rcases st with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · simp at h3
  · -- one count state
    refine rowCore_one_ok hz ((hcI [a] hk).trans (centreInt_one L _ a)) (boxJets_one L B _ a)
      (X := fun j => ∫ q in cbox (boxLo (regions B k)) (boxHi (regions B k)), intF κ c t a.1 a.2 j q)
      (fun q _ => (bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ a q _).1)
      (fun q _ => (bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ a q _).2.1)
      (ident_one hB hR hs hG fun hlt q hq => List.mem_singleton.1 (cm hlt q hq)).1
      (ident_one hB hR hs hG fun hlt q hq => List.mem_singleton.1 (cm hlt q hq)).2.1
      (ident_one hB hR hs hG fun hlt q hq => List.mem_singleton.1 (cm hlt q hq)).2.2
      (colI_G_nonneg κ c t _) (colI_D_nonneg κ c t _) (colI_E_le_R κ c t _) (colI_R_nonneg κ c t _)
      hD.1 hD.2
  · -- two count states
    have hk2 : (∀ i, boxLo B i < boxHi B i) → ∀ q ∈ cbox (boxLo B) (boxHi B),
        (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) = a ∨
          (k2c κ c t (cfg q).1 (cfg q).2, k3c κ c t (cfg q).1 (cfg q).2) = b := fun hlt q hq => by
      have := cm hlt q hq
      simpa using this
    have I2 := ident_two hB hR hs hG hk2
    refine rowCore_two_ok hz ((hcI _ hk).trans (centreInt_three L _ _ a b))
      (boxJets_three L B _ _ a b)
      (X0 := fun j => ∫ q in cbox (boxLo (regions B k)) (boxHi (regions B k)),
        intF κ c t (min a.1 b.1) (min a.2 b.2) j q)
      (X1 := fun j => ∫ q in cbox (boxLo (regions B k)) (boxHi (regions B k)), intF κ c t a.1 a.2 j q)
      (X2 := fun j => ∫ q in cbox (boxLo (regions B k)) (boxHi (regions B k)), intF κ c t b.1 b.2 j q)
      (fun q _ => (bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ (min a.1 b.1, min a.2 b.2) q _).1)
      (fun q _ => (bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ a q _).2.1)
      (fun q _ => (bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ b q _).2.1)
      I2.1 I2.2.1
      (fun v h1 h2 => I2.2.2 v ((bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ a _ _).2.2 h1)
        ((bnd_sem hAG hH hL hκ hκ1 hB hG hR hs _ b _ _).2.2 h2))
      (colI_G_nonneg κ c t _) (colI_D_nonneg κ c t _) (colI_E_le_R κ c t _) (colI_R_nonneg κ c t _)
      hD.1 hD.2
  · simp at h3

end MainCell

end

end Gap2

end TSPConstantL2
