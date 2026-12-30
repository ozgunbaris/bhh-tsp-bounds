/-
Lookahead package, driver with copies (23 December 2026, for the run of the 6 x 10 shard). Core Lean only.

The tasks of `iterateY` and `checkParY` read one loop structure `D : YData`. Lean counts the references to an
object that several threads can see with atomic operations, so the tasks slow each other down: on the grid 3 x 4
one sweep in 80 tasks used more than ten times the processor time of one sweep in 2 tasks. Here every task first
rebuilds its own copy of `D` (`cpY`), whose reference counts are local. A copy equals the original (`cpY_eq`), so the
check is `checkParY` (`checkParYc_eq`). The cost tables are computed with one task per row (`setupYp_eq`) and the soundness proof of the package applies unchanged
(`certifyYc_sound`). No proof reads the sweeps.
-/
import TSPCheck3.Upper.SweepY

namespace TSPCheck3.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-! ## Copies -/

/-- A rebuilt array. -/
def cpA (a : Array Nat) : Array Nat := a.foldl (fun b x => b.push x) #[]

/-- A rebuilt list. -/
def cpL (l : List Nat) : List Nat := l.foldr (fun x y => x :: y) []

/-- A rebuilt array of arrays. -/
def cpAA (a : Array (Array Nat)) : Array (Array Nat) := a.foldl (fun b x => b.push (cpA x)) #[]

/-- A rebuilt array of arrays of arrays. -/
def cpAAA (a : Array (Array (Array Nat))) : Array (Array (Array Nat)) :=
  a.foldl (fun b x => b.push (cpAA x)) #[]

/-- A rebuilt array of lists. -/
def cpAL (a : Array (List Nat)) : Array (List Nat) := a.foldl (fun b x => b.push (cpL x)) #[]

/-- Pushing the entries of `a` one after the other rebuilds `a`. -/
theorem foldl_push_self {α : Type} (a : Array α) : a.foldl (fun b x => b.push x) #[] = a := by
  have h : ∀ (l : List α) (b : Array α), l.foldl (fun b x => b.push x) b = b ++ l.toArray := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons x l ih => intro b; simp [ih]
  rw [← Array.foldl_toList, h]
  simp

theorem cpA_eq (a : Array Nat) : cpA a = a := foldl_push_self a

theorem cpL_eq (l : List Nat) : cpL l = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [cpL, List.foldr_cons] at ih ⊢; rw [ih]

theorem cpAA_eq (a : Array (Array Nat)) : cpAA a = a := by
  simp only [cpAA, cpA_eq]; exact foldl_push_self a

theorem cpAAA_eq (a : Array (Array (Array Nat))) : cpAAA a = a := by
  simp only [cpAAA, cpAA_eq]; exact foldl_push_self a

theorem cpAL_eq (a : Array (List Nat)) : cpAL a = a := by
  simp only [cpAL, cpL_eq]; exact foldl_push_self a

/-- A rebuilt copy of the loop data of phase 1. -/
def cpInst (I : Inst) : Inst :=
  { w := I.w, F := I.F, Ng := I.Ng, Ny := I.Ny, P := I.P, NL := I.NL, NC := I.NC, nch := I.nch
    chPtr := cpA I.chPtr, chNext := cpA I.chNext, rowB := cpA I.rowB, winC := cpAL I.winC
    tbl := cpAAA I.tbl, rad := cpL I.rad }

theorem cpInst_eq (I : Inst) : cpInst I = I := by
  cases I; simp [cpInst, cpA_eq, cpAL_eq, cpAAA_eq, cpL_eq]

/-- A rebuilt copy of the loop data with the spur. -/
def cpSInst (S : SInst) : SInst :=
  { I := cpInst S.I, spur := cpA S.spur, ke := S.ke, rtR := cpA S.rtR, rtC := cpA S.rtC, thS := cpA S.thS
    Nth := S.Nth }

theorem cpSInst_eq (S : SInst) : cpSInst S = S := by
  cases S; simp [cpSInst, cpInst_eq, cpA_eq]

/-- **A rebuilt copy of the loop data of this package.** -/
def cpY (D : YData) : YData :=
  { S := cpSInst D.S, nLY := D.nLY, r := D.r, Nh := D.Nh, K := D.K, tblC := cpAAA D.tblC, tblF := cpAAA D.tblF }

/-- The copy equals the original. -/
theorem cpY_eq (D : YData) : cpY D = D := by
  cases D; simp [cpY, cpSInst_eq, cpAAA_eq]

/-! ## The cost tables, one task per row -/

/-- `Array.map` over `[0, n)` with one task per entry. -/
def mapTasks {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  ((Array.range n).map fun g => Task.spawn fun _ => f g).map Task.get

theorem mapTasks_eq {α : Type} (n : Nat) (f : Nat → α) : mapTasks n f = (Array.range n).map f := by
  unfold mapTasks
  rw [Array.map_map]
  rfl

/-- `classTables` with one task per row. -/
def classTablesP (Y : YInst) : Array (Array (Array Nat)) :=
  let w := Y.base.aut.w
  (Array.range (w + 1)).map fun k =>
    if 1 ≤ k ∧ k < w then
      let P := Y.spanP k
      mapTasks (P.Ng ^ k) fun g => costRow (classData P) P.Ng P.Ny P.m k g
    else #[]

/-- `fineTables` with one task per row. -/
def fineTablesP (Y : YInst) : Array (Array (Array Nat)) :=
  let w := Y.base.aut.w
  (Array.range (w + 1)).map fun k =>
    if 1 ≤ k then
      let P := Y.spanP k
      mapTasks (P.Ng ^ k) fun g => fineRow (classData P) P.Ng P.Ny P.m Y.r k g
    else #[]

theorem classTablesP_eq (Y : YInst) : classTablesP Y = classTables Y := by
  unfold classTablesP classTables
  simp only [mapTasks_eq]

theorem fineTablesP_eq (Y : YInst) : fineTablesP Y = fineTables Y := by
  unfold fineTablesP fineTables
  simp only [mapTasks_eq]

/-- `setupY` with the cost tables computed in parallel. -/
def setupYp (Y : YInst) : YData :=
  let P := Y.base
  let rt := rowTable (spurData P) P
  let K := P.Ntheta + 1
  { S := { I := setupInstY P, spur := P.aut.spurTo, ke := P.ke
           rtR := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).1
           rtC := (Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).2
           thS := thetaScaled P, Nth := P.Ntheta }
    nLY := Y.nLY, r := Y.r, Nh := P.Ny / Y.nLY, K := Y.r * P.Ng * P.Ny
    tblC := classTablesP Y, tblF := fineTablesP Y }

theorem setupYp_eq (Y : YInst) : setupYp Y = setupY Y := by
  unfold setupYp setupY
  simp only [classTablesP_eq, fineTablesP_eq]

/-! ## The sweeps, each task with its own copy -/

/-- `sweepParPY` with one copy of `D` per task. -/
def sweepParPYc (D : YData) (ly : LayoutY) (plans : List (Nat × Nat × RunPlan)) (V : ByteArray)
    (shift : Nat) : ByteArray × Nat × Bool :=
  let tasks := plans.map fun p =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepLPY (cpY D) ly p.2.2 V shift p.1 (p.2.1 - p.1)
        (zeroBytes (4 * (ly.nLY * p.2.2.total)), 2 ^ 40, p.2.2.ok)
  let res := tasks.map Task.get
  let W := (plans.zip res).foldl (fun W pr => placePY ly.nLY pr.1.2.2 pr.2.1 W)
    (zeroBytes (4 * ly.size))
  (W, res.foldl (fun mn r => if r.2.1 < mn then r.2.1 else mn) (2 ^ 40), res.all fun r => r.2.2)

/-- `iterGoPY` with the sweeps `sweepParPYc`. -/
def iterGoPYc (D : YData) (ly : LayoutY) (plans : List (Nat × Nat × RunPlan)) :
    Nat → ByteArray → Nat → Bool → ByteArray × Nat × Bool
  | 0, V, shift, ok => (V, shift, ok)
  | k + 1, V, shift, ok =>
    let r := sweepParPYc D ly plans V shift
    iterGoPYc D ly plans k r.1 r.2.1 (ok && r.2.2)

/-- `iterateY` with the sweeps `sweepParPYc`. -/
def iterateYc (D : YData) (ly : LayoutY) (sweeps T : Nat) : ByteArray × Bool :=
  let plans := plansOf D.S ly.lay T
  let r := iterGoPYc D ly plans sweeps (zeroBytes (4 * ly.size)) 0 (plansOk D.S.I.NL ly.lay plans)
  (r.1, r.2.2)

/-! ## The check, each task with its own copy -/

/-- `checkParY` with one copy of `D` per task. -/
def checkParYc (D : YData) (ly : LayoutY) (Vst : ByteArray) (G T : Nat) : Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkLowY (cpY D) ly Vst G (chunkLo D.S.I.NL T t) (chunkHi D.S.I.NL T t - chunkLo D.S.I.NL T t)
  tasks.all Task.get

/-- The check with copies is the check. -/
theorem checkParYc_eq (D : YData) (ly : LayoutY) (Vst : ByteArray) (G T : Nat) :
    checkParYc D ly Vst G T = checkParY D ly Vst G T := by
  unfold checkParYc checkParY
  simp only [cpY_eq]

/-- `certifyY` with copies: value iteration, then the check of every state of the full table. -/
def certifyYc (Y : YInst) (ly : LayoutY) (sweeps tasks gNum : Nat) : Bool :=
  if setupYOk Y then
    let D := setupYp Y
    checkParYc D ly (iterateYc D ly sweeps tasks).1 gNum tasks
  else false

/-- **A passed `certifyYc` gives a stored table that passes the check `checkParY`.** -/
theorem certifyYc_sound {Y : YInst} {ly : LayoutY} {sweeps tasks gNum : Nat}
    (h : certifyYc Y ly sweeps tasks gNum = true) :
    setupYOk Y = true ∧ ∃ V : ByteArray, checkParY (setupY Y) ly V gNum tasks = true := by
  unfold certifyYc at h
  split at h
  · next hok => exact ⟨hok, _, by simp only [checkParYc_eq, setupYp_eq] at h; exact h⟩
  · exact absurd h (by simp)

end TSPCheck3.Upper
