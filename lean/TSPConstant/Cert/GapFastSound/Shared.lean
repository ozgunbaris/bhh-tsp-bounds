/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapSound.Cell
import TSPCheck.Lower.GapFast

/-!
# Soundness of the fast gap check: the shared tables of a slice

Helper module of WP-N7b: the tables of `TSPCheck.GapFast.mkTab` return the values of their
entries (`entLook_ofFn`, `mkTab_cor`); a ring of a slice adds to every started cell the term of
its ring in the reference form (`ringStep_eq`, `ringLoop_eq`, `loopAcc_eq`); the number of rings
of a cell is the number of rings from `a` to `s'` plus that of the slice (`findL_shift`); hence
the shared computation of a slice equals the reference computation `contribF` cell by cell
(`sliceContribs_eq`). These are equalities of the computed values; no real number is involved.
-/

namespace TSPConstant

namespace WP_N7b

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions TSPCheck.GapFast WP_N7

variable {α : Type} [DirArith α]

/-! ## Lookups in the shared tables -/

theorem entLook_ofFn (g : GapGrid) (C : Ctx α) (e0 N e : ℕ) :
    entLook g C e0 (Array.ofFn (n := N) fun q => Thunk.mk fun _ => entOf g C (e0 + q)) e =
      entOf g C e := by
  unfold entLook
  split_ifs with h
  · simp only [Array.getElem_ofFn, Thunk.get]
    congr 1
    omega
  · rfl

theorem mkTab_cor (g : GapGrid) (ξN sN xl : ℤ) (bx : Box) (i ii jj : ℕ) :
    (mkTab g ξN sN xl bx i : Tab α).cor g ii jj =
      cornerPair (mkCtx g ξN sN xl i) (entOf g (mkCtx g ξN sN xl i) ii)
        (entOf g (mkCtx g ξN sN xl i) jj) := by
  unfold Tab.cor mkTab
  dsimp only
  split_ifs with h1 h2
  · simp only [Array.getElem_ofFn, Thunk.get, entLook_ofFn]
    congr 2 <;> omega
  · simp only [entLook_ofFn]
  · simp only [entLook_ofFn]

theorem tabAt_ofFn (g : GapGrid) (ξN sN xl : ℤ) (bx : Box) (i : ℕ) :
    tabAt g ξN sN xl bx (Array.ofFn (n := nBins g) fun i => (mkTab g ξN sN xl bx i : Tab α)) i =
      mkTab g ξN sN xl bx i := by
  unfold tabAt
  split_ifs with h
  · simp only [Array.getElem_ofFn]
  · rfl

/-- The shared tables give the reference bin of a cell of the slice. -/
theorem binOfTab_eq (g : GapGrid) (ξN : ℤ) (bx : Box) (x : Cell) (l i : ℕ) :
    binOfTab g (mkTab g ξN (edge g x.2.2) (edge g x.1 + (l : ℤ) * hN g) bx i : Tab α) x =
      binIvF g x ξN l i := by
  unfold binOfTab binIvF
  simp only [mkTab_cor]

/-! ## The rings of a slice -/

/-- The term of the ring `l` of the cell `x` in `nbarIvF`. -/
def ringTerm (g : GapGrid) (ξN : ℤ) (x : Cell) (l : ℕ) : Ival α :=
  (ringW g (edge g x.1 + (l : ℤ) * hN g)).mul (Ival.sum (fun i => binIvF g x ξN l i) 0 (nBins g))

/-- The effect of the ring `il` on the state of one cell. -/
def stepCell (g : GapGrid) (ξN : ℤ) (il : ℕ) (p : Cell × Ival α) : Cell × Ival α :=
  if p.1.1 * nBins g ≤ il then (p.1, p.2.add (ringTerm g ξN p.1 (il - p.1.1 * nBins g))) else p

theorem edge_eq_mul (g : GapGrid) (hg : gridOk g = true) (i : ℕ) :
    edge g i = ((i * nBins g : ℕ) : ℤ) * hN g := by
  unfold edge
  rw [uC_eq hg]
  push_cast
  ring

theorem ringStep_eq (g : GapGrid) (hg : gridOk g = true) (ξN : ℤ) (k : ℕ) (bx : Box) (il : ℕ)
    (st : List (Cell × Ival α)) (hst : ∀ p ∈ st, p.1.2.2 = k) :
    ringStep g ξN (edge g k) bx il st = st.map (stepCell g ξN il) := by
  unfold ringStep
  dsimp only
  simp only [tabAt_ofFn]
  refine List.map_congr_left fun p hp => ?_
  unfold stepCell ringTerm
  split_ifs with h
  · have e : ((il : ℕ) : ℤ) * hN g = edge g p.1.1 + ((il - p.1.1 * nBins g : ℕ) : ℤ) * hN g := by
      rw [edge_eq_mul g hg, ← add_mul]
      congr 1
      push_cast [Nat.cast_sub h]
      ring
    rw [e, ← hst p hp]
    simp only [binOfTab_eq]
  · rfl

/-- The rings `il, …, il + n - 1` applied to the sum `acc` of the cell `x`. -/
def loopAcc (g : GapGrid) (ξN : ℤ) (x : Cell) : ℕ → ℕ → Ival α → Ival α
  | _, 0, acc => acc
  | il, n + 1, acc => loopAcc g ξN x (il + 1) n (stepCell g ξN il (x, acc)).2

theorem stepCell_fst (g : GapGrid) (ξN : ℤ) (il : ℕ) (p : Cell × Ival α) :
    (stepCell g ξN il p).1 = p.1 := by
  unfold stepCell
  split_ifs <;> rfl

theorem ringLoop_eq (g : GapGrid) (hg : gridOk g = true) (ξN : ℤ) (k : ℕ) (bx : Box) :
    ∀ (n il : ℕ) (st : List (Cell × Ival α)), (∀ p ∈ st, p.1.2.2 = k) →
      ringLoop g ξN (edge g k) bx il n st = st.map fun p => (p.1, loopAcc g ξN p.1 il n p.2) := by
  intro n
  induction n with
  | zero =>
    intro il st _
    simp [ringLoop, loopAcc]
  | succ n ih =>
    intro il st hst
    simp only [ringLoop]
    rw [ringStep_eq g hg ξN k bx il st hst, ih (il + 1) _ (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [stepCell_fst]
      exact hst q hq), List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, stepCell_fst, loopAcc]

theorem sumLoop_succ (f : ℕ → Ival α) :
    ∀ (n i : ℕ) (acc : Ival α),
      Ival.sumLoop f i (n + 1) acc = (Ival.sumLoop f i n acc).add (f (i + n))
  | 0, i, acc => rfl
  | n + 1, i, acc => by
    rw [Ival.sumLoop, sumLoop_succ f n (i + 1), Ival.sumLoop]
    congr 2
    omega

theorem sumLoop_succ0 (f : ℕ → Ival α) (n : ℕ) (acc : Ival α) :
    Ival.sumLoop f 0 (n + 1) acc = (Ival.sumLoop f 0 n acc).add (f n) := by
  rw [sumLoop_succ, zero_add]

theorem loopAcc_eq (g : GapGrid) (ξN : ℤ) (x : Cell) :
    ∀ (n il : ℕ),
      loopAcc g ξN x il n (Ival.sumLoop (ringTerm g ξN x) 0 (il - x.1 * nBins g) Ival.zero) =
        Ival.sumLoop (ringTerm g ξN x) 0 (il + n - x.1 * nBins g) (Ival.zero : Ival α)
  | 0, il => rfl
  | n + 1, il => by
    simp only [loopAcc, stepCell]
    split_ifs with h
    · rw [← sumLoop_succ0, show il - x.1 * nBins g + 1 = il + 1 - x.1 * nBins g by omega,
        loopAcc_eq g ξN x n (il + 1)]
      congr 1
      omega
    · rw [show il - x.1 * nBins g = il + 1 - x.1 * nBins g by omega, loopAcc_eq g ξN x n (il + 1)]
      congr 1
      omega

/-! ## The number of rings -/

theorem findLLoop_shift (κ c : α) (g : GapGrid) (aN sN ξN tN : ℤ) (d : ℕ)
    (hd : aN + (d : ℤ) * hN g = sN) :
    ∀ (f t : ℕ), findLLoop κ c g aN ξN tN f (d + t) = d + findLLoop κ c g sN ξN tN f t
  | 0, t => rfl
  | f + 1, t => by
    simp only [findLLoop]
    have e : aN + ((d + t : ℕ) : ℤ) * hN g = sN + (t : ℤ) * hN g := by
      push_cast
      rw [← hd]
      ring
    rw [e]
    split_ifs
    · rfl
    · rw [show d + t + 1 = d + (t + 1) by omega]
      exact findLLoop_shift κ c g aN sN ξN tN d hd f (t + 1)

/-- `ρ̄` is the same for all cells of a slice: the number of rings of the cell `x` of the slice
`k` is the number of rings from `a` to `s'` plus the number of rings beyond `s'`. -/
theorem findL_shift (κ c : α) (g : GapGrid) (hg : gridOk g = true) (ξN : ℤ) (x : Cell) (k : ℕ)
    (hx : x.1 ≤ k + 1) :
    findL κ c g (edge g x.1) ξN (edge g (k + 1)) =
      (k + 1) * nBins g - x.1 * nBins g + findL κ c g (edge g (k + 1)) ξN (edge g (k + 1)) := by
  have hh := hN_pos g
  have hd : edge g x.1 + (((k + 1) * nBins g - x.1 * nBins g : ℕ) : ℤ) * hN g =
      edge g (k + 1) := by
    rw [edge_eq_mul g hg, edge_eq_mul g hg, ← add_mul]
    congr 1
    have : x.1 * nBins g ≤ (k + 1) * nBins g := Nat.mul_le_mul_right _ hx
    push_cast [Nat.cast_sub this]
    ring
  unfold findL
  have e1 : ((edge g (k + 1) - edge g x.1) / hN g).toNat = (k + 1) * nBins g - x.1 * nBins g := by
    rw [← hd, add_sub_cancel_left, Int.mul_ediv_cancel _ hh.ne', Int.toNat_natCast]
  have e2 : ((edge g (k + 1) - edge g (k + 1)) / hN g).toNat = 0 := by simp
  rw [e1, e2, ← findLLoop_shift κ c g _ _ ξN _ _ hd, add_zero]

/-! ## The contributions of a slice -/

theorem foldl_min_le {β : Type} (f : β → ℕ) : ∀ (l : List β) (m : ℕ),
    l.foldl (fun m y => min m (f y)) m ≤ m ∧ ∀ y ∈ l, l.foldl (fun m y => min m (f y)) m ≤ f y
  | [], _ => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | y :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_min_le f l (min m (f y))
    simp only [List.foldl_cons]
    refine ⟨h1.trans (min_le_left _ _), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h1.trans (min_le_right _ _)
    · exact h2 z hz

/-- **The shared computation of a slice equals the reference computation cell by cell**: for
cells of the slice `k` with `a < s'`, `sliceContribs` gives `contribF` of every cell. -/
theorem sliceContribs_eq (κ c : α) (g : GapGrid) (hg : gridOk g = true) (ξN : ℤ) (k : ℕ)
    (cs : List Cell) (hcs : ∀ x ∈ cs, x.2.2 = k ∧ x.1 ≤ k) :
    sliceContribs κ c g ξN k cs = cs.map fun x => (x, contribF κ c g x ξN) := by
  cases cs with
  | nil => rfl
  | cons x0 rest =>
    have hmin := foldl_min_le (fun y : Cell => y.1 * nBins g) (x0 :: rest) (x0.1 * nBins g)
    unfold sliceContribs
    dsimp only
    rw [ringLoop_eq g hg ξN k _ _ _ _ (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hcs q hq).1), List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hxk, hx1⟩ := hcs x hx
    have hst := hmin.2 x hx
    set ilS := (x0 :: rest).foldl (fun m y => min m (y.1 * nBins g)) (x0.1 * nBins g) with hilS
    set m := findL κ c g (edge g (k + 1)) ξN (edge g (k + 1)) with hm
    have hle : x.1 * nBins g ≤ (k + 1) * nBins g := Nat.mul_le_mul_right _ (by omega)
    have h0 : (Ival.zero : Ival α) =
        Ival.sumLoop (ringTerm g ξN x) 0 (ilS - x.1 * nBins g) Ival.zero := by
      rw [Nat.sub_eq_zero_of_le hst]
      rfl
    have hL : findL κ c g (edge g x.1) ξN (edge g (x.2.2 + 1)) =
        (k + 1) * nBins g + m - x.1 * nBins g := by
      rw [hxk, findL_shift κ c g hg ξN x k (by omega)]
      omega
    simp only [Function.comp]
    rw [h0, loopAcc_eq, show ilS + ((k + 1) * nBins g + m - ilS) = (k + 1) * nBins g + m by omega]
    unfold contribF nbarIvF
    rw [hL, hxk]
    rfl

end WP_N7b

end TSPConstant
