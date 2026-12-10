/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Atoms
import TSPConstant.Num.GammaSound
import TSPConstant.Geom.MCell

/-!
# Soundness of the sum over the count vectors of a cell

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: the sum of `Ψ`
(paper:2330-2333) at one sign pattern. `phiRec_lo` and `phiRec_hi` show that `Mbar.phiRec`
bounds the real recursion `phiR`; `phiR_eq` shows that `phiR` is the sum `sumF` over the count
vectors within the capacities, and `sumF_inner` that this sum is the inner sum `WP_N8.inner` of
`MDisks.Psi`, through the bijection `atomSet` of the seven atoms with the nonempty subsets of
the three sites.
-/

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Mbar Elem

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-! ## The sum over the count vectors -/

/-- The real number that `Mbar.phiRec` bounds: the same recursion over the atoms. -/
def phiR (G : ℕ → ℝ) : List ((Bool × Bool × Bool) × ℝ) → ℤ → ℤ → ℤ → ℕ → ℝ → ℝ
  | [], _, _, _, cnt, prod => prod * G cnt
  | (msk, a) :: rest, c1, c2, c3, cnt, prod =>
    let fits := fun (x : ℤ) => (!msk.1 || decide (x ≤ c1)) && (!msk.2.1 || decide (x ≤ c2)) &&
      (!msk.2.2 || decide (x ≤ c3))
    let sub := fun (x : ℤ) (c : ℤ) (b : Bool) => if b then c - x else c
    phiR G rest c1 c2 c3 cnt prod +
      ((if fits 1 then
        phiR G rest (sub 1 c1 msk.1) (sub 1 c2 msk.2.1) (sub 1 c3 msk.2.2) (cnt + 1) (prod * a)
      else 0) +
      (if fits 2 then
        phiR G rest (sub 2 c1 msk.1) (sub 2 c2 msk.2.1) (sub 2 c3 msk.2.2) (cnt + 2)
          (prod * (a * a / 2))
      else 0))

theorem lo_zero (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧
    DirArithModel.val (DirArith.zeroDn : α) = 0) : Lo ((DirArith.zeroDn : α), true) 0 :=
  fun _ => ⟨hz.1, hz.2.le⟩

theorem hi_zero (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧
    DirArithModel.val (DirArith.zeroDn : α) = 0) : Hi ((DirArith.zeroDn : α), true) 0 :=
  fun _ => ⟨hz.1, hz.2.ge⟩

theorem lo_ite {b : Bool} {x y : α × Bool} {X Y : ℝ} (hx : Lo x X) (hy : Lo y Y) :
    Lo (if b then x else y) (if b then X else Y) := by
  cases b <;> simpa

theorem hi_ite {b : Bool} {x y : α × Bool} {X Y : ℝ} (hx : Hi x X) (hy : Hi y Y) :
    Hi (if b then x else y) (if b then X else Y) := by
  cases b <;> simpa

/-- **Lower bound of the recursion**: `phiRec true` is a lower bound of `phiR`. -/
theorem phiRec_lo (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧
    DirArithModel.val (DirArith.zeroDn : α) = 0) {G : List (α × Bool)} {Gr : ℕ → ℝ}
    (hG : ∀ n, Lo (G.getD n (DirArith.zeroDn, false)) (Gr n)) (hGn : ∀ n, 0 ≤ Gr n) :
    ∀ (l : List ((Bool × Bool × Bool) × (α × Bool))) (lr : List ((Bool × Bool × Bool) × ℝ)),
      List.Forall₂ (fun p q => p.1 = q.1 ∧ Lo p.2 q.2 ∧ 0 ≤ q.2) l lr →
      ∀ (c1 c2 c3 : ℤ) (cnt : ℕ) (prod : α × Bool) (P : ℝ), Lo prod P → 0 ≤ P →
        Lo (phiRec true G l c1 c2 c3 cnt prod) (phiR Gr lr c1 c2 c3 cnt P) := by
  intro l
  induction l with
  | nil =>
    intro lr h c1 c2 c3 cnt prod P hp hP
    cases h
    simp only [phiRec, phiR, ↓reduceIte]
    exact lo_mul hp (hG cnt) hP (hGn cnt)
  | cons x rest ih =>
    intro lr h c1 c2 c3 cnt prod P hp hP
    cases h with
    | cons hx hrest =>
      rename_i y lr'
      obtain ⟨msk, a⟩ := x
      obtain ⟨msk', ar⟩ := y
      obtain ⟨rfl, ha, har⟩ := hx
      simp only [phiRec, phiR, ↓reduceIte]
      refine lo_add (ih _ hrest _ _ _ _ _ _ hp hP) (lo_add ?_ ?_)
      · exact lo_ite (ih _ hrest _ _ _ _ _ _ (lo_mul hp ha hP har) (mul_nonneg hP har)) (lo_zero hz)
      · refine lo_ite ?_ (lo_zero hz)
        · have h2 : Lo (divNatLo (mulLo a a) 2) (ar * ar / 2) := by
            simpa using lo_divNat (lo_mul ha ha har har) (mul_nonneg har har) two_pos
          exact ih _ hrest _ _ _ _ _ _ (lo_mul hp h2 hP (by positivity)) (by positivity)

/-- **Upper bound of the recursion**: `phiRec false` is an upper bound of `phiR`. -/
theorem phiRec_hi (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧
    DirArithModel.val (DirArith.zeroDn : α) = 0) {G : List (α × Bool)} {Gr : ℕ → ℝ}
    (hG : ∀ n, Hi (G.getD n (DirArith.zeroDn, false)) (Gr n)) (hGn : ∀ n, 0 ≤ Gr n) :
    ∀ (l : List ((Bool × Bool × Bool) × (α × Bool))) (lr : List ((Bool × Bool × Bool) × ℝ)),
      List.Forall₂ (fun p q => p.1 = q.1 ∧ Hi p.2 q.2 ∧ 0 ≤ q.2) l lr →
      ∀ (c1 c2 c3 : ℤ) (cnt : ℕ) (prod : α × Bool) (P : ℝ), Hi prod P → 0 ≤ P →
        Hi (phiRec false G l c1 c2 c3 cnt prod) (phiR Gr lr c1 c2 c3 cnt P) := by
  intro l
  induction l with
  | nil =>
    intro lr h c1 c2 c3 cnt prod P hp hP
    cases h
    simp only [phiRec, phiR, Bool.false_eq_true, ↓reduceIte]
    exact hi_mul hp (hG cnt) hP (hGn cnt)
  | cons x rest ih =>
    intro lr h c1 c2 c3 cnt prod P hp hP
    cases h with
    | cons hx hrest =>
      rename_i y lr'
      obtain ⟨msk, a⟩ := x
      obtain ⟨msk', ar⟩ := y
      obtain ⟨rfl, ha, har⟩ := hx
      simp only [phiRec, phiR, Bool.false_eq_true, ↓reduceIte]
      refine hi_add (ih _ hrest _ _ _ _ _ _ hp hP) (hi_add ?_ ?_)
      · exact hi_ite (ih _ hrest _ _ _ _ _ _ (hi_mul hp ha hP har) (mul_nonneg hP har)) (hi_zero hz)
      · refine hi_ite ?_ (hi_zero hz)
        · have h2 : Hi (divNatHi (mulHi a a) 2) (ar * ar / 2) := by
            simpa using hi_divNat (hi_mul ha ha har har) (mul_nonneg har har) 2
          exact ih _ hrest _ _ _ _ _ _ (hi_mul hp h2 hP (by positivity)) (by positivity)

/-- The test of `phiRec` that `x` more points fit the capacities of the sites of `msk`. -/
def fitsB (msk : Bool × Bool × Bool) (c1 c2 c3 x : ℤ) : Bool :=
  (!msk.1 || decide (x ≤ c1)) && (!msk.2.1 || decide (x ≤ c2)) && (!msk.2.2 || decide (x ≤ c3))

/-- The capacity left at a site after `x` more points (when the site is in the atom). -/
def subB (x c : ℤ) (b : Bool) : ℤ := if b then c - x else c

theorem phiR_cons (G : ℕ → ℝ) (msk : Bool × Bool × Bool) (a : ℝ)
    (rest : List ((Bool × Bool × Bool) × ℝ)) (c1 c2 c3 : ℤ) (cnt : ℕ) (P : ℝ) :
    phiR G ((msk, a) :: rest) c1 c2 c3 cnt P = phiR G rest c1 c2 c3 cnt P +
      ((if fitsB msk c1 c2 c3 1 then phiR G rest (subB 1 c1 msk.1) (subB 1 c2 msk.2.1)
          (subB 1 c3 msk.2.2) (cnt + 1) (P * a) else 0) +
       (if fitsB msk c1 c2 c3 2 then phiR G rest (subB 2 c1 msk.1) (subB 2 c2 msk.2.1)
          (subB 2 c3 msk.2.2) (cnt + 2) (P * (a * a / 2)) else 0)) := rfl

/-- The capacity condition on a count vector `m` of the atoms with memberships `masks`. -/
def condF {n : ℕ} (masks : Fin n → Bool × Bool × Bool) (m : Fin n → Fin 3) (c1 c2 c3 : ℤ) :
    Prop :=
  (∑ i, if (masks i).1 then ((m i : ℕ) : ℤ) else 0) ≤ c1 ∧
  (∑ i, if (masks i).2.1 then ((m i : ℕ) : ℤ) else 0) ≤ c2 ∧
  (∑ i, if (masks i).2.2 then ((m i : ℕ) : ℤ) else 0) ≤ c3

open Classical in
/-- The sum over the count vectors that `phiR` computes. -/
def sumF (G : ℕ → ℝ) {n : ℕ} (masks : Fin n → Bool × Bool × Bool) (as : Fin n → ℝ)
    (c1 c2 c3 : ℤ) (cnt : ℕ) (P : ℝ) : ℝ :=
  ∑ m : Fin n → Fin 3, if condF masks m c1 c2 c3 then
    P * (∏ i, as i ^ (m i : ℕ) / ((m i : ℕ).factorial : ℝ)) * G (cnt + ∑ i, (m i : ℕ)) else 0

theorem sum_ite_nonneg {n : ℕ} (b : Fin n → Bool) (m : Fin n → Fin 3) :
    0 ≤ ∑ i, if b i then ((m i : ℕ) : ℤ) else 0 :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem cond_cons {n : ℕ} (masks : Fin (n + 1) → Bool × Bool × Bool) (k : Fin 3)
    (m : Fin n → Fin 3) (c1 c2 c3 : ℤ) :
    condF masks (Fin.cons k m : Fin (n + 1) → Fin 3) c1 c2 c3 ↔
      fitsB (masks 0) c1 c2 c3 (k : ℕ) = true ∧
      condF (fun i => masks i.succ) m (subB (k : ℕ) c1 (masks 0).1)
        (subB (k : ℕ) c2 (masks 0).2.1) (subB (k : ℕ) c3 (masks 0).2.2) := by
  unfold condF fitsB subB
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h1 := sum_ite_nonneg (fun i => (masks i.succ).1) m
  have h2 := sum_ite_nonneg (fun i => (masks i.succ).2.1) m
  have h3 := sum_ite_nonneg (fun i => (masks i.succ).2.2) m
  generalize (∑ i : Fin n, if (masks i.succ).1 then ((m i : ℕ) : ℤ) else 0) = S1 at *
  generalize (∑ i : Fin n, if (masks i.succ).2.1 then ((m i : ℕ) : ℤ) else 0) = S2 at *
  generalize (∑ i : Fin n, if (masks i.succ).2.2 then ((m i : ℕ) : ℤ) else 0) = S3 at *
  obtain ⟨b1, b2, b3⟩ := masks 0
  cases b1 <;> cases b2 <;> cases b3 <;> simp <;> omega

theorem prod_cons {n : ℕ} (as : Fin (n + 1) → ℝ) (k : Fin 3) (m : Fin n → Fin 3) :
    (∏ i, as i ^ ((Fin.cons k m : Fin (n + 1) → Fin 3) i : ℕ) /
      (((Fin.cons k m : Fin (n + 1) → Fin 3) i : ℕ).factorial : ℝ)) =
    as 0 ^ (k : ℕ) / ((k : ℕ).factorial : ℝ) *
      ∏ i : Fin n, as i.succ ^ (m i : ℕ) / ((m i : ℕ).factorial : ℝ) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem sum_cons {n : ℕ} (k : Fin 3) (m : Fin n → Fin 3) :
    (∑ i, ((Fin.cons k m : Fin (n + 1) → Fin 3) i : ℕ)) = (k : ℕ) + ∑ i, (m i : ℕ) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- One step of the sum over the count vectors: the count of the first atom is `0`, `1` or `2`. -/
theorem sumF_succ (G : ℕ → ℝ) {n : ℕ} (masks : Fin (n + 1) → Bool × Bool × Bool)
    (as : Fin (n + 1) → ℝ) (c1 c2 c3 : ℤ) (cnt : ℕ) (P : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (h3 : 0 ≤ c3) :
    sumF G masks as c1 c2 c3 cnt P =
      sumF G (fun i => masks i.succ) (fun i => as i.succ) c1 c2 c3 cnt P +
      ((if fitsB (masks 0) c1 c2 c3 1 then sumF G (fun i => masks i.succ) (fun i => as i.succ)
          (subB 1 c1 (masks 0).1) (subB 1 c2 (masks 0).2.1) (subB 1 c3 (masks 0).2.2) (cnt + 1)
          (P * as 0) else 0) +
       (if fitsB (masks 0) c1 c2 c3 2 then sumF G (fun i => masks i.succ) (fun i => as i.succ)
          (subB 2 c1 (masks 0).1) (subB 2 c2 (masks 0).2.1) (subB 2 c3 (masks 0).2.2) (cnt + 2)
          (P * (as 0 * as 0 / 2)) else 0)) := by
  classical
  rw [sumF, ← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 3).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_three]
  have key : ∀ k : Fin 3, ∀ m : Fin n → Fin 3,
      (if condF masks ((Fin.consEquiv fun _ : Fin (n + 1) => Fin 3) (k, m)) c1 c2 c3 then
        P * (∏ i, as i ^ ((Fin.consEquiv fun _ : Fin (n + 1) => Fin 3) (k, m) i : ℕ) /
          (((Fin.consEquiv fun _ : Fin (n + 1) => Fin 3) (k, m) i : ℕ).factorial : ℝ)) *
          G (cnt + ∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => Fin 3) (k, m) i : ℕ)) else 0) =
      if fitsB (masks 0) c1 c2 c3 (k : ℕ) = true then
        (if condF (fun i => masks i.succ) m (subB (k : ℕ) c1 (masks 0).1)
          (subB (k : ℕ) c2 (masks 0).2.1) (subB (k : ℕ) c3 (masks 0).2.2) then
          P * (as 0 ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) *
            (∏ i : Fin n, as i.succ ^ (m i : ℕ) / ((m i : ℕ).factorial : ℝ)) *
            G (cnt + (k : ℕ) + ∑ i, (m i : ℕ)) else 0) else 0 := by
    intro k m
    rw [show (Fin.consEquiv fun _ : Fin (n + 1) => Fin 3) (k, m) = Fin.cons k m from rfl,
      prod_cons, sum_cons]
    by_cases hc : condF masks (Fin.cons k m : Fin (n + 1) → Fin 3) c1 c2 c3
    · obtain ⟨hf, hc'⟩ := (cond_cons masks k m c1 c2 c3).1 hc
      simp only [hc, hf, hc', ↓reduceIte]
      rw [Nat.add_assoc]
      ring
    · simp only [hc, ↓reduceIte]
      split_ifs with hf hc'
      · exact absurd ((cond_cons masks k m c1 c2 c3).2 ⟨hf, hc'⟩) hc
      · rfl
      · rfl
  simp only [key]
  have branch : ∀ k : Fin 3, (∑ m : Fin n → Fin 3,
      if fitsB (masks 0) c1 c2 c3 (k : ℕ) = true then
        (if condF (fun i => masks i.succ) m (subB (k : ℕ) c1 (masks 0).1)
          (subB (k : ℕ) c2 (masks 0).2.1) (subB (k : ℕ) c3 (masks 0).2.2) then
          P * (as 0 ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) *
            (∏ i : Fin n, as i.succ ^ (m i : ℕ) / ((m i : ℕ).factorial : ℝ)) *
            G (cnt + (k : ℕ) + ∑ i, (m i : ℕ)) else 0) else 0) =
      if fitsB (masks 0) c1 c2 c3 (k : ℕ) = true then
        sumF G (fun i => masks i.succ) (fun i => as i.succ) (subB (k : ℕ) c1 (masks 0).1)
          (subB (k : ℕ) c2 (masks 0).2.1) (subB (k : ℕ) c3 (masks 0).2.2) (cnt + (k : ℕ))
          (P * (as 0 ^ (k : ℕ) / ((k : ℕ).factorial : ℝ))) else 0 := by
    intro k
    by_cases hf : fitsB (masks 0) c1 c2 c3 (k : ℕ) = true
    · simp only [hf, ↓reduceIte, sumF]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
  rw [branch, branch, branch, add_assoc]
  have f0 : fitsB (masks 0) c1 c2 c3 0 = true := by
    unfold fitsB
    simp [h1, h2, h3]
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have p2 : P * (as 0 ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) = P * (as 0 * as 0 / 2) := by
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  congr 1
  · simp only [f0, ↓reduceIte, v0, Nat.cast_zero, subB, sub_zero, ite_self, add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  · simp only [v1, v2, Nat.cast_one, Nat.cast_ofNat, pow_one, Nat.factorial_one,
      div_one, p2]

theorem subB_nonneg {msk : Bool × Bool × Bool} {c1 c2 c3 x : ℤ}
    (hf : fitsB msk c1 c2 c3 x = true) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    0 ≤ subB x c1 msk.1 ∧ 0 ≤ subB x c2 msk.2.1 ∧ 0 ≤ subB x c3 msk.2.2 := by
  obtain ⟨b1, b2, b3⟩ := msk
  unfold fitsB at hf
  unfold subB
  cases b1 <;> cases b2 <;> cases b3 <;> simp at hf ⊢ <;> omega

/-- **The recursion of `phiRec` is the sum over the count vectors** (with nonnegative
capacities). -/
theorem phiR_eq (G : ℕ → ℝ) : ∀ (n : ℕ) (masks : Fin n → Bool × Bool × Bool) (as : Fin n → ℝ)
    (c1 c2 c3 : ℤ) (cnt : ℕ) (P : ℝ), 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 →
    phiR G (List.ofFn fun i => (masks i, as i)) c1 c2 c3 cnt P =
      sumF G masks as c1 c2 c3 cnt P := by
  intro n
  induction n with
  | zero =>
    intro masks as c1 c2 c3 cnt P h1 h2 h3
    simp [phiR, sumF, condF, h1, h2, h3]
  | succ n ih =>
    intro masks as c1 c2 c3 cnt P h1 h2 h3
    rw [List.ofFn_succ, phiR_cons, sumF_succ G masks as c1 c2 c3 cnt P h1 h2 h3,
      ih _ _ _ _ _ _ _ h1 h2 h3]
    congr 2
    · split_ifs with hf
      · obtain ⟨g1, g2, g3⟩ := subB_nonneg hf h1 h2 h3
        exact ih _ _ _ _ _ _ _ g1 g2 g3
      · rfl
    · split_ifs with hf
      · obtain ⟨g1, g2, g3⟩ := subB_nonneg hf h1 h2 h3
        exact ih _ _ _ _ _ _ _ g1 g2 g3
      · rfl

/-! ## The atoms as the nonempty subsets of the three sites -/

/-- The memberships of the atom `i` in the order of `Mbar.atomMasks`. -/
def amask : Fin 7 → Bool × Bool × Bool :=
  ![(true, false, false), (false, true, false), (false, false, true), (true, true, false),
    (true, false, true), (false, true, true), (true, true, true)]

theorem atomMasks_eq : atomMasks = List.ofFn amask := rfl

/-- The index set of the atom `i`. -/
def atomSetF : Fin 7 → {I : Finset (Fin 3) // I.Nonempty} :=
  ![⟨{0}, by decide⟩, ⟨{1}, by decide⟩, ⟨{2}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{0, 1, 2}, by decide⟩]

theorem atomSetF_bij : Function.Bijective atomSetF := by decide

/-- The atoms `Fin 7` and the nonempty subsets of `{0, 1, 2}`. -/
def atomSet : Fin 7 ≃ {I : Finset (Fin 3) // I.Nonempty} :=
  Equiv.ofBijective atomSetF atomSetF_bij

theorem amask_iff (i : Fin 7) : ((amask i).1 = true ↔ (0 : Fin 3) ∈ (atomSet i).1) ∧
    ((amask i).2.1 = true ↔ (1 : Fin 3) ∈ (atomSet i).1) ∧
    ((amask i).2.2 = true ↔ (2 : Fin 3) ∈ (atomSet i).1) := by
  simp only [atomSet, Equiv.ofBijective_apply]
  fin_cases i <;> decide

theorem sum_filter_atom (m : Fin 7 → Fin 3) (j : Fin 3) :
    ((∑ I ∈ Finset.univ.filter (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1),
      (m (atomSet.symm I) : ℕ) : ℕ) : ℤ) =
      ∑ i, if j ∈ (atomSet i).1 then ((m i : ℕ) : ℤ) else 0 := by
  rw [Nat.cast_sum, Finset.sum_filter, ← atomSet.sum_comp]
  simp only [Equiv.symm_apply_apply]

theorem condF_atom (m : Fin 7 → Fin 3) (c : Fin 3 → ℤ) :
    condF amask m (c 0) (c 1) (c 2) ↔ ∀ j : Fin 3,
      ((∑ I ∈ Finset.univ.filter (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1),
        (m (atomSet.symm I) : ℕ) : ℕ) : ℤ) ≤ c j := by
  simp only [sum_filter_atom]
  have e : ∀ (j : Fin 3) (b : Fin 7 → Bool), (∀ i, b i = true ↔ j ∈ (atomSet i).1) →
      (∑ i, if b i then ((m i : ℕ) : ℤ) else 0) =
        ∑ i, if j ∈ (atomSet i).1 then ((m i : ℕ) : ℤ) else 0 := by
    intro j b hb
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : b i = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true ((hb i).1 h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((hb i).2 h'))]
  unfold condF
  rw [e 0 _ fun i => (amask_iff i).1, e 1 _ fun i => (amask_iff i).2.1,
    e 2 _ fun i => (amask_iff i).2.2]
  constructor
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    exacts [h0, h1, h2]
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- **The sum of `phiR` is the inner sum of `Ψ`** at one sign pattern (`MCell.lean`, `inner`). -/
theorem sumF_inner (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) (e : Fin 3 → Bool) :
    sumF (fun cnt => IpBin (2 * cnt + 7) (D.Ueps e) Dlo Dhi) amask
      (fun i => D.alpha e (atomSet i).1) (D.lim e 0) (D.lim e 1) (D.lim e 2) 0 1 =
      WP_N8.inner D Dlo Dhi e := by
  classical
  unfold sumF WP_N8.inner
  rw [← (atomSet.arrowCongr (Equiv.refl (Fin 3))).sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc := condF_atom m (D.lim e)
  have hp : (∏ I, D.alpha e I.1 ^ ((atomSet.arrowCongr (Equiv.refl (Fin 3)) m) I : ℕ) /
      (((atomSet.arrowCongr (Equiv.refl (Fin 3)) m) I : ℕ).factorial : ℝ)) =
      ∏ i, D.alpha e (atomSet i).1 ^ (m i : ℕ) / ((m i : ℕ).factorial : ℝ) := by
    rw [← atomSet.prod_comp]
    simp [Equiv.arrowCongr_apply]
  have hs : (∑ I, ((atomSet.arrowCongr (Equiv.refl (Fin 3)) m) I : ℕ)) = ∑ i, (m i : ℕ) := by
    rw [← atomSet.sum_comp]
    simp [Equiv.arrowCongr_apply]
  have hm : ∀ I, (atomSet.arrowCongr (Equiv.refl (Fin 3)) m) I = m (atomSet.symm I) := by
    intro I
    simp [Equiv.arrowCongr_apply]
  simp only [hm] at hp hs ⊢
  rw [hp, hs, zero_add, one_mul]
  by_cases h : condF amask m (D.lim e 0) (D.lim e 1) (D.lim e 2)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hc.1 h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hc.2 h'))]

end

end WP_N8b

end TSPConstant
