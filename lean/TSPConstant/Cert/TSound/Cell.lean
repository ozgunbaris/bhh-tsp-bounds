/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.TSound.Level
import TSPConstant.Cert.TSound.Strip
import TSPConstant.Limit.Bounds

/-!
# One cell of the check of `T`

Helper module of WP-N5 (BLUEPRINT.md Sections 4.2 and 5.6) for the proof of Proposition 6.7
(`prop:Tcells`, paper:961-1000). `cellPsi_sound` shows that the numbers that
`TSPCheck.T.cellPsi` computes for a square and a level cell are admissible data of
Definition 6.4 (`def:data`, `TData.Admissible`) at every point `z` of the square (`GeoOK`, from
WP-N3b's `TriCell.cell_sound`) and every `ζ ∈ (ζ_{l-1}, ζ_l]`, with value at least the computed
`Ψ`, as the proof of the proposition checks (paper:986-997). The names `cellA`, `cellM`, `cellRb`,
`cellP`, `cellR2`, `cellU`, `cellOk`, `cellRun` are the numbers of `TSPCheck.T.cellPsi` with names
(`cellPsi_eq`).
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N5

open BHHBounds (Pt euclidDist)
open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-! ## The geometry at one point of the square -/

/-- The facts of `TSPConstant.TriCell.cell_sound` at one point `z` of the square. -/
structure GeoOK (cd : TriCell.Cell α) (z : Pt) : Prop where
  hz : euclidDist z (vl cd.zx, vl cd.zy) ≤ vl cd.delta
  l02 : Encl cd.geo.l02 (side z 0 2)
  l12 : Encl cd.geo.l12 (side z 1 2)
  om0 : Elem.Hi (cd.geo.om0, cd.geo.ok) (triAngle z 0)
  om1 : Elem.Hi (cd.geo.om1, cd.geo.ok) (triAngle z 1)
  om2 : Elem.Hi (cd.geo.om2, cd.geo.ok) (triAngle z 2)

theorem side_two_zero (z : Pt) : side z 2 0 = side z 0 2 := TriCell.side_comm z 2 0

theorem side_one_zero (z : Pt) : side z 1 0 = 1 := by
  rw [TriCell.side_comm, TriCell.side_zero_one]

theorem side_two_one (z : Pt) : side z 2 1 = side z 1 2 := TriCell.side_comm z 2 1

theorem sideP_encl {cd : TriCell.Cell α} {z : Pt} (h : GeoOK cd z) (v : Fin 3) :
    Encl (T.sideP cd.geo v) (side z v (v + 1)) := by
  fin_cases v
  · simpa [T.sideP, T.sel3, TriCell.side_zero_one] using (Encl.one (α := α))
  · simpa [T.sideP, T.sel3] using h.l12
  · simpa [T.sideP, T.sel3, side_two_zero] using h.l02

theorem sideQ_encl {cd : TriCell.Cell α} {z : Pt} (h : GeoOK cd z) (v : Fin 3) :
    Encl (T.sideQ cd.geo v) (side z v (v + 2)) := by
  fin_cases v
  · simpa [T.sideQ, T.sel3] using h.l02
  · simpa [T.sideQ, T.sel3, side_one_zero] using (Encl.one (α := α))
  · simpa [T.sideQ, T.sel3, side_two_one] using h.l12

theorem sideOpp_encl {cd : TriCell.Cell α} {z : Pt} (h : GeoOK cd z) (k : Fin 3) :
    Encl (T.sideOpp cd.geo k) (side z (k + 1) (k + 2)) := by
  fin_cases k
  · simpa [T.sideOpp, T.sel3] using h.l12
  · simpa [T.sideOpp, T.sel3, side_two_zero] using h.l02
  · simpa [T.sideOpp, T.sel3, TriCell.side_zero_one] using (Encl.one (α := α))

theorem omegaAt_hi {cd : TriCell.Cell α} {z : Pt} (h : GeoOK cd z) (v : Fin 3) :
    Elem.Hi (T.omegaAt cd.geo v) (triAngle z v) := by
  fin_cases v
  · simpa [T.omegaAt, T.sel3] using h.om0
  · simpa [T.omegaAt, T.sel3] using h.om1
  · simpa [T.omegaAt, T.sel3] using h.om2

theorem muIv_encl {cd : TriCell.Cell α} {z : Pt} (h : GeoOK cd z) (v : Fin 3) :
    Encl (T.muIv cd.geo v) (longSide z v) :=
  Encl.max (sideP_encl h v) (sideQ_encl h v)

theorem side_le_longSide_succ (z : Pt) (v : Fin 3) : side z v (v + 1) ≤ longSide z (v + 1) := by
  have e : v + 1 + 2 = v := by fin_cases v <;> rfl
  rw [longSide, e, TriCell.side_comm z v (v + 1)]
  exact le_max_right _ _

theorem side_le_longSide_add_two (z : Pt) (v : Fin 3) :
    side z v (v + 2) ≤ longSide z (v + 2) := by
  have e : v + 2 + 1 = v := by fin_cases v <;> rfl
  rw [longSide, e, TriCell.side_comm z v (v + 2)]
  exact le_max_left _ _

/-! ## The numbers of a cell -/

/-- The numbers `ā` of the pairs opposite the vertices. -/
def cellA (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) : Fin 3 → α :=
  fun k => (T.aBar κ zhi geo k).1

/-- The bounds `μ̄_v`. -/
def cellM (geo : TriCell.Geo α) : Fin 3 → α := fun v => (T.muIv geo v).hi

/-- The bound `r̄`. -/
def cellRb (κ c : α) (zlo : α × Bool) : α × Bool :=
  Elem.divHi (Elem.negB (Elem.chk c)) (Elem.mulLo (Elem.addLo (Elem.chk κ) (Elem.chk κ)) zlo)

/-- The enclosures of `τ⁺_i`. -/
def cellP (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (i : Fin 3) : Ival α :=
  (T.tauIv (cellA κ zhi geo) i).max (Ival.point (cellM geo i))

/-- The radius `τ⁺_3 + δ`. -/
def cellR2 (κ : α) (zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  Elem.addHi (Elem.chk (cellP κ zhi cd.geo 2).hi) (Elem.chk cd.delta)

/-- The union bound `Ū⁺`. -/
def cellU (κ : α) (zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  Union3.union3Hi cd.zx cd.zy (cellP κ zhi cd.geo 0).hi (cellP κ zhi cd.geo 1).hi
    (cellR2 κ zhi cd).1

/-- The flags of the numbers of a cell. -/
def cellOk (κ c : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) : Bool :=
  cd.ok && zlo.2 && zhi.2 && (T.aBar κ zhi cd.geo 0).2 && (T.aBar κ zhi cd.geo 1).2 &&
    (T.aBar κ zhi cd.geo 2).2 && (T.muIv cd.geo 0).ok && (T.muIv cd.geo 1).ok &&
    (T.muIv cd.geo 2).ok && (cellP κ zhi cd.geo 0).ok && (cellP κ zhi cd.geo 1).ok &&
    (cellP κ zhi cd.geo 2).ok && (cellRb κ c zlo).2 && (cellR2 κ zhi cd).2 &&
    (cellU κ zhi cd).2 && Elem.pos (cellU κ zhi cd).1

/-- The strips of the vertex `v`. -/
def cellRun (κ c d : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) (v : Fin 3)
    (acc : α × Bool) : α × Bool :=
  if (T.tauIv (cellA κ zhi cd.geo) v).ok then
    T.stripLoop cd.zx cd.zy cd.delta (cellRb κ c zlo).1 d v
      (T.vertAt (cellA κ zhi cd.geo) (cellM cd.geo) cd.geo v) T.stripFuel
      (T.tauIv (cellA κ zhi cd.geo) v).lo acc
  else acc

omit [DirArithModel α] in
theorem cellPsi_eq (κ c d : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    T.cellPsi κ c d zlo zhi cd = if cellOk κ c zlo zhi cd then
      cellRun κ c d zlo zhi cd 2 (cellRun κ c d zlo zhi cd 1 (cellRun κ c d zlo zhi cd 0
        (Elem.ip5Lo (Elem.chk (cellU κ zhi cd).1) (Elem.chk (cellRb κ c zlo).1))))
    else (Elem.zLo.1, false) := rfl

theorem side_nonneg (z : Pt) (i j : Fin 3) : 0 ≤ side z i j := BHHBounds.euclidDist_nonneg _ _

/-- **Admissible data of one cell** (Proposition 6.7, proof, paper:986-997): for every point `z`
of the square and every `ζ ∈ (ζ_{l-1}, ζ_l]`, the numbers of the cell are admissible data of
Definition 6.4 whose value is at least the computed `Ψ`. -/
theorem cellPsi_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    {zlo zhi : α × Bool} {ζ0 ζ1 : ℝ} (hzlo : Elem.Lo zlo ζ0) (hzhi : Elem.Hi zhi ζ1)
    (hζ0 : 0 < ζ0) (cd : TriCell.Cell α) {z : Pt} (hg : GeoOK cd z) {ζ : ℝ}
    (hζ : ζ ∈ Ioc ζ0 ζ1) (hψ : (T.cellPsi κ c d zlo zhi cd).2 = true) :
    ∃ D : TData, TData.Admissible kappa0 c0 D z ζ ∧
      vl (T.cellPsi κ c d zlo zhi cd).1 ≤ D.value := by
  rw [cellPsi_eq] at hψ ⊢
  by_cases hok : cellOk κ c zlo zhi cd = true
  swap
  · simp [hok] at hψ
  simp only [hok, ↓reduceIte] at hψ ⊢
  have hok' := hok
  simp only [cellOk, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, ha0⟩, ha1⟩, ha2⟩, hm0⟩, hm1⟩, hm2⟩, hp0⟩, hp1⟩, hp2⟩, hrb⟩,
    hr2⟩, hU⟩, hUp⟩ := hok'
  have hκ0 := kappa0_pos
  have hc0 := c0_neg
  have hζ1 : 0 ≤ ζ1 := (hζ0.trans hζ.1).le.trans hζ.2
  set A := cellA κ zhi cd.geo with hA
  set M := cellM cd.geo with hM
  set rb := cellRb κ c zlo with hrbd
  -- the numbers `ā`
  have hAk : ∀ k, 2 * ζ + side z (k + 1) (k + 2) / kappa0 ≤ vl (A k) := by
    intro k
    have hflag : (T.aBar κ zhi cd.geo k).2 = true := by fin_cases k; exacts [ha0, ha1, ha2]
    have hlk : Elem.Lo (Elem.chk κ) kappa0 := (Elem.lo_chk κ).mono hκ.le
    have h1 := Elem.hi_add (Elem.hi_mul (Elem.hi_cUp (α := α) 2 0) hzhi (by norm_num) hζ1)
      (Elem.hi_div (Elem.lo_hi_of_encl (sideOpp_encl hg k)).2 hlk (side_nonneg z _ _))
    have h2 := (h1 hflag).2
    have e2 : (((2 : ℤ) : ℝ) / 2 ^ 0) = 2 := by norm_num
    rw [e2] at h2
    exact le_trans (by linarith [hζ.2]) h2
  -- the numbers `μ̄`
  have hMv : ∀ v, longSide z v ≤ vl (M v) := by
    intro v
    have hflag : (T.muIv cd.geo v).ok = true := by fin_cases v; exacts [hm0, hm1, hm2]
    exact (muIv_encl hg v).le_hi hflag
  -- `r̄`
  have hRb : -c0 / (2 * kappa0 * ζ) ≤ vl rb.1 := by
    have hk2 := Elem.lo_add ((Elem.lo_chk κ).mono hκ.le) ((Elem.lo_chk κ).mono hκ.le)
    have hden := Elem.lo_mul hk2 hzlo (by linarith) hζ0.le
    have hnum : Elem.Hi (Elem.negB (Elem.chk c)) (-c0) :=
      (Elem.hi_neg (Elem.lo_chk c)).mono (by rw [hc])
    have h2 := ((Elem.hi_div hnum hden (by linarith)) hrb).2
    refine le_trans ?_ h2
    refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
    nlinarith [hζ.1]
  -- `τ̄` and `τ⁺`
  have hT : ∀ i, Encl (T.tauIv A i) ((vl (A (i + 1)) + vl (A (i + 2)) - vl (A i)) / 2) := by
    intro i
    have h := Encl.mul (Encl.sub (Encl.add (Encl.point (A (i + 1))) (Encl.point (A (i + 2))))
      (Encl.point (A i))) (Encl.ofDyadic (α := α) 1 1)
    refine h.congr ?_
    norm_num
    ring
  have hPi : ∀ i, max ((vl (A (i + 1)) + vl (A (i + 2)) - vl (A i)) / 2) (vl (M i)) ≤
      vl (cellP κ zhi cd.geo i).hi := by
    intro i
    have hflag : (cellP κ zhi cd.geo i).ok = true := by fin_cases i; exacts [hp0, hp1, hp2]
    exact (Encl.max (hT i) (Encl.point (M i))).le_hi hflag
  -- `Ū⁺`
  have hUp' : unionArea (triV z) (fun i => vl (cellP κ zhi cd.geo i).hi) ≤
      vl (cellU κ zhi cd).1 := by
    have h2 := ((Elem.hi_add (Elem.hi_chk (cellP κ zhi cd.geo 2).hi)
      (Elem.hi_chk cd.delta)) hr2).2
    exact (Union3.union3Hi_triV cd.zx cd.zy cd.delta _ _ _ hg.hz
      (R := fun i => vl (cellP κ zhi cd.geo i).hi) le_rfl le_rfl h2 hU).2
  -- the strips
  have hS : ∀ v : Fin 3, (T.tauIv A v).ok = true →
      (∀ st ∈ stripsR cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v) T.stripFuel
          (T.tauIv A v).lo, StripOK z (fun k => vl (A k)) (fun k => vl (M k))
          ((vl (A (v + 1)) + vl (A (v + 2)) - vl (A v)) / 2) v st ∧
          st.sHi ≤ vl (T.tauIv A v).lo) ∧
      (stripsR cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v) T.stripFuel
          (T.tauIv A v).lo).Pairwise
        (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
      ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
        Elem.Lo (T.stripLoop cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v) T.stripFuel
          (T.tauIv A v).lo acc)
          (x + ((stripsR cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v) T.stripFuel
            (T.tauIv A v).lo).map (contrib (vl rb.1))).sum) := by
    intro v hv
    exact stripLoop_sound (V := T.vertAt A M cd.geo v) hg.hz (aP := fun k => vl (A k))
      (mu := fun k => vl (M k)) rfl rfl rfl rfl rfl (sideP_encl hg v) (sideQ_encl hg v)
      (omegaAt_hi hg v) ((side_le_longSide_succ z v).trans (hMv (v + 1)))
      ((side_le_longSide_add_two z v).trans (hMv (v + 2))) _ T.stripFuel _
      ((hT v).lo_le hv)
  -- the data
  let D : TData :=
    { aPair := fun k => vl (A k)
      mu := fun v => vl (M v)
      rbar := vl rb.1
      tauPlus := fun i => vl (cellP κ zhi cd.geo i).hi
      Uplus := vl (cellU κ zhi cd).1
      strips := fun v => if (T.tauIv A v).ok then
        stripsR cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v) T.stripFuel
          (T.tauIv A v).lo else [] }
  have hrun : ∀ (v : Fin 3) (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
      Elem.Lo (cellRun κ c d zlo zhi cd v acc) (x + ((D.strips v).map (contrib D.rbar)).sum) := by
    intro v acc x hx
    by_cases hv : (T.tauIv A v).ok = true
    · have e1 : cellRun κ c d zlo zhi cd v acc = T.stripLoop cd.zx cd.zy cd.delta rb.1 d v
          (T.vertAt A M cd.geo v) T.stripFuel (T.tauIv A v).lo acc := by
        simp only [cellRun, ← hA, ← hM, ← hrbd, hv, ↓reduceIte]
      have e2 : D.strips v = stripsR cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M cd.geo v)
          T.stripFuel (T.tauIv A v).lo := by
        simp only [D, hv, ↓reduceIte]
      rw [e1, e2]
      exact (hS v hv).2.2 acc x hx
    · have hv' : (T.tauIv A v).ok = false := by simpa using hv
      have e1 : cellRun κ c d zlo zhi cd v acc = acc := by
        simp only [cellRun, ← hA, hv', Bool.false_eq_true, ↓reduceIte]
      have e2 : D.strips v = [] := by simp only [D, hv', Bool.false_eq_true, ↓reduceIte]
      rw [e1, e2]
      simpa using hx
  have h0 : Elem.Lo (Elem.ip5Lo (Elem.chk (cellU κ zhi cd).1) (Elem.chk rb.1))
      (Ip 5 (vl (cellU κ zhi cd).1) (vl rb.1)) :=
    Elem.ip5Lo_sound (Elem.hi_chk _) (Elem.hi_chk _) (Elem.pos_spec hUp).2
  have hall := hrun 2 _ _ (hrun 1 _ _ (hrun 0 _ _ h0))
  refine ⟨D, ⟨fun k => hAk k, fun v => hMv v, hRb, fun i => hPi i, hUp', ?_, ?_⟩, ?_⟩
  · intro i s hs
    by_cases hv : (T.tauIv A i).ok = true
    · have e2 : D.strips i = stripsR cd.zx cd.zy cd.delta rb.1 d i (T.vertAt A M cd.geo i)
          T.stripFuel (T.tauIv A i).lo := by
        simp only [D, hv, ↓reduceIte]
      rw [e2] at hs
      exact ((hS i hv).1 s hs).1
    · have hv' : (T.tauIv A i).ok = false := by simpa using hv
      simp [D, hv'] at hs
  · intro i
    by_cases hv : (T.tauIv A i).ok = true
    · have e2 : D.strips i = stripsR cd.zx cd.zy cd.delta rb.1 d i (T.vertAt A M cd.geo i)
          T.stripFuel (T.tauIv A i).lo := by
        simp only [D, hv, ↓reduceIte]
      rw [e2]
      exact (hS i hv).2.1
    · have hv' : (T.tauIv A i).ok = false := by simpa using hv
      simp [D, hv']
  · have h := (hall hψ).2
    have e : D.value = Ip 5 D.Uplus D.rbar + ((D.strips 0).map (contrib D.rbar)).sum +
        ((D.strips 1).map (contrib D.rbar)).sum + ((D.strips 2).map (contrib D.rbar)).sum := by
      have hc : contrib D.rbar = fun s => Ip 5 s.Ubar D.rbar - Ip 5 (s.Ubar + s.Dlow) D.rbar :=
        rfl
      rw [hc]
      simp only [TData.value, Fin.sum_univ_three]
      ring
    rw [e]
    exact h

end WP_N5

end TSPConstant
