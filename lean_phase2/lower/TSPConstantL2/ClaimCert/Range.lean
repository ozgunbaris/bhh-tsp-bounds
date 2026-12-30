/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Pair

/-!
# The claim cells of the checked ranges

The analog of phase-1 `TSPConstant/Cert/MbarSound/Range.lean` and `MbarQuickSound/Range.lean` for
the claim term (class C8 of `lean_lower2/PLAN.md` Section 3.4). The check `rangeSumC` takes, for
each first square `a` of a range, the pairs `(a, a)` and `(a, b)` for the later squares `b` of
`Mbar.squares`, each with `b` and with its reflection, and weights the value of the pair with the
size of its class: `2` for `(a, a)`, `4` otherwise. The members of a class are the pair, the
swapped pair (`ClaimCell.exists_swap`), the reflected pair (`ClaimCell.exists_reflect`) and the
swapped reflected pair; the integer indices of the squares of the members (phase-1 `tkey`,
`tupR_pairwise`) separate the cells of different members, and the level and size parts separate
the cells of one member (`flat_disjC`).

The sum is written for any evaluation `pv` of a pair of squares (`rangeSumP`), so that it serves
the reference loops of `TSPCheckL2/Claim/Core.lean` (`rangeSumC_eq`) and any other evaluation
with the same values. `claimCells_of_rangesP` is the conclusion: checked ranges give a
`ClaimCells` whose value is at least the sum of the bounds.
-/

open MeasureTheory Set
open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b TSPConstant.WP_N8c
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

/-! ## The cells of the members of a class -/

section Copies

variable {κ c : ℝ}

/-- The value `μ₁ μ₂ (η_hi - η_lo) Ψ` of a cell in the sum (5.7). -/
def cvalC (D : ClaimCell κ c) : ℝ := D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ

/-- The swapped cell of `ClaimCell.exists_swap`. -/
def swapCC (C : ClaimCell κ c) : ClaimCell κ c := Classical.choose (ClaimCell.exists_swap C)

/-- The reflected cell of `ClaimCell.exists_reflect`. -/
def reflCC (C : ClaimCell κ c) : ClaimCell κ c := Classical.choose (ClaimCell.exists_reflect C)

theorem swapCC_spec (C : ClaimCell κ c) :
    (swapCC C).x1 = C.x2 ∧ (swapCC C).y1 = C.y2 ∧ (swapCC C).x2 = C.x1 ∧ (swapCC C).y2 = C.y1 ∧
      (swapCC C).h = C.h ∧ (swapCC C).μ1 = C.μ2 ∧ (swapCC C).μ2 = C.μ1 ∧
      (swapCC C).ηlo = C.ηlo ∧ (swapCC C).ηhi = C.ηhi ∧ (swapCC C).Dlo = C.Dlo ∧
      (swapCC C).Dhi = C.Dhi ∧ (swapCC C).Ψ = C.Ψ :=
  Classical.choose_spec (ClaimCell.exists_swap C)

theorem reflCC_spec (C : ClaimCell κ c) :
    (reflCC C).x1 = C.x1 ∧ (reflCC C).y1 = -C.y1 - C.h ∧ (reflCC C).x2 = C.x2 ∧
      (reflCC C).y2 = -C.y2 - C.h ∧ (reflCC C).h = C.h ∧ (reflCC C).μ1 = C.μ1 ∧
      (reflCC C).μ2 = C.μ2 ∧ (reflCC C).ηlo = C.ηlo ∧ (reflCC C).ηhi = C.ηhi ∧
      (reflCC C).Dlo = C.Dlo ∧ (reflCC C).Dhi = C.Dhi ∧ (reflCC C).Ψ = C.Ψ :=
  Classical.choose_spec (ClaimCell.exists_reflect C)

/-- The cell of the member `m` made from a cell of the pair (member `0`). -/
def copyCC (m : ℕ) (C : ClaimCell κ c) : ClaimCell κ c :=
  match m with
  | 0 => C
  | 1 => swapCC C
  | 2 => reflCC C
  | _ => swapCC (reflCC C)

theorem cvalC_swapCC (C : ClaimCell κ c) : cvalC (swapCC C) = cvalC C := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -, -, h5⟩ := swapCC_spec C
  simp only [cvalC, h1, h2, h3, h4, h5]
  ring

theorem cvalC_reflCC (C : ClaimCell κ c) : cvalC (reflCC C) = cvalC C := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -, -, h5⟩ := reflCC_spec C
  simp only [cvalC, h1, h2, h3, h4, h5]

theorem cvalC_copyCC (m : ℕ) (C : ClaimCell κ c) : cvalC (copyCC m C) = cvalC C := by
  rcases m with _ | _ | _ | m
  · rfl
  · exact cvalC_swapCC C
  · exact cvalC_reflCC C
  · exact (cvalC_swapCC _).trans (cvalC_reflCC C)

theorem etaDC_swapCC (C : ClaimCell κ c) : etaDC (swapCC C) = etaDC C := by
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h6, h7, -⟩ := swapCC_spec C
  simp only [etaDC, h3, h4, h6, h7]

theorem etaDC_reflCC (C : ClaimCell κ c) : etaDC (reflCC C) = etaDC C := by
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h6, h7, -⟩ := reflCC_spec C
  simp only [etaDC, h3, h4, h6, h7]

theorem etaDC_copyCC (m : ℕ) (C : ClaimCell κ c) : etaDC (copyCC m C) = etaDC C := by
  rcases m with _ | _ | _ | m
  · rfl
  · exact etaDC_swapCC C
  · exact etaDC_reflCC C
  · exact (etaDC_swapCC _).trans (etaDC_reflCC C)

/-- The squares of `C` are the grid squares of side `h` with the integer indices `K`. -/
def KeyedC (h : ℝ) (K : (ℤ × ℤ) × (ℤ × ℤ)) (C : ClaimCell κ c) : Prop :=
  C.h = h ∧ C.x1 = K.1.1 * h ∧ C.y1 = K.1.2 * h ∧ C.x2 = K.2.1 * h ∧ C.y2 = K.2.2 * h

theorem keyedC_swapCC {h : ℝ} {K : (ℤ × ℤ) × (ℤ × ℤ)} {C : ClaimCell κ c} (hC : KeyedC h K C) :
    KeyedC h (K.2, K.1) (swapCC C) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := swapCC_spec C
  obtain ⟨k0, k1, k2, k3, k4⟩ := hC
  exact ⟨e5.trans k0, e1.trans k3, e2.trans k4, e3.trans k1, e4.trans k2⟩

theorem keyedC_reflCC {h : ℝ} {xa ya xc yc : ℤ} {C : ClaimCell κ c}
    (hC : KeyedC h ((xa, ya), (xc, yc)) C) :
    KeyedC h ((xa, -ya - 1), (xc, -yc - 1)) (reflCC C) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := reflCC_spec C
  obtain ⟨k0, k1, k2, k3, k4⟩ := hC
  refine ⟨e5.trans k0, e1.trans k1, ?_, e3.trans k3, ?_⟩
  · rw [e2, k2, k0]
    push_cast
    ring
  · rw [e4, k4, k0]
    push_cast
    ring

theorem keyedC_copyCC {h : ℝ} {xa ya xc yc : ℤ} {C : ClaimCell κ c}
    (hC : KeyedC h ((xa, ya), (xc, yc)) C) (m : ℕ) :
    KeyedC h (mkey xa ya xc yc m) (copyCC m C) := by
  rcases m with _ | _ | _ | m
  · exact hC
  · exact keyedC_swapCC hC
  · exact keyedC_reflCC hC
  · exact keyedC_swapCC (keyedC_reflCC hC)

theorem disjC_of_key_ne {h : ℝ} (hh : 0 < h) {K K' : (ℤ × ℤ) × (ℤ × ℤ)}
    {C C' : ClaimCell κ c} (hC : KeyedC h K C) (hC' : KeyedC h K' C') (hne : K ≠ K') :
    Disjoint C.region C'.region := by
  rw [regionC_eq, regionC_eq]
  refine Set.disjoint_prod.2 (Or.inl (Set.disjoint_prod.2 ?_))
  obtain ⟨h0, x1, y1, x2, y2⟩ := hC
  obtain ⟨h0', x1', y1', x2', y2'⟩ := hC'
  rw [h0, x1, y1, x2, y2, h0', x1', y1', x2', y2']
  by_cases e1 : K.1 = K'.1
  · right
    refine sqr_disj hh fun e2 => hne (Prod.ext e1 ?_)
    simpa using e2
  · left
    exact sqr_disj hh (by simpa using e1)

/-- Cells with different pairs of squares, or with disjoint levels and sizes, are disjoint. -/
theorem flat_disjC {h : ℝ} (hh : 0 < h) {β : Type} (T : List β) (key : β → (ℤ × ℤ) × (ℤ × ℤ))
    (F : β → List (ClaimCell κ c)) (hT : T.Pairwise fun τ τ' => key τ ≠ key τ')
    (hK : ∀ τ ∈ T, ∀ C ∈ F τ, KeyedC h (key τ) C)
    (hE : ∀ τ ∈ T, (F τ).Pairwise fun C C' => Disjoint (etaDC C) (etaDC C')) :
    (T.flatMap F).Pairwise fun C C' => Disjoint C.region C'.region := by
  rw [List.pairwise_flatMap]
  refine ⟨fun τ hτ => (hE τ hτ).imp fun hd => ?_,
    hT.imp_of_mem fun hτ hτ' hne C hC C' hC' =>
      disjC_of_key_ne hh (hK _ hτ C hC) (hK _ hτ' C' hC') hne⟩
  rw [regionC_eq, regionC_eq]
  exact Set.disjoint_prod.2 (Or.inr hd)

end Copies

/-! ## The checked sum for any evaluation of a pair of squares -/

variable {α : Type} [DirArith α]

/-- The pairs of the first square `(ixa, iya)` with the square `(ixb, iyb)`, both signs, as in
`rangeSumC`, with the evaluation `pv` of a pair. -/
def oneFP (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg) (ixa : ℤ) (iya ca : ℕ) (ib : ℕ) (ixb : ℤ)
    (iyb cb : ℕ) (acc : α × Bool) : α × Bool :=
  [false, true].foldl (fun acc sgn =>
    let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
    let v := pv ixa iya ixb iyb'
    let sym : Nat := if ib == 0 then 2 else 4
    let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * (2 * (g.hExp + g.subExp)))
    if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc

/-- One first square of the sum. -/
def stepFP (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg) (k₀ : ℕ) (acc : α × Bool) (t : ℕ) :
    α × Bool :=
  match (squares g).drop (k₀ + t) with
  | [] => acc
  | (ixa, iya, ca) :: rest =>
    (rest.zip (List.range rest.length)).foldl (fun acc q =>
      oneFP pv g ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (oneFP pv g ixa iya ca 0 ixa iya ca acc)

/-- The sum over the first squares `k₀ ≤ k < k₁` with the evaluation `pv`. -/
def rangeSumP (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg) (k₀ k₁ : ℕ) : α × Bool :=
  (List.range (k₁ - k₀)).foldl (stepFP pv g k₀) Elem.zLo

/-- `(π κ / 2)` times the sum, rounded down. -/
def rangeValP (κ : α) (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg) (k₀ k₁ : ℕ) : α × Bool :=
  Elem.mulLo (Elem.mulLo (Elem.divNatLo Elem.piLo 2) (Elem.chk κ)) (rangeSumP pv g k₀ k₁)

/-- The reference sum of `TSPCheckL2/Claim/Core.lean` is `rangeSumP` with `pairValC`. -/
theorem rangeSumC_eq (κ c : α) (g : Cfg) (ops : Ops α) (mode bMin k₀ k₁ : ℕ) :
    rangeSumC κ c g ops mode bMin k₀ k₁ =
      rangeSumP (pairValC κ c g ops mode bMin) g k₀ k₁ := rfl

theorem rangeValC_eq (κ c : α) (g : Cfg) (ops : Ops α) (mode bMin k₀ k₁ : ℕ) :
    rangeValC κ c g ops mode bMin k₀ k₁ =
      rangeValP κ (pairValC κ c g ops mode bMin) g k₀ k₁ := rfl

variable [DirArithModel α]

/-- What the soundness of a pair gives for the pair of the squares `(ixa, iya)` and
`(ixb, iyb)`, the second reflected when `s`, with the weights `μ_Z` of `Mbar.subCount`. -/
def LSpecP (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg)
    (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) : Prop :=
  ∀ ixa iya ixb iyb s,
    (∀ C ∈ L ixa iya ixb iyb s, PairCellC (ixa * hR g) (iya * hR g) (ixb * hR g)
      ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
      (muZ g ixb iyb) C) ∧
    (L ixa iya ixb iyb s).Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
    Elem.Lo (pv ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)) (pairSumC (L ixa iya ixb iyb s))

/-- An evaluation of pairs whose values have cells (as `pairValC_sound` gives) has an `LSpecP`. -/
theorem exists_LSpecP (pv : ℤ → ℕ → ℤ → ℤ → α × Bool) (g : Cfg)
    (hpv : ∀ (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ},
      (0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR g) (iya * hR g) (hR g) ∩ cdisk (0, 0) 1)) →
      (0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR g) (iyb * hR g) (hR g) ∩ cdisk (0, 0) 1)) →
      ∃ L : List (ClaimCell kappa0 c0),
        (∀ C ∈ L, PairCellC (ixa * hR g) (iya * hR g) (ixb * hR g) (iyb * hR g) (hR g) μ1 μ2 C) ∧
        L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
        Elem.Lo (pv ixa iya ixb iyb) (pairSumC L)) :
    ∃ L, LSpecP pv g L := by
  have : ∀ (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ) (s : Bool),
      ∃ L' : List (ClaimCell kappa0 c0),
        (∀ C ∈ L', PairCellC (ixa * hR g) (iya * hR g) (ixb * hR g)
          ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
          (muZ g ixb iyb) C) ∧
        L'.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
        Elem.Lo (pv ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)) (pairSumC L') :=
    fun ixa iya ixb iyb s =>
      hpv ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)
        ⟨muZ_nonneg g ixa iya, muZ_le g ixa iya⟩
        ⟨muZ_nonneg g ixb iyb, muZ_le_sgn g ixb iyb s⟩
  choose L hL using this
  exact ⟨L, hL⟩

/-- The cells of the member `τ`. -/
def cellsOfC (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) (τ : Tup) :
    List (ClaimCell kappa0 c0) :=
  (L τ.a.1 τ.a.2.1 τ.b.1 τ.b.2.1 τ.s).map (copyCC τ.m)

/-- The part of the sum (5.7) of the cells of the member `τ`. -/
def gsumC (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) (τ : Tup) : ℝ :=
  ((cellsOfC L τ).map cvalC).sum

/-- The part of the sum (5.7) of the cells with first square at the position `p` of `sq`. -/
def TpC (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) (sq : List Ent) (p : ℕ) : ℝ :=
  ((tupP (sq.drop p)).map (gsumC L)).sum

/-- The part of the sum (5.7) of the cells with first square at the positions `k₀ ≤ p < k₁`. -/
def SsumC (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) (sq : List Ent)
    (k₀ k₁ : ℕ) : ℝ :=
  ((List.range' k₀ (k₁ - k₀)).map (TpC L sq)).sum

omit [DirArith α] [DirArithModel α] in
theorem SsumC_split {L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)} {sq : List Ent}
    {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    SsumC L sq a b + SsumC L sq b d = SsumC L sq a d := by
  unfold SsumC
  rw [← List.sum_append, ← List.map_append,
    show List.range' b (d - b) = List.range' (a + (b - a)) (d - b) by congr 1; omega,
    List.range'_append_1, show b - a + (d - b) = d - a by omega]

omit [DirArith α] [DirArithModel α] in
theorem valueC_eq (L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)) (sq : List Ent)
    (k₀ k₁ : ℕ) :
    (((tupR sq k₀ (k₁ - k₀)).flatMap (cellsOfC L)).map cvalC).sum = SsumC L sq k₀ k₁ := by
  rw [sum_flatMap_map, tupR, sum_flatMap_map]
  rfl

section Spec

variable {pv : ℤ → ℕ → ℤ → ℤ → α × Bool} {g : Cfg}
  {L : ℤ → ℕ → ℤ → ℕ → Bool → List (ClaimCell kappa0 c0)}

theorem pairSumC_L_nonneg (hL : LSpecP pv g L) (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ)
    (s : Bool) : 0 ≤ pairSumC (L ixa iya ixb iyb s) :=
  pairSumC_nonneg fun C hC => ((hL ixa iya ixb iyb s).1 C hC).2.2.2.2.2.2.2

theorem gsumC_eq (hL : LSpecP pv g L) (τ : Tup) :
    gsumC L τ = muZ g τ.a.1 τ.a.2.1 * muZ g τ.b.1 τ.b.2.1 *
      pairSumC (L τ.a.1 τ.a.2.1 τ.b.1 τ.b.2.1 τ.s) := by
  unfold gsumC cellsOfC pairSumC
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun C hC => ?_
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := (hL _ _ _ _ _).1 C hC
  rw [Function.comp_apply, cvalC_copyCC, cvalC, h1, h2]
  ring

theorem keyedC_cellsOf (hL : LSpecP pv g L) (τ : Tup) :
    ∀ C ∈ cellsOfC L τ, KeyedC (hR g) (tkey τ) C := by
  intro C hC
  rw [cellsOfC, List.mem_map] at hC
  obtain ⟨C0, hC0, rfl⟩ := hC
  obtain ⟨x1, y1, x2, y2, h0, -⟩ := (hL _ _ _ _ _).1 C0 hC0
  refine keyedC_copyCC ⟨h0, x1, ?_, x2, y2⟩ τ.m
  rw [y1]
  push_cast
  rfl

theorem etaDC_cellsOf (hL : LSpecP pv g L) (τ : Tup) :
    (cellsOfC L τ).Pairwise fun C C' => Disjoint (etaDC C) (etaDC C') := by
  rw [cellsOfC, List.pairwise_map]
  refine (hL _ _ _ _ _).2.1.imp fun hd => ?_
  rwa [etaDC_copyCC, etaDC_copyCC]

theorem gsumC_nonneg (hL : LSpecP pv g L) (τ : Tup) : 0 ≤ gsumC L τ := by
  rw [gsumC_eq hL]
  exact mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSumC_L_nonneg hL ..)

theorem SsumC_nonneg (hL : LSpecP pv g L) (sq : List Ent) (k₀ k₁ : ℕ) :
    0 ≤ SsumC L sq k₀ k₁ :=
  List.sum_nonneg fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy
      obtain ⟨τ, -, rfl⟩ := hy
      exact gsumC_nonneg hL τ

theorem lo_oneFP (hL : LSpecP pv g L) {ixa : ℤ} {iya ca : ℕ} (ib : ℕ) {ixb : ℤ} {iyb cb : ℕ}
    (hca : ca = subCount g.hExp g.subExp ixa iya) (hcb : cb = subCount g.hExp g.subExp ixb iyb)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (oneFP pv g ixa iya ca ib ixb iyb cb acc) (r + ([false, true].map fun s =>
      ((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb *
        pairSumC (L ixa iya ixb iyb s))).sum) := by
  unfold oneFP
  refine lo_foldl _ _ _ (fun s _ acc r h => ?_) acc r h
  have hv := (hL ixa iya ixb iyb s).2.2
  have hw : Elem.Lo (Elem.cDn ((((if ib == 0 then 2 else 4 : ℕ) * ca * cb : ℕ)) : ℤ)
      (2 * (2 * (g.hExp + g.subExp))) : α × Bool)
      (((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb)) := by
    refine (Elem.lo_cDn _ _).mono (le_of_eq ?_)
    rw [hca, hcb]
    unfold muZ
    push_cast
    ring
  have hsym : (0 : ℝ) ≤ ((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _))
  dsimp only
  generalize pv ixa iya ixb (if s = true then -(iyb : ℤ) - 1 else iyb) = v at hv ⊢
  by_cases hc : (v.2 && Elem.pos v.1) = true
  · simp only [hc, ↓reduceIte]
    refine (Elem.lo_add h (Elem.lo_mul hw hv hsym (pairSumC_L_nonneg hL ..))).mono
      (le_of_eq ?_)
    ring
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact h.mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSumC_L_nonneg hL ..))))

theorem lo_stepFP (hL : LSpecP pv g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ t : ℕ)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (stepFP pv g k₀ acc t) (r + TpC L (squares g) (k₀ + t)) := by
  unfold stepFP TpC
  rcases hd : (squares g).drop (k₀ + t) with _ | ⟨⟨ixa, iya, ca⟩, rest⟩
  · simpa [tupP] using h
  · have hmem : ∀ e ∈ (ixa, iya, ca) :: rest, e ∈ squares g := fun e he =>
      List.mem_of_mem_drop (hd ▸ he)
    have hca : ca = subCount g.hExp g.subExp ixa iya := hcnt _ (hmem (ixa, iya, ca) (by simp))
    have h1 := lo_oneFP hL 0 hca hca h
    have h2 := lo_foldl
      (fun acc q => oneFP pv g ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (fun q => ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsumC L)).sum)
      (rest.zip (List.range rest.length)) ?_ _ _ h1
    · refine h2.mono (le_of_eq ?_)
      have hz : ((rest.zip (List.range rest.length)).map fun q =>
          ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsumC L)).sum) =
          rest.map fun b => ((tupsOf (ixa, iya, ca) b [0, 1, 2, 3]).map (gsumC L)).sum := by
        conv_rhs => rw [← List.map_fst_zip (l₁ := rest) (l₂ := List.range rest.length) (by simp)]
        rw [List.map_map]
        rfl
      rw [hz, tupP, List.map_append, List.sum_append, sum_flatMap_map, add_assoc]
      congr 2
      simp [tupsOf, gsumC_eq hL]
      ring
    · rintro ⟨⟨ixb, iyb, cb⟩, i⟩ hq acc' r' h'
      have hb : (ixb, iyb, cb) ∈ rest := (List.of_mem_zip hq).1
      have hcb : cb = subCount g.hExp g.subExp ixb iyb :=
        hcnt _ (hmem (ixb, iyb, cb) (by simp [hb]))
      refine (lo_oneFP hL (i + 1) hca hcb h').mono (le_of_eq ?_)
      simp [tupsOf, gsumC_eq hL]
      ring

theorem lo_rangeSumP (hL : LSpecP pv g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeSumP pv g k₀ k₁) (SsumC L (squares g) k₀ k₁) := by
  rw [rangeSumP, SsumC, List.range'_eq_map_range, List.map_map]
  have := lo_foldl (stepFP pv g k₀) (fun t => TpC L (squares g) (k₀ + t))
    (List.range (k₁ - k₀))
    (fun t _ acc r h => lo_stepFP hL hcnt k₀ t h) Elem.zLo 0 (Elem.lo_zLo le_rfl)
  rw [zero_add] at this
  exact this

theorem lo_rangeValP {κ : α} (hκ : val κ = kappa0) (hL : LSpecP pv g L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeValP κ pv g k₀ k₁)
      (Real.pi * kappa0 / 2 * SsumC L (squares g) k₀ k₁) := by
  have hpi : Elem.Lo (Elem.divNatLo Elem.piLo 2 : α × Bool) (Real.pi / ((2 : ℕ) : ℝ)) :=
    Elem.lo_divNat Elem.piLo_sound Real.pi_pos.le (by norm_num)
  have hk : Elem.Lo (Elem.chk κ) kappa0 := hκ ▸ Elem.lo_chk κ
  have h1 := Elem.lo_mul hpi hk (by positivity) kappa0_pos.le
  have h2 := Elem.lo_mul h1 (lo_rangeSumP hL hcnt k₀ k₁)
    (mul_nonneg (by positivity) kappa0_pos.le) (SsumC_nonneg hL _ k₀ k₁)
  refine h2.mono (le_of_eq ?_)
  push_cast
  ring

end Spec

/-- **Proposition 5.12 from checked ranges** (any evaluation `pv` of the pairs whose values have
cells): the cells of the members of all classes of pairs of squares whose first square lies in a
checked range form one family of disjoint cells, whose value is at least the sum of the
bounds. -/
theorem claimCells_of_rangesP {κ : α} (hκ : val κ = kappa0) (g : MbarGrid)
    (pv : ℤ → ℕ → ℤ → ℤ → α × Bool)
    (hpv : ∀ (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ},
      (0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR (cfgOf g)) (iya * hR (cfgOf g)) (hR (cfgOf g)) ∩
        cdisk (0, 0) 1)) →
      (0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR (cfgOf g)) (iyb * hR (cfgOf g)) (hR (cfgOf g)) ∩
        cdisk (0, 0) 1)) →
      ∃ L : List (ClaimCell kappa0 c0),
        (∀ C ∈ L, PairCellC (ixa * hR (cfgOf g)) (iya * hR (cfgOf g)) (ixb * hR (cfgOf g))
          (iyb * hR (cfgOf g)) (hR (cfgOf g)) μ1 μ2 C) ∧
        L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
        Elem.Lo (pv ixa iya ixb iyb) (pairSumC L))
    (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α) (hmono : Monotone cut)
    (hchk : ∀ k < K, (rangeValP κ pv (cfgOf g) (cut k) (cut (k + 1))).2 = true ∧
      Elem.leC (b k) (rangeValP κ pv (cfgOf g) (cut k) (cut (k + 1))).1 = true) :
    ∃ C : ClaimCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  obtain ⟨L, hL⟩ := exists_LSpecP pv (cfgOf g) hpv
  have hcnt := squares_count (cfgOf g)
  have hT := tupR_pairwise (squares_pairwise (cfgOf g)) (cut 0) (cut K - cut 0)
  refine ⟨⟨(tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOfC L),
    flat_disjC (hR_pos (cfgOf g)) _ tkey (cellsOfC L) hT (fun τ _ => keyedC_cellsOf hL τ)
      (fun τ _ => etaDC_cellsOf hL τ)⟩, ?_⟩
  change _ ≤ Real.pi * kappa0 / 2 *
    (((tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOfC L)).map cvalC).sum
  rw [valueC_eq]
  have shard : ∀ k < K, val (b k) ≤
      Real.pi * kappa0 / 2 * SsumC L (squares (cfgOf g)) (cut k) (cut (k + 1)) := by
    intro k hk
    obtain ⟨hv, hle⟩ := hchk k hk
    obtain ⟨-, -, hle⟩ := Elem.leC_spec hle
    exact hle.trans ((lo_rangeValP hκ hL hcnt _ _) hv).2
  have hsum : ∀ K' ≤ K, ∑ k ∈ Finset.range K', val (b k) ≤
      Real.pi * kappa0 / 2 * SsumC L (squares (cfgOf g)) (cut 0) (cut K') := by
    intro K' hK'
    induction K' with
    | zero => simp [SsumC]
    | succ K' ih =>
      rw [Finset.sum_range_succ, ← SsumC_split (hmono (Nat.zero_le K')) (hmono (Nat.le_succ K')),
        mul_add]
      exact add_le_add (ih (by omega)) (shard K' (by omega))
  exact hsum K le_rfl

/-- The pairs of the reference checker in mode `1` have cells (`pairValC_sound`). -/
theorem pairValC_cells {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ) (ixa : ℤ) (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ}
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR g) (iya * hR g) (hR g) ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR g) (iyb * hR g) (hR g) ∩ cdisk (0, 0) 1)) :
    ∃ L : List (ClaimCell kappa0 c0),
      (∀ C ∈ L, PairCellC (ixa * hR g) (iya * hR g) (ixb * hR g) (iyb * hR g) (hR g) μ1 μ2 C) ∧
      L.Pairwise (fun C C' => Disjoint (etaDC C) (etaDC C')) ∧
      Elem.Lo (pairValC κ c g ops 1 bMin ixa iya ixb iyb) (pairSumC L) :=
  (pairValC_sound hκ hc g hops bMin ixa iya ixb iyb hμ1 hμ2).imp
    fun _ hL => ⟨fun C hC => (hL.1 C hC).1, hL.2.1, hL.2.2⟩

/-- **Proposition 5.12 from checked ranges of the reference claim checker** (mode `1`, bins
`b ≥ bMin`). -/
theorem claimCells_of_rangesC {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    (g : MbarGrid) {ops : Ops α} (hops : OpsOK ops) (bMin K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, (rangeValC κ c (cfgOf g) ops 1 bMin (cut k) (cut (k + 1))).2 = true ∧
      Elem.leC (b k) (rangeValC κ c (cfgOf g) ops 1 bMin (cut k) (cut (k + 1))).1 = true) :
    ∃ C : ClaimCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value :=
  claimCells_of_rangesP hκ g (pairValC κ c (cfgOf g) ops 1 bMin)
    (fun ixa iya ixb iyb _ _ hμ1 hμ2 =>
      pairValC_cells hκ hc (cfgOf g) hops bMin ixa iya ixb iyb hμ1 hμ2) K cut b hmono hchk

end

end ClaimCert

end TSPConstantL2
