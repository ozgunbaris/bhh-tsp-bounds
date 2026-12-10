/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Range
import TSPConstant.Cert.MbarQuickSound.Pair

/-!
# The cell family of the checked ranges of the quick check
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.Mbar TSPCheck.WP_N8c DirArithModel WP_N8b

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The quick check over any instance of `DirArith`: `rangeValQ` with its flag, at least `b`. -/
def rangeQ (κ c : α) (g : MbarGrid) (key : α → UInt64) (ops : Ops α)
    (bMin k₀ k₁ : ℕ) (b : α) : Bool :=
  let v := rangeValQ κ c (cfgOf g) key ops bMin k₀ k₁
  v.2 && Elem.leC b v.1

noncomputable section

/-- What `pairVal_sound` gives for the pair of the squares `(ixa, iya)` and `(ixb, iyb)`, the
second reflected when `s`, with the weights `μ_Z` of `Mbar.subCount`. -/
def LSpecQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : ℕ)
    (L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)) : Prop :=
  ∀ ixa iya ixb iyb s,
    (∀ C ∈ L ixa iya ixb iyb s, PairCell (ixa * hR g) (iya * hR g) (ixb * hR g)
      ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
      (muZ g ixb iyb) C) ∧
    (L ixa iya ixb iyb s).Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
    Elem.Lo (pairValQ κ c g key ops bMin ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb))
      (WP_N8b.pairSum (L ixa iya ixb iyb s))

theorem exists_LSpecQ {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg)
    {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} (hops : OpsOK ops)
    (bMin : ℕ) :
    ∃ L, LSpecQ κ c g key ops bMin L := by
  have : ∀ (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ) (s : Bool),
      ∃ L' : List (MCell kappa0 c0),
        (∀ C ∈ L', PairCell (ixa * hR g) (iya * hR g) (ixb * hR g)
          ((if s then -(iyb : ℤ) - 1 else (iyb : ℤ)) * hR g) (hR g) (muZ g ixa iya)
          (muZ g ixb iyb) C) ∧
        L'.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (pairValQ κ c g key ops bMin ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb))
          (WP_N8b.pairSum L') :=
    fun ixa iya ixb iyb s =>
      (pairValQ_sound hκ hc g hkey hops bMin ixa iya ixb (if s then -(iyb : ℤ) - 1 else iyb)
        ⟨muZ_nonneg g ixa iya, muZ_le g ixa iya⟩
        ⟨muZ_nonneg g ixb iyb, muZ_le_sgn g ixb iyb s⟩).imp
        fun _ hL' => ⟨fun C hC => (hL'.1 C hC).1, hL'.2.1, hL'.2.2⟩
  choose L hL using this
  exact ⟨L, hL⟩

section Spec

variable {κ c : α} {g : Cfg} {key : α → UInt64} {ops : Ops α} {bMin : ℕ}
  {L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)}

theorem pairSum_L_nonnegQ (hL : LSpecQ κ c g key ops bMin L) (ixa : ℤ) (iya : ℕ) (ixb : ℤ) (iyb : ℕ)
    (s : Bool) : 0 ≤ WP_N8b.pairSum (L ixa iya ixb iyb s) :=
  pairSum_nonneg fun C hC => ((hL ixa iya ixb iyb s).1 C hC).2.2.2.2.2.2.2

theorem gsum_eqQ (hL : LSpecQ κ c g key ops bMin L) (τ : Tup) :
    gsum L τ = muZ g τ.a.1 τ.a.2.1 * muZ g τ.b.1 τ.b.2.1 *
      WP_N8b.pairSum (L τ.a.1 τ.a.2.1 τ.b.1 τ.b.2.1 τ.s) := by
  unfold gsum cellsOf WP_N8b.pairSum
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun C hC => ?_
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := (hL _ _ _ _ _).1 C hC
  rw [Function.comp_apply, cval_copyC, cval, h1, h2]
  ring

theorem keyed_cellsOfQ (hL : LSpecQ κ c g key ops bMin L) (τ : Tup) :
    ∀ C ∈ cellsOf L τ, Keyed (hR g) (tkey τ) C := by
  intro C hC
  rw [cellsOf, List.mem_map] at hC
  obtain ⟨C0, hC0, rfl⟩ := hC
  obtain ⟨x1, y1, x2, y2, h0, -⟩ := (hL _ _ _ _ _).1 C0 hC0
  refine keyed_copyC ⟨h0, x1, ?_, x2, y2⟩ τ.m
  rw [y1]
  push_cast
  rfl

theorem etaD_cellsOfQ (hL : LSpecQ κ c g key ops bMin L) (τ : Tup) :
    (cellsOf L τ).Pairwise fun C C' => Disjoint (etaD C) (etaD C') := by
  rw [cellsOf, List.pairwise_map]
  refine (hL _ _ _ _ _).2.1.imp fun hd => ?_
  rwa [etaD_copyC, etaD_copyC]

end Spec

/-- The pairs of the first square `(ixa, iya)` with the square `(ixb, iyb)`, both signs, in
`Mbar.rangeSum`. -/
def oneFQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : ℕ) (ixa : ℤ) (iya ca : ℕ) (ib : ℕ) (ixb : ℤ) (iyb cb : ℕ)
    (acc : α × Bool) : α × Bool :=
  [false, true].foldl (fun acc sgn =>
    let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
    let v := pairValQ κ c g key ops bMin ixa iya ixb iyb'
    let sym : Nat := if ib == 0 then 2 else 4
    let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * (2 * (g.hExp + g.subExp)))
    if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc

/-- One first square of `Mbar.rangeSum`. -/
def stepFQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : ℕ) (k₀ : ℕ) (acc : α × Bool) (t : ℕ) : α × Bool :=
  match (squares g).drop (k₀ + t) with
  | [] => acc
  | (ixa, iya, ca) :: rest =>
    (rest.zip (List.range rest.length)).foldl (fun acc q =>
      oneFQ κ c g key ops bMin ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (oneFQ κ c g key ops bMin ixa iya ca 0 ixa iya ca acc)

omit [DirArithModel α] in
theorem rangeSum_eqQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : ℕ) (k₀ k₁ : ℕ) :
    rangeSumQ κ c g key ops bMin k₀ k₁ =
      (List.range (k₁ - k₀)).foldl (stepFQ κ c g key ops bMin k₀) Elem.zLo := rfl

section Spec

variable {κ c : α} {g : Cfg} {key : α → UInt64} {ops : Ops α} {bMin : ℕ}
  {L : ℤ → ℕ → ℤ → ℕ → Bool → List (MCell kappa0 c0)}

theorem gsum_nonnegQ (hL : LSpecQ κ c g key ops bMin L) (τ : Tup) : 0 ≤ gsum L τ := by
  rw [gsum_eqQ hL]
  exact mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSum_L_nonnegQ hL ..)

theorem Ssum_nonnegQ (hL : LSpecQ κ c g key ops bMin L) (sq : List Ent) (k₀ k₁ : ℕ) :
    0 ≤ Ssum L sq k₀ k₁ :=
  List.sum_nonneg fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy
      obtain ⟨τ, -, rfl⟩ := hy
      exact gsum_nonnegQ hL τ

theorem lo_oneFQ (hL : LSpecQ κ c g key ops bMin L) {ixa : ℤ} {iya ca : ℕ} (ib : ℕ) {ixb : ℤ}
    {iyb cb : ℕ}
    (hca : ca = subCount g.hExp g.subExp ixa iya) (hcb : cb = subCount g.hExp g.subExp ixb iyb)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (oneFQ κ c g key ops bMin ixa iya ca ib ixb iyb cb acc) (r + ([false, true].map fun s =>
      ((if ib == 0 then 2 else 4 : ℕ) : ℝ) * (muZ g ixa iya * muZ g ixb iyb *
        WP_N8b.pairSum (L ixa iya ixb iyb s))).sum) := by
  unfold oneFQ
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
  generalize pairValQ κ c g key ops bMin ixa iya ixb (if s = true then -(iyb : ℤ) - 1 else iyb) =
    v at hv ⊢
  by_cases hc : (v.2 && Elem.pos v.1) = true
  · simp only [hc, ↓reduceIte]
    refine (Elem.lo_add h (Elem.lo_mul hw hv hsym (pairSum_L_nonnegQ hL ..))).mono (le_of_eq ?_)
    ring
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact h.mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (muZ_nonneg _ _ _) (muZ_nonneg _ _ _)) (pairSum_L_nonnegQ hL ..))))

theorem lo_stepFQ (hL : LSpecQ κ c g key ops bMin L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ t : ℕ)
    {acc : α × Bool} {r : ℝ} (h : Elem.Lo acc r) :
    Elem.Lo (stepFQ κ c g key ops bMin k₀ acc t) (r + Tp L (squares g) (k₀ + t)) := by
  unfold stepFQ Tp
  rcases hd : (squares g).drop (k₀ + t) with _ | ⟨⟨ixa, iya, ca⟩, rest⟩
  · simpa [tupP] using h
  · have hmem : ∀ e ∈ (ixa, iya, ca) :: rest, e ∈ squares g := fun e he =>
      List.mem_of_mem_drop (hd ▸ he)
    have hca : ca = subCount g.hExp g.subExp ixa iya := hcnt _ (hmem (ixa, iya, ca) (by simp))
    have h1 := lo_oneFQ hL 0 hca hca h
    have h2 := lo_foldl
      (fun acc q => oneFQ κ c g key ops bMin ixa iya ca (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc)
      (fun q => ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsum L)).sum)
      (rest.zip (List.range rest.length)) ?_ _ _ h1
    · refine h2.mono (le_of_eq ?_)
      have hz : ((rest.zip (List.range rest.length)).map fun q =>
          ((tupsOf (ixa, iya, ca) q.1 [0, 1, 2, 3]).map (gsum L)).sum) =
          rest.map fun b => ((tupsOf (ixa, iya, ca) b [0, 1, 2, 3]).map (gsum L)).sum := by
        conv_rhs => rw [← List.map_fst_zip (l₁ := rest) (l₂ := List.range rest.length) (by simp)]
        rw [List.map_map]
        rfl
      rw [hz, tupP, List.map_append, List.sum_append, sum_flatMap_map, add_assoc]
      congr 2
      simp [tupsOf, gsum_eqQ hL]
      ring
    · rintro ⟨⟨ixb, iyb, cb⟩, i⟩ hq acc' r' h'
      have hb : (ixb, iyb, cb) ∈ rest := (List.of_mem_zip hq).1
      have hcb : cb = subCount g.hExp g.subExp ixb iyb :=
        hcnt _ (hmem (ixb, iyb, cb) (by simp [hb]))
      refine (lo_oneFQ hL (i + 1) hca hcb h').mono (le_of_eq ?_)
      simp [tupsOf, gsum_eqQ hL]
      ring

theorem lo_rangeSumQ (hL : LSpecQ κ c g key ops bMin L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeSumQ κ c g key ops bMin k₀ k₁) (Ssum L (squares g) k₀ k₁) := by
  rw [rangeSum_eqQ, Ssum, List.range'_eq_map_range, List.map_map]
  have := lo_foldl (stepFQ κ c g key ops bMin k₀) (fun t => Tp L (squares g) (k₀ + t))
    (List.range (k₁ - k₀))
    (fun t _ acc r h => lo_stepFQ hL hcnt k₀ t h) Elem.zLo 0 (Elem.lo_zLo le_rfl)
  rw [zero_add] at this
  exact this

theorem lo_rangeValQ (hκ : val κ = kappa0) (hL : LSpecQ κ c g key ops bMin L)
    (hcnt : ∀ e ∈ squares g, e.2.2 = subCount g.hExp g.subExp e.1 e.2.1) (k₀ k₁ : ℕ) :
    Elem.Lo (rangeValQ κ c g key ops bMin k₀ k₁)
      (Real.pi * kappa0 / 2 * Ssum L (squares g) k₀ k₁) := by
  have hpi : Elem.Lo (Elem.divNatLo Elem.piLo 2 : α × Bool) (Real.pi / ((2 : ℕ) : ℝ)) :=
    Elem.lo_divNat Elem.piLo_sound Real.pi_pos.le (by norm_num)
  have hk : Elem.Lo (Elem.chk κ) kappa0 := hκ ▸ Elem.lo_chk κ
  have h1 := Elem.lo_mul hpi hk (by positivity) kappa0_pos.le
  have h2 := Elem.lo_mul h1 (lo_rangeSumQ hL hcnt k₀ k₁)
    (mul_nonneg (by positivity) kappa0_pos.le) (Ssum_nonnegQ hL _ k₀ k₁)
  refine h2.mono (le_of_eq ?_)
  push_cast
  ring

end Spec

/-- **Proposition 8.32** from the checked ranges: the cells of the members of all classes of
pairs of squares whose first square lies in a checked range form one family of disjoint cells. -/
theorem mcells_of_rangesQ {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : MbarGrid)
    (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α) (hmono : Monotone cut)
    {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ)
    (hchk : ∀ k < K, rangeQ κ c g key ops bMin (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  obtain ⟨L, hL⟩ := exists_LSpecQ hκ hc (cfgOf g) hkey hops bMin
  have hcnt := squares_count (cfgOf g)
  have hT := tupR_pairwise (squares_pairwise (cfgOf g)) (cut 0) (cut K - cut 0)
  refine ⟨⟨(tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOf L),
    flat_disj (hR_pos (cfgOf g)) _ tkey (cellsOf L) hT (fun τ _ => keyed_cellsOfQ hL τ)
      (fun τ _ => etaD_cellsOfQ hL τ)⟩, ?_⟩
  change _ ≤ Real.pi * kappa0 / 2 *
    (((tupR (squares (cfgOf g)) (cut 0) (cut K - cut 0)).flatMap (cellsOf L)).map cval).sum
  rw [value_eq]
  have shard : ∀ k < K, val (b k) ≤
      Real.pi * kappa0 / 2 * Ssum L (squares (cfgOf g)) (cut k) (cut (k + 1)) := by
    intro k hk
    have h := hchk k hk
    simp only [rangeQ, Bool.and_eq_true] at h
    obtain ⟨hv, hle⟩ := h
    obtain ⟨-, -, hle⟩ := Elem.leC_spec hle
    exact hle.trans ((lo_rangeValQ hκ hL hcnt _ _) hv).2
  have hsum : ∀ K' ≤ K, ∑ k ∈ Finset.range K', val (b k) ≤
      Real.pi * kappa0 / 2 * Ssum L (squares (cfgOf g)) (cut 0) (cut K') := by
    intro K' hK'
    induction K' with
    | zero => simp [Ssum]
    | succ K' ih =>
      rw [Finset.sum_range_succ, ← Ssum_split (hmono (Nat.zero_le K')) (hmono (Nat.le_succ K')),
        mul_add]
      exact add_le_add (ih (by omega)) (shard K' (by omega))
  exact hsum K le_rfl

end

end WP_N8c

end TSPConstant
