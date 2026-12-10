/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2Sound.Vertex
import TSPConstant.Cert.TSound.Family

/-!
# The cell family of the check of `T₂`

Helper module of WP-N6 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 8.12 (`prop:cells2`,
paper:1488-1531):

1. `kPsi_sound`: for a used square and level, the numbers of the open vertex `k` are data
   satisfying the hypotheses of Proposition 8.9 at every point of the cell, with value at least the
   computed `Ψ_k` (paper:1515-1531); `exists_T2Data_zero` gives data of value `0` for a vertex
   whose value is not confirmed;
2. `levelAt_ok`, `cellTerm_lo`, `levelVal_lo`, `rangeVal_lo`, `range_sound`: the rounded terms and
   sums are lower bounds of the real sums `termR`, `levelR`;
3. `mkCell`, `allCells`, `allCells_pairwise`, `allCells_value`: the cells of all ranges form one
   family of pairwise disjoint cells with the value of the real sums.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- Admissible data with value `0` exist at every point (no strips, `Λ̲₀ = 0`). -/
theorem exists_T2Data_zero (k : Fin 3) (z : Pt) (ζ : ℝ) :
    ∃ D : T2Data, D.Admissible kappa0 c0 k z ζ ∧ 0 ≤ D.value := by
  set Ae := max (longSide z (nearV k)) (2 * ζ + side z (nearV k) k / kappa0 - longSide z k)
  set Af := max (longSide z (farV k)) (2 * ζ + (1 - kappa0) * longSide z k / kappa0)
  set ab := 2 * ζ + side z (nearV k) (farV k) / kappa0
  refine ⟨⟨ab, Ae, Af, -c0 / (2 * kappa0 * ζ), max Ae (ab - Af), U2 z k (max Ae (ab - Af)) Af,
    0, []⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ⟨le_rfl, area_nonneg _⟩,
    by simp, List.Pairwise.nil⟩, ?_⟩
  simp [T2Data.value]

/-- **Admissible data of one open vertex** (Proposition 8.12, proof, paper:1515-1531): for every
point `z` of the square and every `ζ ∈ (ζ_{l-1}, ζ_l]`, the numbers of the open vertex `k` are
data satisfying the hypotheses of Proposition 8.9 whose value is at least the computed `Ψ_k`. -/
theorem kPsi_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (nR : ℕ)
    {zlo zhi : α × Bool} {ζ0 ζ1 : ℝ} (hzlo : Elem.Lo zlo ζ0) (hzhi : Elem.Hi zhi ζ1)
    (hζ0 : 0 < ζ0) (cd : TriCell.Cell α) {z : Pt} (hg : WP_N5.GeoOK cd z) {ζ : ℝ}
    (hζ : ζ ∈ Ioc ζ0 ζ1) (k : Fin 3) (hψ : (T2.kPsi κ c d nR zlo zhi cd k).2 = true) :
    ∃ D : T2Data, D.Admissible kappa0 c0 k z ζ ∧
      vl (T2.kPsi κ c d nR zlo zhi cd k).1 ≤ D.value := by
  unfold T2.kPsi at hψ ⊢
  by_cases hok : T2.kOk κ c zlo zhi cd k = true
  swap
  · simp [hok] at hψ
  simp only [hok, ↓reduceIte] at hψ ⊢
  have hok' := hok
  simp only [T2.kOk, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hN⟩, hrb⟩, hU0⟩ := hok'
  set N := T2.kNum κ zhi cd.geo k with hNd
  set rb := T2.rbarOf κ c zlo with hrbd
  have hζp : 0 < ζ := hζ0.trans hζ.1
  obtain ⟨hab, hAe, hAf, hs0, hmk, hmlo⟩ := kNum_ok hκ hzhi hζp.le hζ.2 hg k hN
  obtain ⟨hrb1, hrb2⟩ := rbarOf_ok hκ hc hzlo hζ0 hζ.1 hrb
  have hK : KOK z ζ k N rb.1 := ⟨hab, hAe, hAf, hs0, hmk, hmlo, hrb1, hrb2⟩
  have hek : side z (nearV k) k ≤ vl N.Ae :=
    (side_ek_le_long_e z k).trans ((le_max_left _ _).trans hAe)
  have hfk : side z (farV k) k ≤ vl N.Af :=
    (side_fk_le_long_f z k).trans ((le_max_left _ _).trans hAf)
  obtain ⟨hU0le, hU0pos⟩ := unionK_sound cd k N.s0 N.Af N.muk hg.hz hmk hU0
  set L := T2.freeK cd.geo k N.s0 N.Af N.mlo nR with hLd
  have hLlo := freeK_sound hg k N.s0 N.Af N.mlo nR (hek.trans ((le_max_left _ _).trans hs0)) hfk
    hmlo
  set L0 : ℝ := if L.2 && Elem.pos L.1 then vl L.1 else 0 with hL0d
  have hL0 : 0 ≤ L0 ∧ L0 ≤ Lam2 z k (vl N.s0) (vl N.Af) := by
    rw [hL0d]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact ⟨(Elem.pos_spec h.2).2.le, (hLlo h.1).2⟩
    · exact ⟨le_rfl, area_nonneg _⟩
  have hq : Elem.Lo (T2.quadTerm cd k N rb.1 nR)
      (L0 * Ip 7 (vl (T2.unionK cd k N.s0 N.Af N.muk).1) (vl rb.1)) := by
    change Elem.Lo (if L.2 && Elem.pos L.1 then Elem.mulLo L (Gamma.ipLo 7
      (Elem.chk (T2.unionK cd k N.s0 N.Af N.muk).1) (Elem.chk rb.1)) else Elem.zLo) _
    rw [hL0d]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact Elem.lo_mul (fun _ => ⟨(Elem.pos_spec h.2).1, le_rfl⟩)
        (Gamma.ipLo_sound 7 (Elem.hi_chk _) (Elem.hi_chk _) hU0pos hrb2.le)
        (Elem.pos_spec h.2).2.le (Gamma.Ip_nonneg_of_nonneg 7 _ hrb2.le)
    · exact Elem.lo_zLo (by simp)
  obtain ⟨hSA, hSB, hSC⟩ := stripLoop_sound (d := d) (nR := nR) hg hK (vl N.s0) T2.stripFuel
    N.s0 le_rfl
  refine ⟨⟨vl N.abar, vl N.Ae, vl N.Af, vl rb.1, vl N.s0,
    vl (T2.unionK cd k N.s0 N.Af N.muk).1, L0, stripsR cd k N rb.1 d nR T2.stripFuel N.s0⟩,
    ⟨hab, hAe, hAf, hrb1, hs0, hU0le, hL0, fun s hs => (hSA s hs).1, hSB⟩, ?_⟩
  have h := (hSC _ _ hq hψ).2
  simp only [T2Data.value]
  exact h

/-! ## The cells -/

/-- The real edge `m · width`. -/
noncomputable def edge2 (g : T2Grid) (m : ℕ) : ℝ := (m : ℝ) * (g.width : ℝ)

theorem levelAt_ok (g : T2Grid) (l : ℕ) (h : (T2.levelAt g l : T2.Level α).ok = true) :
    2 ≤ l ∧ 0 < (g.width : ℝ) ∧ 0 < vl (T2.levelAt g l : T2.Level α).zlo.1 ∧
    Elem.Lo (T2.levelAt g l : T2.Level α).zlo (edge2 g (l - 1)) ∧
    Elem.Hi (T2.levelAt g l : T2.Level α).zhi (edge2 g l) ∧
    Elem.Lo (T2.levelAt g l : T2.Level α).w (edge2 g l - edge2 g (l - 1)) ∧
    (T2.levelAt g l : T2.Level α).zlo.2 = true := by
  have h' := h
  simp only [T2.levelAt, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hw⟩, -⟩, he0⟩, hp0⟩, -⟩, -⟩, -⟩ := h'
  have hwR : 0 < (g.width : ℝ) := by exact_mod_cast hw
  have E0 : Encl (Ival.ofRat (((l - 1 : ℕ) : ℚ) * g.width) : Ival α) (edge2 g (l - 1)) :=
    (Encl.ofRat _).congr (by simp [edge2])
  have E1 : Encl (Ival.ofRat ((l : ℚ) * g.width) : Ival α) (edge2 g l) :=
    (Encl.ofRat _).congr (by simp [edge2])
  have EW : Encl (Ival.ofRat g.width : Ival α) (edge2 g l - edge2 g (l - 1)) :=
    (Encl.ofRat _).congr (by
      rw [edge2, edge2, Nat.cast_sub (by omega : 1 ≤ l)]
      ring)
  refine ⟨hl, hwR, (Elem.pos_spec hp0).2, (Elem.lo_hi_of_encl E0).1, (Elem.lo_hi_of_encl E1).2,
    (Elem.lo_hi_of_encl EW).1, he0⟩

theorem edge2_mono (g : T2Grid) (hw : 0 < (g.width : ℝ)) {m m' : ℕ} (h : m ≤ m') :
    edge2 g m ≤ edge2 g m' := by
  unfold edge2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw.le

/-- The real value `Ψ_{Z,l,k}`: the computed value when it is confirmed nonnegative, else `0`. -/
noncomputable def psiR (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : ℝ :=
  if (T2.kPsi κ c d nR zlo zhi cd k).2 && Elem.nonneg (T2.kPsi κ c d nR zlo zhi cd k).1 then
    vl (T2.kPsi κ c d nR zlo zhi cd k).1 else 0

theorem psiR_nonneg (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : 0 ≤ psiR κ c d nR zlo zhi cd k := by
  unfold psiR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact (Elem.nonneg_spec h.2).2
  · exact le_rfl

theorem kPsiNN_lo (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : Elem.Lo (T2.kPsiNN κ c d nR zlo zhi cd k) (psiR κ c d nR zlo zhi cd k) := by
  unfold T2.kPsiNN psiR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact fun _ => ⟨(Elem.nonneg_spec h.2).1, le_rfl⟩
  · exact Elem.lo_zLo le_rfl

theorem cellPsi_lo (κ c d : α) (nR : ℕ) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    Elem.Lo (T2.cellPsi κ c d nR zlo zhi cd) (∑ k, psiR κ c d nR zlo zhi cd k) := by
  rw [Fin.sum_univ_three]
  exact Elem.lo_add (Elem.lo_add (kPsiNN_lo _ _ _ _ _ _ _ 0) (kPsiNN_lo _ _ _ _ _ _ _ 1))
    (kPsiNN_lo _ _ _ _ _ _ _ 2)

/-- The cell `(i, j)` of the level `l` is used. -/
def cellOK (g : T2Grid) (l i j : ℕ) : Bool :=
  (T2.levelAt g l : T2.Level α).ok && TriCell.sqInD i j g.hExp

/-- The real value `Ψ_k` of the cell `(i, j)` of the level `l`. -/
noncomputable def psiOf (κ c d : α) (g : T2Grid) (l i j : ℕ) (k : Fin 3) : ℝ :=
  psiR κ c d g.nRho (T2.levelAt g l : T2.Level α).zlo (T2.levelAt g l : T2.Level α).zhi
    (TriCell.cell i j g.hExp) k

/-- The real term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of a used cell. -/
noncomputable def termR (κ c d : α) (g : T2Grid) (l i j : ℕ) : ℝ :=
  if cellOK (α := α) g l i j then (1 / 2 ^ g.hExp) ^ 2 * (edge2 g l - edge2 g (l - 1)) *
    ∑ k, psiOf κ c d g l i j k else 0

/-- The real sum of the level `l`. -/
noncomputable def levelR (κ c d : α) (g : T2Grid) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ g.hExp), ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR κ c d g l i j

theorem termR_nonneg (κ c d : α) (g : T2Grid) (l i j : ℕ) : 0 ≤ termR κ c d g l i j := by
  unfold termR
  split_ifs with h
  · simp only [cellOK, Bool.and_eq_true] at h
    obtain ⟨-, hw, -, -, -, -, -⟩ := levelAt_ok (α := α) g l h.1
    have : edge2 g (l - 1) ≤ edge2 g l := edge2_mono g hw (by omega)
    have hs : 0 ≤ ∑ k, psiOf κ c d g l i j k :=
      Finset.sum_nonneg fun k _ => psiR_nonneg _ _ _ _ _ _ _ k
    have : 0 ≤ edge2 g l - edge2 g (l - 1) := by linarith
    positivity
  · exact le_rfl

theorem cellTerm_lo (κ c d : α) (g : T2Grid) (l i j : ℕ) :
    Elem.Lo (T2.cellTerm κ c d g (T2.levelAt g l : T2.Level α) i j) (termR κ c d g l i j) := by
  unfold T2.cellTerm termR
  by_cases h1 : cellOK (α := α) g l i j = true
  · have h1' : ((T2.levelAt g l : T2.Level α).ok && TriCell.sqInD i j g.hExp) = true := h1
    simp only [h1', h1, ↓reduceIte]
    simp only [Bool.and_eq_true] at h1'
    obtain ⟨-, hw, -, -, -, hW, -⟩ := levelAt_ok (α := α) g l h1'.1
    have hwp : 0 ≤ edge2 g l - edge2 g (l - 1) := by
      have := edge2_mono g hw (by omega : l - 1 ≤ l)
      linarith
    have e : (((1 : ℤ) : ℝ) / 2 ^ (2 * g.hExp)) = (1 / 2 ^ g.hExp) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm]
      norm_num
    have h4 := Elem.lo_mul (Elem.lo_mul (Elem.lo_cDn (α := α) 1 (2 * g.hExp)) hW (by positivity)
      hwp) (cellPsi_lo κ c d g.nRho (T2.levelAt g l : T2.Level α).zlo
        (T2.levelAt g l : T2.Level α).zhi
        (TriCell.cell i j g.hExp)) (by positivity)
      (Finset.sum_nonneg fun k _ => psiR_nonneg _ _ _ _ _ _ _ k)
    rw [e] at h4
    exact h4
  · have h1' : ((T2.levelAt g l : T2.Level α).ok && TriCell.sqInD i j g.hExp) = false := by
      simpa [cellOK] using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    have h1'' : cellOK (α := α) g l i j = false := by simpa using h1
    simp only [h1'', Bool.false_eq_true, ↓reduceIte]
    exact Elem.lo_zLo le_rfl

theorem levelVal_lo (κ c d : α) (g : T2Grid) (l : ℕ) :
    Elem.Lo (T2.levelVal κ c d g l) (levelR κ c d g l) := by
  unfold T2.levelVal levelR
  by_cases hl : (T2.levelAt g l : T2.Level α).ok = true
  · simp only [hl, ↓reduceIte]
    have hin : ∀ jj, Elem.Lo (DirArith.sumDn (fun i => T2.cellTerm κ c d g
        (T2.levelAt g l : T2.Level α) i jj) 0 (2 ^ (g.hExp - 1)))
        (∑ i ∈ Finset.range (2 ^ (g.hExp - 1)), termR κ c d g l i jj) := by
      intro jj hh
      have := DirArithModel.sumDn_le _ (fun i => termR κ c d g l i jj) 0 _
        (fun i _ _ hf _ => ((cellTerm_lo κ c d g l i jj) hf).2) hh
      simpa using this
    intro h
    have := DirArithModel.sumDn_le _ (fun jj => ∑ i ∈ Finset.range (2 ^ (g.hExp - 1)),
      termR κ c d g l i jj) 0 _ (fun jj _ _ hf _ => ((hin jj) hf).2) h
    simpa using this
  · have hl' : (T2.levelAt g l : T2.Level α).ok = false := by simpa using hl
    have h0 : ∀ i j, termR κ c d g l i j = 0 := by
      intro i j
      simp [termR, cellOK, hl']
    simp only [hl', Bool.false_eq_true, ↓reduceIte, h0, Finset.sum_const_zero]
    exact Elem.lo_zLo le_rfl

theorem levelR_nonneg (κ c d : α) (g : T2Grid) (l : ℕ) : 0 ≤ levelR κ c d g l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => termR_nonneg κ c d g l _ _

/-- The strip step of the check. -/
def stepOf (g : T2Grid) : α := (Ival.ofRat g.d : Ival α).hi

theorem rangeVal_lo {κ c : α} (hκ : vl κ = kappa0) (g : T2Grid) (l₀ l₁ : ℕ) :
    Elem.Lo (T2.rangeVal κ c g l₀ l₁) (4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t)) := by
  have hs : Elem.Lo (DirArith.sumDn (fun l => T2.levelVal κ c (stepOf g) g l) l₀ (l₁ - l₀))
      (∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t)) := by
    intro h
    exact DirArithModel.sumDn_le _ _ l₀ _ (fun l _ _ hf _ =>
      ((levelVal_lo κ c (stepOf g) g l) hf).2) h
  have h4 : Elem.Lo (Elem.cDn 4 0 : α × Bool) 4 := (Elem.lo_cDn 4 0).mono (by norm_num)
  have h4π := Elem.lo_mul h4 Elem.piLo_sound (by norm_num) Real.pi_pos.le
  have h4πκ := Elem.lo_mul h4π ((Elem.lo_chk κ).mono hκ.le) (by positivity) kappa0_pos.le
  exact Elem.lo_mul h4πκ hs (by have := kappa0_pos; positivity)
    (Finset.sum_nonneg fun _ _ => levelR_nonneg _ _ _ _ _)

/-- **Soundness of the check of a range**: a passed check bounds the part of the sum of
Proposition 8.12 over the levels of the range. -/
theorem range_sound {κ c : α} (hκ : vl κ = kappa0) (g : T2Grid) (l₀ l₁ : ℕ) (b : α)
    (h : T2.range κ c g l₀ l₁ b = true) :
    vl b ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (l₁ - l₀), levelR κ c (stepOf g) g (l₀ + t) := by
  have h' : ((T2.rangeVal κ c g l₀ l₁).2 && Elem.leC b (T2.rangeVal κ c g l₀ l₁).1) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (Elem.leC_spec h'.2).2.2.trans ((rangeVal_lo hκ g l₀ l₁) h'.1).2

/-! ## The family of cells -/

omit [DirArithModel α] in
theorem kPsi_cell_ok {κ c d : α} {nR : ℕ} {zlo zhi : α × Bool} {cd : TriCell.Cell α} {k : Fin 3}
    (h : (T2.kPsi κ c d nR zlo zhi cd k).2 = true) : cd.ok = true := by
  unfold T2.kPsi at h
  by_cases hok : T2.kOk κ c zlo zhi cd k = true
  · simp only [T2.kOk, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1
  · simp [hok] at h

/-- The cell of Proposition 8.12 for the square `(i, j)` of the level `l`. -/
noncomputable def mkCell {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) (h : cellOK (α := α) g l i j = true) : T2Cell kappa0 c0 where
  x0 := ((i : ℤ) : ℝ) / 2 ^ g.hExp
  y0 := ((j : ℤ) : ℝ) / 2 ^ g.hExp
  h := 1 / 2 ^ g.hExp
  ζlo := edge2 g (l - 1)
  ζhi := edge2 g l
  Ψ := psiOf κ c d g l i j
  h_pos := by positivity
  ζlo_pos := by
    simp only [cellOK, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, -, -, h7⟩ := levelAt_ok (α := α) g l h.1
    exact h3.trans_le (h4 h7).2
  ζ_lt := by
    simp only [cellOK, Bool.and_eq_true] at h
    obtain ⟨hl, hw, -, -, -, -, -⟩ := levelAt_ok (α := α) g l h.1
    unfold edge2
    refine mul_lt_mul_of_pos_right ?_ hw
    exact_mod_cast (by omega : l - 1 < l)
  sub := by
    simp only [cellOK, Bool.and_eq_true] at h
    exact TriCell.sqInD_sound h.2
  adm := by
    intro z hz ζ hζ k
    simp only [cellOK, Bool.and_eq_true] at h
    obtain ⟨-, -, h3, h4, h5, -, h7⟩ := levelAt_ok (α := α) g l h.1
    unfold psiOf psiR
    split_ifs with hk
    · simp only [Bool.and_eq_true] at hk
      obtain ⟨hz', h1, h2, h3', h3'', h3'''⟩ :=
        (TriCell.cell_sound _ _ _ (kPsi_cell_ok hk.1)).2 z hz
      exact kPsi_sound hκ hc d g.nRho h4 h5 (h3.trans_le (h4 h7).2) _
        ⟨hz', h1, h2, h3', h3'', h3'''⟩ hζ k hk.1
    · exact exists_T2Data_zero k z ζ

/-- The cells of the square `(i, j)` of the level `l`: one cell when it is used. -/
noncomputable def cellOpt {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) : List (T2Cell kappa0 c0) :=
  if h : cellOK (α := α) g l i j = true then [mkCell hκ hc d g l i j h] else []

theorem mem_cellOpt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j : ℕ} {C : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j) :
    ∃ h, C = mkCell hκ hc d g l i j h := by
  unfold cellOpt at hC
  split_ifs at hC with h
  · exact ⟨h, List.mem_singleton.mp hC⟩
  · simp at hC

theorem cellOpt_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (g : T2Grid)
    (l i j : ℕ) : ((cellOpt hκ hc d g l i j).map
      fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum = termR κ c d g l i j := by
  unfold cellOpt termR
  split_ifs with h
  · simp [mkCell]
  · simp

theorem disj_of_lt {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j l' i' j' : ℕ} {C C' : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l' i' j') (hll : l < l') : Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  have h2 := h
  simp only [cellOK, Bool.and_eq_true] at h2
  obtain ⟨-, hw, -⟩ := levelAt_ok (α := α) g l h2.1
  have hm : edge2 g l ≤ edge2 g (l' - 1) := edge2_mono g hw (by omega)
  simp only [T2Cell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun x hx hx' => ?_))
  simp only [Set.mem_Ioc] at hx hx'
  linarith [hx.2, hx'.1]

theorem disj_same {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l i j i' j' : ℕ} {C C' : T2Cell kappa0 c0} (hC : C ∈ cellOpt hκ hc d g l i j)
    (hC' : C' ∈ cellOpt hκ hc d g l i' j') (hne : (i, j) ≠ (i', j')) :
    Disjoint C.region C'.region := by
  obtain ⟨h, rfl⟩ := mem_cellOpt hC
  obtain ⟨h', rfl⟩ := mem_cellOpt hC'
  simp only [T2Cell.region, mkCell]
  refine Set.disjoint_prod.mpr (Or.inl (WP_N5.sqr_disjoint fun he => hne ?_))
  simp only [Prod.mk.injEq, Nat.cast_inj] at he ⊢
  exact he

/-- The cells of the level `l` (all squares of `D` of side `2^-hExp`). -/
noncomputable def levelCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (l : ℕ) : List (T2Cell kappa0 c0) :=
  (List.range (2 ^ g.hExp)).flatMap fun j =>
    (List.range (2 ^ (g.hExp - 1))).flatMap fun i => cellOpt hκ hc d g l i j

theorem mem_levelCells {κ c : α} {hκ : vl κ = kappa0} {hc : vl c = c0} {d : α} {g : T2Grid}
    {l : ℕ} {C : T2Cell kappa0 c0} (hC : C ∈ levelCells hκ hc d g l) :
    ∃ i j, C ∈ cellOpt hκ hc d g l i j := by
  simp only [levelCells, List.mem_flatMap] at hC
  obtain ⟨j, -, i, -, h⟩ := hC
  exact ⟨i, j, h⟩

theorem levelCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (l : ℕ) :
    (levelCells hκ hc d g l).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun j _ => ?_) (fun j j' hjj _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun i _ => ?_) (fun i i' hii _ x hx y hy => ?_)
    · unfold cellOpt
      split_ifs <;> simp
    · exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega
  · simp only [List.mem_flatMap] at hx hy
    obtain ⟨i, -, hx⟩ := hx
    obtain ⟨i', -, hy⟩ := hy
    exact disj_same hx hy fun he => by simp only [Prod.mk.injEq] at he; omega

/-- The cells of the levels `cut kk ≤ l < cut (kk + 1)`. -/
noncomputable def shardCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (cut : ℕ → ℕ) (kk : ℕ) : List (T2Cell kappa0 c0) :=
  (List.range (cut (kk + 1) - cut kk)).flatMap fun t => levelCells hκ hc d g (cut kk + t)

/-- The cells of all ranges. -/
noncomputable def allCells {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) : List (T2Cell kappa0 c0) :=
  (List.range K).flatMap (shardCells hκ hc d g cut)

theorem allCells_pairwise {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) {cut : ℕ → ℕ} (hmono : Monotone cut) :
    (allCells hκ hc d g K cut).Pairwise fun C C' => Disjoint C.region C'.region := by
  refine WP_N5.pairwise_flatMap_range _ _ _ (fun a _ => ?_) (fun a b hab _ x hx y hy => ?_)
  · refine WP_N5.pairwise_flatMap_range _ _ _ (fun t _ => levelCells_pairwise _ _ _ _ _)
      (fun t t' htt _ x hx y hy => ?_)
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (by omega)
  · simp only [shardCells, List.mem_flatMap] at hx hy
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', -, hy⟩ := hy
    obtain ⟨i, j, hx⟩ := mem_levelCells hx
    obtain ⟨i', j', hy⟩ := mem_levelCells hy
    exact disj_of_lt hx hy (WP_N5.cut_lt hmono hab (List.mem_range.mp ht))

theorem allCells_value {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α)
    (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) :
    ((allCells hκ hc d g K cut).map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum =
      ∑ kk ∈ Finset.range K, ∑ t ∈ Finset.range (cut (kk + 1) - cut kk),
        levelR κ c d g (cut kk + t) := by
  simp only [allCells, shardCells, levelCells, WP_N5.sum_map_flatMap_range, cellOpt_value, levelR]

end WP_N6

end TSPConstant
