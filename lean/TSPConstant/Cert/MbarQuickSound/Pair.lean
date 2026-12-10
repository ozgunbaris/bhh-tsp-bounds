/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Pair
import TSPConstant.Cert.MbarQuickSound.Cell

/-!
# Soundness of the value of a pair of squares of the quick check
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4 TSPCheck.Mbar DirArith WP_N8b DirArithModel

variable {α : Type} [DirArith α]

/-! ## The memo of the tables of lower disks -/

section Memo

variable (κ : α) (G : Geo α) (a1x a1y a2x a2y : α)

/-- The lower disks of the reference radii for `s2`. -/
def Lof (s2 : Ival α) : Nat → Dk α := fun j => ⟨siteX a1x a2x j, siteY a1y a2y j, rloV κ G s2 j⟩

/-- The lower radii and their flags depend on `s2` only through its upper end. -/
theorem rlo_hi {s2 s2' : Ival α} (h : s2.hi = s2'.hi) (j : Nat) :
    presB κ G s2 j = presB κ G s2' j ∧ rloV κ G s2 j = rloV κ G s2' j := by
  have hp : presB κ G s2 j = presB κ G s2' j := by
    unfold presB sjIv
    simp only [Ival.add, Ival.sub, Ival.mkChk]
    rw [h]
  refine ⟨hp, ?_⟩
  unfold rloV
  rw [hp]
  unfold rloIv sjIv
  simp only [Ival.add, Ival.sub, Ival.mkChk]
  rw [h]

/-- Every table of the memo holds the reference entries of the codes of lower disks for an `s2`
with its key. -/
def MemoInv (key : α → UInt64) (ops : Ops α) (M : Memo α) : Prop :=
  ∀ m, ∀ e ∈ M.getD m [], ∃ s2 : Ival α, key s2.hi = e.1 ∧
    ∀ c < 27, isLowCode c = true → (e.2.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      codeVal ops (Lof κ G a1x a1y a2x a2y s2) (Lof κ G a1x a1y a2x a2y s2) (presB κ G s2) c

theorem memoInv_replicate (key : α → UInt64) (ops : Ops α) (n : Nat) :
    MemoInv κ G a1x a1y a2x a2y key ops (Array.replicate n []) := by
  intro m e he
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at he
  split_ifs at he <;> simp at he

theorem memoGet_spec {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} {M : Memo α}
    (hM : MemoInv κ G a1x a1y a2x a2y key ops M) (m : Nat) (s2 : Ival α) (L : Nat → Dk α)
    (pres : Nat → Bool)
    (hL : ∀ j < 3, L j = Lof κ G a1x a1y a2x a2y s2 j ∧ pres j = presB κ G s2 j) :
    MemoInv κ G a1x a1y a2x a2y key ops (memoGet ops M m (key s2.hi) L pres).2 ∧
      ∀ c < 27, isLowCode c = true →
        ((memoGet ops M m (key s2.hi) L pres).1.getD c
          (Thunk.pure (Ival.zero, Ival.zero))).get =
          codeVal ops (Lof κ G a1x a1y a2x a2y s2) (Lof κ G a1x a1y a2x a2y s2)
            (presB κ G s2) c := by
  have hmg : memoGet ops M m (key s2.hi) L pres =
      match (M.getD m []).find? (fun e => e.1 == key s2.hi) with
      | some e => (e.2, M)
      | none => (lowTab ops L pres,
          M.setIfInBounds m ((key s2.hi, lowTab ops L pres) :: M.getD m [])) :=
    rfl
  rw [hmg]
  cases hf : (M.getD m []).find? (fun e => e.1 == key s2.hi) with
  | some e =>
    refine ⟨hM, fun c hc hl => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [beq_iff_eq] at hk
    obtain ⟨s2', hk', hT⟩ := hM m e hmem
    have hs : s2'.hi = s2.hi := hkey _ _ (by rw [hk', hk])
    have e1 : Lof κ G a1x a1y a2x a2y s2' = Lof κ G a1x a1y a2x a2y s2 := by
      funext j
      simp only [Lof, (rlo_hi κ G hs j).2]
    have e2 : presB κ G s2' = presB κ G s2 := by
      funext j
      exact (rlo_hi κ G hs j).1
    rw [hT c hc hl, e1, e2]
  | none =>
    have hnew : ∀ c < 27, isLowCode c = true →
        ((lowTab ops L pres).getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
          codeVal ops (Lof κ G a1x a1y a2x a2y s2) (Lof κ G a1x a1y a2x a2y s2)
            (presB κ G s2) c :=
      fun c hc hl => lowTab_get ops L _ _ pres _ c hc hl hL _
    refine ⟨fun m' e he => ?_, hnew⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at he
    by_cases h1 : m = m'
    · subst h1
      by_cases h2 : m < M.size
      · simp only [↓reduceIte, h2, Option.getD_some, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨s2, rfl, hnew⟩
        · exact hM m e he
      · simp only [↓reduceIte, h2, Option.getD_none] at he
        simp at he
    · simp only [h1, ↓reduceIte] at he
      exact hM m' e (by rw [Array.getD_eq_getD_getElem?]; exact he)

end Memo

end WP_N8c

end TSPConstant

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4 TSPCheck.Mbar DirArith WP_N8b DirArithModel

variable {α : Type} [DirArith α]

omit [DirArith α] in
theorem sel3_lt {β : Type} (v0 v1 v2 : β) (f : Nat → β) (h0 : v0 = f 0) (h1 : v1 = f 1)
    (h2 : v2 = f 2) (j : Nat) (hj : j < 3) : sel3 v0 v1 v2 j = f j := by
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- One step of `binLoopQ`. -/
theorem binLoopQ_succ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : Nat)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (l : Nat) (w z2 : Ival α) (lt : Tab α)
    (U : Nat → Dk α) (f b : Nat) (acc : α × Bool) (M : Memo α) :
    binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U (f + 1) b acc M =
      if (radiiV κ V (z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))) z2).1 == 0 then
        ((acc, b == 1), M)
      else if (radiiV κ V (z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))) z2).1 == 1
      then binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1) acc M
      else if decide (b < bMin) || skipU n0 n1
          (radiiV κ V (z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))) z2).2 then
        binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1) acc M
      else
        let s2 := z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))
        let R := (radiiV κ V s2 z2).2
        let L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α)
        let tm := memoGet ops M (l + b) (key s2.hi) L R.pres
        let v := cellQ ops R (binEdge κ c g.theta b) (dhiIv κ c g.theta b)
          (cellTab ops lt tm.1 L U R.pres)
        binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1)
          (if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v) else acc)
          tm.2 := rfl

variable [DirArithModel α]

/-- **The bins of one level of the quick check**: `binLoopQ` adds the values of cells of this
level with disjoint bins, and keeps the memo valid. -/
theorem binLoopQ_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (geo a1x a1y a2x a2y δ).ok = true) {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width)
    {l : ℕ} (hl : 1 ≤ l) {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} (hops : OpsOK ops) (bMin : Nat)
    (n0 n1 : α) {U : Nat → Dk α}
    (hU : ∀ j < 3, U j = ⟨siteX a1x a2x j, siteY a1y a2y j,
      rupV κ (geo a1x a1y a2x a2y δ) (z2Iv l g.width) j⟩) :
    ∀ (f b : ℕ) (acc : α × Bool) (A : ℝ) (M : Memo α), 1 ≤ b → Elem.Lo acc A →
      MemoInv κ (geo a1x a1y a2x a2y δ) a1x a1y a2x a2y key ops M →
      ∃ L : List (MCell kappa0 c0),
        (∀ C ∈ L, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧ ∃ b', b ≤ b' ∧ CellAt g.theta g.width C l b') ∧
        L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1
          (geoV (geo a1x a1y a2x a2y δ)) l (Ival.ofRat g.width) (z2Iv l g.width) (levTab ops U) U
          f b acc M).1.1 (A + WP_N8b.pairSum L) ∧
        MemoInv κ (geo a1x a1y a2x a2y δ) a1x a1y a2x a2y key ops
          (binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 (geoV (geo a1x a1y a2x a2y δ)) l
            (Ival.ofRat g.width) (z2Iv l g.width) (levTab ops U) U f b acc M).2 := by
  have hw' : (0 : ℝ) < g.width := by exact_mod_cast hw
  set G := geo a1x a1y a2x a2y δ with hGdef
  intro f
  induction f with
  | zero =>
    intro b acc A M _ hacc hM
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [binLoopQ, WP_N8b.pairSum] using hacc, hM⟩
  | succ f ih =>
    intro b acc A M hb hacc hM
    rw [binLoopQ_succ, show (z2Iv l g.width).add ((Ival.ofNat (2 * b)).mul
      (Ival.ofRat g.theta)) = (s2Iv l b g.width g.theta : Ival α) from rfl, radiiV_fst]
    rcases radii_status κ G (s2Iv l b g.width g.theta) (z2Iv l g.width) with hs | hs | hs
    · simp only [hs, beq_self_eq_true, ↓reduceIte]
      exact ⟨[], by simp, List.Pairwise.nil, by simpa [WP_N8b.pairSum] using hacc, hM⟩
    · simp only [hs, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      obtain ⟨L, hL1, hL2, hL3, hL4⟩ := ih (b + 1) acc A M (by omega) hacc hM
      refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3, hL4⟩
      obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
      exact ⟨b', by omega, hC'⟩
    · simp only [hs, OfNat.ofNat_ne_zero, beq_iff_eq, ↓reduceIte, OfNat.ofNat_ne_one]
      split
      · obtain ⟨L, hL1, hL2, hL3, hL4⟩ := ih (b + 1) acc A M (by omega) hacc hM
        refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3, hL4⟩
        obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
        exact ⟨b', by omega, hC'⟩
      · -- the cell is evaluated
        have hag := fun j hj => radiiV_snd κ G (s2Iv l b g.width g.theta) (z2Iv l g.width) j hj
        have hLm : ∀ j < 3, (⟨siteX a1x a2x j, siteY a1y a2y j,
            (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rlo j⟩ : Dk α) =
              Lof κ G a1x a1y a2x a2y (s2Iv l b g.width g.theta) j ∧
            (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.pres j =
              presB κ G (s2Iv l b g.width g.theta) j := by
          intro j hj
          obtain ⟨e1, e2, -, -, -⟩ := hag j hj
          rw [radii_snd] at e1 e2
          exact ⟨by rw [e2]; rfl, e1⟩
        obtain ⟨hM', htab⟩ := memoGet_spec κ G a1x a1y a2x a2y hkey hM (l + b)
          (s2Iv l b g.width g.theta)
          (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
            (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rlo j⟩ : Dk α))
          (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.pres hLm
        -- the table holds the reference entries
        have hT : ∀ c' < 27, ((cellTab ops (levTab ops U) (memoGet ops M (l + b)
            (key (s2Iv (α := α) l b g.width g.theta).hi)
            (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
              (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rlo j⟩ : Dk α))
            (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.pres).1
            (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
              (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rlo j⟩ : Dk α)) U
            (radiiV κ (geoV G) (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.pres).getD c'
              (Thunk.pure (Ival.zero, Ival.zero))).get =
            refEntry (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
                (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rlo j⟩ : Dk α))
              (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
                (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.rup j⟩ : Dk α))
              (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2.pres c' := by
          intro c' hc'
          rw [cellTab_get _ _ _ _ U _ c' hc' (fun hup => levTab_get ops U _ _ c' hc' hup _)
            (fun hlow => ?_) _, refEntry_eq hops.1 _ _ _ c' hc']
          · refine codeVal_ext hc' (fun j hj _ => ?_) (fun j hj _ => ?_)
            · obtain ⟨e1, e2, -, -, -⟩ := hag j hj
              exact ⟨by rw [e2], e1⟩
            · rw [hU j hj, radii_snd]
              rfl
          · rw [htab c' hc' hlow]
            refine codeVal_ext hc' (fun j hj _ => ?_)
              (fun j hj h2 => absurd h2 (low_digit hlow j hj))
            exact ⟨(hLm j hj).1.symm, (hLm j hj).2.symm⟩
        have hv := cellQ_eq hops.2.1 hops.2.2 _
          (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2 a1x a1y a2x
          a2y (binEdge κ c g.theta b) (dhiIv κ c g.theta b) _
          (fun j hj => ⟨(hag j hj).2.2.2.1, (hag j hj).2.2.2.2⟩) hT
        rw [hv]
        set v := cellVal a1x a1y a2x a2y (radii κ G (s2Iv l b g.width g.theta) (z2Iv l g.width)).2
          (binEdge κ c g.theta b) (dhiIv κ c g.theta b) with hvdef
        by_cases hvp : (v.2 && Elem.pos v.1) = true
        · simp only [hvp, ↓reduceIte]
          simp only [Bool.and_eq_true] at hvp
          obtain ⟨hf, hp⟩ := Elem.pos_spec hvp.2
          obtain ⟨C0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
            cell_of_bin hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hθ hw hl hb hs hvp.1
          have hwl : Elem.Lo ((Ival.ofRat g.width : Ival α).lo, (Ival.ofRat g.width : Ival α).ok)
              (g.width : ℝ) := (Elem.lo_hi_of_encl (Encl.ofRat _)).1
          have hvl : Elem.Lo v (val v.1) := fun _ => ⟨hf, le_rfl⟩
          have hacc' := Elem.lo_add hacc (Elem.lo_mul hwl hvl hw'.le hp.le)
          obtain ⟨L, hL1, hL2, hL3, hL4⟩ := ih (b + 1) _ _ _ (by omega) hacc' hM'
          have hC0 : CellAt g.theta g.width C0 l b := ⟨e8, e9, e10, e11⟩
          refine ⟨C0 :: L, ?_, ?_, ?_, hL4⟩
          · intro C hC
            rcases List.mem_cons.1 hC with rfl | hC
            · exact ⟨⟨e1, e2, e3, e4, e5, e6, e7, by rw [e12]; exact hp⟩, b, le_rfl, hC0⟩
            · obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
              exact ⟨(hL1 C hC).1, b', by omega, hC'⟩
          · refine List.Pairwise.cons (fun C hC => ?_) hL2
            obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
            exact etaD_disj hθ hw hC0 hC' hb (by omega) (Or.inr (by omega))
          · convert hL3 using 1
            simp only [WP_N8b.pairSum, List.map_cons, List.sum_cons, e8, e9, e12]
            ring
        · have hv' : (v.2 && Elem.pos v.1) = false := by simpa using hvp
          simp only [hv', Bool.false_eq_true, ↓reduceIte]
          obtain ⟨L, hL1, hL2, hL3, hL4⟩ := ih (b + 1) acc A _ (by omega) hacc hM'
          refine ⟨L, fun C hC => ⟨(hL1 C hC).1, ?_⟩, hL2, hL3, hL4⟩
          obtain ⟨b', hb', hC'⟩ := (hL1 C hC).2
          exact ⟨b', by omega, hC'⟩

omit [DirArithModel α] in
/-- One step of `levelLoopQ`. -/
theorem levelLoopQ_succ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : Nat)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (f l : Nat) (acc : α × Bool) (M : Memo α) :
    levelLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V (f + 1) l acc M =
      let U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j,
        sel3 (rupOf κ (z2Iv l g.width) V.th0 V.dl0) (rupOf κ (z2Iv l g.width) V.th1 V.dl1)
          (rupOf κ (z2Iv l g.width) V.th2 V.dl2) j⟩ : Dk α)
      let r := binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l (Ival.ofRat g.width)
        (z2Iv l g.width) (levTab ops U) U g.nBins 1 acc M
      if r.1.2 then r.1.1
      else levelLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V f (l + 1) r.1.1 r.2 :=
  rfl

/-- **The levels of a pair of squares of the quick check**: `levelLoopQ` adds the values of cells
with disjoint levels and bins. -/
theorem levelLoopQ_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (geo a1x a1y a2x a2y δ).ok = true) {g : Cfg} (hθ : 0 < g.theta) (hw : 0 < g.width)
    {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} (hops : OpsOK ops) (bMin : Nat)
    (n0 n1 : α) :
    ∀ (f l : ℕ) (acc : α × Bool) (A : ℝ) (M : Memo α), 1 ≤ l → Elem.Lo acc A →
      MemoInv κ (geo a1x a1y a2x a2y δ) a1x a1y a2x a2y key ops M →
      ∃ L : List (MCell kappa0 c0),
        (∀ C ∈ L, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧
          ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAt g.theta g.width C l' b') ∧
        L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
        Elem.Lo (levelLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1
          (geoV (geo a1x a1y a2x a2y δ)) f
          l acc M) (A + WP_N8b.pairSum L) := by
  intro f
  induction f with
  | zero =>
    intro l acc A M _ hacc _
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [levelLoopQ, WP_N8b.pairSum] using hacc⟩
  | succ f ih =>
    intro l acc A M hl hacc hM
    rw [levelLoopQ_succ]
    have hU : ∀ j < 3, (⟨siteX a1x a2x j, siteY a1y a2y j,
        sel3 (rupOf κ (z2Iv l g.width) (geoV (geo a1x a1y a2x a2y δ)).th0
          (geoV (geo a1x a1y a2x a2y δ)).dl0)
          (rupOf κ (z2Iv l g.width) (geoV (geo a1x a1y a2x a2y δ)).th1
          (geoV (geo a1x a1y a2x a2y δ)).dl1)
          (rupOf κ (z2Iv l g.width) (geoV (geo a1x a1y a2x a2y δ)).th2
          (geoV (geo a1x a1y a2x a2y δ)).dl2) j⟩ : Dk α) =
        ⟨siteX a1x a2x j, siteY a1y a2y j, rupV κ (geo a1x a1y a2x a2y δ) (z2Iv l g.width) j⟩ := by
      intro j hj
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    obtain ⟨L1, hL1, hP1, hS1, hM1⟩ := binLoopQ_sound hκ hc hh hμ1 hμ2 hz h1 hδ hc1 hc2 hG hθ hw
      hl hkey hops bMin n0 n1 hU g.nBins 1 acc A M le_rfl hacc hM
    have hL1' : ∀ C ∈ L1, PairCell x1 y1 x2 y2 h μ1 μ2 C ∧
        ∃ l' b', l ≤ l' ∧ 1 ≤ b' ∧ CellAt g.theta g.width C l' b' := by
      intro C hC
      obtain ⟨hp, b', hb', hC'⟩ := hL1 C hC
      exact ⟨hp, l, b', le_rfl, hb', hC'⟩
    dsimp only
    split
    · exact ⟨L1, hL1', hP1, hS1⟩
    · obtain ⟨L2, hL2, hP2, hS2⟩ := ih (l + 1) _ _ _ (by omega) hS1 hM1
      refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_append.1 hC with hC | hC
        · exact hL1' C hC
        · obtain ⟨hp, l', b', hl', hb', hC'⟩ := hL2 C hC
          exact ⟨hp, l', b', by omega, hb', hC'⟩
      · refine List.pairwise_append.2 ⟨hP1, hP2, fun C hC C' hC' => ?_⟩
        obtain ⟨-, b, hb, hCb⟩ := hL1 C hC
        obtain ⟨-, l', b', hl', hb', hC'b⟩ := hL2 C' hC'
        exact etaD_disj hθ hw hCb hC'b (by omega) hb' (Or.inl (by omega))
      · convert hS2 using 1
        simp only [WP_N8b.pairSum, List.map_append, List.sum_append]
        ring

omit [DirArithModel α] in
theorem pairValQ_eq (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : ℕ) (ixa : ℤ) (iya : ℕ)
    (ixb iyb : ℤ) :
    pairValQ κ c g key ops bMin ixa iya ixb iyb =
      if exactB (α := α) g ixa iya ixb iyb && (geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi).ok then
        levelLoopQ κ c g key ops bMin (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1))
          ((((pt (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)).sqr.add
            (pt (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1) : α)).sqr).sqrt).hi)
          ((((pt (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1) : α)).sqr.add
            (pt (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1) : α)).sqr).sqrt).hi)
          (geoV (geo
          (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) (deltaIv (α := α) g).hi))
          g.nLevels 1 Elem.zLo (Array.replicate (g.nLevels + g.nBins + 2) [])
      else Elem.zLo :=
  rfl

/-- **The cells of a pair of squares of the quick check** (Proposition 8.32): `pairValQ` is a
lower bound of the sum of `(η_l - η_{l-1}) Ψ` over cells of the pair with disjoint levels and
bins. -/
theorem pairValQ_sound {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : Cfg)
    {key : α → UInt64} (hkey : ∀ a b, key a = key b → a = b)
    {ops : Ops α} (hops : OpsOK ops) (bMin : ℕ) (ixa : ℤ)
    (iya : ℕ) (ixb iyb : ℤ) {μ1 μ2 : ℝ}
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr (ixa * hR g) (iya * hR g) (hR g) ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr (ixb * hR g) (iyb * hR g) (hR g) ∩ cdisk (0, 0) 1)) :
    ∃ L : List (MCell kappa0 c0),
      (∀ C ∈ L, PairCell (ixa * hR g) (iya * hR g) (ixb * hR g) (iyb * hR g) (hR g) μ1 μ2 C ∧
        ∃ l b, 1 ≤ l ∧ 1 ≤ b ∧ CellAt g.theta g.width C l b) ∧
      L.Pairwise (fun C C' => Disjoint (etaD C) (etaD C')) ∧
      Elem.Lo (pairValQ κ c g key ops bMin ixa iya ixb iyb) (WP_N8b.pairSum L) := by
  rw [pairValQ_eq]
  split
  · rename_i hcond
    simp only [exactB, Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ex1, ex2⟩, ex3⟩, ex4⟩, ex5⟩, ex6⟩, hδok⟩, hθ⟩, hw⟩, hG⟩ := hcond
    have hh : 0 < hR g := by unfold hR; positivity
    have h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1 := by rw [dyadic_exact ex5]; simp
    obtain ⟨fu, fd, hle⟩ := leFin_sound ex6
    have hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0 :=
      ⟨fd, le_antisymm (val_zeroDn_le fd) ((zero_le_val_zeroUp fu).trans hle)⟩
    have hδ : Encl (deltaIv (α := α) g) (((1 : ℤ) : ℝ) / 2 ^ (g.hExp + 1) * √((2 : ℕ) : ℝ)) :=
      (Encl.ofDyadic (α := α) 1 (g.hExp + 1)).mul (Encl.ofNat (α := α) 2).sqrt
    have hδv : hR g / 2 * Real.sqrt 2 ≤ val (deltaIv (α := α) g).hi := by
      have := Encl.le_hi hδ hδok
      convert this using 1
      unfold hR
      push_cast
      rw [pow_succ]
      field_simp
    have hδ0 : 0 ≤ val (deltaIv (α := α) g).hi :=
      le_trans (by have := hh.le; positivity) hδv
    have hcen : ∀ (m : ℤ) (h : DirArith.leFin (DirArith.ofDyadicUp (2 * m + 1) (g.hExp + 1))
        (DirArith.ofDyadicDn (2 * m + 1) (g.hExp + 1) : α) = true),
        val (DirArith.ofDyadicDn (2 * m + 1) (g.hExp + 1) : α) = m * hR g + hR g / 2 := by
      intro m h
      rw [dyadic_exact h]
      unfold hR
      push_cast
      rw [pow_succ]
      field_simp
    have hc1 : ∀ ξ ∈ csqr (ixa * hR g) (iya * hR g) (hR g),
        nrm (ξ - siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 0 =
          (ixa * hR g + hR g / 2, iya * hR g + hR g / 2) := by
        simp only [WP_N8b.siteR, siteX, siteY]
        rw [hcen ixa ex1, hcen (iya : ℤ) ex2]
        simp
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    have hc2 : ∀ ξ ∈ csqr (ixb * hR g) (iyb * hR g) (hR g),
        nrm (ξ - siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1) ≤
          val (deltaIv (α := α) g).hi := by
      intro ξ hξ
      have e : siteR (DirArith.ofDyadicDn (2 * ixa + 1) (g.hExp + 1) : α)
          (DirArith.ofDyadicDn (2 * (iya : ℤ) + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * ixb + 1) (g.hExp + 1))
          (DirArith.ofDyadicDn (2 * iyb + 1) (g.hExp + 1)) 1 =
          (ixb * hR g + hR g / 2, iyb * hR g + hR g / 2) := by
        simp only [WP_N8b.siteR, siteX, siteY]
        rw [hcen ixb ex3, hcen iyb ex4]
      rw [e]
      exact (csqr_dist hh hξ).trans hδv
    obtain ⟨L, hL, hP, hS⟩ := levelLoopQ_sound hκ hc hh hμ1 hμ2 hz h1 hδ0 hc1 hc2 hG hθ hw hkey
      hops bMin _ _ g.nLevels 1 Elem.zLo 0 _ le_rfl (Elem.lo_zLo le_rfl)
      (memoInv_replicate _ _ _ _ _ _ _ _ _)
    refine ⟨L, fun C hC => ?_, hP, by simpa using hS⟩
    obtain ⟨hp, l, b, hl, hb, hC'⟩ := hL C hC
    exact ⟨hp, l, b, hl, hb, hC'⟩
  · exact ⟨[], by simp, List.Pairwise.nil, by simpa [WP_N8b.pairSum] using Elem.lo_zLo le_rfl⟩


end WP_N8c

end TSPConstant
