/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3BSound.Free

/-!
# Bins and strips of the check of `T₃` with choice (B)

Helper module of WP-N12b for Proposition 8.18 (`prop:cells3`, paper:1868-1965): WP-N6's proofs
for `TSPCheck.T3` (`TSPConstant/Cert/T3Sound`), copied for the functions of `TSPCheck.T3B` with
the names suffixed by `B` and WP-N6's `lrK_sound` replaced by `lrKB_sound` (choice (B) of (vii)
where it is certified, module `Cert/T3BSound/Free`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12b

open WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- **Soundness of the strips of a high bin** (Proposition 8.18 (v), (vi), (viii) with
Proposition 8.15). -/
theorem stripLoop3_soundB {cd : TriCell.Cell α} {k : Fin 3} {B : T3.Bin α} {abar rb d : α}
    {nR : ℕ} {z : Pt} (hg : WP_N5.GeoOK cd z) (hek : side z (nearV k) k ≤ vl B.Ae)
    (hfk : side z (farV k) k ≤ vl B.Af) (hef : side z (nearV k) (farV k) ≤ vl B.Af)
    (hdU : side z (nearV k) k ≤ vl B.dU) {lo hi : ℝ} (hhi : hi ≤ vl B.dU)
    (hb : BinGeo B lo hi) (hrb : 0 < vl rb) (s0r : ℝ) :
    ∀ (n : ℕ) (sp : α), vl sp ≤ s0r → ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
      ∃ L : List T3Strip,
        (∀ s ∈ L, Strip3OK z k (vl abar) (vl B.Ae) (vl B.Af) s0r lo hi s ∧ s.sHi ≤ vl sp) ∧
        L.Pairwise (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
        Elem.Lo (T3B.stripLoop cd k B abar rb d nR n sp acc) (x + (L.map (c3 (vl rb))).sum) := by
  intro n
  induction n with
  | zero =>
    intro sp _ acc x hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3B.stripLoop] using hx⟩
  | succ n ih =>
    intro sp hsp acc x hx
    by_cases hstop : Elem.leC sp B.Ae = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.stripLoop, hstop, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hstop' : Elem.leC sp B.Ae = false := by simpa using hstop
    by_cases hok : (T3.stepAt d abar B sp).ok = true
    swap
    · have hok' : (T3.stepAt d abar B sp).ok = false := by simpa using hok
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.stripLoop, hstop', hok', Bool.false_eq_true, ↓reduceIte, List.map_nil,
        List.sum_nil, add_zero]
      exact hx
    obtain ⟨hs1, hs2, hb1⟩ : vl B.Ae ≤ vl (T3.stepAt d abar B sp).s ∧
        vl (T3.stepAt d abar B sp).s < vl sp ∧
        max (vl abar - vl (T3.stepAt d abar B sp).s) (vl B.Af) ≤ vl (T3.stepAt d abar B sp).b :=
      stepAt_spec d (⟨abar, B.Ae, B.Af, B.Ae, B.Af, B.Af, true⟩ : T2.KNum α) sp hok
    set r := T3.stepAt d abar B sp with hr
    have hsr : vl r.s ≤ s0r := by linarith
    have hbf : vl B.Af ≤ vl r.b := (le_max_right _ _).trans hb1
    set dA := T2.ringK cd.geo k r.s sp r.b B.dU with hdA
    by_cases hd : (dA.2 && Elem.pos dA.1) = true
    swap
    · have hd' : (dA.2 && Elem.pos dA.1) = false := by simpa using hd
      have eM : T3B.stripLoop cd k B abar rb d nR (n + 1) sp acc =
          T3B.stripLoop cd k B abar rb d nR n r.s acc := by
        simp only [T3B.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr acc x hx
      refine ⟨L, fun s hs => ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩, hL2, ?_⟩
      rw [eM]
      exact hL3
    have hd2 := hd
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hD0, hD1⟩ := ringK_sound' hg k r.s sp r.b B.dU (hef.trans hbf) hdU hhi hs2.le hd.1
    set lr := T3B.lrK cd k B sp r.b nR with hlr
    set w := T3.upsLo lr.1 lr.2 with hw
    by_cases hwp : (w.2 && Elem.pos w.1) = true
    swap
    · have hwp' : (w.2 && Elem.pos w.1) = false := by simpa using hwp
      have eM : T3B.stripLoop cd k B abar rb d nR (n + 1) sp acc =
          T3B.stripLoop cd k B abar rb d nR n r.s acc := by
        simp only [T3B.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hlr, ← hw, hwp']
      obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr acc x hx
      refine ⟨L, fun s hs => ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩, hL2, ?_⟩
      rw [eM]
      exact hL3
    set U := T2.unionK cd k r.s r.b B.dU with hU
    set c := T3.stripTerm rb U.1 dA.1 w with hc
    by_cases hgood : (U.2 && c.2 && Elem.pos c.1) = true
    swap
    · have hgood' : (U.2 && c.2 && Elem.pos c.1) = false := by simpa using hgood
      have eM : T3B.stripLoop cd k B abar rb d nR (n + 1) sp acc =
          T3B.stripLoop cd k B abar rb d nR n r.s acc := by
        simp only [T3B.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hlr, ← hw, hwp, ← hU, ← hc, hgood']
      obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr acc x hx
      refine ⟨L, fun s hs => ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩, hL2, ?_⟩
      rw [eM]
      exact hL3
    have eM : T3B.stripLoop cd k B abar rb d nR (n + 1) sp acc =
        T3B.stripLoop cd k B abar rb d nR n r.s (Elem.addLo acc c) := by
      simp only [T3B.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
        ← hlr, ← hw, hwp, ← hU, ← hc, hgood]
    have hgood2 := hgood
    simp only [Bool.and_eq_true] at hgood2
    obtain ⟨⟨hUt, hct⟩, hcp⟩ := hgood2
    have hwt : w.2 = true := ((Bool.and_eq_true _ _).mp hwp).1
    obtain ⟨hUle, hUpos⟩ := unionK_sound' cd k r.s r.b B.dU hg.hz hhi hUt
    obtain ⟨hl1, hl2, hl1n, hl2n, hwlo⟩ := upsLo_spec hwt
    obtain ⟨hLle, hRle⟩ := lrKB_sound hg k B hb sp r.b nR (hek.trans (by linarith))
      (hfk.trans hbf) hl1 hl2
    set st : T3Strip := ⟨vl r.s, vl sp, vl r.b, vl lr.1.1, vl lr.2.1, vl U.1, vl dA.1⟩ with hst
    have hCt : Elem.Lo c (c3 (vl rb) st) := by
      have := stripTerm3_lo (rb := rb) (U := U.1) (dA := dA.1) hwlo (ups_nonneg hl1n hl2n) hUpos
        hD0 hrb.le
      simpa [c3, hst] using this
    have hstOK : Strip3OK z k (vl abar) (vl B.Ae) (vl B.Af) s0r lo hi st :=
      ⟨hs1, hs2, hsp, hb1, hl1n, hLle, hl2n, hRle, hUle, hD0, hD1⟩
    obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr (Elem.addLo acc c) (x + c3 (vl rb) st)
      (Elem.lo_add hx hCt)
    refine ⟨st :: L, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with hs | hs
      · subst hs
        exact ⟨hstOK, le_rfl⟩
      · exact ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩
    · refine List.Pairwise.cons (fun b hb => ?_) hL2
      refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
      have := (hL1 b hb).2
      simp only [Set.mem_Ioc] at ht1 ht2
      simp only [hst] at ht1
      linarith [ht1.1, ht2.2]
    · rw [eM]
      simpa [add_assoc] using hL3

omit [DirArithModel α] in
theorem quadTerm_eqB (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (abar rb : α) (nR : ℕ) :
    T3B.quadTerm cd k B abar rb nR =
      if (T3.upsLo (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).1
            (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).2).2 &&
          Elem.pos (T3.upsLo (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).1
            (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).2).1 then
        if (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).2 &&
            (Elem.mulLo (T3.upsLo (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).1
              (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).2)
              (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
                (Elem.chk rb))).2 &&
            Elem.pos (Elem.mulLo (T3.upsLo (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).1
              (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).2)
              (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
                (Elem.chk rb))).1
        then Elem.mulLo (T3.upsLo (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).1
              (T3B.lrK cd k B (T3.s0Of abar B).hi B.Af nR).2)
              (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
                (Elem.chk rb))
        else Elem.zLo
      else Elem.zLo := rfl

/-- **Soundness of one high bin** (Proposition 8.18 with Proposition 8.15, high bins): a passed
bin value is at most the value of data satisfying the conditions of the bin. -/
theorem binVal_soundB {cd : TriCell.Cell α} {k : Fin 3} {B : T3.Bin α} {abar rb d : α}
    {nR : ℕ} {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hek : side z (nearV k) k ≤ vl B.Ae)
    (hfk : side z (farV k) k ≤ vl B.Af) (hef : side z (nearV k) (farV k) ≤ vl B.Af)
    (hdU : side z (nearV k) k ≤ vl B.dU) {lo hi : ℝ} (hhi : hi ≤ vl B.dU)
    (hb : BinGeo B lo hi) (hrb : 0 < vl rb) (hlo0 : 0 ≤ lo) (hlohi : lo < hi)
    (hsh : side z (nearV k) k ≤ hi) (hhk : hi ≤ longSide z k)
    (hAe : AeFun kappa0 ζ z k (max lo (side z (nearV k) k)) ≤ vl B.Ae)
    (hAf : AfFun kappa0 ζ z k (max lo (side z (nearV k) k)) ≤ vl B.Af) :
    ∃ Bd : T3High, Bd.lo = lo ∧ Bd.hi = hi ∧ HighOK z ζ k (vl abar) Bd ∧
      Elem.Lo (T3B.binVal cd k B abar rb d nR) (highValue (vl rb) Bd) := by
  unfold T3B.binVal
  by_cases hs : ((T3.s0Of abar B).ok && ((Ival.point abar).sub (Ival.point B.Af)).ok) = true
  swap
  · have hs' : ((T3.s0Of abar B).ok &&
        ((Ival.point abar).sub (Ival.point B.Af)).ok) = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨lo, hi, vl B.Ae, vl B.Af, max (vl B.Ae) (vl abar - vl B.Af), 0, 0,
      U3 z k hi (max (vl B.Ae) (vl abar - vl B.Af)) (vl B.Af), []⟩, rfl, rfl,
      ⟨hlo0, hlohi, hsh, hhk, hAe, hAf, le_rfl, le_rfl, area_nonneg _, le_rfl,
        sub_nonneg.2 (Lam3_mono z k hlohi.le _ _), le_rfl, by simp, List.Pairwise.nil⟩, ?_⟩
    exact Elem.lo_zLo (by simp [highValue, ups])
  simp only [hs, ↓reduceIte]
  have hs2 := hs
  simp only [Bool.and_eq_true] at hs2
  set s0 := (T3.s0Of abar B).hi with hs0d
  have hs0 : max (vl B.Ae) (vl abar - vl B.Af) ≤ vl s0 := by
    have h1 := maxIv_hi B.Ae ((Ival.point abar).sub (Ival.point B.Af)).hi hs2.1
    have h2 := (Encl.sub (Encl.point abar) (Encl.point B.Af)).le_hi hs2.2
    exact (max_le_max le_rfl h2).trans h1
  have hxe : side z (nearV k) k ≤ vl s0 := hek.trans ((le_max_left _ _).trans hs0)
  set lr := T3B.lrK cd k B s0 B.Af nR with hlr
  set w := T3.upsLo lr.1 lr.2 with hw
  set U := T2.unionK cd k s0 B.Af B.dU with hU
  set c := Elem.mulLo w (Gamma.ipLo 9 (Elem.chk U.1) (Elem.chk rb)) with hc
  set qc := ((w.2 && Elem.pos w.1) && (U.2 && c.2 && Elem.pos c.1)) with hqc
  set L0 : ℝ := if qc then vl lr.1.1 else 0 with hL0
  set R0 : ℝ := if qc then vl lr.2.1 else 0 with hR0
  set U0 : ℝ := if qc then vl U.1 else U3 z k hi (vl s0) (vl B.Af) with hU0
  have hq : Elem.Lo (T3B.quadTerm cd k B abar rb nR) (ups L0 R0 * Ip 9 U0 (vl rb)) := by
    have eQ : T3B.quadTerm cd k B abar rb nR = if qc then c else Elem.zLo := by
      rw [quadTerm_eqB, ← hs0d, ← hlr, ← hw, ← hU, ← hc, hqc]
      by_cases h1 : (w.2 && Elem.pos w.1) = true
      · simp only [h1, ↓reduceIte, Bool.true_and]
      · have h1' : (w.2 && Elem.pos w.1) = false := by simpa using h1
        simp only [h1', Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rw [eQ, hL0, hR0, hU0]
    by_cases hq : qc = true
    · simp only [hq, ↓reduceIte]
      have hq2 := hq
      rw [hqc] at hq2
      simp only [Bool.and_eq_true] at hq2
      obtain ⟨⟨hwt, -⟩, ⟨hUt, -⟩, -⟩ := hq2
      obtain ⟨-, -, hl1n, hl2n, hwlo⟩ := upsLo_spec hwt
      obtain ⟨-, hUpos⟩ := unionK_sound' cd k s0 B.Af B.dU hg.hz hhi hUt
      exact Elem.lo_mul hwlo (Gamma.ipLo_sound 9 (Elem.hi_chk _) (Elem.hi_chk _) hUpos hrb.le)
        (ups_nonneg hl1n hl2n) (Gamma.Ip_nonneg_of_nonneg 9 _ hrb.le)
    · have hq' : qc = false := by simpa using hq
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
      exact Elem.lo_zLo (by simp [ups])
  have hLR : 0 ≤ L0 ∧ L0 ≤ Lam3 z k lo (vl s0) (vl B.Af) ∧ 0 ≤ R0 ∧
      R0 ≤ Lam3 z k hi (vl s0) (vl B.Af) - Lam3 z k lo (vl s0) (vl B.Af) ∧
      U3 z k hi (vl s0) (vl B.Af) ≤ U0 := by
    rw [hL0, hR0, hU0]
    by_cases hq : qc = true
    · simp only [hq, ↓reduceIte]
      rw [hqc] at hq
      simp only [Bool.and_eq_true] at hq
      obtain ⟨⟨hwt, -⟩, ⟨hUt, -⟩, -⟩ := hq
      obtain ⟨hl1, hl2, hl1n, hl2n, -⟩ := upsLo_spec hwt
      obtain ⟨hLle, hRle⟩ := lrKB_sound hg k B hb s0 B.Af nR hxe hfk hl1 hl2
      exact ⟨hl1n, hLle, hl2n, hRle, (unionK_sound' cd k s0 B.Af B.dU hg.hz hhi hUt).1⟩
    · have hq' : qc = false := by simpa using hq
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, area_nonneg _, le_rfl, sub_nonneg.2 (Lam3_mono z k hlohi.le _ _), le_rfl⟩
  obtain ⟨L, hL1, hL2, hL3⟩ := stripLoop3_soundB (abar := abar) (d := d) (nR := nR) hg hek hfk
    hef hdU hhi hb hrb (vl s0) T2.stripFuel s0 le_rfl _ _ hq
  refine ⟨⟨lo, hi, vl B.Ae, vl B.Af, vl s0, L0, R0, U0, L⟩, rfl, rfl,
    ⟨hlo0, hlohi, hsh, hhk, hAe, hAf, hs0, hLR.1, hLR.2.1, hLR.2.2.1, hLR.2.2.2.1,
      hLR.2.2.2.2, fun s hs => (hL1 s hs).1, hL2⟩, hL3⟩


end WP_N12b

end TSPConstant
