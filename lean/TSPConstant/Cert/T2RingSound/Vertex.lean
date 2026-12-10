/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2Sound.Family
import TSPConstant.Cert.T2RingSound.RingTerm

/-!
# One open vertex of the check of `T₂` with the ring term

Helper module of WP-N12a for Proposition 8.12 (`prop:cells2`, paper:1510-1555) with
Proposition 8.9 (`prop:scale2`) and item (vii): the strips of `T2Ring.stripLoop` satisfy the
conditions of Proposition 8.9 with the ring term `Λ̲^ring_j` (`stripLoop_sound`), and the value of
an open vertex is at most the value of admissible data (`kPsi_sound`). WP-N6's lemmas for the
numbers (i)-(iv) (`TSPConstant/Cert/T2Sound/Vertex.lean`) apply unchanged, and the free areas and
ring bounds (v), (vi) are sound by `TSPConstant/Cert/T2RingSound/Fast.lean`.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12a

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- `addIfPos acc c` is `acc` plus `c` when `c` is confirmed positive. -/
theorem addIfPos_lo {acc c : α × Bool} {x y : ℝ} (hacc : Elem.Lo acc x)
    (hc : (c.2 && Elem.pos c.1) = true → Elem.Lo c y) :
    Elem.Lo (T2Ring.addIfPos acc c) (x + if (c.2 && Elem.pos c.1) = true then y else 0) := by
  unfold T2Ring.addIfPos
  split_ifs with h
  · exact Elem.lo_add hacc (hc h)
  · simpa using hacc

/-- The ring term of a strip, `Λ̲^ring I₇(Ū, r̄)`. -/
theorem ringTerm_lo {il lr : α × Bool} {I : ℝ} (hil : Elem.Lo il I) (hI : 0 ≤ I)
    (hlr : 0 < vl lr.1) (hfin : DirArith.isFin lr.1 = true) :
    Elem.Lo (T2Ring.ringTerm il lr) (vl lr.1 * I) :=
  Elem.lo_mul (fun _ => ⟨hfin, le_rfl⟩) hil hlr.le hI

/-- The term `Λ̲ (I₇(Ū, r̄) - I₇(Ū + Δ̲, r̄))` of a strip. -/
theorem diffTerm_lo {rb U L dA : α} {il : α × Bool} (hil : Elem.Lo il (Ip 7 (vl U) (vl rb)))
    (hU : 0 < vl U) (hL : 0 ≤ vl L) (hd : 0 ≤ vl dA) (hrb : 0 ≤ vl rb) :
    Elem.Lo (T2Ring.diffTerm rb U L dA il)
      (vl L * (Ip 7 (vl U) (vl rb) - Ip 7 (vl U + vl dA) (vl rb))) :=
  Elem.lo_mul (Elem.lo_chk L) (Elem.lo_sub hil (Gamma.ipHi_sound 7
    (Elem.lo_add (Elem.lo_chk U) (Elem.lo_chk dA)) (Elem.lo_chk rb))) hL
    (sub_nonneg.2 (Gamma.Ip_anti_UR 7 hU (by linarith) hrb le_rfl))

/-- The real strips of the loop `T2Ring.stripLoop`, in the same order: a strip with a union bound
gets the free area and ring bound of its term `Λ̲ (I₇(Ū) - I₇(Ū + Δ̲))` when this term is added,
else `0`, and the ring term `Λ̲^ring` when the term `Λ̲^ring I₇(Ū)` is added, else `0`. -/
noncomputable def stripsR (cd : TriCell.Cell α) (k : Fin 3) (N : T2.KNum α) (rb d : α)
    (nR : ℕ) (wl : α × Bool) : ℕ → α → List T2Strip
  | 0, _ => []
  | n + 1, sp =>
    if Elem.leC sp N.Ae then []
    else
      let r := T2.stepAt d N sp
      if r.ok then
        let pf := T2Ring.psiFD cd.geo k r.s r.b
        let dA := T2Ring.ringKD cd.geo k r.s sp N.muk pf
        let lr := T2Ring.ringInK cd.geo k r.s sp N.mlo pf wl
        let dOk := dA.2 && Elem.pos dA.1
        let lOk := lr.2 && Elem.pos lr.1
        if dOk || lOk then
          let U := T2.unionK cd k r.s r.b N.muk
          if U.2 then
            let il := Gamma.ipLo 7 (Elem.chk U.1) (Elem.chk rb)
            let c1 := T2Ring.ringTerm il lr
            let L := T2Ring.freeKD cd.geo k sp r.b N.mlo nR
            let c2 := T2Ring.diffTerm rb U.1 L.1 dA.1 il
            let use1 := lOk && (c1.2 && Elem.pos c1.1)
            let use2 := dOk && (L.2 && Elem.pos L.1) && (c2.2 && Elem.pos c2.1)
            ⟨vl r.s, vl sp, vl r.b, vl U.1, if use2 then vl L.1 else 0,
              if use2 then vl dA.1 else 0, if use1 then vl lr.1 else 0⟩ ::
              stripsR cd k N rb d nR wl n r.s
          else stripsR cd k N rb d nR wl n r.s
        else stripsR cd k N rb d nR wl n r.s
      else []

/-- **Soundness of the strips** of one open vertex (Proposition 8.12 (iii)-(vii) with
Proposition 8.9 and Lemma 8.11): every strip satisfies the conditions of Proposition 8.9, the
strips are disjoint, and the loop adds lower bounds of their contributions. -/
theorem stripLoop_sound {cd : TriCell.Cell α} {k : Fin 3} {N : T2.KNum α} {rb d : α} {nR : ℕ}
    {wl : α × Bool} {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : WP_N6.KOK z ζ k N rb)
    (hwl : Elem.Lo wl (triAngle z (nearV k))) (s0r : ℝ) :
    ∀ (n : ℕ) (sp : α), vl sp ≤ s0r →
      (∀ st ∈ stripsR cd k N rb d nR wl n sp,
        WP_N6.StripOK2 z k (vl N.Ae) (vl N.abar) (vl N.Af) s0r st ∧ st.sHi ≤ vl sp) ∧
      (stripsR cd k N rb d nR wl n sp).Pairwise
        (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
      ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
        Elem.Lo (T2Ring.stripLoop cd k N rb d nR wl n sp acc)
          (x + ((stripsR cd k N rb d nR wl n sp).map (WP_N6.contrib2 (vl rb))).sum) := by
  have hek : side z (nearV k) k ≤ vl N.Ae :=
    (WP_N6.side_ek_le_long_e z k).trans ((le_max_left _ _).trans hK.Ae)
  have hfk : side z (farV k) k ≤ vl N.Af :=
    (WP_N6.side_fk_le_long_f z k).trans ((le_max_left _ _).trans hK.Af)
  have hef : side z (nearV k) (farV k) ≤ vl N.Af :=
    (WP_N6.side_ef_le_long_f z k).trans ((le_max_left _ _).trans hK.Af)
  intro n
  induction n with
  | zero =>
    intro sp _
    simp only [stripsR, T2Ring.stripLoop, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero, true_and]
    exact fun _ _ h => h
  | succ n ih =>
    intro sp hsp
    by_cases hstop : Elem.leC sp N.Ae = true
    · simp only [stripsR, T2Ring.stripLoop, hstop, ↓reduceIte, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, List.map_nil, List.sum_nil, add_zero,
        true_and]
      exact fun _ _ h => h
    have hstop' : Elem.leC sp N.Ae = false := by simpa using hstop
    by_cases hok : (T2.stepAt d N sp).ok = true
    swap
    · have hok' : (T2.stepAt d N sp).ok = false := by simpa using hok
      simp only [stripsR, T2Ring.stripLoop, hstop', hok', Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, List.map_nil,
        List.sum_nil, add_zero, true_and]
      exact fun _ _ h => h
    obtain ⟨hs1, hs2, hb1⟩ := WP_N6.stepAt_spec d N sp hok
    set r := T2.stepAt d N sp with hr
    have hsr : vl r.s ≤ s0r := by linarith
    obtain ⟨ihA, ihB, ihC⟩ := ih r.s hsr
    have hbf : vl N.Af ≤ vl r.b := (le_max_right _ _).trans hb1
    set pf := T2Ring.psiFD cd.geo k r.s r.b with hpf
    set dA := T2Ring.ringKD cd.geo k r.s sp N.muk pf with hdA
    set lr := T2Ring.ringInK cd.geo k r.s sp N.mlo pf wl with hlr
    -- a step without a strip
    have skip : (∀ st ∈ stripsR cd k N rb d nR wl n r.s,
        WP_N6.StripOK2 z k (vl N.Ae) (vl N.abar) (vl N.Af) s0r st ∧ st.sHi ≤ vl sp) ∧
        (stripsR cd k N rb d nR wl n r.s).Pairwise
          (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
        ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
          Elem.Lo (T2Ring.stripLoop cd k N rb d nR wl n r.s acc)
            (x + ((stripsR cd k N rb d nR wl n r.s).map (WP_N6.contrib2 (vl rb))).sum) :=
      ⟨fun st hst => ⟨(ihA st hst).1, (ihA st hst).2.trans hs2.le⟩, ihB, ihC⟩
    by_cases hdl : ((dA.2 && Elem.pos dA.1) || (lr.2 && Elem.pos lr.1)) = true
    swap
    · have hdl' : ((dA.2 && Elem.pos dA.1) || (lr.2 && Elem.pos lr.1)) = false := by
        simpa using hdl
      have eL : stripsR cd k N rb d nR wl (n + 1) sp = stripsR cd k N rb d nR wl n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf, ← hdA,
          ← hlr, hdl']
      have eM : ∀ acc, T2Ring.stripLoop cd k N rb d nR wl (n + 1) sp acc =
          T2Ring.stripLoop cd k N rb d nR wl n r.s acc := by
        intro acc
        simp only [T2Ring.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf,
          ← hdA, ← hlr, hdl']
      rw [eL]
      exact ⟨skip.1, skip.2.1, fun acc x hx => by rw [eM]; exact skip.2.2 acc x hx⟩
    set U := T2.unionK cd k r.s r.b N.muk with hU
    by_cases hU2 : U.2 = true
    swap
    · have hU2' : U.2 = false := by simpa using hU2
      have eL : stripsR cd k N rb d nR wl (n + 1) sp = stripsR cd k N rb d nR wl n r.s := by
        simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf, ← hdA,
          ← hlr, hdl, ← hU, hU2']
      have eM : ∀ acc, T2Ring.stripLoop cd k N rb d nR wl (n + 1) sp acc =
          T2Ring.stripLoop cd k N rb d nR wl n r.s acc := by
        intro acc
        simp only [T2Ring.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf,
          ← hdA, ← hlr, hdl, ← hU, hU2']
      rw [eL]
      exact ⟨skip.1, skip.2.1, fun acc x hx => by rw [eM]; exact skip.2.2 acc x hx⟩
    -- a strip
    obtain ⟨hUle, hUpos⟩ := WP_N6.unionK_sound cd k r.s r.b N.muk hg.hz hK.muk hU2
    set il := Gamma.ipLo 7 (Elem.chk U.1) (Elem.chk rb) with hil
    have hilo : Elem.Lo il (Ip 7 (vl U.1) (vl rb)) :=
      Gamma.ipLo_sound 7 (Elem.hi_chk _) (Elem.hi_chk _) hUpos hK.rbpos.le
    have hI0 : 0 ≤ Ip 7 (vl U.1) (vl rb) := Gamma.Ip_nonneg_of_nonneg 7 _ hK.rbpos.le
    set c1 := T2Ring.ringTerm il lr with hc1
    set L := T2Ring.freeKD cd.geo k sp r.b N.mlo nR with hL
    set c2 := T2Ring.diffTerm rb U.1 L.1 dA.1 il with hc2
    set use1 := (lr.2 && Elem.pos lr.1) && (c1.2 && Elem.pos c1.1) with huse1
    set use2 := (dA.2 && Elem.pos dA.1) && (L.2 && Elem.pos L.1) && (c2.2 && Elem.pos c2.1)
      with huse2
    set st : T2Strip := ⟨vl r.s, vl sp, vl r.b, vl U.1, if use2 = true then vl L.1 else 0,
      if use2 = true then vl dA.1 else 0, if use1 = true then vl lr.1 else 0⟩ with hst
    have eL : stripsR cd k N rb d nR wl (n + 1) sp = st :: stripsR cd k N rb d nR wl n r.s := by
      simp only [stripsR, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf, ← hdA,
        ← hlr, hdl, ← hU, hU2, ← hil, ← hc1, ← hL, ← hc2, ← huse1, ← huse2, hst]
    -- the facts of the two terms
    have hring : (lr.2 && Elem.pos lr.1) = true →
        0 < vl lr.1 ∧ vl lr.1 ≤ area ((annulus (triV z (nearV k)) (vl r.s) (vl sp) ∩
          cdisk (triV z k) (longSide z k)) \ cdisk (triV z (farV k)) (vl r.b)) := by
      intro h
      simp only [Bool.and_eq_true] at h
      exact ringInK_sound hg k r.s sp N.mlo r.b hK.mlo (hef.trans hbf) hs2.le hwl h.1
    have hdelta : (dA.2 && Elem.pos dA.1) = true →
        0 ≤ vl dA.1 ∧ vl dA.1 ≤ area (annulus (triV z (nearV k)) (vl r.s) (vl sp) \
          (cdisk (triV z (farV k)) (vl r.b) ∪ cdisk (triV z k) (longSide z k))) := by
      intro h
      simp only [Bool.and_eq_true] at h
      rw [hdA, hpf] at h ⊢
      exact ringKD_sound hg k r.s sp r.b N.muk (hef.trans hbf) hK.muk hs2.le h.1
    have hfree : (L.2 && Elem.pos L.1) = true →
        0 < vl L.1 ∧ vl L.1 ≤ Lam2 z k (vl sp) (vl r.b) := by
      intro h
      simp only [Bool.and_eq_true] at h
      have hLlo := freeKD_sound' hg k sp r.b N.mlo nR (hek.trans (by linarith))
        (hfk.trans hbf) hK.mlo
      rw [hL] at h ⊢
      exact ⟨(Elem.pos_spec h.2).2, (hLlo h.1).2⟩
    -- the accumulator
    have hacc : ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
        Elem.Lo (let acc1 := if (lr.2 && Elem.pos lr.1) = true then T2Ring.addIfPos acc c1
            else acc
          if (dA.2 && Elem.pos dA.1) = true then
            (if (L.2 && Elem.pos L.1) = true then T2Ring.addIfPos acc1 c2 else acc1)
          else acc1) (x + WP_N6.contrib2 (vl rb) st) := by
      intro acc x hx
      have hacc1 : Elem.Lo (if (lr.2 && Elem.pos lr.1) = true then T2Ring.addIfPos acc c1
          else acc) (x + (if use1 = true then vl lr.1 else 0) * Ip 7 (vl U.1) (vl rb)) := by
        by_cases hl : (lr.2 && Elem.pos lr.1) = true
        · have hlp := hring hl
          have hl2 := hl
          simp only [Bool.and_eq_true] at hl2
          have h1 := addIfPos_lo (c := c1) hx (fun _ =>
            ringTerm_lo hilo hI0 hlp.1 (Elem.pos_spec hl2.2).1)
          simp only [hl, ↓reduceIte]
          refine h1.mono (le_of_eq ?_)
          simp only [huse1, hl, Bool.true_and]
          split_ifs <;> ring
        · have hl' : (lr.2 && Elem.pos lr.1) = false := by simpa using hl
          simp only [hl', Bool.false_eq_true, ↓reduceIte, huse1, Bool.false_and, zero_mul,
            add_zero]
          exact hx
      simp only
      by_cases hd : (dA.2 && Elem.pos dA.1) = true
      · by_cases hf : (L.2 && Elem.pos L.1) = true
        · have hdp := hdelta hd
          have hfp := hfree hf
          have h2 := addIfPos_lo (c := c2) hacc1 (fun _ =>
            diffTerm_lo hilo hUpos hfp.1.le hdp.1 hK.rbpos.le)
          simp only [hd, hf, ↓reduceIte]
          refine h2.mono (le_of_eq ?_)
          simp only [WP_N6.contrib2, hst, huse2, hd, hf, Bool.true_and]
          split_ifs <;> ring
        · have hf' : (L.2 && Elem.pos L.1) = false := by simpa using hf
          simp only [hd, hf', Bool.false_eq_true, ↓reduceIte]
          refine hacc1.mono (le_of_eq ?_)
          simp only [WP_N6.contrib2, hst, huse2, hf', Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          ring
      · have hd' : (dA.2 && Elem.pos dA.1) = false := by simpa using hd
        simp only [hd', Bool.false_eq_true, ↓reduceIte]
        refine hacc1.mono (le_of_eq ?_)
        simp only [WP_N6.contrib2, hst, huse2, hd', Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        ring
    have eM : ∀ acc, T2Ring.stripLoop cd k N rb d nR wl (n + 1) sp acc =
        T2Ring.stripLoop cd k N rb d nR wl n r.s
          (let acc1 := if (lr.2 && Elem.pos lr.1) = true then T2Ring.addIfPos acc c1 else acc
          if (dA.2 && Elem.pos dA.1) = true then
            (if (L.2 && Elem.pos L.1) = true then T2Ring.addIfPos acc1 c2 else acc1)
          else acc1) := by
      intro acc
      simp only [T2Ring.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hpf,
        ← hdA, ← hlr, hdl, ← hU, hU2, ← hil, ← hc1, ← hL, ← hc2]
    -- the conditions of the strip
    have hstOK : WP_N6.StripOK2 z k (vl N.Ae) (vl N.abar) (vl N.Af) s0r st := by
      refine ⟨hs1, hs2, hsp, hb1, hUle, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hst]
        split_ifs with h
        · simp only [huse2, Bool.and_eq_true] at h
          exact (hfree (by rw [Bool.and_eq_true]; exact h.1.2)).1.le
        · exact le_rfl
      · simp only [hst]
        split_ifs with h
        · simp only [huse2, Bool.and_eq_true] at h
          exact (hfree (by rw [Bool.and_eq_true]; exact h.1.2)).2
        · exact WP_N6.area_nonneg _
      · simp only [hst]
        split_ifs with h
        · simp only [huse2, Bool.and_eq_true] at h
          exact (hdelta (by rw [Bool.and_eq_true]; exact h.1.1)).1
        · exact le_rfl
      · simp only [hst]
        split_ifs with h
        · simp only [huse2, Bool.and_eq_true] at h
          exact (hdelta (by rw [Bool.and_eq_true]; exact h.1.1)).2
        · exact WP_N6.area_nonneg _
      · simp only [hst]
        split_ifs with h
        · simp only [huse1, Bool.and_eq_true] at h
          exact (hring (by rw [Bool.and_eq_true]; exact h.1)).1.le
        · exact le_rfl
      · simp only [hst]
        split_ifs with h
        · simp only [huse1, Bool.and_eq_true] at h
          exact (hring (by rw [Bool.and_eq_true]; exact h.1)).2
        · exact WP_N6.area_nonneg _
    rw [eL]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with hs | hs
      · subst hs
        exact ⟨hstOK, le_rfl⟩
      · exact ⟨(ihA s hs).1, (ihA s hs).2.trans hs2.le⟩
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ihB⟩
      refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
      have := (ihA b hb).2
      simp only [Set.mem_Ioc] at ht1 ht2
      simp only [hst] at ht1
      linarith [ht1.1, ht2.2]
    · intro acc x hx
      rw [eM]
      have h1 := ihC _ (x + WP_N6.contrib2 (vl rb) st) (hacc acc x hx)
      simpa [List.map_cons, List.sum_cons, add_assoc] using h1

/-- **Admissible data of one open vertex with the ring term** (Proposition 8.12, proof,
paper:1540-1555): for every point `z` of the square and every `ζ ∈ (ζ_{l-1}, ζ_l]`, the numbers of
the open vertex `k` are data satisfying the hypotheses of Proposition 8.9 whose value is at least
the computed `Ψ_k` of `T2Ring.kPsi`. -/
theorem kPsi_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (d : α) (nR : ℕ)
    {zlo zhi : α × Bool} {ζ0 ζ1 : ℝ} (hzlo : Elem.Lo zlo ζ0) (hzhi : Elem.Hi zhi ζ1)
    (hζ0 : 0 < ζ0) (cd : TriCell.Cell α) {z : Pt} (hg : WP_N5.GeoOK cd z) {ζ : ℝ}
    (hζ : ζ ∈ Ioc ζ0 ζ1) (k : Fin 3) (hψ : (T2Ring.kPsi κ c d nR zlo zhi cd k).2 = true) :
    ∃ D : T2Data, D.Admissible kappa0 c0 k z ζ ∧
      vl (T2Ring.kPsi κ c d nR zlo zhi cd k).1 ≤ D.value := by
  dsimp only [T2Ring.kPsi] at hψ ⊢
  set N := T2.kNum κ zhi cd.geo k with hNd
  set rb := T2.rbarOf κ c zlo with hrbd
  set U0 := T2.unionK cd k N.s0 N.Af N.muk with hU0d
  by_cases hok : (cd.ok && zlo.2 && zhi.2 && N.ok && rb.2 && U0.2) = true
  swap
  · simp [hok] at hψ
  simp only [hok, ↓reduceIte] at hψ ⊢
  have hok' := hok
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hN⟩, hrb⟩, hU0⟩ := hok'
  have hζp : 0 < ζ := hζ0.trans hζ.1
  obtain ⟨hab, hAe, hAf, hs0, hmk, hmlo⟩ := WP_N6.kNum_ok hκ hzhi hζp.le hζ.2 hg k hN
  obtain ⟨hrb1, hrb2⟩ := WP_N6.rbarOf_ok hκ hc hzlo hζ0 hζ.1 hrb
  have hK : WP_N6.KOK z ζ k N rb.1 := ⟨hab, hAe, hAf, hs0, hmk, hmlo, hrb1, hrb2⟩
  have hek : side z (nearV k) k ≤ vl N.Ae :=
    (WP_N6.side_ek_le_long_e z k).trans ((le_max_left _ _).trans hAe)
  have hfk : side z (farV k) k ≤ vl N.Af :=
    (WP_N6.side_fk_le_long_f z k).trans ((le_max_left _ _).trans hAf)
  obtain ⟨hU0le, hU0pos⟩ := WP_N6.unionK_sound cd k N.s0 N.Af N.muk hg.hz hmk hU0
  set L := T2Ring.freeKD cd.geo k N.s0 N.Af N.mlo nR with hLd
  have hLlo : Elem.Lo L (Lam2 z k (vl N.s0) (vl N.Af)) := by
    rw [hLd]
    exact freeKD_sound' hg k N.s0 N.Af N.mlo nR
      (hek.trans ((le_max_left _ _).trans hs0)) hfk hmlo
  set L0 : ℝ := if L.2 && Elem.pos L.1 then vl L.1 else 0 with hL0d
  have hL0 : 0 ≤ L0 ∧ L0 ≤ Lam2 z k (vl N.s0) (vl N.Af) := by
    rw [hL0d]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact ⟨(Elem.pos_spec h.2).2.le, (hLlo h.1).2⟩
    · exact ⟨le_rfl, WP_N6.area_nonneg _⟩
  have hq : Elem.Lo (T2Ring.quadTerm cd k N rb.1 U0.1 nR)
      (L0 * Ip 7 (vl U0.1) (vl rb.1)) := by
    change Elem.Lo (if L.2 && Elem.pos L.1 then Elem.mulLo L (Gamma.ipLo 7
      (Elem.chk U0.1) (Elem.chk rb.1)) else Elem.zLo) _
    rw [hL0d]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact Elem.lo_mul (fun _ => ⟨(Elem.pos_spec h.2).1, le_rfl⟩)
        (Gamma.ipLo_sound 7 (Elem.hi_chk _) (Elem.hi_chk _) hU0pos hrb2.le)
        (Elem.pos_spec h.2).2.le (Gamma.Ip_nonneg_of_nonneg 7 _ hrb2.le)
    · exact Elem.lo_zLo (by simp)
  have hwl : Elem.Lo (T2Ring.omegaLoAt cd (T2.nearI k)) (triAngle z (nearV k)) := by
    rw [← WP_N6.nearI_eq]
    exact omegaLoAt_sound cd hg.hz (T2.nearI k)
  obtain ⟨hSA, hSB, hSC⟩ := stripLoop_sound (d := d) (nR := nR) hg hK hwl (vl N.s0)
    T2.stripFuel N.s0 le_rfl
  refine ⟨⟨vl N.abar, vl N.Ae, vl N.Af, vl rb.1, vl N.s0, vl U0.1, L0,
    stripsR cd k N rb.1 d nR (T2Ring.omegaLoAt cd (T2.nearI k)) T2.stripFuel N.s0⟩,
    ⟨hab, hAe, hAf, hrb1, hs0, hU0le, hL0, fun s hs => (hSA s hs).1, hSB⟩, ?_⟩
  have h := (hSC _ _ hq hψ).2
  simp only [T2Data.value]
  exact h

end WP_N12a

end TSPConstant
