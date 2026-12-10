/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3BSound.Bins

/-!
# The bins of an open vertex of the check of `T₃` with choice (B)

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

/-- **The high bins `i ≥ 1`** (Proposition 8.18 (iii)-(viii)): the loop adds lower bounds of the
values of bins with the edges `dIn + σ < τ_k ≤ dOut + σ`, `σ = μ_k - μ̲_k`. -/
theorem hiLoop_soundB {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb d dth : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb) :
    ∀ (n m : ℕ) (dOut : α) (acc : α × Bool) (x : ℝ), vl N.nhi ≤ vl dOut →
      vl dOut ≤ vl N.mlo → Elem.Lo acc x →
      ∃ bins : List T3High,
        (∀ Bd ∈ bins, HighOK z ζ k (vl N.abar) Bd ∧
          vl N.nhi + (longSide z k - vl N.mlo) ≤ Bd.lo ∧
          Bd.hi ≤ vl dOut + (longSide z k - vl N.mlo)) ∧
        bins.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
        Elem.Lo (T3B.hiLoop cd k N rb d dth nR n m dOut acc)
          (x + (bins.map (highValue (vl rb))).sum) := by
  have hσ : 0 ≤ longSide z k - vl N.mlo := by linarith [hK.mlo]
  have hν0 : 0 ≤ side z (nearV k) k := BHHBounds.euclidDist_nonneg _ _
  intro n
  induction n with
  | zero =>
    intro m dOut acc x _ _ hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3B.hiLoop] using hx⟩
  | succ n ih =>
    intro m dOut acc x hd1 hd2 hx
    by_cases hstop : Elem.leC dOut N.nhi = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.hiLoop, hstop, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hstop' : Elem.leC dOut N.nhi = false := by simpa using hstop
    set dIn := T3.nextIn N dth m with hdIn
    set gap := Elem.subLo (Elem.chk dOut) (Elem.chk dIn) with hgap
    by_cases hc : (Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1) = true
    swap
    · have hc' : (Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1) = false := by simpa using hc
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.hiLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hdIn, ← hgap, hc',
        List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hc2 := hc
    simp only [Bool.and_eq_true] at hc2
    obtain ⟨⟨hc1, hg2⟩, hg3⟩ := hc2
    have hdin : vl N.nhi ≤ vl dIn := (Elem.leC_spec hc1).2.2
    have hlt : vl dIn < vl dOut := by
      have e2 := ((Elem.lo_sub (Elem.lo_chk dOut) (Elem.hi_chk dIn)) hg2).2
      have e3 := (Elem.pos_spec hg3).2
      linarith
    set B := T3.binI N dIn dOut with hB
    by_cases hcov : T3B.covered cd.geo k B.1.Af dOut = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.hiLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hdIn, ← hgap, hc, ← hB,
        hcov, List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hcov' : T3B.covered cd.geo k B.1.Af dOut = false := by simpa using hcov
    set acc' := (if B.2 then T3.addPos acc (T3B.binVal cd k B.1 N.abar rb d nR) else acc)
      with hacc'
    have eM : T3B.hiLoop cd k N rb d dth nR (n + 1) m dOut acc =
        T3B.hiLoop cd k N rb d dth nR n (m + 1) dIn acc' := by
      simp only [T3B.hiLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hdIn, ← hgap, hc, ← hB,
        hcov', ← hacc']
    rw [eM]
    -- the bin of this step
    have hstep : (∃ Bd : T3High, (HighOK z ζ k (vl N.abar) Bd ∧
        vl N.nhi + (longSide z k - vl N.mlo) ≤ Bd.lo ∧
        Bd.hi ≤ vl dOut + (longSide z k - vl N.mlo)) ∧ vl dIn + (longSide z k - vl N.mlo) = Bd.lo ∧
        Elem.Lo acc' (x + highValue (vl rb) Bd)) ∨ Elem.Lo acc' x := by
      rw [hacc']
      by_cases hB2 : B.2 = true
      swap
      · have hB2' : B.2 = false := by simpa using hB2
        simp only [hB2', Bool.false_eq_true, ↓reduceIte]
        exact Or.inr hx
      simp only [hB2, ↓reduceIte]
      obtain ⟨hAe, hAf, hdU, hme, hmf⟩ := binI_spec hK hB2
      have hek : side z (nearV k) k ≤ vl B.1.Ae := (side_ek_le_long_e z k).trans hme
      have hfk : side z (farV k) k ≤ vl B.1.Af := (side_fk_le_long_f z k).trans hmf
      have hef : side z (nearV k) (farV k) ≤ vl B.1.Af := (side_ef_le_long_f z k).trans hmf
      have hdU' : side z (nearV k) k ≤ vl B.1.dU := by linarith [hK.nhi]
      have hgeo : BinGeo B.1 (vl dIn + (longSide z k - vl N.mlo))
          (vl dOut + (longSide z k - vl N.mlo)) :=
        Or.inr ⟨rfl, hlt.le, _, hσ, rfl, rfl⟩
      have hmax : max (vl dIn + (longSide z k - vl N.mlo)) (side z (nearV k) k) =
          vl dIn + (longSide z k - vl N.mlo) := max_eq_left (by linarith [hK.nhi])
      by_cases hv : ((T3B.binVal cd k B.1 N.abar rb d nR).2 &&
          Elem.pos (T3B.binVal cd k B.1 N.abar rb d nR).1) = true
      · have hv2 := hv
        simp only [Bool.and_eq_true] at hv2
        obtain ⟨Bd, hlo, hhi, hok, hle⟩ := binVal_soundB (abar := N.abar) (d := d) (nR := nR)
          hg hek hfk hef hdU' hdU hgeo hrb
          (by linarith [hK.nhi]) (by linarith) (by linarith [hK.nhi]) (by linarith [hK.mlo])
          (by rw [hmax]; exact hAe) (by rw [hmax]; exact hAf)
        refine Or.inl ⟨Bd, ⟨hok, by rw [hlo]; linarith, by rw [hhi]⟩, hlo.symm, ?_⟩
        unfold T3.addPos FreeArea.addPos
        simp only [hv, ↓reduceIte]
        exact Elem.lo_add hx hle
      · have hv' : ((T3B.binVal cd k B.1 N.abar rb d nR).2 &&
            Elem.pos (T3B.binVal cd k B.1 N.abar rb d nR).1) = false := by simpa using hv
        refine Or.inr ?_
        unfold T3.addPos FreeArea.addPos
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        exact hx
    rcases hstep with ⟨Bd, hBd, hlo, hacc⟩ | hacc
    · obtain ⟨bins, h1, h2, h3⟩ := ih (m + 1) dIn acc' _ hdin (by linarith) hacc
      refine ⟨Bd :: bins, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst hb
          exact hBd
        · exact ⟨(h1 b hb).1, (h1 b hb).2.1, (h1 b hb).2.2.trans (by linarith)⟩
      · refine List.Pairwise.cons (fun b hb => ?_) h2
        refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        have := (h1 b hb).2.2
        simp only [Set.mem_Ioc] at ht1 ht2
        linarith [ht1.1, ht2.2]
      · simpa [add_assoc] using h3
    · obtain ⟨bins, h1, h2, h3⟩ := ih (m + 1) dIn acc' x hdin (by linarith) hacc
      exact ⟨bins, fun b hb => ⟨(h1 b hb).1, (h1 b hb).2.1, (h1 b hb).2.2.trans (by linarith)⟩,
        h2, h3⟩

/-- **One low bin** (Proposition 8.18 (ix) with Proposition 8.15, low bins). -/
theorem lowTerm_soundB {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb)
    {gIn gOut : α} (hg0 : 0 < vl gIn) (hlt : vl gIn < vl gOut) (hgo : vl gOut ≤ vl N.nlo)
    (h : ((T3B.lowTerm cd k N rb nR gIn gOut).2 &&
      Elem.pos (T3B.lowTerm cd k N rb nR gIn gOut).1) = true) :
    ∃ Bl : T3Low, Bl.lo = vl gIn + (side z (nearV k) k - vl N.nlo) ∧
      Bl.hi = vl gOut + (side z (nearV k) k - vl N.nlo) ∧ LowOK z ζ k (vl N.abar) Bl ∧
      Elem.Lo (T3B.lowTerm cd k N rb nR gIn gOut) (lowValue (vl rb) Bl) := by
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hk0 : 0 ≤ vl N.kinv := (div_pos one_pos hκ0).le.trans hK.kinv
  have hσ : 0 ≤ side z (nearV k) k - vl N.nlo := by linarith [hK.nlo]
  set σ := side z (nearV k) k - vl N.nlo with hσd
  set af := T2.maxIv N.mf (T3.thr N N.muk gIn (DirArith.ofDyadicUp 0 0)).1 with haf
  set ce := T3.thr N N.nlo gIn (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).1 with hce
  set ae := T2.maxIv N.me ce.1 with hae
  set s := T2.maxIv ae.hi ((Ival.point N.abar).sub (Ival.point af.hi)).hi with hs
  set du := Elem.addHi (Elem.chk gOut) (Elem.chk N.sigp) with hdu
  set lr := T3B.lrK cd k (T3B.lowBin gIn gOut) s.hi af.hi nR with hlr
  set w := T3.ups3Lo lr.1 lr.2 with hw
  set U := T2.unionK cd k s.hi af.hi du.1 with hU
  set c := Elem.mulLo w (Gamma.ipLo 11 (Elem.chk U.1) (Elem.chk rb)) with hc
  set cond := (af.ok && (T3.thr N N.muk gIn (DirArith.ofDyadicUp 0 0)).2 && ce.2 &&
      (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).2 && ae.ok && s.ok &&
      ((Ival.point N.abar).sub (Ival.point af.hi)).ok && du.2 && U.2 && c.2 &&
      Elem.pos c.1) with hcond
  have eT : T3B.lowTerm cd k N rb nR gIn gOut =
      if (w.2 && Elem.pos w.1) then (if cond then c else Elem.zLo) else Elem.zLo := rfl
  rw [eT] at h ⊢
  by_cases hwp : (w.2 && Elem.pos w.1) = true
  swap
  · have hwp' : (w.2 && Elem.pos w.1) = false := by simpa using hwp
    simp only [hwp', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have h1 := ((Elem.lo_zLo (α := α) (le_refl (0 : ℝ))) h.1).2
    have h2 := (Elem.pos_spec h.2).2
    linarith
  simp only [hwp, ↓reduceIte] at h ⊢
  have hwo : w.2 = true := ((Bool.and_eq_true _ _).mp hwp).1
  by_cases hcd : cond = true
  swap
  · have hcd' : cond = false := by simpa using hcd
    simp only [hcd', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have h1 := ((Elem.lo_zLo (α := α) (le_refl (0 : ℝ))) h.1).2
    have h2 := (Elem.pos_spec h.2).2
    linarith
  simp only [hcd, ↓reduceIte]
  have hcd2 := hcd
  rw [hcond] at hcd2
  simp only [Bool.and_eq_true] at hcd2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hafo, hthr⟩, hceo⟩, hrs⟩, haeo⟩, hso⟩, hsubo⟩, hduo⟩, hUo⟩, -⟩,
    -⟩ := hcd2
  have hthr' := thr_hi hk0 ((longSide_nonneg z k).trans hK.muk) hthr
  have hz0 := zeroUp_nonneg (thr_flag hthr)
  have hrs' := ((Elem.hi_mul (Elem.hi_chk N.ratio) (Elem.hi_chk N.sigp)
    ((div_nonneg (by linarith) hκ0.le).trans hK.ratio) (hσ.trans hK.sigp)) hrs).2
  have hce' := thr_hi hk0 hK.nlo0 hceo
  have hAf := maxIv_hi _ _ hafo
  have hAe := maxIv_hi _ _ haeo
  have hS := maxIv_hi _ _ hso
  have hsub := (Encl.sub (Encl.point N.abar) (Encl.point af.hi)).le_hi hsubo
  have hdu' := ((Elem.hi_add (Elem.hi_chk gOut) (Elem.hi_chk N.sigp)) hduo).2
  obtain ⟨hl1, hl2, hl1n, hl2n, hwlo⟩ := ups3Lo_spec hwo
  have hxe : side z (nearV k) k ≤ vl s.hi :=
    (side_ek_le_long_e z k).trans (hK.me.trans ((le_max_left _ _).trans
      (hAe.trans' (le_refl _)) |>.trans ((le_max_left _ _).trans hS)))
  have hxf : side z (farV k) k ≤ vl af.hi :=
    (side_fk_le_long_f z k).trans (hK.mf.trans ((le_max_left _ _).trans hAf))
  have hhi : vl gOut + σ ≤ vl du.1 := by linarith [hK.sigp]
  obtain ⟨hUle, hUpos⟩ := unionK_sound' cd k s.hi af.hi du.1 hg.hz hhi hUo
  obtain ⟨hLle, hRle⟩ := lrKB_sound hg k (T3B.lowBin gIn gOut) (lo := vl gIn + σ)
    (hi := vl gOut + σ) (Or.inr ⟨rfl, hlt.le, σ, hσ, rfl, rfl⟩) s.hi af.hi nR hxe hxf hl1 hl2
  have hm1 := kinv_mul hK (longSide_nonneg z k) hK.muk
  have hn1 := kinv_mul hK hK.nlo0 (le_refl (vl N.nlo))
  have hr1 := ratio_mul hK hσ hK.sigp
  have hκne : kappa0 ≠ 0 := hκ0.ne'
  have e : side z (nearV k) k / kappa0 - (vl gIn + σ) =
      vl N.nlo / kappa0 - vl gIn + (1 - kappa0) / kappa0 * σ := by
    rw [hσd]
    field_simp
    ring
  refine ⟨⟨vl gIn + σ, vl gOut + σ, vl ae.hi, vl af.hi, vl s.hi, vl lr.1.1, vl lr.2.1,
    vl U.1⟩, rfl, rfl,
    ⟨by linarith, by linarith, by linarith [hK.nlo], ?_, ?_, ?_, hl1n, hLle, hUle, hl2n, hRle⟩, ?_⟩
  · refine max_le (hK.me.trans ((le_max_left _ _).trans hAe)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAe)
    linarith [hK.tz]
  · refine max_le (hK.mf.trans ((le_max_left _ _).trans hAf)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAf)
    linarith [hK.tz]
  · exact (max_le_max le_rfl hsub).trans hS
  · exact Elem.lo_mul hwlo (Gamma.ipLo_sound 11 (Elem.hi_chk _) (Elem.hi_chk _) hUpos hrb.le)
      (ups3_nonneg hl1n hl2n) (Gamma.Ip_nonneg_of_nonneg 11 _ hrb.le)

/-- **The low bins** (Proposition 8.18 (ix)). -/
theorem loLoop_soundB {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb dth : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb) :
    ∀ (n : ℕ) (gOut : α) (acc : α × Bool) (x : ℝ), vl gOut ≤ vl N.nlo → Elem.Lo acc x →
      ∃ lows : List T3Low,
        (∀ Bl ∈ lows, LowOK z ζ k (vl N.abar) Bl ∧
          Bl.hi ≤ vl gOut + (side z (nearV k) k - vl N.nlo)) ∧
        lows.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
        Elem.Lo (T3B.loLoop cd k N rb dth nR n gOut acc)
          (x + (lows.map (lowValue (vl rb))).sum) := by
  intro n
  induction n with
  | zero =>
    intro gOut acc x _ hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3B.loLoop] using hx⟩
  | succ n ih =>
    intro gOut acc x hgo hx
    set gIn := (Elem.subLo (Elem.chk gOut) (Elem.chk dth)).1 with hgIn
    set gap := Elem.subLo (Elem.chk gOut) (Elem.chk gIn) with hgap
    by_cases hc : (Elem.pos gIn && gap.2 && Elem.pos gap.1) = true
    swap
    · have hc' : (Elem.pos gIn && gap.2 && Elem.pos gap.1) = false := by simpa using hc
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.loLoop, ← hgIn, ← hgap, hc', Bool.false_eq_true, ↓reduceIte, List.map_nil,
        List.sum_nil, add_zero]
      exact hx
    have hc2 := hc
    simp only [Bool.and_eq_true] at hc2
    obtain ⟨⟨hp, hg2⟩, hg3⟩ := hc2
    have hg0 := (Elem.pos_spec hp).2
    have hlt : vl gIn < vl gOut := by
      have e2 := ((Elem.lo_sub (Elem.lo_chk gOut) (Elem.hi_chk gIn)) hg2).2
      have e3 := (Elem.pos_spec hg3).2
      linarith
    by_cases hcov : T3B.covered cd.geo k (T3B.lowAf N gIn).hi gOut = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3B.loLoop, ← hgIn, ← hgap, hc, ↓reduceIte, hcov, List.map_nil, List.sum_nil,
        add_zero]
      exact hx
    have hcov' : T3B.covered cd.geo k (T3B.lowAf N gIn).hi gOut = false := by simpa using hcov
    set acc' := T3.addPos acc (T3B.lowTerm cd k N rb nR gIn gOut) with hacc'
    have eM : T3B.loLoop cd k N rb dth nR (n + 1) gOut acc =
        T3B.loLoop cd k N rb dth nR n gIn acc' := by
      simp only [T3B.loLoop, ← hgIn, ← hgap, hc, ↓reduceIte, hcov', Bool.false_eq_true,
        ← hacc']
    rw [eM]
    by_cases hv : ((T3B.lowTerm cd k N rb nR gIn gOut).2 &&
        Elem.pos (T3B.lowTerm cd k N rb nR gIn gOut).1) = true
    · obtain ⟨Bl, hlo, hhi, hok, hle⟩ := lowTerm_soundB hg hK hrb hg0 hlt hgo hv
      have hacc : Elem.Lo acc' (x + lowValue (vl rb) Bl) := by
        rw [hacc']
        unfold T3.addPos FreeArea.addPos
        simp only [hv, ↓reduceIte]
        exact Elem.lo_add hx hle
      obtain ⟨lows, l1, l2, l3⟩ := ih gIn acc' _ (by linarith) hacc
      refine ⟨Bl :: lows, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst hb
          exact ⟨hok, by rw [hhi]⟩
        · exact ⟨(l1 b hb).1, (l1 b hb).2.trans (by linarith)⟩
      · refine List.Pairwise.cons (fun b hb => ?_) l2
        refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        have := (l1 b hb).2
        simp only [Set.mem_Ioc] at ht1 ht2
        rw [hlo] at ht1
        linarith [ht1.1, ht2.2]
      · simpa [add_assoc] using l3
    · have hv' : ((T3B.lowTerm cd k N rb nR gIn gOut).2 &&
          Elem.pos (T3B.lowTerm cd k N rb nR gIn gOut).1) = false := by simpa using hv
      have h1 : Elem.Lo acc' x := by
        rw [hacc']
        unfold T3.addPos FreeArea.addPos
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        exact hx
      obtain ⟨lows, l1, l2, l3⟩ := ih gIn acc' x (by linarith) h1
      exact ⟨lows, fun b hb => ⟨(l1 b hb).1, (l1 b hb).2.trans (by linarith)⟩, l2, l3⟩

/-- **Admissible data of one open vertex** (Proposition 8.18, proof, paper:1905-1947): for every
point `z` of the square and every `ζ ∈ (ζ_{l-1}, ζ_l]`, the bins of the open vertex `k` are data
satisfying the hypotheses of Proposition 8.15 whose value is at least the computed `Ψ_k`. -/
theorem kPsi3_soundB {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (dd : α × α) (nR : ℕ)
    {zlo zhi : α × Bool} {ζ0 ζ1 : ℝ} (hzlo : Elem.Lo zlo ζ0) (hzhi : Elem.Hi zhi ζ1)
    (hζ0 : 0 < ζ0) (cd : TriCell.Cell α) {z : Pt} (hg : WP_N5.GeoOK cd z) {ζ : ℝ}
    (hζ : ζ ∈ Ioc ζ0 ζ1) (k : Fin 3) (hψ : (T3B.kPsi κ c dd nR zlo zhi cd k).2 = true) :
    ∃ D : T3Data, D.Admissible kappa0 c0 k z ζ ∧
      vl (T3B.kPsi κ c dd nR zlo zhi cd k).1 ≤ D.value := by
  unfold T3B.kPsi at hψ ⊢
  by_cases hok : T3.kOk κ c zlo zhi cd k = true
  swap
  · simp [hok] at hψ
  simp only [hok, ↓reduceIte] at hψ ⊢
  have hok' := hok
  simp only [T3.kOk, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hN⟩, hrb⟩ := hok'
  set N := T3.kNum κ zhi cd.geo k with hNd
  set rb := T2.rbarOf κ c zlo with hrbd
  have hζp : 0 < ζ := hζ0.trans hζ.1
  have hK := kNum3_ok hκ hzhi hζp.le hζ.2 hg k hN
  obtain ⟨hrb1, hrb2⟩ := rbarOf_ok hκ hc hzlo hζ0 hζ.1 hrb
  have hν0 : 0 ≤ side z (nearV k) k := BHHBounds.euclidDist_nonneg _ _
  have hσ : 0 ≤ longSide z k - vl N.mlo := by linarith [hK.mlo]
  set proper := (Elem.leC N.nhi N.mlo && !(Elem.leC N.mlo N.nhi)) with hpr
  set hi0 : ℝ := if proper then vl N.nhi + (longSide z k - vl N.mlo) else side z (nearV k) k
    with hhi0
  -- bin 0
  set v0 := (if ((T3.bin0 N).2 && !(T3B.covered cd.geo k (T3.bin0 N).1.Af (T3.bin0 N).1.dOut))
    then T3B.binVal cd k (T3.bin0 N).1 N.abar rb.1 dd.1 nR else Elem.zLo) with hv0
  have hbin0 : ∃ l0 : List T3High, (∀ Bd ∈ l0, HighOK z ζ k (vl N.abar) Bd ∧ Bd.hi ≤ hi0) ∧
      l0.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
      Elem.Lo v0 ((l0.map (highValue (vl rb.1))).sum) := by
    rw [hv0]
    by_cases hB0 : ((T3.bin0 N).2 &&
        !(T3B.covered cd.geo k (T3.bin0 N).1.Af (T3.bin0 N).1.dOut)) = true
    swap
    · have hB' : ((T3.bin0 N).2 &&
          !(T3B.covered cd.geo k (T3.bin0 N).1.Af (T3.bin0 N).1.dOut)) = false := by
        simpa using hB0
      simp only [hB', Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], by simp, List.Pairwise.nil, by simpa using Elem.lo_zLo (α := α) le_rfl⟩
    simp only [hB0, ↓reduceIte]
    have hB : (T3.bin0 N).2 = true := ((Bool.and_eq_true _ _).mp hB0).1
    obtain ⟨hAe, hAf, hme, hmf, hpos, hz, hdu⟩ := bin0_spec hK hB
    have hek : side z (nearV k) k ≤ vl (T3.bin0 N).1.Ae := (side_ek_le_long_e z k).trans hme
    have hfk : side z (farV k) k ≤ vl (T3.bin0 N).1.Af := (side_fk_le_long_f z k).trans hmf
    have hef : side z (nearV k) (farV k) ≤ vl (T3.bin0 N).1.Af :=
      (side_ef_le_long_f z k).trans hmf
    -- the outer edge
    have hedge : vl (T3.bin0 N).1.dOut ≤ hi0 ∧ hi0 ≤ vl (T3.bin0 N).1.dU ∧
        side z (nearV k) k ≤ hi0 ∧ hi0 ≤ longSide z k := by
      rw [hhi0]
      by_cases hp : proper = true
      · have hp2 := hp
        rw [hpr] at hp2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp2
        have hle := (Elem.leC_spec hp2.1).2.2
        simp only [hp, ↓reduceIte, T3.bin0]
        rw [← hpr]
        simp only [hp, ↓reduceIte]
        refine ⟨by linarith, hdu, by linarith [hK.nhi], by linarith⟩
      · have hp' : proper = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ↓reduceIte, T3.bin0]
        rw [← hpr]
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        refine ⟨hK.nlo, hK.nhi, le_rfl, ?_⟩
        exact (side_ek_le_long_k z k)
    obtain ⟨he1, he2, he3, he4⟩ := hedge
    have hdU : side z (nearV k) k ≤ vl (T3.bin0 N).1.dU := he3.trans he2
    have hgeo : BinGeo (T3.bin0 N).1 0 hi0 := Or.inl ⟨hz, rfl, he1⟩
    have hmax : max 0 (side z (nearV k) k) = side z (nearV k) k := max_eq_right hν0
    obtain ⟨Bd, hlo, hhi, hok2, hle⟩ := binVal_soundB (ζ := ζ) (abar := N.abar) (d := dd.1)
      (nR := nR) hg hek hfk hef hdU he2 hgeo hrb2
      le_rfl (by linarith) he3 he4 (by rw [hmax]; exact hAe) (by rw [hmax]; exact hAf)
    refine ⟨[Bd], ?_, List.pairwise_singleton _ _, ?_⟩
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hok2, by rw [hhi]⟩
    · simpa using hle
  obtain ⟨l0, h01, h02, h03⟩ := hbin0
  set vh := (if proper then T3B.hiLoop cd k N rb.1 dd.1 dd.2 nR T3.binFuel 0 N.mlo v0 else v0)
    with hvh
  have hhigh : ∃ hs : List T3High, (∀ Bd ∈ hs, HighOK z ζ k (vl N.abar) Bd) ∧
      hs.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
      Elem.Lo vh ((hs.map (highValue (vl rb.1))).sum) := by
    rw [hvh]
    by_cases hp : proper = true
    · simp only [hp, ↓reduceIte]
      have hp2 := hp
      rw [hpr] at hp2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp2
      have hle := (Elem.leC_spec hp2.1).2.2
      obtain ⟨bins, b1, b2, b3⟩ := hiLoop_soundB (d := dd.1) (dth := dd.2) (nR := nR) hg hK hrb2
        T3.binFuel 0 N.mlo v0 _ hle le_rfl h03
      refine ⟨l0 ++ bins, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact (h01 b hb).1
        · exact (b1 b hb).1
      · refine List.pairwise_append.mpr ⟨h02, b2, fun a ha b hb => ?_⟩
        refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
        have h1 := (h01 a ha).2
        have h2 := (b1 b hb).2.1
        rw [hhi0] at h1
        simp only [hp, ↓reduceIte] at h1
        simp only [Set.mem_Ioc] at ht1 ht2
        linarith [ht1.2, ht2.1]
      · simpa [List.map_append, List.sum_append] using b3
    · have hp' : proper = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte]
      exact ⟨l0, fun b hb => (h01 b hb).1, h02, h03⟩
  obtain ⟨hs, s1, s2, s3⟩ := hhigh
  obtain ⟨lows, w1, w2, w3⟩ := loLoop_soundB (dth := dd.2) (nR := nR) hg hK hrb2 T3.binFuel N.nlo
    vh _ le_rfl s3
  refine ⟨⟨vl N.abar, vl rb.1, hs, lows⟩,
    ⟨hK.abar, hrb1, s1, s2, fun B hB => (w1 B hB).1, w2⟩, ?_⟩
  have e : (⟨vl N.abar, vl rb.1, hs, lows⟩ : T3Data).value =
      (hs.map (highValue (vl rb.1))).sum + (lows.map (lowValue (vl rb.1))).sum := rfl
  rw [e]
  exact (w3 hψ).2


end WP_N12b

end TSPConstant
