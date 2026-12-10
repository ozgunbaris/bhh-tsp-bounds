/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3Sound.Bins

/-!
# The bins of an open vertex of the check of `T₃`

Helper module of WP-N6 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 8.18 (`prop:cells3`,
paper:1846-1947): the numbers of the open vertex (`kNum3_ok`), the high bins `i ≥ 1`
(`binI_spec`, `hiLoop_sound`), the low bins (`lowTerm_sound`, `loLoop_sound`), bin `0`
(`bin0_spec`) and the admissible data of one open vertex (`kPsi3_sound`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The facts about the numbers of the open vertex `k` at the point `(z, ζ)` that the bins of
Proposition 8.18 need. -/
structure KF3 (z : Pt) (ζ : ℝ) (k : Fin 3) (N : T3.KNum α) : Prop where
  abar : 2 * ζ + side z (nearV k) (farV k) / kappa0 ≤ vl N.abar
  me : longSide z (nearV k) ≤ vl N.me
  mf : longSide z (farV k) ≤ vl N.mf
  muk : longSide z k ≤ vl N.muk
  mlo : vl N.mlo ≤ longSide z k
  mlo0 : 0 ≤ vl N.mlo
  nhi : side z (nearV k) k ≤ vl N.nhi
  nlo : vl N.nlo ≤ side z (nearV k) k
  nlo0 : 0 ≤ vl N.nlo
  sig : longSide z k - vl N.mlo ≤ vl N.sig
  sig0 : 0 ≤ vl N.sig
  sigp : side z (nearV k) k - vl N.nlo ≤ vl N.sigp
  ratio : (1 - kappa0) / kappa0 ≤ vl N.ratio
  tz : 2 * ζ ≤ vl N.tz
  kinv : 1 / kappa0 ≤ vl N.kinv

theorem kNum3_ok {κ : α} (hκ : vl κ = kappa0) {zhi : α × Bool} {ζ ζ1 : ℝ}
    (hzhi : Elem.Hi zhi ζ1) (hζ : 0 ≤ ζ) (hζζ : ζ ≤ ζ1) {cd : TriCell.Cell α} {z : Pt}
    (hg : WP_N5.GeoOK cd z) (k : Fin 3) (h : (T3.kNum κ zhi cd.geo k).ok = true) :
    KF3 z ζ k (T3.kNum κ zhi cd.geo k) := by
  have h' := h
  simp only [T3.kNum, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hme⟩, hmf⟩, hmk⟩, hn⟩, hsg⟩, hsgn⟩, hsp⟩, hra⟩, htz⟩, hki⟩, hnlo⟩,
    hmlo⟩ := h'
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hζ1 : 0 ≤ ζ1 := hζ.trans hζζ
  have hlk : Elem.Lo (Elem.chk κ) kappa0 := (Elem.lo_chk κ).mono hκ.le
  have h2 : Elem.Hi (Elem.mulHi (Elem.cUp 2 0) zhi : α × Bool) (2 * ζ1) := by
    have := Elem.hi_mul (Elem.hi_cUp (α := α) 2 0) hzhi (by norm_num) hζ1
    exact this.mono (by norm_num)
  have hMk := WP_N5.muIv_encl hg k
  have hMe : Encl (T.muIv cd.geo (T2.nearI k)) (longSide z (nearV k)) :=
    (WP_N5.muIv_encl hg (T2.nearI k)).congr (by rw [nearI_eq])
  have hMf : Encl (T.muIv cd.geo (T2.farI k)) (longSide z (farV k)) :=
    (WP_N5.muIv_encl hg (T2.farI k)).congr (by rw [farI_eq])
  have hN := sideEK_encl hg k
  have hA : 2 * ζ + side z (nearV k) (farV k) / kappa0 ≤ vl (T.aBar κ zhi cd.geo k).1 := by
    have h1 : Elem.Hi (T.aBar κ zhi cd.geo k) (2 * ζ1 + side z (k + 1) (k + 2) / kappa0) :=
      Elem.hi_add h2 (Elem.hi_div (Elem.lo_hi_of_encl (WP_N5.sideOpp_encl hg k)).2 hlk
        (WP_N5.side_nonneg z _ _))
    have h3 := (h1 hab).2
    rw [side_ef]
    linarith
  have hsg' := ((Elem.hi_sub (Elem.hi_chk (T.muIv cd.geo k).hi)
    (Elem.lo_chk (T.muIv cd.geo k).lo)) hsg).2
  have hsp' := ((Elem.hi_sub (Elem.hi_chk (T2.sideEK cd.geo k).hi)
    (Elem.lo_chk (T2.sideEK cd.geo k).lo)) hsp).2
  have hra' : (1 - kappa0) / kappa0 ≤
      vl (Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk κ)) (Elem.chk κ) : α × Bool).1 :=
    (((Elem.hi_div (Elem.hi_sub (Elem.hi_cUp (α := α) 1 0) hlk) hlk
      (by norm_num; linarith)).mono (le_of_eq (by norm_num))) hra).2
  have hki' : 1 / kappa0 ≤ vl (Elem.divHi (Elem.cUp 1 0) (Elem.chk κ) : α × Bool).1 :=
    (((Elem.hi_div (Elem.hi_cUp (α := α) 1 0) hlk (by norm_num)).mono
      (le_of_eq (by norm_num))) hki).2
  have hmkhi := hMk.le_hi hmk
  have hmklo := hMk.lo_le hmk
  have hnhi := hN.le_hi hn
  have hnlo' := hN.lo_le hn
  exact ⟨hA, hMe.le_hi hme, hMf.le_hi hmf, hmkhi, hmklo, (Elem.nonneg_spec hmlo).2, hnhi,
    hnlo', (Elem.nonneg_spec hnlo).2, by simp only [T3.kNum]; linarith,
    (Elem.nonneg_spec hsgn).2, by simp only [T3.kNum]; linarith, hra',
    ((h2 htz).2).trans' (by linarith), hki'⟩

theorem thr_hi {N : T3.KNum α} {x y z' : α} (hk : 0 ≤ vl N.kinv) (hx : 0 ≤ vl x)
    (h : (T3.thr N x y z').2 = true) :
    vl N.tz + vl N.kinv * vl x - vl y + vl z' ≤ vl (T3.thr N x y z').1 :=
  ((Elem.hi_add (Elem.hi_sub (Elem.hi_add (Elem.hi_chk N.tz) (Elem.hi_mul (Elem.hi_chk N.kinv)
    (Elem.hi_chk x) hk hx)) (Elem.lo_chk y)) (Elem.hi_chk z')) h).2

omit [DirArithModel α] in
theorem thr_flag {N : T3.KNum α} {x y z' : α} (h : (T3.thr N x y z').2 = true) :
    DirArith.isFin z' = true := by
  simp only [T3.thr, Elem.addHi, Elem.chk, Bool.and_eq_true] at h
  exact h.1.2

theorem zeroUp_nonneg (h : DirArith.isFin (DirArith.ofDyadicUp 0 0 : α) = true) :
    0 ≤ vl (DirArith.ofDyadicUp 0 0 : α) := by
  have h2 : ((0 : ℤ) : ℝ) / 2 ^ 0 ≤ vl (Elem.cUp (α := α) 0 0).1 := ((Elem.hi_cUp 0 0) h).2
  have e : (Elem.cUp (α := α) 0 0).1 = DirArith.ofDyadicUp 0 0 := rfl
  rw [e] at h2
  simpa using h2

theorem kinv_mul {N : T3.KNum α} {z : Pt} {ζ : ℝ} {k : Fin 3} (hK : KF3 z ζ k N) {X : ℝ}
    {x : α} (hX0 : 0 ≤ X) (hX : X ≤ vl x) : X / kappa0 ≤ vl N.kinv * vl x := by
  have hκ0 := kappa0_pos
  have e : X / kappa0 = 1 / kappa0 * X := by ring
  rw [e]
  exact mul_le_mul hK.kinv hX hX0 ((div_pos one_pos hκ0).le.trans hK.kinv)

theorem ratio_mul {N : T3.KNum α} {z : Pt} {ζ : ℝ} {k : Fin 3} (hK : KF3 z ζ k N) {X : ℝ}
    {x : α} (hX0 : 0 ≤ X) (hX : X ≤ vl x) : (1 - kappa0) / kappa0 * X ≤ vl N.ratio * vl x := by
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  exact mul_le_mul hK.ratio hX hX0 ((div_nonneg (by linarith) hκ0.le).trans hK.ratio)

/-- The thresholds and radii of a high bin `i ≥ 1` (Proposition 8.18 (iii), (iv), proof,
paper:1915-1923). -/
theorem binI_spec {N : T3.KNum α} {z : Pt} {ζ : ℝ} {k : Fin 3} (hK : KF3 z ζ k N) {dIn dOut : α}
    (h : (T3.binI N dIn dOut).2 = true) :
    AeFun kappa0 ζ z k (vl dIn + (longSide z k - vl N.mlo)) ≤ vl (T3.binI N dIn dOut).1.Ae ∧
    AfFun kappa0 ζ z k (vl dIn + (longSide z k - vl N.mlo)) ≤ vl (T3.binI N dIn dOut).1.Af ∧
    vl dOut + (longSide z k - vl N.mlo) ≤ vl (T3.binI N dIn dOut).1.dU ∧
    longSide z (nearV k) ≤ vl (T3.binI N dIn dOut).1.Ae ∧
    longSide z (farV k) ≤ vl (T3.binI N dIn dOut).1.Af := by
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hk0 : 0 ≤ vl N.kinv := (div_pos one_pos hκ0).le.trans hK.kinv
  have h' := h
  simp only [T3.binI, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨hcf, hrs⟩, haf⟩, hce⟩, hae⟩, hdu⟩ := h'
  have hσ : 0 ≤ longSide z k - vl N.mlo := by linarith [hK.mlo]
  have hrs' := ((Elem.hi_mul (Elem.hi_chk N.ratio) (Elem.hi_chk N.sig)
    ((div_nonneg (by linarith) hκ0.le).trans hK.ratio) hK.sig0) hrs).2
  have hcf' := thr_hi hk0 hK.mlo0 hcf
  have hce' := thr_hi hk0 ((BHHBounds.euclidDist_nonneg _ _).trans hK.nhi) hce
  have hz0 := zeroUp_nonneg (thr_flag hce)
  have hAf := maxIv_hi _ _ haf
  have hAe := maxIv_hi _ _ hae
  have hdu' := ((Elem.hi_add (Elem.hi_chk dOut) (Elem.hi_chk N.sig)) hdu).2
  have hm1 := kinv_mul hK hK.mlo0 (le_refl (vl N.mlo))
  have hn1 := kinv_mul hK (WP_N5.side_nonneg z _ _) hK.nhi
  have hr1 := ratio_mul hK hσ hK.sig
  have hκne : kappa0 ≠ 0 := hκ0.ne'
  have e : longSide z k / kappa0 - (vl dIn + (longSide z k - vl N.mlo)) =
      vl N.mlo / kappa0 - vl dIn + (1 - kappa0) / kappa0 * (longSide z k - vl N.mlo) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hK.me.trans ((le_max_left _ _).trans hAe),
    hK.mf.trans ((le_max_left _ _).trans hAf)⟩
  · refine max_le (hK.me.trans ((le_max_left _ _).trans hAe)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAe)
    linarith [hK.tz]
  · refine max_le (hK.mf.trans ((le_max_left _ _).trans hAf)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAf)
    linarith [hK.tz]
  · exact le_trans (by linarith [hK.sig]) hdu'

/-- **The high bins `i ≥ 1`** (Proposition 8.18 (iii)-(viii)): the loop adds lower bounds of the
values of bins with the edges `dIn + σ < τ_k ≤ dOut + σ`, `σ = μ_k - μ̲_k`. -/
theorem hiLoop_sound {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb d dth : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb) :
    ∀ (n m : ℕ) (dOut : α) (acc : α × Bool) (x : ℝ), vl N.nhi ≤ vl dOut →
      vl dOut ≤ vl N.mlo → Elem.Lo acc x →
      ∃ bins : List T3High,
        (∀ Bd ∈ bins, HighOK z ζ k (vl N.abar) Bd ∧
          vl N.nhi + (longSide z k - vl N.mlo) ≤ Bd.lo ∧
          Bd.hi ≤ vl dOut + (longSide z k - vl N.mlo)) ∧
        bins.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
        Elem.Lo (T3.hiLoop cd k N rb d dth nR n m dOut acc)
          (x + (bins.map (highValue (vl rb))).sum) := by
  have hσ : 0 ≤ longSide z k - vl N.mlo := by linarith [hK.mlo]
  have hν0 : 0 ≤ side z (nearV k) k := BHHBounds.euclidDist_nonneg _ _
  intro n
  induction n with
  | zero =>
    intro m dOut acc x _ _ hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3.hiLoop] using hx⟩
  | succ n ih =>
    intro m dOut acc x hd1 hd2 hx
    by_cases hstop : Elem.leC dOut N.nhi = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3.hiLoop, hstop, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hstop' : Elem.leC dOut N.nhi = false := by simpa using hstop
    set dIn := T3.nextIn N dth m with hdIn
    set gap := Elem.subLo (Elem.chk dOut) (Elem.chk dIn) with hgap
    by_cases hc : (Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1) = true
    swap
    · have hc' : (Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1) = false := by simpa using hc
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3.hiLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hdIn, ← hgap, hc',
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
    set acc' := (if B.2 then T3.addPos acc (T3.binVal cd k B.1 N.abar rb d nR) else acc)
      with hacc'
    have eM : T3.hiLoop cd k N rb d dth nR (n + 1) m dOut acc =
        T3.hiLoop cd k N rb d dth nR n (m + 1) dIn acc' := by
      simp only [T3.hiLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hdIn, ← hgap, hc, ← hB,
        ← hacc']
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
      by_cases hv : ((T3.binVal cd k B.1 N.abar rb d nR).2 &&
          Elem.pos (T3.binVal cd k B.1 N.abar rb d nR).1) = true
      · have hv2 := hv
        simp only [Bool.and_eq_true] at hv2
        obtain ⟨Bd, hlo, hhi, hok, hle⟩ := binVal_sound (abar := N.abar) (d := d) (nR := nR)
          hg hek hfk hef hdU' hdU hgeo hrb
          (by linarith [hK.nhi]) (by linarith) (by linarith [hK.nhi]) (by linarith [hK.mlo])
          (by rw [hmax]; exact hAe) (by rw [hmax]; exact hAf)
        refine Or.inl ⟨Bd, ⟨hok, by rw [hlo]; linarith, by rw [hhi]⟩, hlo.symm, ?_⟩
        unfold T3.addPos FreeArea.addPos
        simp only [hv, ↓reduceIte]
        exact Elem.lo_add hx hle
      · have hv' : ((T3.binVal cd k B.1 N.abar rb d nR).2 &&
            Elem.pos (T3.binVal cd k B.1 N.abar rb d nR).1) = false := by simpa using hv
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

/-- The conditions of `T3Data.Admissible.low_ok` for one low bin. -/
def LowOK (z : Pt) (ζ : ℝ) (k : Fin 3) (abar : ℝ) (B : T3Low) : Prop :=
  0 < B.lo ∧ B.lo < B.hi ∧ B.hi ≤ side z (nearV k) k ∧
    AeFun kappa0 ζ z k B.lo ≤ B.Ae ∧ AfFun kappa0 ζ z k B.lo ≤ B.Af ∧ max B.Ae (abar - B.Af) ≤ B.s ∧
    0 ≤ B.L ∧ B.L ≤ Lam3 z k B.lo B.s B.Af ∧ U3 z k B.hi B.s B.Af ≤ B.Ubar ∧
    0 ≤ B.R ∧ B.R ≤ Lam3 z k B.hi B.s B.Af - Lam3 z k B.lo B.s B.Af

/-- The value of one low bin in `T3Data.value`. -/
noncomputable def lowValue (rb : ℝ) (B : T3Low) : ℝ := ups3 B.L B.R * Ip 11 B.Ubar rb

/-- **One low bin** (Proposition 8.18 (ix) with Proposition 8.15, low bins). -/
theorem lowTerm_sound {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb)
    {gIn gOut : α} (hg0 : 0 < vl gIn) (hlt : vl gIn < vl gOut) (hgo : vl gOut ≤ vl N.nlo)
    (h : ((T3.lowTerm cd k N rb nR gIn gOut).2 &&
      Elem.pos (T3.lowTerm cd k N rb nR gIn gOut).1) = true) :
    ∃ Bl : T3Low, Bl.lo = vl gIn + (side z (nearV k) k - vl N.nlo) ∧
      Bl.hi = vl gOut + (side z (nearV k) k - vl N.nlo) ∧ LowOK z ζ k (vl N.abar) Bl ∧
      Elem.Lo (T3.lowTerm cd k N rb nR gIn gOut) (lowValue (vl rb) Bl) := by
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
  set U := T2.unionK cd k s.hi af.hi du.1 with hU
  set L := T2.freeK cd.geo k s.hi af.hi gIn nR with hL
  set R := T3.shiftK cd.geo k s.hi af.hi gIn gOut 4 with hR
  set w := T3.ups3Lo L R with hw
  set c := Elem.mulLo w (Gamma.ipLo 11 (Elem.chk U.1) (Elem.chk rb)) with hc
  set cond := (af.ok && (T3.thr N N.muk gIn (DirArith.ofDyadicUp 0 0)).2 && ce.2 &&
      (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).2 && ae.ok && s.ok &&
      ((Ival.point N.abar).sub (Ival.point af.hi)).ok && du.2 && U.2 && w.2 && c.2 &&
      Elem.pos c.1) with hcond
  have eT : T3.lowTerm cd k N rb nR gIn gOut = if cond then c else Elem.zLo := rfl
  rw [eT] at h ⊢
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hafo, hthr⟩, hceo⟩, hrs⟩, haeo⟩, hso⟩, hsubo⟩, hduo⟩, hUo⟩, hwo⟩, -⟩,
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
  have hLle := ((freeK_sound' hg k s.hi af.hi gIn nR hxe hxf (ρ := vl gIn + σ)
    (by linarith)) hl1).2
  have hRle := ((shiftK_sound hg k s.hi af.hi gIn gOut 4 hxe hxf hσ) hl2).2
  rw [← Lam3_sub_eq z k (by linarith)] at hRle
  have hm1 := kinv_mul hK (longSide_nonneg z k) hK.muk
  have hn1 := kinv_mul hK hK.nlo0 (le_refl (vl N.nlo))
  have hr1 := ratio_mul hK hσ hK.sigp
  have hκne : kappa0 ≠ 0 := hκ0.ne'
  have e : side z (nearV k) k / kappa0 - (vl gIn + σ) =
      vl N.nlo / kappa0 - vl gIn + (1 - kappa0) / kappa0 * σ := by
    rw [hσd]
    field_simp
    ring
  refine ⟨⟨vl gIn + σ, vl gOut + σ, vl ae.hi, vl af.hi, vl s.hi, vl L.1, vl R.1, vl U.1⟩, rfl, rfl,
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
theorem loLoop_sound {cd : TriCell.Cell α} {k : Fin 3} {N : T3.KNum α} {rb dth : α} {nR : ℕ}
    {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hK : KF3 z ζ k N) (hrb : 0 < vl rb) :
    ∀ (n : ℕ) (gOut : α) (acc : α × Bool) (x : ℝ), vl gOut ≤ vl N.nlo → Elem.Lo acc x →
      ∃ lows : List T3Low,
        (∀ Bl ∈ lows, LowOK z ζ k (vl N.abar) Bl ∧
          Bl.hi ≤ vl gOut + (side z (nearV k) k - vl N.nlo)) ∧
        lows.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
        Elem.Lo (T3.loLoop cd k N rb dth nR n gOut acc)
          (x + (lows.map (lowValue (vl rb))).sum) := by
  intro n
  induction n with
  | zero =>
    intro gOut acc x _ hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3.loLoop] using hx⟩
  | succ n ih =>
    intro gOut acc x hgo hx
    set gIn := (Elem.subLo (Elem.chk gOut) (Elem.chk dth)).1 with hgIn
    set gap := Elem.subLo (Elem.chk gOut) (Elem.chk gIn) with hgap
    by_cases hc : (Elem.pos gIn && gap.2 && Elem.pos gap.1) = true
    swap
    · have hc' : (Elem.pos gIn && gap.2 && Elem.pos gap.1) = false := by simpa using hc
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3.loLoop, ← hgIn, ← hgap, hc', Bool.false_eq_true, ↓reduceIte, List.map_nil,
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
    set acc' := T3.addPos acc (T3.lowTerm cd k N rb nR gIn gOut) with hacc'
    have eM : T3.loLoop cd k N rb dth nR (n + 1) gOut acc =
        T3.loLoop cd k N rb dth nR n gIn acc' := by
      simp only [T3.loLoop, ← hgIn, ← hgap, hc, ↓reduceIte, ← hacc']
    rw [eM]
    by_cases hv : ((T3.lowTerm cd k N rb nR gIn gOut).2 &&
        Elem.pos (T3.lowTerm cd k N rb nR gIn gOut).1) = true
    · obtain ⟨Bl, hlo, hhi, hok, hle⟩ := lowTerm_sound hg hK hrb hg0 hlt hgo hv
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
    · have hv' : ((T3.lowTerm cd k N rb nR gIn gOut).2 &&
          Elem.pos (T3.lowTerm cd k N rb nR gIn gOut).1) = false := by simpa using hv
      have h1 : Elem.Lo acc' x := by
        rw [hacc']
        unfold T3.addPos FreeArea.addPos
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        exact hx
      obtain ⟨lows, l1, l2, l3⟩ := ih gIn acc' x (by linarith) h1
      exact ⟨lows, fun b hb => ⟨(l1 b hb).1, (l1 b hb).2.trans (by linarith)⟩, l2, l3⟩

end WP_N6

end TSPConstant

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- Admissible data with value `0` exist at every point (no bins). -/
theorem exists_T3Data_zero (k : Fin 3) (z : Pt) (ζ : ℝ) :
    ∃ D : T3Data, D.Admissible kappa0 c0 k z ζ ∧ 0 ≤ D.value := by
  refine ⟨⟨2 * ζ + side z (nearV k) (farV k) / kappa0, -c0 / (2 * kappa0 * ζ), [], []⟩,
    ⟨le_rfl, le_rfl, by simp, List.Pairwise.nil, by simp, List.Pairwise.nil⟩, ?_⟩
  simp [T3Data.value]

/-- The thresholds and radii of bin `0` (Proposition 8.18 (iii), (iv), proof, paper:1912-1919). -/
theorem bin0_spec {N : T3.KNum α} {z : Pt} {ζ : ℝ} {k : Fin 3} (hK : KF3 z ζ k N)
    (h : (T3.bin0 N).2 = true) :
    AeFun kappa0 ζ z k (side z (nearV k) k) ≤ vl (T3.bin0 N).1.Ae ∧
    AfFun kappa0 ζ z k (side z (nearV k) k) ≤ vl (T3.bin0 N).1.Af ∧
    longSide z (nearV k) ≤ vl (T3.bin0 N).1.Ae ∧ longSide z (farV k) ≤ vl (T3.bin0 N).1.Af ∧
    0 < vl (T3.bin0 N).1.dOut ∧ (T3.bin0 N).1.zero = true ∧
    vl N.nhi + (longSide z k - vl N.mlo) ≤ vl (Elem.addHi (Elem.chk N.nhi) (Elem.chk N.sig)).1 := by
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hk0 : 0 ≤ vl N.kinv := (div_pos one_pos hκ0).le.trans hK.kinv
  have h' := h
  simp only [T3.bin0, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨haf, hthr⟩, hae2⟩, hae⟩, hdu⟩, -⟩ := h'
  have hpos : Elem.pos (T3.bin0 N).1.dOut = true := ((Bool.and_eq_true _ _).mp h).2
  have hν0 : 0 ≤ side z (nearV k) k := BHHBounds.euclidDist_nonneg _ _
  have hthr' := thr_hi hk0 ((longSide_nonneg z k).trans hK.muk) hthr
  have hz0 := zeroUp_nonneg (thr_flag hthr)
  have hae2' := ((Elem.hi_add (Elem.hi_chk N.tz) (Elem.hi_mul (Elem.hi_chk N.ratio)
    (Elem.hi_chk N.nhi) ((div_nonneg (by linarith) hκ0.le).trans hK.ratio)
    (hν0.trans hK.nhi))) hae2).2
  have hAf := maxIv_hi _ _ haf
  have hAe := maxIv_hi _ _ hae
  have hm1 := kinv_mul hK (longSide_nonneg z k) hK.muk
  have hr1 := ratio_mul hK hν0 hK.nhi
  have hκne : kappa0 ≠ 0 := hκ0.ne'
  have e : side z (nearV k) k / kappa0 - side z (nearV k) k =
      (1 - kappa0) / kappa0 * side z (nearV k) k := by
    field_simp
  refine ⟨?_, ?_, hK.me.trans ((le_max_left _ _).trans hAe),
    hK.mf.trans ((le_max_left _ _).trans hAf), (Elem.pos_spec hpos).2, rfl, ?_⟩
  · refine max_le (hK.me.trans ((le_max_left _ _).trans hAe)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAe)
    linarith [hK.tz]
  · refine max_le (hK.mf.trans ((le_max_left _ _).trans hAf)) ?_
    refine le_trans ?_ ((le_max_right _ _).trans hAf)
    linarith [hK.tz, hK.nlo]
  · have := ((Elem.hi_add (Elem.hi_chk N.nhi) (Elem.hi_chk N.sig)) hdu).2
    linarith [hK.sig]

/-- **Admissible data of one open vertex** (Proposition 8.18, proof, paper:1905-1947): for every
point `z` of the square and every `ζ ∈ (ζ_{l-1}, ζ_l]`, the bins of the open vertex `k` are data
satisfying the hypotheses of Proposition 8.15 whose value is at least the computed `Ψ_k`. -/
theorem kPsi3_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (dd : α × α) (nR : ℕ)
    {zlo zhi : α × Bool} {ζ0 ζ1 : ℝ} (hzlo : Elem.Lo zlo ζ0) (hzhi : Elem.Hi zhi ζ1)
    (hζ0 : 0 < ζ0) (cd : TriCell.Cell α) {z : Pt} (hg : WP_N5.GeoOK cd z) {ζ : ℝ}
    (hζ : ζ ∈ Ioc ζ0 ζ1) (k : Fin 3) (hψ : (T3.kPsi κ c dd nR zlo zhi cd k).2 = true) :
    ∃ D : T3Data, D.Admissible kappa0 c0 k z ζ ∧
      vl (T3.kPsi κ c dd nR zlo zhi cd k).1 ≤ D.value := by
  unfold T3.kPsi at hψ ⊢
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
  set v0 := (if (T3.bin0 N).2 then T3.binVal cd k (T3.bin0 N).1 N.abar rb.1 dd.1 nR
    else Elem.zLo) with hv0
  have hbin0 : ∃ l0 : List T3High, (∀ Bd ∈ l0, HighOK z ζ k (vl N.abar) Bd ∧ Bd.hi ≤ hi0) ∧
      l0.Pairwise (fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)) ∧
      Elem.Lo v0 ((l0.map (highValue (vl rb.1))).sum) := by
    rw [hv0]
    by_cases hB : (T3.bin0 N).2 = true
    swap
    · have hB' : (T3.bin0 N).2 = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], by simp, List.Pairwise.nil, by simpa using Elem.lo_zLo (α := α) le_rfl⟩
    simp only [hB, ↓reduceIte]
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
    obtain ⟨Bd, hlo, hhi, hok2, hle⟩ := binVal_sound (ζ := ζ) (abar := N.abar) (d := dd.1)
      (nR := nR) hg hek hfk hef hdU he2 hgeo hrb2
      le_rfl (by linarith) he3 he4 (by rw [hmax]; exact hAe) (by rw [hmax]; exact hAf)
    refine ⟨[Bd], ?_, List.pairwise_singleton _ _, ?_⟩
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hok2, by rw [hhi]⟩
    · simpa using hle
  obtain ⟨l0, h01, h02, h03⟩ := hbin0
  set vh := (if proper then T3.hiLoop cd k N rb.1 dd.1 dd.2 nR T3.binFuel 0 N.mlo v0 else v0)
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
      obtain ⟨bins, b1, b2, b3⟩ := hiLoop_sound (d := dd.1) (dth := dd.2) (nR := nR) hg hK hrb2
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
  obtain ⟨lows, w1, w2, w3⟩ := loLoop_sound (dth := dd.2) (nR := nR) hg hK hrb2 T3.binFuel N.nlo
    vh _ le_rfl s3
  refine ⟨⟨vl N.abar, vl rb.1, hs, lows⟩,
    ⟨hK.abar, hrb1, s1, s2, fun B hB => (w1 B hB).1, w2⟩, ?_⟩
  have e : (⟨vl N.abar, vl rb.1, hs, lows⟩ : T3Data).value =
      (hs.map (highValue (vl rb.1))).sum + (lows.map (lowValue (vl rb.1))).sum := rfl
  rw [e]
  exact (w3 hψ).2

end WP_N6

end TSPConstant
