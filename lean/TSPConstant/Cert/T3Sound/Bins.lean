/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2Sound.Family
import TSPCheck.Lower.T3

/-!
# Bins and strips of the check of `T₃`

Helper module of WP-N6 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 8.18 (`prop:cells3`,
paper:1846-1947) with Proposition 8.15 (`prop:scale3`): the real facts about the free areas `Λ`
(`Lam3_mono`, `Lam3_sub_eq`, `Lam3_zero`), the shifted rings of Lemma 8.16(b) at `v_k`
(`shiftK_sound`), the machine forms of `Υ`, `Υ'` (`upsLo_spec`, `ups3Lo_spec`), the free areas
`L̲`, `R̲` of (vii), choice (A) (`lrK_sound`), the strips of a high bin (`stripLoop3_sound`) and
one high bin (`binVal_sound`).
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

/-! ## Real facts about the free areas of Proposition 8.15 -/

theorem Lam3_mono (z : Pt) (k : Fin 3) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (xe xf : ℝ) :
    Lam3 z k ρ xe xf ≤ Lam3 z k ρ' xe xf :=
  WP_N3a.area_mono_of_subset_cdisk (p := triV z k) (r := ρ')
    (sdiff_subset_sdiff_left fun _ hq => mem_cdisk_mono hq h) sdiff_subset

theorem Lam3_sub_eq (z : Pt) (k : Fin 3) {ρ ρ' : ℝ} (h : ρ ≤ ρ') (xe xf : ℝ) :
    Lam3 z k ρ' xe xf - Lam3 z k ρ xe xf = area (annulus (triV z k) ρ ρ' \
      (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf)) := by
  set W := cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf
  have hset : cdisk (triV z k) ρ' \ W =
      (cdisk (triV z k) ρ \ W) ∪ (annulus (triV z k) ρ ρ' \ W) := by
    ext q
    simp only [cdisk, annulus, mem_sdiff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hq : euclidDist q (triV z k) ≤ ρ
      · exact Or.inl ⟨hq, h2⟩
      · exact Or.inr ⟨⟨not_le.mp hq, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨h1.trans h, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint (cdisk (triV z k) ρ \ W) (annulus (triV z k) ρ ρ' \ W) := by
    refine Set.disjoint_left.mpr fun q h1 h2 => ?_
    simp only [cdisk, annulus, mem_sdiff, mem_ofPred_eq] at h1 h2
    linarith [h1.1, h2.1.1]
  have hm : MeasurableSet (annulus (triV z k) ρ ρ' \ W) :=
    (measurableSet_annulus _ _ _).diff (measurableSet_disks _ _ _ _)
  have hf1 : volume (cdisk (triV z k) ρ \ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (measure_mono sdiff_subset)
  have hf2 : volume (annulus (triV z k) ρ ρ' \ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top _ _ _) (measure_mono sdiff_subset)
  unfold Lam3
  unfold area
  rw [hset, measure_union hdisj hm, ENNReal.toReal_add hf1 hf2]
  ring

theorem Lam3_zero (z : Pt) (k : Fin 3) (xe xf : ℝ) : Lam3 z k 0 xe xf = 0 := by
  refine le_antisymm ?_ (area_nonneg _)
  have h := WP_N3a.area_mono_of_subset_cdisk (p := triV z k) (r := 0)
    (sdiff_subset : cdisk (triV z k) 0 \ (cdisk (triV z (nearV k)) xe ∪
      cdisk (triV z (farV k)) xf) ⊆ cdisk (triV z k) 0) subset_rfl
  rw [WP_N3a.area_cdisk_eq _ le_rfl] at h
  unfold Lam3
  simpa using h

theorem ups_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups L R := by
  unfold ups
  positivity

theorem ups3_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups3 L R := by
  unfold ups3
  positivity

theorem disks_eq (z : Pt) (k : Fin 3) {α : Type} [DirArith α] [DirArithModel α] (xe xf : α) :
    cdisk (triV z (k + 1)) (val (T2.freePair k xe xf).1) ∪
      cdisk (triV z (k + 2)) (val (T2.freePair k xe xf).2) =
      cdisk (triV z (nearV k)) (val xe) ∪ cdisk (triV z (farV k)) (val xf) := by
  fin_cases k
  · exact union_comm _ _
  · rfl
  · rfl

theorem freePair_dist (z : Pt) (k : Fin 3) {α : Type} [DirArith α] [DirArithModel α]
    {xe xf : α} (hxe : side z (nearV k) k ≤ val xe) (hxf : side z (farV k) k ≤ val xf) :
    euclidDist (triV z (k + 1)) (triV z k) ≤ val (T2.freePair k xe xf).1 ∧
      euclidDist (triV z (k + 2)) (triV z k) ≤ val (T2.freePair k xe xf).2 := by
  fin_cases k
  · exact ⟨hxf, hxe⟩
  · exact ⟨hxe, hxf⟩
  · exact ⟨hxe, hxf⟩

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- **The shifted ring of an open vertex** (Lemma 8.16(b) at `v_k`). -/
theorem shiftK_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (xe xf lo hi : α) (n : ℕ) (hxe : side z (nearV k) k ≤ vl xe)
    (hxf : side z (farV k) k ≤ vl xf) {σ : ℝ} (hσ : 0 ≤ σ) :
    Elem.Lo (T3.shiftK cd.geo k xe xf lo hi n) (area (annulus (triV z k) (vl lo + σ) (vl hi + σ) \
      (cdisk (triV z (nearV k)) (vl xe) ∪ cdisk (triV z (farV k)) (vl xf)))) := by
  have hl1 : Encl (T.sideP cd.geo k) (euclidDist (triV z (k + 1)) (triV z k)) :=
    (WP_N5.sideP_encl hg k).congr (dist_triV z k (k + 1)).symm
  have hl2 : Encl (T.sideQ cd.geo k) (euclidDist (triV z (k + 2)) (triV z k)) :=
    (WP_N5.sideQ_encl hg k).congr (dist_triV z k (k + 2)).symm
  have hom : Elem.Hi (T.omegaAt cd.geo k) (vAngle (triV z k) (triV z (k + 1)) (triV z (k + 2))) :=
    WP_N5.omegaAt_hi hg k
  obtain ⟨h1, h2⟩ := freePair_dist z k hxe hxf
  have h := FreeArea.shiftLo_sound hl1 hl2 hom h1 h2 lo hi n hσ
  rw [disks_eq] at h
  exact h

/-! ## The machine forms of `Υ` -/

theorem upsLo_spec {L R : α × Bool} (h : (T3.upsLo L R).2 = true) :
    L.2 = true ∧ R.2 = true ∧ 0 ≤ vl L.1 ∧ 0 ≤ vl R.1 ∧
      Elem.Lo (T3.upsLo L R) (ups (vl L.1) (vl R.1)) := by
  have h' := h
  simp only [T3.upsLo, Elem.withFlag, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨hL2, hR2⟩, hLn⟩, hRn⟩, -⟩ := h'
  have eL := Elem.nonneg_spec hLn
  have eR := Elem.nonneg_spec hRn
  have lL : Elem.Lo L (vl L.1) := fun _ => ⟨eL.1, le_rfl⟩
  have lR : Elem.Lo R (vl R.1) := fun _ => ⟨eR.1, le_rfl⟩
  refine ⟨hL2, hR2, eL.2, eR.2, ?_⟩
  have h1 := Elem.lo_mul (Elem.lo_mul lR (Elem.lo_add (Elem.lo_add lL lL) lR) eR.2
    (by linarith [eL.2, eR.2])) (Elem.lo_cDn (α := α) 1 1)
    (mul_nonneg eR.2 (by linarith [eL.2, eR.2])) (by norm_num)
  refine (Elem.lo_withFlag _ h1).mono (le_of_eq ?_)
  unfold ups
  push_cast
  ring

theorem ups3Lo_spec {L R : α × Bool} (h : (T3.ups3Lo L R).2 = true) :
    L.2 = true ∧ R.2 = true ∧ 0 ≤ vl L.1 ∧ 0 ≤ vl R.1 ∧
      Elem.Lo (T3.ups3Lo L R) (ups3 (vl L.1) (vl R.1)) := by
  have h' := h
  simp only [T3.ups3Lo, Elem.withFlag, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨hL2, hR2⟩, hLn⟩, hRn⟩, -⟩ := h'
  have eL := Elem.nonneg_spec hLn
  have eR := Elem.nonneg_spec hRn
  have lL : Elem.Lo L (vl L.1) := fun _ => ⟨eL.1, le_rfl⟩
  have lR : Elem.Lo R (vl R.1) := fun _ => ⟨eR.1, le_rfl⟩
  refine ⟨hL2, hR2, eL.2, eR.2, ?_⟩
  have a := eL.2
  have b := eR.2
  have hLL := Elem.lo_mul lL lL a a
  have hLR := Elem.lo_mul lL lR a b
  have hRR := Elem.lo_mul lR lR b b
  have hs := Elem.lo_add (Elem.lo_add (Elem.lo_add (Elem.lo_add hLL hLL) hLL)
    (Elem.lo_add (Elem.lo_add hLR hLR) hLR)) hRR
  have h1 := Elem.lo_divNat (Elem.lo_mul lR hs b (by positivity)) (by positivity)
    (by norm_num : 0 < 6)
  refine (Elem.lo_withFlag _ h1).mono (le_of_eq ?_)
  unfold ups3
  push_cast
  ring

/-! ## Bins -/

/-- The edges of a bin at a point: bin `0` has the inner edge `0` and an outer edge at least
`dOut`; a bin `i ≥ 1` has the edges `dIn + σ`, `dOut + σ` for one shift `σ ≥ 0`. -/
def BinGeo (B : T3.Bin α) (lo hi : ℝ) : Prop :=
  (B.zero = true ∧ lo = 0 ∧ vl B.dOut ≤ hi) ∨
    (B.zero = false ∧ vl B.dIn ≤ vl B.dOut ∧ ∃ σ, 0 ≤ σ ∧ lo = vl B.dIn + σ ∧ hi = vl B.dOut + σ)

/-- The free areas `L̲`, `R̲` of a bin (Proposition 8.18 (vii), choice (A)). -/
theorem lrK_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (B : T3.Bin α) {lo hi : ℝ} (hb : BinGeo B lo hi) (xe xf : α) (nR : ℕ)
    (hxe : side z (nearV k) k ≤ vl xe) (hxf : side z (farV k) k ≤ vl xf)
    (h1 : (T3.lrK cd.geo k B xe xf nR).1.2 = true)
    (h2 : (T3.lrK cd.geo k B xe xf nR).2.2 = true) :
    vl (T3.lrK cd.geo k B xe xf nR).1.1 ≤ Lam3 z k lo (vl xe) (vl xf) ∧
      vl (T3.lrK cd.geo k B xe xf nR).2.1 ≤
        Lam3 z k hi (vl xe) (vl xf) - Lam3 z k lo (vl xe) (vl xf) := by
  rcases hb with ⟨hz, hlo, hhi⟩ | ⟨hz, hio, σ, hσ, hlo, hhi⟩
  · simp only [T3.lrK, hz, ↓reduceIte] at h1 h2 ⊢
    have hL := (Elem.lo_zLo (α := α) (le_refl (0 : ℝ))) h1
    have hR := (freeK_sound' hg k xe xf B.dOut nR hxe hxf hhi) h2
    rw [hlo, Lam3_zero, sub_zero]
    exact ⟨hL.2, hR.2⟩
  · simp only [T3.lrK, hz, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    have hL := (freeK_sound' hg k xe xf B.dIn nR hxe hxf (ρ := lo) (by linarith)) h1
    have hR := (shiftK_sound hg k xe xf B.dIn B.dOut 4 hxe hxf hσ) h2
    have hle : lo ≤ hi := by rw [hlo, hhi]; linarith
    refine ⟨hL.2, ?_⟩
    rw [Lam3_sub_eq z k hle, hlo, hhi]
    exact hR.2

end WP_N6

end TSPConstant

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N6

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The conditions of `T3Data.Admissible.high_ok` for one strip of a high bin. -/
def Strip3OK (z : Pt) (k : Fin 3) (abar Ae Af s0 lo hi : ℝ) (s : T3Strip) : Prop :=
  Ae ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ s0 ∧ max (abar - s.sLo) Af ≤ s.b ∧
    0 ≤ s.L ∧ s.L ≤ Lam3 z k lo s.sHi s.b ∧
    0 ≤ s.R ∧ s.R ≤ Lam3 z k hi s.sHi s.b - Lam3 z k lo s.sHi s.b ∧
    U3 z k hi s.sLo s.b ≤ s.Ubar ∧ 0 ≤ s.Dlow ∧
    s.Dlow ≤ area (annulus (triV z (nearV k)) s.sLo s.sHi \
      (cdisk (triV z (farV k)) s.b ∪ cdisk (triV z k) hi))

/-- The contribution of a strip of a high bin. -/
noncomputable def c3 (rb : ℝ) (s : T3Strip) : ℝ :=
  ups s.L s.R * (Ip 9 s.Ubar rb - Ip 9 (s.Ubar + s.Dlow) rb)

theorem stripTerm3_lo {rb U dA : α} {w : α × Bool} {W : ℝ} (hw : Elem.Lo w W) (hW : 0 ≤ W)
    (hU : 0 < vl U) (hd : 0 ≤ vl dA) (hrb : 0 ≤ vl rb) :
    Elem.Lo (T3.stripTerm rb U dA w) (W * (Ip 9 (vl U) (vl rb) - Ip 9 (vl U + vl dA) (vl rb))) :=
  Elem.lo_mul hw (Elem.lo_sub (Gamma.ipLo_sound 9 (Elem.hi_chk U) (Elem.hi_chk rb) hU hrb)
    (Gamma.ipHi_sound 9 (Elem.lo_add (Elem.lo_chk U) (Elem.lo_chk dA)) (Elem.lo_chk rb))) hW
    (sub_nonneg.2 (Gamma.Ip_anti_UR 9 hU (by linarith) hrb le_rfl))

/-- **Soundness of the strips of a high bin** (Proposition 8.18 (v), (vi), (viii) with
Proposition 8.15). -/
theorem stripLoop3_sound {cd : TriCell.Cell α} {k : Fin 3} {B : T3.Bin α} {abar rb d : α}
    {nR : ℕ} {z : Pt} (hg : WP_N5.GeoOK cd z) (hek : side z (nearV k) k ≤ vl B.Ae)
    (hfk : side z (farV k) k ≤ vl B.Af) (hef : side z (nearV k) (farV k) ≤ vl B.Af)
    (hdU : side z (nearV k) k ≤ vl B.dU) {lo hi : ℝ} (hhi : hi ≤ vl B.dU)
    (hb : BinGeo B lo hi) (hrb : 0 < vl rb) (s0r : ℝ) :
    ∀ (n : ℕ) (sp : α), vl sp ≤ s0r → ∀ (acc : α × Bool) (x : ℝ), Elem.Lo acc x →
      ∃ L : List T3Strip,
        (∀ s ∈ L, Strip3OK z k (vl abar) (vl B.Ae) (vl B.Af) s0r lo hi s ∧ s.sHi ≤ vl sp) ∧
        L.Pairwise (fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)) ∧
        Elem.Lo (T3.stripLoop cd k B abar rb d nR n sp acc) (x + (L.map (c3 (vl rb))).sum) := by
  intro n
  induction n with
  | zero =>
    intro sp _ acc x hx
    exact ⟨[], by simp, List.Pairwise.nil, by simpa [T3.stripLoop] using hx⟩
  | succ n ih =>
    intro sp hsp acc x hx
    by_cases hstop : Elem.leC sp B.Ae = true
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3.stripLoop, hstop, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      exact hx
    have hstop' : Elem.leC sp B.Ae = false := by simpa using hstop
    by_cases hok : (T3.stepAt d abar B sp).ok = true
    swap
    · have hok' : (T3.stepAt d abar B sp).ok = false := by simpa using hok
      refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp only [T3.stripLoop, hstop', hok', Bool.false_eq_true, ↓reduceIte, List.map_nil,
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
      have eM : T3.stripLoop cd k B abar rb d nR (n + 1) sp acc =
          T3.stripLoop cd k B abar rb d nR n r.s acc := by
        simp only [T3.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd']
      obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr acc x hx
      refine ⟨L, fun s hs => ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩, hL2, ?_⟩
      rw [eM]
      exact hL3
    have hd2 := hd
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hD0, hD1⟩ := ringK_sound' hg k r.s sp r.b B.dU (hef.trans hbf) hdU hhi hs2.le hd.1
    set U := T2.unionK cd k r.s r.b B.dU with hU
    set lr := T3.lrK cd.geo k B sp r.b nR with hlr
    set w := T3.upsLo lr.1 lr.2 with hw
    set c := T3.stripTerm rb U.1 dA.1 w with hc
    by_cases hgood : (U.2 && w.2 && c.2 && Elem.pos c.1) = true
    swap
    · have hgood' : (U.2 && w.2 && c.2 && Elem.pos c.1) = false := by simpa using hgood
      have eM : T3.stripLoop cd k B abar rb d nR (n + 1) sp acc =
          T3.stripLoop cd k B abar rb d nR n r.s acc := by
        simp only [T3.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
          ← hU, ← hlr, ← hw, ← hc, hgood']
      obtain ⟨L, hL1, hL2, hL3⟩ := ih r.s hsr acc x hx
      refine ⟨L, fun s hs => ⟨(hL1 s hs).1, (hL1 s hs).2.trans hs2.le⟩, hL2, ?_⟩
      rw [eM]
      exact hL3
    have eM : T3.stripLoop cd k B abar rb d nR (n + 1) sp acc =
        T3.stripLoop cd k B abar rb d nR n r.s (Elem.addLo acc c) := by
      simp only [T3.stripLoop, hstop', Bool.false_eq_true, ↓reduceIte, ← hr, hok, ← hdA, hd2,
        ← hU, ← hlr, ← hw, ← hc, hgood]
    have hgood2 := hgood
    simp only [Bool.and_eq_true] at hgood2
    obtain ⟨⟨⟨hUt, hwt⟩, hct⟩, hcp⟩ := hgood2
    obtain ⟨hUle, hUpos⟩ := unionK_sound' cd k r.s r.b B.dU hg.hz hhi hUt
    obtain ⟨hl1, hl2, hl1n, hl2n, hwlo⟩ := upsLo_spec hwt
    obtain ⟨hLle, hRle⟩ := lrK_sound hg k B hb sp r.b nR (hek.trans (by linarith))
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

/-- The conditions of `T3Data.Admissible.high_ok` for one high bin. -/
def HighOK (z : Pt) (ζ : ℝ) (k : Fin 3) (abar : ℝ) (B : T3High) : Prop :=
  0 ≤ B.lo ∧ B.lo < B.hi ∧ side z (nearV k) k ≤ B.hi ∧ B.hi ≤ longSide z k ∧
    AeFun kappa0 ζ z k (max B.lo (side z (nearV k) k)) ≤ B.Ae ∧
    AfFun kappa0 ζ z k (max B.lo (side z (nearV k) k)) ≤ B.Af ∧
    max B.Ae (abar - B.Af) ≤ B.s0 ∧
    0 ≤ B.L0 ∧ B.L0 ≤ Lam3 z k B.lo B.s0 B.Af ∧
    0 ≤ B.R0 ∧ B.R0 ≤ Lam3 z k B.hi B.s0 B.Af - Lam3 z k B.lo B.s0 B.Af ∧
    U3 z k B.hi B.s0 B.Af ≤ B.U0 ∧
    (∀ s ∈ B.strips, Strip3OK z k abar B.Ae B.Af B.s0 B.lo B.hi s) ∧
    B.strips.Pairwise fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)

/-- The value of one high bin in `T3Data.value`. -/
noncomputable def highValue (rb : ℝ) (B : T3High) : ℝ :=
  ups B.L0 B.R0 * Ip 9 B.U0 rb + (B.strips.map (c3 rb)).sum

omit [DirArithModel α] in
theorem quadTerm_eq (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (abar rb : α) (nR : ℕ) :
    T3.quadTerm cd k B abar rb nR =
      if (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).2 &&
          (T3.upsLo (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).1
            (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).2).2 &&
          (Elem.mulLo (T3.upsLo (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).1
            (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).2)
            (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
              (Elem.chk rb))).2 &&
          Elem.pos (Elem.mulLo (T3.upsLo (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).1
            (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).2)
            (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
              (Elem.chk rb))).1
      then Elem.mulLo (T3.upsLo (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).1
            (T3.lrK cd.geo k B (T3.s0Of abar B).hi B.Af nR).2)
            (Gamma.ipLo 9 (Elem.chk (T2.unionK cd k (T3.s0Of abar B).hi B.Af B.dU).1)
              (Elem.chk rb))
      else Elem.zLo := rfl

/-- **Soundness of one high bin** (Proposition 8.18 with Proposition 8.15, high bins): a passed
bin value is at most the value of data satisfying the conditions of the bin. -/
theorem binVal_sound {cd : TriCell.Cell α} {k : Fin 3} {B : T3.Bin α} {abar rb d : α}
    {nR : ℕ} {z : Pt} {ζ : ℝ} (hg : WP_N5.GeoOK cd z) (hek : side z (nearV k) k ≤ vl B.Ae)
    (hfk : side z (farV k) k ≤ vl B.Af) (hef : side z (nearV k) (farV k) ≤ vl B.Af)
    (hdU : side z (nearV k) k ≤ vl B.dU) {lo hi : ℝ} (hhi : hi ≤ vl B.dU)
    (hb : BinGeo B lo hi) (hrb : 0 < vl rb) (hlo0 : 0 ≤ lo) (hlohi : lo < hi)
    (hsh : side z (nearV k) k ≤ hi) (hhk : hi ≤ longSide z k)
    (hAe : AeFun kappa0 ζ z k (max lo (side z (nearV k) k)) ≤ vl B.Ae)
    (hAf : AfFun kappa0 ζ z k (max lo (side z (nearV k) k)) ≤ vl B.Af) :
    ∃ Bd : T3High, Bd.lo = lo ∧ Bd.hi = hi ∧ HighOK z ζ k (vl abar) Bd ∧
      Elem.Lo (T3.binVal cd k B abar rb d nR) (highValue (vl rb) Bd) := by
  unfold T3.binVal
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
  set lr := T3.lrK cd.geo k B s0 B.Af nR with hlr
  set w := T3.upsLo lr.1 lr.2 with hw
  set U := T2.unionK cd k s0 B.Af B.dU with hU
  set c := Elem.mulLo w (Gamma.ipLo 9 (Elem.chk U.1) (Elem.chk rb)) with hc
  set qc := (U.2 && w.2 && c.2 && Elem.pos c.1) with hqc
  set L0 : ℝ := if qc then vl lr.1.1 else 0 with hL0
  set R0 : ℝ := if qc then vl lr.2.1 else 0 with hR0
  set U0 : ℝ := if qc then vl U.1 else U3 z k hi (vl s0) (vl B.Af) with hU0
  have hq : Elem.Lo (T3.quadTerm cd k B abar rb nR) (ups L0 R0 * Ip 9 U0 (vl rb)) := by
    rw [quadTerm_eq, ← hs0d, ← hlr, ← hw, ← hU, ← hc, ← hqc]
    rw [hL0, hR0, hU0]
    by_cases hq : qc = true
    · simp only [hq, ↓reduceIte]
      have hq2 := hq
      rw [hqc] at hq2
      simp only [Bool.and_eq_true] at hq2
      obtain ⟨⟨⟨hUt, hwt⟩, -⟩, -⟩ := hq2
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
      obtain ⟨⟨⟨hUt, hwt⟩, -⟩, -⟩ := hq
      obtain ⟨hl1, hl2, hl1n, hl2n, -⟩ := upsLo_spec hwt
      obtain ⟨hLle, hRle⟩ := lrK_sound hg k B hb s0 B.Af nR hxe hfk hl1 hl2
      exact ⟨hl1n, hLle, hl2n, hRle, (unionK_sound' cd k s0 B.Af B.dU hg.hz hhi hUt).1⟩
    · have hq' : qc = false := by simpa using hq
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, area_nonneg _, le_rfl, sub_nonneg.2 (Lam3_mono z k hlohi.le _ _), le_rfl⟩
  obtain ⟨L, hL1, hL2, hL3⟩ := stripLoop3_sound (abar := abar) (d := d) (nR := nR) hg hek hfk
    hef hdU hhi hb hrb (vl s0) T2.stripFuel s0 le_rfl _ _ hq
  refine ⟨⟨lo, hi, vl B.Ae, vl B.Af, vl s0, L0, R0, U0, L⟩, rfl, rfl,
    ⟨hlo0, hlohi, hsh, hhk, hAe, hAf, hs0, hLR.1, hLR.2.1, hLR.2.2.1, hLR.2.2.2.1,
      hLR.2.2.2.2, fun s hs => (hL1 s hs).1, hL2⟩, hL3⟩

/-- A bin is added to the sum only when its value is confirmed positive. -/
theorem addPos_bin {acc v : α × Bool} {x : ℝ} (hx : Elem.Lo acc x) (P : Prop)
    (hv : (v.2 && Elem.pos v.1) = true → ∃ y, P ∧ vl v.1 ≤ y) :
    (∃ y, P ∧ Elem.Lo (T3.addPos acc v) (x + y)) ∨ Elem.Lo (T3.addPos acc v) x := by
  unfold T3.addPos FreeArea.addPos
  by_cases h : (v.2 && Elem.pos v.1) = true
  · obtain ⟨y, hP, hy⟩ := hv h
    simp only [h, ↓reduceIte]
    have h' := h
    simp only [Bool.and_eq_true] at h'
    exact Or.inl ⟨y, hP, Elem.lo_add hx fun _ => ⟨(Elem.pos_spec h'.2).1, hy⟩⟩
  · have h' : (v.2 && Elem.pos v.1) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    exact Or.inr hx

end WP_N6

end TSPConstant
