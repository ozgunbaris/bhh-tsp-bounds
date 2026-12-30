/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainL12Gen

/-!
# G12 (iv): the meaning of a row of the main-cell checker

A row `MRow` of `TSPCheckL2.Gap2.MainCell` is read against the integrals `colI κ c t S` of its
columns over a set `S` of cell coordinates: `∫_S ρ G`, `∫_S ρ Δ_X` (index `wIdx`),
`∫_S ρ Ē v_ab` (index `mIdx`) and `∫_S ρ`, with `ρ` the density of `Limit/Gap2.lean`.
`RowOK r I` states: when `r.ok`, all columns are finite, the lower columns are at most and the
upper columns at least the integrals `I`.

* real facts: `mob_Jg_le_one`, `EvQ_le_one`, `GmQ_nonneg`, `DltQ_nonneg`, and the signs of
  `colI` (`colI_G_nonneg`, `colI_D_nonneg`, `colI_R_nonneg`, `colI_E_le_R`);
* flagged ends `LoB`, `HiB`; `clampLo_le`, `clampV_ge`; `row0_ok` (rows of value `0`);
* `l12_lo`, `l12_hi`, `l12_int`: the two ends of `l12Bounds` on a box of any widths with
  finiteness, and integrability of the integrand when the upper end is certified;
* `rhoB_lo`, `rhoB_hi`, `rhoMaxD_hi`: the columns `D^±` of a region of a cell;
* `midIn_spec`, `regions_ok`, `halves_eq`, `halves_ok`: the split points and sub-boxes;
* additivity: `split_x`, `split_y`, `split_z` (integrals over two boxes meeting in a face),
  `colI_split`, `addRow_ok`, `zeroRow_ok`, `foldl_addRow`, `bestRow_ok`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Box baseJets centreBox widths rhoBounds rhoMaxD l12Mean
  l12Bounds l12Rad MRow row0 clampLo clampV midIn regions halves addRow zeroRow bestRow mIdx)
open TSPCheckL2.Gap2 (LevelC)
open BHHBounds (Pt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Real facts -/

theorem mob_Jg_le_one (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) (a b : Bool) :
    mob (Jg κ c t p2 p3) n2 n3 a b ≤ 1 := by
  have h0 := fun n m => Jg_nonneg κ c t p2 p3 n m
  have h1 := fun n m => Jg_le_one κ c t p2 p3 n m
  cases a <;> cases b <;> simp only [mob]
  · exact h1 _ _
  · linarith [h1 n2 (n3 + 1), h0 n2 n3]
  · linarith [h1 (n2 + 1) n3, h0 n2 n3]
  · linarith [h1 (n2 + 1) (n3 + 1), h0 (n2 + 1) n3,
      Jg_mono κ c t p2 p3 (le_refl n2) (Nat.le_succ n3)]

theorem EvQ_le_one (κ c t : ℝ) (q : P3) (a b : Bool) : EvQ κ c t q a b ≤ 1 := by
  unfold EvQ Ev
  refine (le_abs_self _).trans (abs_p1Avg_le zero_le_one fun p1 _ => abs_le.2 ⟨?_, ?_⟩)
  · linarith [vab_nonneg κ c t (cfg q).1 (cfg q).2
      (bit (gdisk κ c t (nrm (cfg q).2) (cfg q).1) p1)
      (bit (gdisk κ c t (nrm (cfg q).2) (cfg q).2) p1) a b]
  · exact mob_Jg_le_one κ c t _ _ _ _ a b

theorem GmQ_nonneg (κ c t : ℝ) (q : P3) : 0 ≤ GmQ κ c t q := by
  unfold GmQ Gmain
  exact p1Avg_nonneg_of_bonus fun _ => Jg_nonneg _ _ _ _ _ _ _

theorem DltQ_nonneg (κ c t : ℝ) (q : P3) (a b : Bool) : 0 ≤ DltQ κ c t q a b :=
  Dlt_nonneg κ c t _ _ a b

/-! ## Integrals of the columns -/

/-- Values of the columns of a row: `G` (`M`), `Δ_X` (`W`, index `wIdx`), `Ē v_ab` (`V`, index
`mIdx`), `ρ` (`D^±`). -/
abbrev ColI := ℝ × (Fin 4 → ℝ) × (Fin 3 → ℝ) × ℝ

/-- The integrals of the columns over `S`. -/
def colI (κ c t : ℝ) (S : Set P3) : ColI :=
  (∫ q in S, rho q.1 q.2.1 q.2.2 * GmQ κ c t q,
    fun i => ∫ q in S, rho q.1 q.2.1 q.2.2 * DltQ κ c t q (wIdx i).1 (wIdx i).2,
    fun v => ∫ q in S, rho q.1 q.2.1 q.2.2 * EvQ κ c t q (mIdx v).1 (mIdx v).2,
    ∫ q in S, rho q.1 q.2.1 q.2.2)

theorem colI_G_nonneg (κ c t : ℝ) (S : Set P3) : 0 ≤ (colI κ c t S).1 :=
  integral_nonneg fun q => mul_nonneg (rho_nonneg _ _ _) (GmQ_nonneg κ c t q)

theorem colI_D_nonneg (κ c t : ℝ) (S : Set P3) (i : Fin 4) : 0 ≤ (colI κ c t S).2.1 i :=
  integral_nonneg fun q => mul_nonneg (rho_nonneg _ _ _) (DltQ_nonneg κ c t q _ _)

theorem colI_R_nonneg (κ c t : ℝ) (S : Set P3) : 0 ≤ (colI κ c t S).2.2.2 :=
  integral_nonneg fun q => rho_nonneg _ _ _

theorem colI_E_le_R (κ c t : ℝ) (S : Set P3) (v : Fin 3) :
    (colI κ c t S).2.2.1 v ≤ (colI κ c t S).2.2.2 :=
  integral_mono (integrable_rho_EvQ κ c t _ _).integrableOn integrable_rho.integrableOn fun q => by
    have h0 := rho_nonneg q.1 q.2.1 q.2.2
    have h1 := EvQ_le_one κ c t q (mIdx v).1 (mIdx v).2
    nlinarith

/-! ## Rows -/

/-- All columns of a row are finite. -/
structure RowFin (r : MRow α) : Prop where
  M : isFin r.M = true
  W : ∀ i, isFin (r.W i) = true
  V : ∀ v, isFin (r.V v) = true
  Dp : isFin r.Dp = true
  Dm : isFin r.Dm = true

/-- The columns of a row bound the values `I`. -/
structure RowB (r : MRow α) (I : ColI) : Prop where
  fin : RowFin r
  M : val r.M ≤ I.1
  W : ∀ i, val (r.W i) ≤ I.2.1 i
  V : ∀ v, I.2.2.1 v ≤ val (r.V v)
  Dp : I.2.2.2 ≤ val r.Dp
  Dm : val r.Dm ≤ I.2.2.2

/-- A row with `ok` bounds the values `I`. -/
def RowOK (r : MRow α) (I : ColI) : Prop := r.ok = true → RowB r I

/-! ## Flagged ends and clamps -/

/-- A flagged lower end: with the flag, the end is finite and at most `x`. -/
def LoB (p : α × Bool) (x : ℝ) : Prop := p.2 = true → isFin p.1 = true ∧ val p.1 ≤ x

/-- A flagged upper end: with the flag, the end is finite and at least `x`. -/
def HiB (p : α × Bool) (x : ℝ) : Prop := p.2 = true → isFin p.1 = true ∧ x ≤ val p.1

theorem LoB.mono {p : α × Bool} {x y : ℝ} (h : LoB p x) (hxy : x ≤ y) : LoB p y :=
  fun hp => ⟨(h hp).1, (h hp).2.trans hxy⟩

theorem HiB.mono {p : α × Bool} {x y : ℝ} (h : HiB p x) (hxy : y ≤ x) : HiB p y :=
  fun hp => ⟨(h hp).1, hxy.trans (h hp).2⟩

theorem clampLo_le (hz : isFin (zeroDn : α) = true) {v : α × Bool} {y : ℝ} (h : LoB v y)
    (hy : 0 ≤ y) : isFin (clampLo v) = true ∧ val (clampLo v) ≤ y := by
  unfold clampLo
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    exact h hc.1
  · exact ⟨hz, (val_zeroDn_le hz).trans hy⟩

theorem clampV_ge {D : α} {v : α × Bool} {y : ℝ} (hD : isFin D = true ∧ y ≤ val D) (h : HiB v y) :
    isFin (clampV D v) = true ∧ y ≤ val (clampV D v) := by
  unfold clampV
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    exact h hc.1.1
  · exact hD

/-- **Rows of value `0`** (types `zero`, `trivial`, `drop3`). -/
theorem row0_ok (hz : isFin (zeroDn : α) = true) {D : (α × Bool) × (α × Bool)} {I : ColI}
    (hG : 0 ≤ I.1) (hD : ∀ i, 0 ≤ I.2.1 i) (hE : ∀ v, I.2.2.1 v ≤ I.2.2.2) (hR : 0 ≤ I.2.2.2)
    (hlo : LoB D.1 I.2.2.2) (hhi : HiB D.2 I.2.2.2) : RowOK (row0 D) I := by
  intro hok
  obtain ⟨fp, vp⟩ := hhi hok
  have z := val_zeroDn_le hz
  have dm : isFin (if D.1.2 = true then D.1.1 else zeroDn) = true ∧
      val (if D.1.2 = true then D.1.1 else zeroDn) ≤ I.2.2.2 := by
    split_ifs with h
    · exact hlo h
    · exact ⟨hz, z.trans hR⟩
  exact ⟨⟨hz, fun _ => hz, fun _ => fp, fp, dm.1⟩, z.trans hG, fun i => z.trans (hD i),
    fun v => (hE v).trans vp, vp, dm.2⟩

/-! ## `l12Bounds` with finiteness -/

theorem l12_lo {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool}
    (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : (∀ i, a i < b i) →
      Encl fc (F (ctr a b)) ∧ JSlopes J F a b ∧ (pe = true → JLine2 J F a b)) :
    LoB (l12Bounds fc J w pe).1 (∫ q in cbox a b, F q) := by
  intro h
  refine ⟨?_, l12Bounds_lo_gen hab hw hS h⟩
  have h' := h
  unfold l12Bounds at h' ⊢
  dsimp only at h' ⊢
  simp only [Bool.and_eq_true] at h'
  exact ((vol_encl hw).mul (Encl.point (l12Mean fc J w pe).1.1) h'.1.1).1

theorem l12_hi {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool}
    (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : (∀ i, a i < b i) →
      Encl fc (F (ctr a b)) ∧ JSlopes J F a b ∧ (pe = true → JLine2 J F a b)) :
    HiB (l12Bounds fc J w pe).2 (∫ q in cbox a b, F q) := by
  intro h
  refine ⟨?_, l12Bounds_hi_gen hab hw hS h⟩
  have h' := h
  unfold l12Bounds at h' ⊢
  dsimp only at h' ⊢
  simp only [Bool.and_eq_true] at h'
  exact ((vol_encl hw).mul (Encl.point (l12Mean fc J w pe).2.1) h'.1.1).2.1

/-- A certified upper end of `l12Bounds` needs certified gradient rows, so the integrand is
continuous on the box. -/
theorem l12_int {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool}
    (hw : ∀ i, Encl (w.get i) (b i - a i)) (hS : (∀ i, a i < b i) → JSlopes J F a b)
    (h : (l12Bounds fc J w pe).2.2 = true) : IntegrableOn F (cbox a b) := by
  by_cases hlt : ∀ i, a i < b i
  · have hJ := hS hlt
    unfold l12Bounds at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    have hm := h.1.2
    have h0 : (fc.ok && (l12Rad J w).2) = true := by
      by_contra hn
      simp only [Bool.not_eq_true] at hn
      simp [l12Mean, hn] at hm
    simp only [Bool.and_eq_true] at h0
    have hc : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.2 (hab i)
    obtain ⟨gok, -, -⟩ := l12Rad_spec hc hw (fun i => hJ.row hab i) h0.2
    exact integrableOn_of_slopes (hJ.slopes gok)
  · push Not at hlt
    obtain ⟨i, hi⟩ := hlt
    have e : a i = b i := le_antisymm (hab i) hi
    rw [IntegrableOn, Measure.restrict_eq_zero.2 (volume_cbox_zero e)]
    exact integrable_zero_measure

/-! ## `D^±` of a region -/

theorem colI_R_eq {κ c t : ℝ} {R : Box α} (hR : GeomBox R) :
    (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 = ∫ q in cbox (boxLo R) (boxHi R), rhoF q :=
  integral_rho_eq ⟨hR.s0, hR.sr, hR.p0, hR.ppi⟩ (obox_subset_cbox _ _) subset_rfl

theorem rhoB_lo {L : LevelC α} {κ c t : ℝ} {B R : Box α} (hB : GeomBox B) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R)) :
    LoB (rhoBounds L (baseJets L B).rho R).1 (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 := by
  rw [colI_R_eq (hB.sub hR hs)]
  exact l12_lo hR.le (widths_encl hR) fun hlt =>
    have h := rhoBounds_args (L := L) ⟨hB.ok, hR, hs, hlt, hB.pos⟩
    ⟨h.1, (h.2.sem1 hlt).2, fun _ => h.2.line2⟩

theorem rhoB_hi {L : LevelC α} {κ c t : ℝ} {B R : Box α} (hB : GeomBox B) (hR : BoxOK R)
    (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R)) :
    HiB (rhoBounds L (baseJets L B).rho R).2 (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 := by
  rw [colI_R_eq (hB.sub hR hs)]
  exact l12_hi hR.le (widths_encl hR) fun hlt =>
    have h := rhoBounds_args (L := L) ⟨hB.ok, hR, hs, hlt, hB.pos⟩
    ⟨h.1, (h.2.sem1 hlt).2, fun _ => h.2.line2⟩

theorem rhoMaxD_hi {κ c t : ℝ} {R : Box α} (hR : BoxOK R) (h0 : 0 ≤ val R.r3lo) :
    HiB (rhoMaxD R) (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 := by
  intro hf
  refine ⟨?_, rhoMaxD_sound hR h0 (obox_subset_cbox _ _) subset_rfl hf⟩
  unfold rhoMaxD at hf ⊢
  dsimp only at hf ⊢
  by_cases hz : leFin (subUp R.r3hi R.slo) zeroDn = true
  · rw [if_pos hz] at hf ⊢
    exact (isNonneg_sound hf).1
  · rw [if_neg hz] at hf ⊢
    simp only [Bool.and_eq_true] at hf
    exact ((vol_encl (widths_encl hR)).mul (Encl.point _) hf.1.1.1).2.1

/-- The pair `D` of a region (`Dk` of `boundsBox`). -/
theorem dPair_ok (hz : isFin (zeroDn : α) = true) {L : LevelC α} {κ c t : ℝ} {B R : Box α}
    (hB : GeomBox B) (hR : BoxOK R) (hs : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R))
    (r2le0 : Bool) :
    LoB (if r2le0 = true then (((zeroDn : α), true), rhoMaxD R)
        else rhoBounds L (baseJets L B).rho R).1 (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 ∧
      HiB (if r2le0 = true then (((zeroDn : α), true), rhoMaxD R)
        else rhoBounds L (baseJets L B).rho R).2 (colI κ c t (cbox (boxLo R) (boxHi R))).2.2.2 := by
  split_ifs
  · have GR := hB.sub hR hs
    have h0 : 0 ≤ val R.r3lo := GR.s0.trans ((hR.le 1).trans GR.sr)
    exact ⟨fun _ => ⟨hz, (val_zeroDn_le hz).trans (colI_R_nonneg κ c t _)⟩, rhoMaxD_hi hR h0⟩
  · exact ⟨rhoB_lo hB hR hs, rhoB_hi hB hR hs⟩

/-! ## Split points and sub-boxes -/

theorem midIn_spec {lo hi : α} (fl : isFin lo = true) (fh : isFin hi = true)
    (hle : val lo ≤ val hi) :
    isFin (midIn lo hi) = true ∧ val lo ≤ val (midIn lo hi) ∧ val (midIn lo hi) ≤ val hi := by
  unfold midIn
  dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨fl, le_rfl, hle⟩
  · exact ⟨fh, hle, le_rfl⟩
  · simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨hm, a⟩, b⟩ := h3
    exact ⟨hm, le_sound _ _ fl hm a, le_sound _ _ hm fh b⟩
  · exact ⟨fl, le_rfl, hle⟩

theorem boxOK_mk {a b c d e f : α} (fa : isFin a = true) (fb : isFin b = true)
    (fc : isFin c = true) (fd : isFin d = true) (fe : isFin e = true) (ff : isFin f = true)
    (h0 : val a ≤ val b) (h1 : val c ≤ val d) (h2 : val e ≤ val f) :
    BoxOK (⟨a, b, c, d, e, f⟩ : Box α) :=
  ⟨fa, fb, fc, fd, fe, ff, fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2⟩

theorem subBox_mk {B : Box α} {a b c d e f : α} (h0 : val B.r3lo ≤ val a) (h1 : val b ≤ val B.r3hi)
    (h2 : val B.slo ≤ val c) (h3 : val d ≤ val B.shi) (h4 : val B.phlo ≤ val e)
    (h5 : val f ≤ val B.phhi) :
    SubBox (boxLo B) (boxHi B) (boxLo (⟨a, b, c, d, e, f⟩ : Box α)) (boxHi ⟨a, b, c, d, e, f⟩) :=
  fun i => by
    fin_cases i
    · exact ⟨h0, h1⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h4, h5⟩

theorem regions_ok {B : Box α} (hB : BoxOK B) (k : Fin 5) :
    BoxOK (regions B k) ∧
      SubBox (boxLo B) (boxHi B) (boxLo (regions B k)) (boxHi (regions B k)) := by
  obtain ⟨fa, la, ua⟩ := midIn_spec hB.f0 hB.f1 (hB.le 0)
  obtain ⟨fb, lb, ub⟩ := midIn_spec hB.f2 hB.f3 (hB.le 1)
  have h2 := hB.le 2
  fin_cases k
  · exact ⟨hB, fun i => ⟨le_rfl, le_rfl⟩⟩
  · exact ⟨boxOK_mk hB.f0 fa hB.f2 fb hB.f4 hB.f5 la lb h2,
      subBox_mk le_rfl ua le_rfl ub le_rfl le_rfl⟩
  · exact ⟨boxOK_mk fa hB.f1 hB.f2 fb hB.f4 hB.f5 ua lb h2,
      subBox_mk la le_rfl le_rfl ub le_rfl le_rfl⟩
  · exact ⟨boxOK_mk hB.f0 fa fb hB.f3 hB.f4 hB.f5 la ub h2,
      subBox_mk le_rfl ua lb le_rfl le_rfl le_rfl⟩
  · exact ⟨boxOK_mk fa hB.f1 fb hB.f3 hB.f4 hB.f5 ua ub h2,
      subBox_mk la le_rfl lb le_rfl le_rfl le_rfl⟩

omit [DirArithModel α] in
theorem halves_eq (B : Box α) : halves B =
    [⟨B.r3lo, midIn B.r3lo B.r3hi, B.slo, midIn B.slo B.shi, B.phlo, midIn B.phlo B.phhi⟩,
     ⟨B.r3lo, midIn B.r3lo B.r3hi, B.slo, midIn B.slo B.shi, midIn B.phlo B.phhi, B.phhi⟩,
     ⟨B.r3lo, midIn B.r3lo B.r3hi, midIn B.slo B.shi, B.shi, B.phlo, midIn B.phlo B.phhi⟩,
     ⟨B.r3lo, midIn B.r3lo B.r3hi, midIn B.slo B.shi, B.shi, midIn B.phlo B.phhi, B.phhi⟩,
     ⟨midIn B.r3lo B.r3hi, B.r3hi, B.slo, midIn B.slo B.shi, B.phlo, midIn B.phlo B.phhi⟩,
     ⟨midIn B.r3lo B.r3hi, B.r3hi, B.slo, midIn B.slo B.shi, midIn B.phlo B.phhi, B.phhi⟩,
     ⟨midIn B.r3lo B.r3hi, B.r3hi, midIn B.slo B.shi, B.shi, B.phlo, midIn B.phlo B.phhi⟩,
     ⟨midIn B.r3lo B.r3hi, B.r3hi, midIn B.slo B.shi, B.shi, midIn B.phlo B.phhi, B.phhi⟩] := rfl

theorem halves_ok {B : Box α} (hB : BoxOK B) :
    ∀ H ∈ halves B, BoxOK H ∧ SubBox (boxLo B) (boxHi B) (boxLo H) (boxHi H) := by
  obtain ⟨fa, la, ua⟩ := midIn_spec hB.f0 hB.f1 (hB.le 0)
  obtain ⟨fb, lb, ub⟩ := midIn_spec hB.f2 hB.f3 (hB.le 1)
  obtain ⟨fc, lc, uc⟩ := midIn_spec hB.f4 hB.f5 (hB.le 2)
  rw [halves_eq]
  intro H hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨boxOK_mk hB.f0 fa hB.f2 fb hB.f4 fc la lb lc, subBox_mk le_rfl ua le_rfl ub le_rfl uc⟩
  · exact ⟨boxOK_mk hB.f0 fa hB.f2 fb fc hB.f5 la lb uc, subBox_mk le_rfl ua le_rfl ub lc le_rfl⟩
  · exact ⟨boxOK_mk hB.f0 fa fb hB.f3 hB.f4 fc la ub lc, subBox_mk le_rfl ua lb le_rfl le_rfl uc⟩
  · exact ⟨boxOK_mk hB.f0 fa fb hB.f3 fc hB.f5 la ub uc, subBox_mk le_rfl ua lb le_rfl lc le_rfl⟩
  · exact ⟨boxOK_mk fa hB.f1 hB.f2 fb hB.f4 fc ua lb lc, subBox_mk la le_rfl le_rfl ub le_rfl uc⟩
  · exact ⟨boxOK_mk fa hB.f1 hB.f2 fb fc hB.f5 ua lb uc, subBox_mk la le_rfl le_rfl ub lc le_rfl⟩
  · exact ⟨boxOK_mk fa hB.f1 fb hB.f3 hB.f4 fc ua ub lc, subBox_mk la le_rfl lb le_rfl le_rfl uc⟩
  · exact ⟨boxOK_mk fa hB.f1 fb hB.f3 fc hB.f5 ua ub uc, subBox_mk la le_rfl lb le_rfl lc le_rfl⟩

/-! ## Additivity over boxes meeting in a face -/

theorem split_x {f : P3 → ℝ} (hf : Integrable f) {x0 m x1 : ℝ} (h0 : x0 ≤ m) (h1 : m ≤ x1)
    (T : Set (ℝ × ℝ)) (hT : MeasurableSet T) :
    ∫ q in Icc x0 x1 ×ˢ T, f q = (∫ q in Icc x0 m ×ˢ T, f q) + ∫ q in Icc m x1 ×ˢ T, f q := by
  have e : Icc x0 x1 ×ˢ T = Icc x0 m ×ˢ T ∪ Icc m x1 ×ˢ T := by
    rw [← Set.union_prod, Icc_union_Icc_eq_Icc h0 h1]
  rw [e]
  refine setIntegral_union₀ ?_ (measurableSet_Icc.prod hT).nullMeasurableSet hf.integrableOn
    hf.integrableOn
  refine measure_mono_null (t := Icc m m ×ˢ T) ?_ ?_
  · rintro ⟨x, y⟩ ⟨⟨hx1, hy⟩, ⟨hx2, -⟩⟩
    exact ⟨⟨hx2.1, hx1.2⟩, hy⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_self, ENNReal.ofReal_zero,
      zero_mul]

theorem split_y {f : P3 → ℝ} (hf : Integrable f) (S : Set ℝ) (hS : MeasurableSet S) {y0 m y1 : ℝ}
    (h0 : y0 ≤ m) (h1 : m ≤ y1) (U : Set ℝ) (hU : MeasurableSet U) :
    ∫ q in S ×ˢ (Icc y0 y1 ×ˢ U), f q =
      (∫ q in S ×ˢ (Icc y0 m ×ˢ U), f q) + ∫ q in S ×ˢ (Icc m y1 ×ˢ U), f q := by
  have e : S ×ˢ (Icc y0 y1 ×ˢ U) = S ×ˢ (Icc y0 m ×ˢ U) ∪ S ×ˢ (Icc m y1 ×ˢ U) := by
    rw [← Set.prod_union, ← Set.union_prod, Icc_union_Icc_eq_Icc h0 h1]
  rw [e]
  refine setIntegral_union₀ ?_ (hS.prod (measurableSet_Icc.prod hU)).nullMeasurableSet
    hf.integrableOn hf.integrableOn
  refine measure_mono_null (t := S ×ˢ (Icc m m ×ˢ U)) ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨⟨hx, hy1, hz⟩, ⟨-, hy2, -⟩⟩
    exact ⟨hx, ⟨hy2.1, hy1.2⟩, hz⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, sub_self, ENNReal.ofReal_zero, zero_mul, mul_zero]

theorem split_z {f : P3 → ℝ} (hf : Integrable f) (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) {z0 m z1 : ℝ} (h0 : z0 ≤ m) (h1 : m ≤ z1) :
    ∫ q in S ×ˢ (T ×ˢ Icc z0 z1), f q =
      (∫ q in S ×ˢ (T ×ˢ Icc z0 m), f q) + ∫ q in S ×ˢ (T ×ˢ Icc m z1), f q := by
  have e : S ×ˢ (T ×ˢ Icc z0 z1) = S ×ˢ (T ×ˢ Icc z0 m) ∪ S ×ˢ (T ×ˢ Icc m z1) := by
    rw [← Set.prod_union, ← Set.prod_union, Icc_union_Icc_eq_Icc h0 h1]
  rw [e]
  refine setIntegral_union₀ ?_ (hS.prod (hT.prod measurableSet_Icc)).nullMeasurableSet
    hf.integrableOn hf.integrableOn
  refine measure_mono_null (t := S ×ˢ (T ×ˢ Icc m m)) ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz1⟩, ⟨-, -, hz2⟩⟩
    exact ⟨hx, hy, ⟨hz2.1, hz1.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, sub_self, ENNReal.ofReal_zero, mul_zero, mul_zero]

theorem colI_split {κ c t : ℝ} {S T U : Set P3}
    (h : ∀ f : P3 → ℝ, Integrable f → ∫ q in S, f q = (∫ q in T, f q) + ∫ q in U, f q) :
    colI κ c t S = colI κ c t T + colI κ c t U := by
  unfold colI
  simp only [Prod.mk_add_mk]
  refine Prod.ext (h _ (integrable_rho_GmQ κ c t)) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun v => ?_) (h _ integrable_rho)))
  · exact h _ (integrable_rho_DltQ κ c t _ _)
  · exact h _ (integrable_rho_EvQ κ c t _ _)

/-- The closed box of a checker box as a product of intervals. -/
theorem cbox_eq (B : Box α) : cbox (boxLo B) (boxHi B) =
    Icc (val B.r3lo) (val B.r3hi) ×ˢ (Icc (val B.slo) (val B.shi) ×ˢ Icc (val B.phlo) (val B.phhi)) :=
  rfl

/-! ## Sums of rows -/

theorem addRow_ok {a b : MRow α} {I J : ColI} (ha : RowOK a I) (hb : RowOK b J) :
    RowOK (addRow a b) (I + J) := by
  intro h
  unfold addRow at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hao, hbo⟩, fDp⟩, fM⟩, fDm⟩, fW⟩, fV⟩ := h
  have fW' : ∀ i, isFin (addDn (a.W i) (b.W i)) = true := fun i =>
    List.all_eq_true.1 fW i (List.mem_finRange i)
  have fV' : ∀ i, isFin (addUp (a.V i) (b.V i)) = true := fun i =>
    List.all_eq_true.1 fV i (List.mem_finRange i)
  have A := ha hao
  have B := hb hbo
  refine ⟨⟨fM, fW', fV', fDp, fDm⟩, ?_, fun i => ?_, fun v => ?_, ?_, ?_⟩
  · have := addDn_le a.M b.M A.fin.M B.fin.M fM
    exact this.trans (add_le_add A.M B.M)
  · have := addDn_le (a.W i) (b.W i) (A.fin.W i) (B.fin.W i) (fW' i)
    exact this.trans (add_le_add (A.W i) (B.W i))
  · have := le_addUp (a.V v) (b.V v) (A.fin.V v) (B.fin.V v) (fV' v)
    exact (add_le_add (A.V v) (B.V v)).trans this
  · have := le_addUp a.Dp b.Dp A.fin.Dp B.fin.Dp fDp
    exact (add_le_add A.Dp B.Dp).trans this
  · have := addDn_le a.Dm b.Dm A.fin.Dm B.fin.Dm fDm
    exact this.trans (add_le_add A.Dm B.Dm)

theorem zeroRow_ok (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true) :
    RowOK (zeroRow : MRow α) 0 := by
  intro _
  have a := val_zeroDn_le hz
  have b := zero_le_val_zeroUp hzu
  exact ⟨⟨hz, fun _ => hz, fun _ => hzu, hzu, hz⟩, a, fun _ => a, fun _ => b, b, a⟩

theorem foldl_addRow {β : Type} (f : β → MRow α) (g : β → ColI) :
    ∀ (l : List β) (acc : MRow α) (I : ColI), (∀ x ∈ l, RowOK (f x) (g x)) → RowOK acc I →
      RowOK (l.foldl (fun acc x => addRow acc (f x)) acc) (l.foldl (fun I x => I + g x) I)
  | [], _, _, _, h => h
  | x :: l, acc, I, hl, h =>
    foldl_addRow f g l _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (addRow_ok h (hl x (by simp)))

theorem ite_mem' {β : Type} {P : β → Prop} (c : Prop) [Decidable c] {x y : β} (hx : P x)
    (hy : P y) : P (if c then x else y) := by
  split_ifs
  · exact hx
  · exact hy

/-- **The better of two valid rows** of the same region. -/
theorem bestRow_ok (hz : isFin (zeroDn : α) = true) {a b : MRow α} {I : ColI} (hG : 0 ≤ I.1)
    (hD : ∀ i, 0 ≤ I.2.1 i) (hE : ∀ v, I.2.2.1 v ≤ I.2.2.2) (ha : RowOK a I) (hb : RowOK b I)
    (hbo : b.ok = true) : RowOK (bestRow a b) I := by
  intro h
  have A := ha h
  have Bb := hb hbo
  have z := val_zeroDn_le hz
  have hDp : isFin (if (b.ok && le b.Dp a.Dp) = true then b.Dp else a.Dp) = true ∧
      I.2.2.2 ≤ val (if (b.ok && le b.Dp a.Dp) = true then b.Dp else a.Dp) :=
    ite_mem' (P := fun x : α => isFin x = true ∧ I.2.2.2 ≤ val x) _ ⟨Bb.fin.Dp, Bb.Dp⟩
      ⟨A.fin.Dp, A.Dp⟩
  have lo : ∀ (x y : α) (u : ℝ), isFin x = true ∧ val x ≤ u → isFin y = true ∧ val y ≤ u →
      isFin (if le y x = true then x else y) = true ∧ val (if le y x = true then x else y) ≤ u :=
    fun x y u hx hy => ite_mem' (P := fun x : α => isFin x = true ∧ val x ≤ u) _ hx hy
  have hi : ∀ (x y : α) (u : ℝ), isFin x = true ∧ u ≤ val x → isFin y = true ∧ u ≤ val y →
      isFin (if le x y = true then x else y) = true ∧ u ≤ val (if le x y = true then x else y) :=
    fun x y u hx hy => ite_mem' (P := fun x : α => isFin x = true ∧ u ≤ val x) _ hx hy
  have cl : ∀ (x : α) (u : ℝ), 0 ≤ u → isFin x = true ∧ val x ≤ u →
      isFin (if isPos x = true then x else zeroDn) = true ∧
        val (if isPos x = true then x else zeroDn) ≤ u :=
    fun x u hu hx => ite_mem' (P := fun x : α => isFin x = true ∧ val x ≤ u) _ hx ⟨hz, z.trans hu⟩
  have hM := cl _ _ hG (lo a.M b.M _ ⟨A.fin.M, A.M⟩ ⟨Bb.fin.M, Bb.M⟩)
  have hW := fun i => cl _ _ (hD i) (lo (a.W i) (b.W i) _ ⟨A.fin.W i, A.W i⟩ ⟨Bb.fin.W i, Bb.W i⟩)
  have hV := fun v => hi (a.V v) (b.V v) _ ⟨A.fin.V v, A.V v⟩ ⟨Bb.fin.V v, Bb.V v⟩
  have hV' := fun v => ite_mem' (P := fun x : α => isFin x = true ∧ I.2.2.1 v ≤ val x)
    (c := (le (if le (a.V v) (b.V v) = true then a.V v else b.V v)
      (if (b.ok && le b.Dp a.Dp) = true then b.Dp else a.Dp) &&
      !le (if (b.ok && le b.Dp a.Dp) = true then b.Dp else a.Dp)
        (if le (a.V v) (b.V v) = true then a.V v else b.V v)) = true)
    (hV v) ⟨hDp.1, (hE v).trans hDp.2⟩
  have hDm := lo a.Dm b.Dm _ ⟨A.fin.Dm, A.Dm⟩ ⟨Bb.fin.Dm, Bb.Dm⟩
  exact ⟨⟨hM.1, fun i => (hW i).1, fun v => (hV' v).1, hDp.1, hDm.1⟩, hM.2, fun i => (hW i).2,
    fun v => (hV' v).2, hDp.2, hDm.2⟩

end MainCell

end

end Gap2

end TSPConstantL2
