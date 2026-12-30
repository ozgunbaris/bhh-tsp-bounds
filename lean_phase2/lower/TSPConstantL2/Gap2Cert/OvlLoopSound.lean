/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlPieceSound

/-!
# Soundness of the overlap checker: the loops of `corrBox`

* `cLook_spec`, `cMin_cache`, `cMin_lo`: the `c_state` cache returns `c_state` itself, and the
  minimum over a list of states containing the true state is a lower bound of the true value;
* `AccOK`: an accumulated value is a lower bound of the integral of the density over a measurable
  part of a set inside the far region; `AccOK.add` for disjoint sets;
* `pieceVal_acc`, `thStep_acc`, `uStep_acc`: the invariants of the three loops;
* **`corrBox_lo`**: the value of `corrBox` is a lower bound of `∫_{|x| > r₃} corrDens`;
* **`corrBox_farCorr`**: a value of `corrBox` with its flag set gives `FarCorr` at every
  configuration of the box.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR D1 memOf Pw patReg polarPiece argPt bitZ Pat)
open BHHBounds (Pt euclidDist)
open Classical

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## The cache and the minimum over the states -/

/-- Every entry `(s, c)` of the cache holds `c = f s`. -/
def CacheOK (f : Int × Int × Int → α × Bool) (cache : CCache α) : Prop :=
  ∀ k s c, cache.getD k none = some (s, c) → c = f s

theorem cacheOK_init (f : Int × Int × Int → α × Bool) :
    CacheOK f (Array.replicate 64 none : CCache α) := by
  intro k s c h
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
  split_ifs at h <;> simp at h

theorem cLook_spec {f : Int × Int × Int → α × Bool} {cache : CCache α} (h : CacheOK f cache)
    (s : Int × Int × Int) : (cLook f cache s).1 = f s ∧ CacheOK f (cLook f cache s).2 := by
  unfold cLook
  dsimp only
  split
  · next s' c hc =>
    split_ifs with he
    · subst he; exact ⟨h _ _ _ hc, h⟩
    · exact ⟨rfl, h⟩
  · refine ⟨rfl, fun k s'' c' hk => ?_⟩
    simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hk
    split_ifs at hk with h1 h2
    · simp only [Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk; rfl
    · simp at hk
    · exact h k s'' c' (by simpa [Array.getD_eq_getD_getElem?] using hk)

theorem cMinStep_cache {f : Int × Int × Int → α × Bool} {acc : Option (α × Bool) × CCache α}
    (h : CacheOK f acc.2) (s : Int × Int × Int) : CacheOK f (cMinStep f acc s).2 :=
  (cLook_spec h s).2

theorem cMin_cache {f : Int × Int × Int → α × Bool} {sts : Array (Int × Int × Int)}
    {cache : CCache α} (h : CacheOK f cache) : CacheOK f (cMin f sts cache).2 := by
  unfold cMin
  rw [← Array.foldl_toList]
  suffices ∀ (l : List (Int × Int × Int)) (acc : Option (α × Bool) × CCache α),
      CacheOK f acc.2 → CacheOK f (l.foldl (cMinStep f) acc).2 from this _ _ h
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun acc h => ih _ (cMinStep_cache h a)

theorem lo_minL_left {a b : α × Bool} {X : ℝ} (ha : Lo a X) (hb : ∃ Y, Lo b Y) (hX : 0 ≤ X) :
    Lo (minL a b) X := by
  obtain ⟨Y, hb⟩ := hb
  unfold minL
  split_ifs with h1 h2 h3
  · exact ha
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, -⟩ := hb h1.2
    exact fun _ => ⟨fb, (DirArithModel.le_sound _ _ fb fa h3).trans va⟩
  · exact lo_zLo hX
  · exact lo_zLo hX

theorem lo_minL_right {a b : α × Bool} {X : ℝ} (ha : ∃ Y, Lo a Y) (hb : Lo b X) (hX : 0 ≤ X) :
    Lo (minL a b) X := by
  obtain ⟨Y, ha⟩ := ha
  unfold minL
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, -⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    exact fun _ => ⟨fa, (DirArithModel.le_sound _ _ fa fb h2).trans vb⟩
  · exact hb
  · exact lo_zLo hX
  · exact lo_zLo hX

theorem wf_minL {a b : α × Bool} (ha : ∃ Y, Lo a Y) (hb : ∃ Y, Lo b Y) : ∃ Y, Lo (minL a b) Y := by
  unfold minL
  split_ifs
  · exact ha
  · exact hb
  · exact ⟨0, lo_zLo le_rfl⟩
  · exact ⟨0, lo_zLo le_rfl⟩

/-- **The minimum over the states**: if every state has a valid value and the true state `s₀`
(with value a lower bound of `X₀ ≥ 0`) is in the list, the minimum is a lower bound of `X₀`. -/
theorem cMin_lo {f : Int × Int × Int → α × Bool} (hwf : ∀ s, ∃ Y, Lo (f s) Y) {X0 : ℝ}
    (hX0 : 0 ≤ X0) {s0 : Int × Int × Int} (h0 : Lo (f s0) X0) {sts : Array (Int × Int × Int)}
    (hs0 : s0 ∈ sts) {cache : CCache α} (hc : CacheOK f cache) :
    ∃ m, (cMin f sts cache).1 = some m ∧ Lo m X0 := by
  unfold cMin
  rw [← Array.foldl_toList]
  rw [Array.mem_def] at hs0
  let J : Option (α × Bool) × CCache α → Prop := fun acc =>
    CacheOK f acc.2 ∧ ∀ m, acc.1 = some m → ∃ Y, Lo m Y
  let K : Option (α × Bool) × CCache α → Prop := fun acc =>
    J acc ∧ ∃ m, acc.1 = some m ∧ Lo m X0
  have stepJ : ∀ acc s, J acc → J (cMinStep f acc s) := by
    intro acc s ⟨hc, hm⟩
    obtain ⟨e1, e2⟩ := cLook_spec hc s
    refine ⟨e2, fun m hm' => ?_⟩
    unfold cMinStep at hm'
    dsimp only at hm'
    rw [e1] at hm'
    rcases hacc : acc.1 with _ | m0
    · simp only [hacc, Option.some.injEq] at hm'; subst hm'; exact hwf s
    · simp only [hacc, Option.some.injEq] at hm'; subst hm'; exact wf_minL (hm m0 hacc) (hwf s)
  have stepK : ∀ acc s, K acc → K (cMinStep f acc s) := by
    intro acc s ⟨hJ, m0, hm0, hl⟩
    refine ⟨stepJ acc s hJ, minL m0 (f s), ?_, lo_minL_left hl (hwf s) hX0⟩
    unfold cMinStep
    dsimp only
    rw [(cLook_spec hJ.1 s).1, hm0]
  have stepK0 : ∀ acc, J acc → K (cMinStep f acc s0) := by
    intro acc hJ
    refine ⟨stepJ acc s0 hJ, ?_⟩
    unfold cMinStep
    dsimp only
    rw [(cLook_spec hJ.1 s0).1]
    rcases hacc : acc.1 with _ | m0
    · exact ⟨f s0, rfl, h0⟩
    · exact ⟨minL m0 (f s0), rfl, lo_minL_right (hJ.2 m0 hacc) h0 hX0⟩
  have foldJ : ∀ (l : List (Int × Int × Int)) acc, J acc → J (l.foldl (cMinStep f) acc) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun acc h => ih _ (stepJ acc a h)
  have foldK : ∀ (l : List (Int × Int × Int)) acc, K acc → K (l.foldl (cMinStep f) acc) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun acc h => ih _ (stepK acc a h)
  have main : ∀ (l : List (Int × Int × Int)) acc, s0 ∈ l → J acc →
      K (l.foldl (cMinStep f) acc) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro acc hm hJ
      rcases List.mem_cons.1 hm with he | hl
      · subst he; exact foldK l _ (stepK0 acc hJ)
      · exact ih _ hl (stepJ acc a hJ)
  exact (main _ _ hs0 ⟨hc, fun m h => by simp at h⟩).2

/-! ## Chains of increasing ends -/

theorem chain_le {a : ℕ → α} {n : ℕ} (h : ∀ k < n, ltC (a k) (a (k + 1)) = true) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : vl (a i) ≤ vl (a j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (ltC_spec (h j (by omega))).2.2.le

theorem chain_fin {a : ℕ → α} {n : ℕ} (h : ∀ k < n, ltC (a k) (a (k + 1)) = true) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) : fin (a k) = true := by
  rcases Nat.lt_or_ge k n with hk' | hk'
  · exact (ltC_spec (h k hk')).1
  · have e : k = (n - 1) + 1 := by omega
    rw [e]; exact (ltC_spec (h (n - 1) (by omega))).2.1

/-! ## Accumulated lower bounds of integrals -/

/-- The integrand is integrable and nonnegative on the far region. -/
structure GoodF (f : Pt → ℝ) (p3 : Pt) : Prop where
  int : IntegrableOn f (farSet p3)
  nn : ∀ x ∈ farSet p3, 0 ≤ f x

/-- `acc` is a lower bound of the integral of `f` over a measurable part of `S` inside the far
region. -/
def AccOK (f : Pt → ℝ) (p3 : Pt) (acc : α × Bool) (S : Set Pt) : Prop :=
  ∃ T, T ⊆ S ∧ MeasurableSet T ∧ T ⊆ farSet p3 ∧ Lo acc (∫ x in T, f x)

variable {f : Pt → ℝ} {p3 : Pt}

theorem accOK_zero (S : Set Pt) : AccOK f p3 (zLo : α × Bool) S :=
  ⟨∅, empty_subset _, MeasurableSet.empty, empty_subset _, by
    rw [Measure.restrict_empty, integral_zero_measure]; exact lo_zLo le_rfl⟩

theorem AccOK.mono {a : α × Bool} {S S' : Set Pt} (h : AccOK f p3 a S) (hS : S ⊆ S') :
    AccOK f p3 a S' := by
  obtain ⟨T, hT, h1, h2, h3⟩ := h
  exact ⟨T, hT.trans hS, h1, h2, h3⟩

theorem GoodF.int_nonneg (G : GoodF f p3) {T : Set Pt} (hT : MeasurableSet T)
    (hTF : T ⊆ farSet p3) : 0 ≤ ∫ x in T, f x :=
  setIntegral_nonneg hT fun x hx => G.nn x (hTF hx)

theorem AccOK.add (G : GoodF f p3) {a b : α × Bool} {S R : Set Pt} (ha : AccOK f p3 a S)
    (hb : AccOK f p3 b R) (hd : Disjoint S R) : AccOK f p3 (addL a b) (S ∪ R) := by
  obtain ⟨T, hTS, mT, hTF, hT⟩ := ha
  obtain ⟨Q, hQR, mQ, hQF, hQ⟩ := hb
  refine ⟨T ∪ Q, union_subset_union hTS hQR, mT.union mQ, union_subset hTF hQF, ?_⟩
  rw [setIntegral_union (hd.mono hTS hQR) mQ (G.int.mono_set hTF) (G.int.mono_set hQF)]
  exact lo_addL hT hQ (G.int_nonneg mT hTF) (G.int_nonneg mQ hQF)

theorem AccOK.lo_far (G : GoodF f p3) {a : α × Bool} {S : Set Pt} (h : AccOK f p3 a S) :
    Lo a (∫ x in farSet p3, f x) := by
  obtain ⟨T, -, -, hTF, hT⟩ := h
  refine hT.mono (setIntegral_mono_set G.int ?_ (Filter.Eventually.of_forall (fun x hx => hTF hx)))
  exact ae_restrict_of_forall_mem (measurableSet_farSet p3) fun x hx => G.nn x hx

/-- One kept sub-piece: `min c · area` with `c ≤ f` on the piece. -/
theorem accOK_piece (G : GoodF f p3) {c d : α × Bool} (hc : posB c = true) {Q : Set Pt}
    (mQ : MeasurableSet Q) (hQF : Q ⊆ farSet p3) (hQf : volume Q ≠ ∞)
    (hlo : ∀ x ∈ Q, Lo c (f x)) {D : ℝ} (hd : Lo d D) (hD0 : 0 ≤ D) (hDQ : D ≤ volume.real Q) :
    AccOK f p3 (mulL c d) Q := by
  unfold posB at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨fc, pc⟩ := pos_spec hc.2
  refine ⟨Q, subset_rfl, mQ, hQF, ?_⟩
  have hcc : Lo c (vl c.1) := fun _ => ⟨fc, le_rfl⟩
  refine (lo_mulL hcc hd pc.le hD0).mono ?_
  calc vl c.1 * D ≤ vl c.1 * volume.real Q := mul_le_mul_of_nonneg_left hDQ pc.le
    _ ≤ ∫ x in Q, f x := setIntegral_ge_of_const_le_real mQ hQf
        (fun x hx => ((hlo x hx) hc.1).2) (G.int.mono_set hQF)

/-! ## Polar pieces -/

theorem polar_mono {ρ0 ρ1 θa θb θa' θb' : ℝ} (ha : θa' ≤ θa) (hb : θb ≤ θb') :
    polarPiece ρ0 ρ1 θa θb ⊆ polarPiece ρ0 ρ1 θa' θb' :=
  fun _ hx => ⟨hx.1, hx.2.1, lt_of_le_of_lt ha hx.2.2.1, hx.2.2.2.trans hb⟩

theorem polar_disj {ρ0 ρ1 θa θm θb : ℝ} :
    Disjoint (polarPiece ρ0 ρ1 θa θm) (polarPiece ρ0 ρ1 θm θb) :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd h1.2.2.2 (not_le.2 h2.2.2.1)

theorem polar_union {ρ0 ρ1 θa θm θb : ℝ} (h1 : θa ≤ θm) (h2 : θm ≤ θb) :
    polarPiece ρ0 ρ1 θa θm ∪ polarPiece ρ0 ρ1 θm θb ⊆ polarPiece ρ0 ρ1 θa θb :=
  union_subset (polar_mono le_rfl h2) (polar_mono h1 le_rfl)

/-! ## The loops -/

theorem foldl_range_inv {β : Type*} (g : β → ℕ → β) (I : ℕ → β → Prop) {n : ℕ} {b0 : β}
    (h0 : I 0 b0) (hs : ∀ k < n, ∀ b, I k b → I (k + 1) (g b k)) :
    I n ((List.range n).foldl g b0) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hs n (by omega) _ (ih fun k hk => hs k (by omega))

theorem lo_areaU (h12 : isNonneg (ofDyadicDn 1 1 : α) = true) {X : Ctx α}
    (fr3 : fin X.r3lo = true) (hr3 : 0 ≤ vl X.r3lo) {ua ub A0 Ahi : α} {Mok : Bool}
    (fua : fin ua = true) (fub : fin ub = true) (hua : 0 ≤ vl ua) (hub : vl ua ≤ vl ub) :
    Lo (mkU X ua ub A0 Ahi Mok).areaU ((vl ub - vl ua) * (vl X.r3lo + (vl ua + vl ub) / 2)) := by
  have n1 : 0 ≤ vl ub - vl ua := sub_nonneg.2 hub
  have n2 : 0 ≤ vl X.r3lo + (vl ua + vl ub) / 2 := by linarith
  have h1 : Lo (lo0 (chk (subDn ub ua))) (vl ub - vl ua) :=
    lo_lo0 (lo_chk_of fun h => val_subDn_le fub fua h) n1
  have h2 : Lo (if isFin (addDn ua ub) && isFin (mulDn (ofDyadicDn 1 1) (addDn ua ub)) then
      lo0 (chk (addDn X.r3lo (mulDn (ofDyadicDn 1 1) (addDn ua ub)))) else zLo)
      (vl X.r3lo + (vl ua + vl ub) / 2) := by
    split_ifs with he
    · simp only [Bool.and_eq_true] at he
      obtain ⟨fh, h0⟩ := DirArithModel.isNonneg_sound h12
      have hh : vl (ofDyadicDn 1 1 : α) ≤ 1 / 2 := by
        have := DirArithModel.ofDyadicDn_le (α := α) 1 1 fh; norm_num at this; linarith
      have ve := DirArithModel.addDn_le ua ub fua fub he.1
      have vm := DirArithModel.mulDn_le _ _ fh he.1 he.2
      refine lo_lo0 (lo_chk_of fun h => ?_) n2
      have va := DirArithModel.addDn_le _ _ fr3 he.2 h
      have : vl (ofDyadicDn 1 1 : α) * vl (addDn ua ub) ≤ (vl ua + vl ub) / 2 := by
        calc _ ≤ vl (ofDyadicDn 1 1 : α) * (vl ua + vl ub) := mul_le_mul_of_nonneg_left ve h0
          _ ≤ 1 / 2 * (vl ua + vl ub) := mul_le_mul_of_nonneg_right hh (by linarith)
          _ = _ := by ring
      linarith
    · exact lo_zLo n2
  dsimp only [mkU]
  exact lo_lo0 (lo_mulL h1 h2 n1 n2) (mul_nonneg n1 n2)

variable {Lv : OvlLevel α} {κ c t : ℝ} {r3lo r3hi slo shi phlo phhi : α} {ugrid : Array α}
  {nth nsub : Nat} {ang : Array α} {CS : Array (Ival α × Ival α)} {MA : MainBox α} {r3 s φ : ℝ}

/-- **The loop over the sub-pieces** of an angle piece `[θ_a, θ_b]`. -/
theorem pieceVal_acc
    (F : Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ)
    (G : GoodF (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3)) {X : Ctx α}
    (hXd : X = mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
    {ua ub : α} (fua : fin ua = true) (fub : fin ub = true) (hua : 0 ≤ vl ua)
    (hub : vl ua ≤ vl ub) (hAhi : (aHi Lv.L ub r3hi).2 = true) {tha thb : α}
    (hth0 : -Real.pi ≤ vl tha) (hth1 : vl thb ≤ Real.pi) {aAt : ℕ → α} (ha0 : aAt 0 = tha)
    (han : aAt nsub = thb) (hinc : ∀ k < nsub, ltC (aAt k) (aAt (k + 1)) = true)
    {subs : List (Option (Array (Int × Int × Int)))}
    (hsubs : ∀ sp < nsub,
      subs.getD sp none = (subOf X (uOf X ua ub) (aAt sp) (aAt (sp + 1))).1) :
    AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3)
      (pieceVal X (uOf X ua ub) subs aAt tha thb).1
      (polarPiece (r3 + vl ua) (r3 + vl ub) (vl tha) (vl thb)) := by
  subst hXd
  have H := F.H
  have hn := F.hnsub
  obtain ⟨fr3lo, pr3lo⟩ := pos_spec F.hr3lo
  have hr3 : 0 < r3 := lt_of_lt_of_le pr3lo H.r_lo
  have hp3n : nrm (pt3 r3) = r3 := nrm_pt3' hr3.le
  have ftha : fin tha = true := ha0 ▸ chain_fin hinc hn (Nat.zero_le _)
  have fthb : fin thb = true := han ▸ chain_fin hinc hn le_rfl
  unfold pieceVal
  split
  · exact accOK_zero _
  · next P hP =>
    have key := foldl_range_inv
      (subStep (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
        (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) P aAt subs)
      (fun sp (st : (α × Bool) × CCache α) =>
        CacheOK (cOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
          (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) P) st.2 ∧
        AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) st.1
          (polarPiece (r3 + vl ua) (r3 + vl ub) (vl tha) (vl (aAt sp))))
      (n := nsub) (b0 := ((zLo : α × Bool), (Array.replicate 64 none : CCache α)))
      ⟨cacheOK_init _, accOK_zero _⟩ ?_
    · rw [han] at key
      exact key.2
    intro k hk st ⟨hc, ha⟩
    have fa0 := chain_fin hinc hn hk.le
    have fa1 := chain_fin hinc hn hk
    have hle : vl (aAt k) ≤ vl (aAt (k + 1)) := (ltC_spec (hinc k hk)).2.2.le
    have hstart : vl tha ≤ vl (aAt k) := ha0 ▸ chain_le hinc (Nat.zero_le k) hk.le
    have hend : vl (aAt (k + 1)) ≤ vl thb := han ▸ chain_le hinc hk le_rfl
    have hQF : polarPiece (r3 + vl ua) (r3 + vl ub) (vl (aAt k)) (vl (aAt (k + 1))) ⊆
        farSet (pt3 r3) := fun x hx => by
      have hx1 : r3 + vl ua < nrm x := hx.1
      show nrm (pt3 r3) < nrm x
      rw [hp3n]; linarith
    unfold subStep
    rw [hsubs k hk]
    split
    · exact ⟨hc, ha.mono (polar_mono le_rfl hle)⟩
    · next sts hS =>
      have hc' := cMin_cache (sts := sts) hc
      have hQ : ∀ x ∈ polarPiece (r3 + vl ua) (r3 + vl ub) (vl (aAt k)) (vl (aAt (k + 1))),
          ∀ m, (cMin (cOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
            (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) P) sts
              st.2).1 = some m → Lo m (corrDens κ c t (pt2 r3 s φ) (pt3 r3) x) := by
        intro x hx m hm
        obtain ⟨hmem, hR2, hR3⟩ := sub_sound F fua fub hua hS hx
        obtain ⟨hwf, htrue⟩ := piece_sound F fua fub hua hAhi ftha fthb hP
          (polar_mono hstart hend hx) hR2 hR3
        obtain ⟨m', hm', hlo⟩ := cMin_lo hwf (G.nn x (hQF hx)) htrue hmem hc
        rw [hm, Option.some.injEq] at hm'
        rw [hm']; exact hlo
      dsimp only
      split
      · next cm hcm =>
        split_ifs with hpos
        · refine ⟨hc', ?_⟩
          have hθ0 : -Real.pi ≤ vl (aAt k) := hth0.trans hstart
          have hθ1 : vl (aAt (k + 1)) ≤ Real.pi := hend.trans hth1
          have hA := Overlap.polarPiece_area_ge' (pt3 r3) (r3lo := vl r3lo) (uq := vl ua)
            (uq1 := vl ub) (by rw [hp3n]; exact H.r_lo) (by linarith) hub hθ0 hle hθ1
          rw [hp3n, mul_assoc] at hA
          have n2 : 0 ≤ vl r3lo + (vl ua + vl ub) / 2 := by linarith
          have hd := lo_mulL (lo_lo0 (lo_chk_of fun h => val_subDn_le fa1 fa0 h)
            (sub_nonneg.2 hle))
            (lo_areaU (X := mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
              (A0 := if (aLo Lv.L ua r3lo).2 = true then (aLo Lv.L ua r3lo).1 else zeroDn)
              (Ahi := if (aHi Lv.L ub r3hi).2 = true then (aHi Lv.L ub r3hi).1
                else ofDyadicUp 1 0) (Mok := (aHi Lv.L ub r3hi).2)
              F.h12 fr3lo pr3lo.le fua fub hua hub)
            (sub_nonneg.2 hle) (mul_nonneg (sub_nonneg.2 hub) n2)
          have hacc := AccOK.add G ha (accOK_piece G hpos
            (Overlap.measurableSet_polarPiece _ _ _ _) hQF
            (Overlap.volume_polarPiece_ne_top _ _ _ _) (fun x hx => hQ x hx cm hcm) hd
            (mul_nonneg (sub_nonneg.2 hle) (mul_nonneg (sub_nonneg.2 hub) n2)) hA)
            polar_disj
          exact hacc.mono (polar_union hstart hle)
        · exact ⟨hc', ha.mono (polar_mono le_rfl hle)⟩
      · exact ⟨hc', ha.mono (polar_mono le_rfl hle)⟩

/-- **The loop over the angle pieces** of one `u` step. -/
theorem thStep_acc
    (F : Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ)
    (G : GoodF (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3)) {X : Ctx α}
    (hXd : X = mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
    {ua ub : α} (fua : fin ua = true) (fub : fin ub = true) (hua : 0 ≤ vl ua)
    (hub : vl ua ≤ vl ub) {jt : ℕ} (hjt : jt < nth) {st : (α × Bool) × ℕ × ℕ × ℕ}
    (hst : AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) st.1
      ({x | nrm x ≤ r3 + vl ua} ∪
        polarPiece (r3 + vl ua) (r3 + vl ub) (vl (X.thAt 0)) (vl (X.thAt jt)))) :
    AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) (thStep X (uOf X ua ub) st jt).1
      ({x | nrm x ≤ r3 + vl ua} ∪
        polarPiece (r3 + vl ua) (r3 + vl ub) (vl (X.thAt 0)) (vl (X.thAt (jt + 1)))) := by
  obtain ⟨-, -, -, -, fpiL, piLle, -, -⟩ := constOK_spec F.hC
  have eS : X.nsub = nsub := by rw [hXd]; rfl
  have eT : X.nth = nth := by rw [hXd]; rfl
  have eL : X.L = Lv.L := by rw [hXd]; rfl
  have eR : X.r3hi = r3hi := by rw [hXd]; rfl
  have hch : ∀ j < nth, ltC (X.thAt j) (X.thAt (j + 1)) = true := by
    have hX := F.hX
    rw [← hXd] at hX
    simp only [ctxOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hX
    intro j hj; exact hX.2 j (eT ▸ hj)
  have e0 : X.thAt 0 = neg piL := by unfold Ctx.thAt; simp
  have eN : X.thAt nth = piL := by unfold Ctx.thAt; simp [eT, F.hnth.ne']
  have v0 : -Real.pi ≤ vl (X.thAt 0) := by
    rw [e0, (DirArithModel.val_neg _ fpiL).2]; linarith
  have vN : vl (X.thAt nth) ≤ Real.pi := by rw [eN]; exact piLle
  have h0j : vl (X.thAt 0) ≤ vl (X.thAt jt) := chain_le hch (Nat.zero_le _) hjt.le
  have hjj : vl (X.thAt jt) ≤ vl (X.thAt (jt + 1)) := (ltC_spec (hch jt hjt)).2.2.le
  have hjN : vl (X.thAt (jt + 1)) ≤ vl (X.thAt nth) := chain_le hch hjt le_rfl
  have hmono : AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) st.1
      ({x | nrm x ≤ r3 + vl ua} ∪
        polarPiece (r3 + vl ua) (r3 + vl ub) (vl (X.thAt 0)) (vl (X.thAt (jt + 1)))) :=
    hst.mono (union_subset_union_right _ (polar_mono le_rfl hjj))
  unfold thStep
  dsimp only
  generalize haA : aAtOf X.nsub (X.thAt jt) (X.thAt (jt + 1))
    (divDn (subDn (X.thAt (jt + 1)) (X.thAt jt)) (ofDyadicUp X.nsub 0)) = aAt
  have ha0 : aAt 0 = X.thAt jt := by rw [← haA]; unfold aAtOf; simp
  have han : aAt nsub = X.thAt (jt + 1) := by
    rw [← haA]; unfold aAtOf; simp [eS, F.hnsub.ne']
  split
  · exact hmono
  · next hskip =>
    have hMok : (uOf X ua ub).Mok = true := by
      cases h : (uOf X ua ub).Mok
      · exact absurd (by simp [h]) hskip
      · rfl
    have hinc : ∀ k < nsub, ltC (aAt k) (aAt (k + 1)) = true := by
      cases h : (List.range X.nsub).all fun k => ltC (aAt k) (aAt (k + 1))
      · exact absurd (by simp [h]) hskip
      · simp only [List.all_eq_true, List.mem_range] at h
        intro k hk; exact h k (eS ▸ hk)
    have hAhi : (aHi Lv.L ub r3hi).2 = true := by
      have : (uOf X ua ub).Mok = (aHi X.L ub X.r3hi).2 := rfl
      rw [this, eL, eR] at hMok; exact hMok
    have hP := pieceVal_acc F G hXd fua fub hua hub hAhi (v0.trans h0j) (hjN.trans vN) ha0 han
      hinc (subs := List.map (·.1) (List.map (fun sp => subOf X (uOf X ua ub) (aAt sp)
        (aAt (sp + 1))) (List.range X.nsub))) (fun sp hsp => by
          simp [List.getD_eq_getElem?_getD, eS, hsp])
    have hd : Disjoint ({x | nrm x ≤ r3 + vl ua} ∪
        polarPiece (r3 + vl ua) (r3 + vl ub) (vl (X.thAt 0)) (vl (X.thAt jt)))
        (polarPiece (r3 + vl ua) (r3 + vl ub) (vl (X.thAt jt)) (vl (X.thAt (jt + 1)))) :=
      Set.disjoint_union_left.2 ⟨Set.disjoint_left.2 fun x h1 h2 => (not_le.2 h2.1) h1,
        polar_disj⟩
    dsimp only
    split
    · refine (AccOK.add G hst hP hd).mono (union_subset ?_ ?_)
      · exact union_subset_union_right _ (polar_mono le_rfl hjj)
      · exact fun x hx => Or.inr (polar_mono h0j le_rfl hx)
    · exact hmono

/-- **The loop over the `u` steps**. -/
theorem uStep_acc
    (F : Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ)
    (G : GoodF (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3)) {X : Ctx α}
    (hXd : X = mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) {q : ℕ}
    (hq : q < ugrid.size - 1) {st : (α × Bool) × ℕ × ℕ × ℕ × ℕ × Bool}
    (hst : AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) st.1
      {x | nrm x ≤ r3 + vl (ugrid.getD q zeroDn)}) :
    AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) (uStep X ugrid st q).1
      {x | nrm x ≤ r3 + vl (ugrid.getD (q + 1) zeroDn)} := by
  obtain ⟨fua, fub, hlt⟩ := ltC_spec (F.ginc q hq)
  have hua : 0 ≤ vl (ugrid.getD q zeroDn) :=
    (DirArithModel.isNonneg_sound F.g0).2.trans
      (chain_le (a := fun k => ugrid.getD k zeroDn) F.ginc (Nat.zero_le q) hq.le)
  have hmono : AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) st.1
      {x | nrm x ≤ r3 + vl (ugrid.getD (q + 1) zeroDn)} :=
    hst.mono fun x hx => by
      have hx' : nrm x ≤ r3 + vl (ugrid.getD q zeroDn) := hx
      show nrm x ≤ _; linarith
  have eT : X.nth = nth := by rw [hXd]; rfl
  have key := foldl_range_inv
    (thStep X (uOf X (ugrid.getD q zeroDn) (ugrid.getD (q + 1) zeroDn)))
    (fun j (b : (α × Bool) × ℕ × ℕ × ℕ) =>
      AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) b.1
        ({x | nrm x ≤ r3 + vl (ugrid.getD q zeroDn)} ∪
          polarPiece (r3 + vl (ugrid.getD q zeroDn)) (r3 + vl (ugrid.getD (q + 1) zeroDn))
            (vl (X.thAt 0)) (vl (X.thAt j))))
    (n := X.nth) (b0 := (st.1, st.2.1, st.2.2.1, st.2.2.2.1)) (hst.mono subset_union_left)
    (fun j hj b hb => thStep_acc F G hXd fua fub hua hlt.le (eT ▸ hj) hb)
  have key' := key.mono (S' := {x | nrm x ≤ r3 + vl (ugrid.getD (q + 1) zeroDn)})
    (union_subset (fun x hx => by
      have hx' : nrm x ≤ r3 + vl (ugrid.getD q zeroDn) := hx
      show nrm x ≤ _; linarith) (fun x hx => hx.2.1))
  unfold uStep
  dsimp only
  generalize hU : mkU X (ugrid.getD q zeroDn) (ugrid.getD (q + 1) zeroDn)
    (if (aLo X.L (ugrid.getD q zeroDn) X.r3lo).2 = true then
      (aLo X.L (ugrid.getD q zeroDn) X.r3lo).1 else zeroDn)
    (if (aHi X.L (ugrid.getD (q + 1) zeroDn) X.r3hi).2 = true then
      (aHi X.L (ugrid.getD (q + 1) zeroDn) X.r3hi).1 else ofDyadicUp 1 0)
    (aHi X.L (ugrid.getD (q + 1) zeroDn) X.r3hi).2 = U
  have hU' : U = uOf X (ugrid.getD q zeroDn) (ugrid.getD (q + 1) zeroDn) := hU.symm
  subst hU'
  split_ifs <;> first | exact hmono | exact key'

/-- **The value of `corrBox` is a lower bound of `∫_{|x| > r₃} corrDens`** at every configuration
`(r₃, s, φ)` of the box. -/
theorem corrBox_lo (H : CfgHyp Lv κ c t r3lo r3hi slo shi phlo phhi ang CS MA r3 s φ) :
    Lo (corrBox Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA).val
      (∫ x in farSet (pt3 r3), corrDens κ c t (pt2 r3 s φ) (pt3 r3) x) := by
  have hr2 : 0 < nrm (pt2 r3 s φ) := by rw [nrm_pt2' H.r2pos.le]; exact H.r2pos
  have G : GoodF (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) :=
    ⟨(sum_sub_p1Avg_farTerm H.hK.pos H.hK.lt1 hr2).2, fun x hx => corrDens_nonneg hr2 hx⟩
  have h0 := G.int_nonneg (measurableSet_farSet _) subset_rfl
  unfold corrBox
  dsimp only
  split_ifs with hg hx
  · exact lo_zLo h0
  · exact lo_zLo h0
  · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg hx
    have F := facts_of H hg.1 hg.2 hx
    have key := foldl_range_inv (uStep (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      ugrid) (fun q (b : (α × Bool) × ℕ × ℕ × ℕ × ℕ × Bool) =>
        AccOK (corrDens κ c t (pt2 r3 s φ) (pt3 r3)) (pt3 r3) b.1
          {x | nrm x ≤ r3 + vl (ugrid.getD q zeroDn)})
      (n := ugrid.size - 1) (b0 := ((zLo : α × Bool), 0, 0, 0, 0, false)) (accOK_zero _)
      (fun q hq b hb => uStep_acc F G rfl hq hb)
    exact key.lo_far G

/-- **Proposition O8 for one box**: a value of `corrBox` with its flag set gives the hypothesis
`FarCorr` of `Gap2Cert/Subcell.lean` at every configuration of the box. -/
theorem corrBox_farCorr (H : CfgHyp Lv κ c t r3lo r3hi slo shi phlo phhi ang CS MA r3 s φ)
    (hv : (corrBox Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA).val.2 = true) :
    FarCorr κ c t (pt2 r3 s φ) (pt3 r3)
      (vl (corrBox Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA).val.1) := by
  have hr2 : 0 < nrm (pt2 r3 s φ) := by rw [nrm_pt2' H.r2pos.le]; exact H.r2pos
  obtain ⟨he, -⟩ := sum_sub_p1Avg_farTerm (c := c) (t := t) (p3 := pt3 r3) H.hK.pos H.hK.lt1 hr2
  have := ((corrBox_lo (ugrid := ugrid) (nth := nth) (nsub := nsub) H) hv).2
  unfold FarCorr
  linarith

end Gap2.Ovl

end

end TSPConstantL2
