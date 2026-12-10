/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.GroupFacts
import TSPConstant.Num.ElemSound
import TSPCheck.Lower.W

/-!
# The rule of the group term

Owned by WP-N9 (BLUEPRINT.md Section 4.2). For four plane points with six different distances in
which `o, e₁` have the largest distance:

* Lemma 8.34 (d), (e) on `Fin 4` (`famPlus_sub`): the family `𝓕⁺` of the Stage 1 definitions
  (`sampleNear`, `famPlus`) contains at most the triples `S₀ = {e₁, v, z}` (when `o` is the
  farthest point of `v` or of `z`) and `S₁ = {o, v, z}` (when `e₁` is); `nearest3_eq`,
  `nearest2_eq` compute the nearest points on `Fin 4`.
* `pathMin_eq`: `Δ(G)` is the sum of the excesses along one of the twelve listed paths.
* Lemma 8.43 (`lem:cellD4`) for the checker: `fineL_sound` shows that `TSPCheck.W.fineL` bounds
  `χ₄ / r` from below (minimum over the paths, maximum over the selections, minus the upper
  bounds of the degree terms), from bounds of the six excesses; `chi4_nonneg` (WP-T8) covers
  the branches with the value `0`.
* The soundness of the bound combinators of `TSPCheck/Lower/W.lean` (`lo_minLoL`, `hi_maxHiF`,
  `lo_sumLoL`, `lo_sumLoN`, ...).

Lemma 8.46 (`lem:sym4`) for `chi4` almost everywhere is in `TSPConstant/Cert/WSound.lean`
(`gR_G1` to `gR_G3`, from `chi4_comp_perm`).
-/

open Finset

namespace TSPConstant.WP_N9

noncomputable section

local notation "vl" => TSPConstant.DirArithModel.val
local notation "fin" => TSPCheck.DirArith.isFin



variable {d : Fin 4 → Fin 4 → ℝ}

theorem card_erase_erase (x p : Fin 4) (h : p ≠ x) : ((univ.erase x).erase p).card = 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨h, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
  simp

theorem rank_le (x p : Fin 4) (hp : p ≠ x) : rank d x p ≤ 2 := by
  unfold rank
  calc _ ≤ ((univ.erase x).erase p).card := card_le_card (by
          intro q hq
          rw [mem_filter] at hq
          refine mem_erase.mpr ⟨?_, hq.1⟩
          rintro rfl
          exact before_irrefl d x q hq.2)
    _ = 2 := card_erase_erase x p hp

/-- On four points every other point is among the three nearest. -/
theorem nearest3_eq (d : Fin 4 → Fin 4 → ℝ) (x : Fin 4) : nearest d 3 x = univ.erase x := by
  ext p
  rw [mem_nearest, mem_erase]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨h, mem_univ _⟩
  · rintro ⟨h, -⟩
    exact ⟨h, by have := rank_le (d := d) x p h; omega⟩

/-- The two nearest points of `x` are the points other than `x` and its strictly farthest
point `f`. -/
theorem nearest2_eq {x f : Fin 4} (hf : f ≠ x)
    (hfar : ∀ q, q ≠ x → q ≠ f → d x q < d x f) :
    nearest d 2 x = (univ.erase x).erase f := by
  ext p
  rw [mem_nearest, mem_erase, mem_erase]
  constructor
  · rintro ⟨hpx, hr⟩
    refine ⟨?_, hpx, mem_univ _⟩
    rintro rfl
    have : 2 ≤ rank d x p := by
      unfold rank
      calc 2 = ((univ.erase x).erase p).card := (card_erase_erase x p hf).symm
        _ ≤ _ := card_le_card (by
          intro q hq
          obtain ⟨hqp, hq'⟩ := mem_erase.mp hq
          exact mem_filter.mpr ⟨hq', Or.inl (hfar q (ne_of_mem_erase hq') hqp)⟩)
    omega
  · rintro ⟨hpf, hpx, -⟩
    refine ⟨hpx, ?_⟩
    have hfm : f ∈ (univ.erase x).erase p := mem_erase.mpr ⟨Ne.symm hpf, mem_erase.mpr ⟨hf,
      mem_univ _⟩⟩
    have : rank d x p ≤ 1 := by
      unfold rank
      calc _ ≤ (((univ.erase x).erase p).erase f).card := card_le_card (by
            intro q hq
            rw [mem_filter] at hq
            refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hq.1⟩⟩
            · rintro rfl
              have := hfar p hpx hpf
              rcases hq.2 with h | ⟨h, -⟩ <;> linarith
            · rintro rfl
              exact before_irrefl d x q hq.2)
        _ = 1 := by
          rw [card_erase_of_mem hfm, card_erase_erase x p hpx]
    omega

/-- Pair index of two points of `Fin 4` in the order `01, 02, 03, 12, 13, 23`. -/
def pidx (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 0 | 1, 0 => 0 | 0, 2 => 1 | 2, 0 => 1 | 0, 3 => 2 | 3, 0 => 2
  | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 4 | 3, 1 => 4 | _, _ => 5

/-- The two nearest points of each point when `o, e₁` are farthest from each other and `f2`, `f3`
are the farthest points of `v = 2` and `z = 3`. -/
def n2f (f2 f3 : Fin 4) (x : Fin 4) : Finset (Fin 4) :=
  match x.val with
  | 0 => {2, 3}
  | 1 => {2, 3}
  | 2 => (univ.erase 2).erase f2
  | _ => (univ.erase 3).erase f3

theorem fam_cases : ∀ f2 f3 a b : Fin 4, f2 ≠ 2 → f3 ≠ 3 → a ≠ b →
    insert a (n2f f2 f3 a) = insert b (n2f f2 f3 b) →
    (insert a (n2f f2 f3 a) = {1, 2, 3} ∧ (f2 = 0 ∨ f3 = 0)) ∨
      (insert a (n2f f2 f3 a) = {0, 2, 3} ∧ (f2 = 1 ∨ f3 = 1)) := by
  decide


open BHHBounds (Pt euclidDist)

theorem dist_comm (a b : Pt) : euclidDist a b = euclidDist b a := by
  unfold euclidDist BHHBounds.sqDist
  ring_nf

/-- Two different pairs of a configuration with six different distances have different
distances. -/
theorem dist_ne {x : Fin 4 → Pt} (hx : Distinct6 x) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    euclidDist (x i) (x j) ≠ euclidDist (x k) (x l) := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hkl with h2 | h2
  · exact hx i j k l h1 h2 fun h => hne (by simp only [Prod.mk.injEq] at h; tauto)
  · rw [dist_comm (x k)]
    exact hx i j l k h1 h2 fun h => hne (by simp only [Prod.mk.injEq] at h; tauto)
  · rw [dist_comm (x i)]
    exact hx j i k l h1 h2 fun h => hne (by simp only [Prod.mk.injEq] at h; tauto)
  · rw [dist_comm (x i), dist_comm (x k)]
    exact hx j i l k h1 h2 fun h => hne (by simp only [Prod.mk.injEq] at h; tauto)

theorem erase_nonempty (x : Fin 4) : (univ.erase x).Nonempty :=
  card_pos.mp (by rw [card_erase_of_mem (mem_univ _)]; simp)

/-- The largest distance from `x` is attained at some `f ≠ x`. -/
theorem third_eq (d : Fin 4 → Fin 4 → ℝ) (x : Fin 4) :
    ∃ f, f ≠ x ∧ third d x = d x f ∧ ∀ q, q ≠ x → d x q ≤ d x f := by
  have hne : (nearest d 3 x).Nonempty := by
    rw [nearest3_eq]
    exact erase_nonempty x
  obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_sup' hne (d x)
  have ht : third d x = d x f := by
    unfold third
    split_ifs
    exact he
  refine ⟨f, (mem_nearest.mp hf).1, ht, fun q hq => ?_⟩
  rw [← ht]
  exact le_third (by rw [nearest3_eq]; exact mem_erase.mpr ⟨hq, mem_univ _⟩)


/-! ### The configuration -/

/-- The distance matrix of four points. -/
noncomputable def dm (x : Fin 4 → Pt) : Fin 4 → Fin 4 → ℝ := fun i j => euclidDist (x i) (x j)

/-- First point of the pair with index `e`. -/
def pa : ℕ → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2

/-- Second point of the pair with index `e`. -/
def pb : ℕ → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | _ => 3

/-- The excess of the pair with index `e`. -/
noncomputable def W6 (κ c : ℝ) (x : Fin 4 → Pt) (e : ℕ) : ℝ := wPair κ c (dm x) (pa e) (pb e)

theorem dm_symm (x : Fin 4 → Pt) (u v : Fin 4) : dm x u v = dm x v u := dist_comm _ _

theorem wPair_symm (κ c : ℝ) (x : Fin 4 → Pt) (u v : Fin 4) :
    wPair κ c (dm x) u v = wPair κ c (dm x) v u :=
  excess_symm _ (dm_symm x) _ _ _

theorem pidx_spec : ∀ i j : Fin 4, i ≠ j → (pa (pidx i j) = i ∧ pb (pidx i j) = j) ∨
    (pa (pidx i j) = j ∧ pb (pidx i j) = i) := by
  decide

theorem w_pidx (κ c : ℝ) (x : Fin 4 → Pt) (i j : Fin 4) (h : i ≠ j) :
    wPair κ c (dm x) i j = W6 κ c x (pidx i j) := by
  unfold W6
  rcases pidx_spec i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, wPair_symm]

/-- The twelve paths (the list `TSPCheck.W.paths`). -/
def pathsR : List (ℕ × ℕ × ℕ) :=
  [(1, 5, 4), (2, 5, 3), (0, 4, 5), (2, 4, 3), (0, 3, 5), (1, 3, 4), (0, 2, 5), (4, 2, 1),
    (0, 1, 5), (3, 1, 2), (1, 0, 4), (3, 0, 2)]

theorem path_code : ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    ∃ q ∈ pathsR, (q.1 = pidx a b ∧ q.2.1 = pidx b c ∧ q.2.2 = pidx c e) ∨
      (q.1 = pidx c e ∧ q.2.1 = pidx b c ∧ q.2.2 = pidx a b) := by
  decide

/-- `Δ(G)` is the sum of the excesses along one of the twelve listed paths. -/
theorem pathMin_eq (κ c : ℝ) (x : Fin 4 → Pt) :
    ∃ q ∈ pathsR, pathMin (wPair κ c (dm x)) univ =
      W6 κ c x q.1 + W6 κ c x q.2.1 + W6 κ c x q.2.2 := by
  have hne : (paths4 (univ : Finset (Fin 4))).Nonempty :=
    ⟨(0, 1, 2, 3), by simp [paths4]⟩
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_inf' hne
    (fun t => wPair κ c (dm x) t.1 t.2.1 + wPair κ c (dm x) t.2.1 t.2.2.1 +
      wPair κ c (dm x) t.2.2.1 t.2.2.2)
  have hpm : pathMin (wPair κ c (dm x)) univ = wPair κ c (dm x) t.1 t.2.1 +
      wPair κ c (dm x) t.2.1 t.2.2.1 + wPair κ c (dm x) t.2.2.1 t.2.2.2 := by
    unfold pathMin minOn
    split_ifs
    exact he
  simp only [paths4, mem_filter] at ht
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := ht
  obtain ⟨q, hq, hq'⟩ := path_code _ _ _ _ h1 h2 h3 h4 h5 h6
  refine ⟨q, hq, ?_⟩
  rw [hpm, w_pidx κ c x _ _ h1, w_pidx κ c x _ _ h4, w_pidx κ c x _ _ h6]
  rcases hq' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2, e3]
  · rw [e1, e2, e3]
    ring

theorem minExcess_le {d : Fin 4 → Fin 4 → ℝ} {y : Fin 4 → ℝ} {S : Finset (Fin 4)} {i j : Fin 4}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : minExcess d y S ≤ excess d y i j := by
  unfold minExcess
  split_ifs with h
  · exact (inf'_le_iff h).mpr ⟨(i, j), mem_offDiag.mpr ⟨hi, hj, hij⟩, le_rfl⟩
  · exact absurd ⟨(i, j), mem_offDiag.mpr ⟨hi, hj, hij⟩⟩ h

/-- The triples `S₀ = {e₁, v, z}` and `S₁ = {o, v, z}` that the family `𝓕⁺` can contain. -/
def tset (b0 b1 : Bool) : Finset (Finset (Fin 4)) :=
  (if b0 then {{1, 2, 3}} else ∅) ∪ (if b1 then {{0, 2, 3}} else ∅)

/-- Lemma 8.34 (d), (e) on `Fin 4`: if `o, e₁` have the largest distance and all six distances
differ, the family `𝓕⁺` of the four points contains only `S₀` (when `f(v) = o` or `f(z) = o`) and
`S₁` (when `f(v) = e₁` or `f(z) = e₁`), where `f2`, `f3` are the strictly farthest points of
`v`, `z`. -/
theorem famPlus_sub {x : Fin 4 → Pt} (hx : Distinct6 x) (hmax : ∀ i j, dm x i j ≤ dm x 0 1) :
    ∃ f2 f3 : Fin 4, f2 ≠ 2 ∧ f3 ≠ 3 ∧ (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) ∧
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) ∧
      (sampleNear (dm x)).famPlus ⊆ tset (decide (f2 = 0 ∨ f3 = 0)) (decide (f2 = 1 ∨ f3 = 1)) := by
  obtain ⟨f2, hf2, -, hle2⟩ := third_eq (dm x) 2
  obtain ⟨f3, hf3, -, hle3⟩ := third_eq (dm x) 3
  refine ⟨f2, f3, hf2, hf3, hle2, hle3, ?_⟩
  have strict : ∀ y f : Fin 4, f ≠ y → (∀ q, q ≠ y → dm x y q ≤ dm x y f) →
      ∀ q, q ≠ y → q ≠ f → dm x y q < dm x y f := fun y f hf hle q hq hqf =>
    lt_of_le_of_ne (hle q hq) (dist_ne hx (Ne.symm hq) (Ne.symm hf) (by tauto))
  have h01 : ∀ q, q ≠ 0 → dm x 0 q ≤ dm x 0 1 := fun q _ => hmax 0 q
  have h10 : ∀ q, q ≠ 1 → dm x 1 q ≤ dm x 1 0 := fun q _ => by
    rw [dm_symm x 1 0]; exact hmax 1 q
  have hn : ∀ y, (sampleNear (dm x)).n2 y = n2f f2 f3 y := by
    intro y
    change nearest (dm x) 2 y = _
    fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [nearest2_eq (by decide) (strict 0 1 (by decide) h01)]
      change (univ.erase (0 : Fin 4)).erase 1 = {2, 3}
      decide
    · rw [nearest2_eq (by decide) (strict 1 0 (by decide) h10)]
      change (univ.erase (1 : Fin 4)).erase 0 = {2, 3}
      decide
    · rw [nearest2_eq hf2 (strict 2 f2 hf2 hle2)]
      rfl
    · rw [nearest2_eq hf3 (strict 3 f3 hf3 hle3)]
      rfl
  intro S hS
  obtain ⟨-, a, ha, b, hb, hab, hA, hB⟩ := NearData.mem_famPlus.mp hS
  unfold NearData.IsClosedIn at hA hB
  rw [hn] at hA hB
  have := fam_cases f2 f3 a b hf2 hf3 hab (hA.symm.trans hB)
  rw [← hA] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [tset, h1, h2]
  · simp [tset, h1, h2]



open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem

variable {α : Type} [DirArith α] [DirArithModel α]


theorem lo_self {p : α × Bool} {x : ℝ} (h : Lo p x) : Lo p (vl p.1) := fun hp =>
  ⟨(h hp).1, le_rfl⟩

theorem hi_self_of_lo {p : α × Bool} {x : ℝ} (h : Lo p x) : Hi p (vl p.1) := fun hp =>
  ⟨(h hp).1, le_rfl⟩

theorem hi_self {p : α × Bool} {x : ℝ} (h : Hi p x) : Hi p (vl p.1) := fun hp =>
  ⟨(h hp).1, le_rfl⟩

theorem lo_posLo {p : α × Bool} {x : ℝ} (h : Lo p x) : Lo (posLo p) (max x 0) := by
  unfold posLo
  split_ifs
  · exact h.mono (le_max_left _ _)
  · exact lo_zLo (le_max_right _ _)

theorem hi_posHi {p : α × Bool} {x : ℝ} (h : Hi p x) : Hi (posHi p) (max x 0) := by
  unfold posHi
  split_ifs with hc
  · intro hp
    obtain ⟨f, v⟩ := h hp
    exact ⟨f, max_le v (nonneg_spec hc).2⟩
  · intro hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨-, v⟩ := h h2
    have h4 := (nonpos_spec h3).2
    obtain ⟨hz1, hz2⟩ := hi_zHi (α := α) (x := 0) le_rfl h1
    exact ⟨hz1, max_le (v.trans (h4.trans hz2)) hz2⟩

theorem lo_minLo2_left {a b : α × Bool} {x : ℝ} (h : Lo a x) : Lo (minLo2 a b) x := by
  unfold minLo2
  split_ifs
  · intro hp
    simp only [Bool.and_eq_true] at hp
    exact h hp.1.1.1
  · intro hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩ := hp
    exact ⟨h4, (DirArithModel.le_sound _ _ h4 h3 h5).trans (h h1).2⟩

theorem lo_minLo2_right {a b : α × Bool} {x : ℝ} (h : Lo b x) : Lo (minLo2 a b) x := by
  unfold minLo2
  split_ifs with hab
  · intro hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := hp
    exact ⟨h3, (DirArithModel.le_sound _ _ h3 h4 hab).trans (h h2).2⟩
  · intro hp
    simp only [Bool.and_eq_true] at hp
    exact h hp.1.1.1.2

theorem hi_maxHi2_left {a b : α × Bool} {x : ℝ} (h : Hi a x) : Hi (maxHi2 a b) x := by
  unfold maxHi2
  split_ifs with hab
  · intro hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := hp
    exact ⟨h4, (h h1).2.trans (DirArithModel.le_sound _ _ h3 h4 hab)⟩
  · intro hp
    simp only [Bool.and_eq_true] at hp
    exact h hp.1.1.1.1

theorem hi_maxHi2_right {a b : α × Bool} {x : ℝ} (h : Hi b x) : Hi (maxHi2 a b) x := by
  unfold maxHi2
  split_ifs
  · intro hp
    simp only [Bool.and_eq_true] at hp
    exact h hp.1.1.2
  · intro hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩ := hp
    exact ⟨h3, (h h2).2.trans (DirArithModel.le_sound _ _ h4 h3 h5)⟩

/-- The minimum of a list is a lower bound of `x` if one entry is. -/
theorem lo_minLoL {x : ℝ} : ∀ {l : List (α × Bool)}, (∃ a ∈ l, Lo a x) → Lo (minLoL l) x
  | [], ⟨_, ha, _⟩ => by simp at ha
  | [a], ⟨b, hb, hbx⟩ => by
    simp only [List.mem_singleton] at hb
    subst hb
    simpa [minLoL] using hbx
  | a :: a' :: l, ⟨b, hb, hbx⟩ => by
    simp only [minLoL]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact lo_minLo2_left hbx
    · exact lo_minLo2_right (lo_minLoL ⟨b, hb', hbx⟩)

/-- The maximum of a nonempty list of lower bounds of `x` is one. -/
theorem lo_maxLoL {x : ℝ} : ∀ {l : List (α × Bool)}, l ≠ [] → (∀ a ∈ l, Lo a x) →
    Lo (maxLoL l) x
  | [], h, _ => absurd rfl h
  | [a], _, h => by simpa [maxLoL] using h a (by simp)
  | a :: a' :: l, _, h => by
    simp only [maxLoL]
    exact lo_max (h a (by simp)) (lo_maxLoL (by simp) fun b hb => h b (by simp [hb]))

/-- The flagged maximum is an upper bound of `x` if the accumulator or a flagged entry is. -/
theorem hi_maxHiF {x : ℝ} : ∀ (l : List (Bool × (α × Bool))) (acc : Option (α × Bool)),
    ((∃ a, acc = some a ∧ Hi a x) ∨ ∃ fa ∈ l, fa.1 = true ∧ Hi fa.2 x) →
    Hi (maxHiF l acc) x
  | [], none, h => by
    rcases h with ⟨_, hb, _⟩ | ⟨_, hm, _⟩
    · simp at hb
    · simp at hm
  | [], some a, h => by
    rcases h with ⟨b, hb, hbx⟩ | ⟨_, hm, _⟩
    · simp only [Option.some.injEq] at hb
      subst hb
      simpa [maxHiF] using hbx
    · simp at hm
  | (f, a) :: l, acc, h => by
    simp only [maxHiF]
    split_ifs with hf
    · apply hi_maxHiF
      rcases h with ⟨b, rfl, hb⟩ | ⟨fa, hfa, hfa1, hfa2⟩
      · exact Or.inl ⟨_, rfl, hi_maxHi2_left hb⟩
      · rcases List.mem_cons.mp hfa with rfl | hfa'
        · refine Or.inl ⟨_, rfl, ?_⟩
          cases acc with
          | none => exact hfa2
          | some b => exact hi_maxHi2_right hfa2
        · exact Or.inr ⟨fa, hfa', hfa1, hfa2⟩
    · apply hi_maxHiF
      rcases h with h | ⟨fa, hfa, hfa1, hfa2⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hfa with rfl | hfa'
        · exact absurd hfa1 (by simpa using hf)
        · exact Or.inr ⟨fa, hfa', hfa1, hfa2⟩

/-- The rounded sum of a list bounds the real sum from below. -/
theorem lo_sumLoL {β : Type} (f : β → α × Bool) (g : β → ℝ) :
    ∀ l : List β, (∀ y ∈ l, Lo (f y) (g y)) → Lo (sumLoL f l) (l.map g).sum
  | [], _ => by simpa [sumLoL] using lo_zLo (α := α) (x := 0) le_rfl
  | y :: l, h => by
    simp only [sumLoL, List.map_cons, List.sum_cons]
    exact lo_add (h y (by simp)) (lo_sumLoL f g l fun z hz => h z (by simp [hz]))

/-- The rounded sum over a range of indices. -/
theorem lo_sumLoN (f : ℕ → α × Bool) (g : ℕ → ℝ) (t0 : ℕ) :
    ∀ k : ℕ, (∀ i < k, Lo (f (t0 + i)) (g (t0 + i))) →
      Lo (sumLoN f t0 k) (∑ i ∈ Finset.range k, g (t0 + i))
  | 0, _ => by simpa [sumLoN] using lo_zLo (α := α) (x := 0) le_rfl
  | k + 1, h => by
    simp only [sumLoN, Finset.sum_range_succ]
    exact lo_add (lo_sumLoN f g t0 k fun i hi => h i (by omega)) (h k (by omega))


/-! ### Degree terms -/

theorem degTerm_le (κ c : ℝ) (x : Fin 4 → Pt) {y p p' : Fin 4} (hp : p ≠ y) (hp' : p' ≠ y)
    (hpp : p ≠ p') :
    (sampleNear (dm x)).degTerm (wPair κ c (dm x)) y ≤
      (1 / 2) * max (wPair κ c (dm x) y p - wPair κ c (dm x) p p') 0 := by
  unfold NearData.degTerm
  have hm : p ∈ (sampleNear (dm x)).n3 y := by
    change p ∈ nearest (dm x) 3 y
    rw [nearest3_eq]
    exact mem_erase.mpr ⟨hp, mem_univ _⟩
  have hm' : p' ∈ (sampleNear (dm x)).n3 y := by
    change p' ∈ nearest (dm x) 3 y
    rw [nearest3_eq]
    exact mem_erase.mpr ⟨hp', mem_univ _⟩
  have := minOn_le (a := (p, p')) (f := fun q : Fin 4 × Fin 4 => wPair κ c (dm x) y q.1 -
    wPair κ c (dm x) q.1 q.2) (mem_offDiag.mpr ⟨hm, hm', hpp⟩)
  exact mul_le_mul_of_nonneg_left (max_le_max this le_rfl) (by norm_num)

/-- The pair lists of `TSPCheck.W.degPairs`. -/
def degPairsR : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)]
  | 1 => [(0, 1), (0, 2), (3, 1), (3, 5), (4, 2), (4, 5)]
  | 2 => [(1, 0), (1, 2), (3, 0), (3, 4), (5, 2), (5, 4)]
  | _ => [(2, 0), (2, 1), (4, 0), (4, 3), (5, 1), (5, 3)]

theorem deg_code : ∀ y : Fin 4, ∀ pq ∈ degPairsR y.val, ∃ p p' : Fin 4, p ≠ y ∧ p' ≠ y ∧
    p ≠ p' ∧ pidx y p = pq.1 ∧ pidx p p' = pq.2 := by
  decide

theorem degTerm_le_pair (κ c : ℝ) (x : Fin 4 → Pt) (y : Fin 4) {pq : ℕ × ℕ}
    (hpq : pq ∈ degPairsR y.val) :
    (sampleNear (dm x)).degTerm (wPair κ c (dm x)) y ≤
      (1 / 2) * max (W6 κ c x pq.1 - W6 κ c x pq.2) 0 := by
  obtain ⟨p, p', hp, hp', hpp, h1, h2⟩ := deg_code y pq hpq
  rw [← h1, ← h2, ← w_pidx κ c x _ _ (Ne.symm hp), ← w_pidx κ c x _ _ hpp]
  exact degTerm_le κ c x hp hp' hpp

/-! ### The family term -/

theorem sum_tset (b0 b1 : Bool) (m : Finset (Fin 4) → ℝ) :
    ∑ S ∈ tset b0 b1, m S = (if b0 then m {1, 2, 3} else 0) + (if b1 then m {0, 2, 3} else 0) := by
  cases b0 <;> cases b1
  · simp [tset]
  · simp [tset]
  · simp [tset]
  · rw [show tset true true = {{1, 2, 3}, {0, 2, 3}} by decide, sum_pair (by decide)]
    simp

theorem famSum_le (κ c : ℝ) (x : Fin 4 → Pt) {b0 b1 : Bool}
    (hsub : (sampleNear (dm x)).famPlus ⊆ tset b0 b1) {e0 e1 : ℕ}
    (he0 : e0 ∈ [3, 4, 5]) (he1 : e1 ∈ [1, 2, 5]) :
    ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ), minExcess (dm x) (pot κ c (dm x)) S ≤
      (if b0 then W6 κ c x e0 else 0) + (if b1 then W6 κ c x e1 else 0) := by
  have hf : (sampleNear (dm x)).famPlus.filter (· ⊆ univ) = (sampleNear (dm x)).famPlus :=
    filter_true_of_mem fun S _ => subset_univ S
  rw [hf]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => minExcess_nonneg _ _ _).trans ?_
  rw [sum_tset]
  have h0 : minExcess (dm x) (pot κ c (dm x)) {1, 2, 3} ≤ W6 κ c x e0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl | rfl
    · exact minExcess_le (by decide) (by decide) (by decide)
    · exact minExcess_le (by decide) (by decide) (by decide)
    · exact minExcess_le (by decide) (by decide) (by decide)
  have h1 : minExcess (dm x) (pot κ c (dm x)) {0, 2, 3} ≤ W6 κ c x e1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
    rcases he1 with rfl | rfl | rfl
    · exact minExcess_le (by decide) (by decide) (by decide)
    · exact minExcess_le (by decide) (by decide) (by decide)
    · exact minExcess_le (by decide) (by decide) (by decide)
  cases b0 <;> cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-! ### The cost arithmetic of `pathY` -/

theorem cost_one {W lo hi : ℕ → ℝ} (hlo : ∀ e < 6, lo e ≤ W e) (hhi : ∀ e < 6, W e ≤ hi e)
    {a b c e : ℕ} (ha : a < 6) (hb : b < 6) (hc : c < 6) (he : e < 6) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    lo a + lo b + lo c - (if (e == a || e == b || e == c) = true then lo e else hi e) ≤
      W a + W b + W c - W e := by
  have := hlo a ha
  have := hlo b hb
  have := hlo c hc
  have := hhi e he
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> linarith
  · linarith

theorem cost_two {W lo hi : ℕ → ℝ} (hlo : ∀ e < 6, lo e ≤ W e) (hhi : ∀ e < 6, W e ≤ hi e)
    {a b c e0 e : ℕ} (ha : a < 6) (hb : b < 6) (hc : c < 6) (he0 : e0 < 6) (he : e < 6)
    (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    lo a + lo b + lo c - ((if (e0 == a || e0 == b || e0 == c) = true then lo e0 else hi e0) +
      (if ((e == a || e == b || e == c) && e != e0) = true then lo e else hi e)) ≤
      W a + W b + W c - W e0 - W e := by
  have := hlo a ha
  have := hlo b hb
  have := hlo c hc
  have := hhi e he
  have := hhi e0 he0
  have := hlo e he
  have := hlo e0 he0
  split_ifs with h1 h2 h2
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
    obtain ⟨h2, h3⟩ := h2
    rcases h1 with (rfl | rfl) | rfl <;> rcases h2 with (rfl | rfl) | rfl <;>
      first | exact absurd rfl h3 | linarith
  · simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | rfl) | rfl <;> linarith
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
    obtain ⟨h2, -⟩ := h2
    rcases h2 with (rfl | rfl) | rfl <;> linarith
  · linarith

/-! ### Soundness of the path bound -/

section Check

open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem

variable {α : Type} [DirArith α] [DirArithModel α]


theorem paths_ok : ∀ q ∈ pathsR, q.1 < 6 ∧ q.2.1 < 6 ∧ q.2.2 < 6 ∧ q.1 ≠ q.2.1 ∧
    q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := by
  decide

theorem paths_eq : (W.paths : List (ℕ × ℕ × ℕ)) = pathsR := rfl

omit [DirArith α] [DirArithModel α] in
theorem Six.get_ok {s : W.Six (α × Bool)} (h : s.allOk = true) : ∀ e < 6, (s.get e).2 = true := by
  intro e he
  simp only [W.Six.allOk, Bool.and_eq_true] at h
  interval_cases e <;> simp [W.Six.get, h]

theorem cost_hi (wl wu : W.Six (α × Bool)) {Wv : ℕ → ℝ} (hwl : ∀ e < 6, Lo (wl.get e) (Wv e))
    (hwu : ∀ e < 6, Hi (wu.get e) (Wv e)) (b : Bool) {e : ℕ} (he : e < 6) :
    Hi (if b = true then wl.get e else wu.get e)
      (if b = true then vl (wl.get e).1 else vl (wu.get e).1) := by
  split_ifs
  · exact hi_self_of_lo (hwl e he)
  · exact hi_self (hwu e he)

theorem pathY_lo (wl wu : W.Six (α × Bool)) (hok1 : wl.allOk = true) (hok2 : wu.allOk = true)
    {Wv : ℕ → ℝ} (hwl : ∀ e < 6, Lo (wl.get e) (Wv e)) (hwu : ∀ e < 6, Hi (wu.get e) (Wv e))
    {q : ℕ × ℕ × ℕ} (hq : q ∈ pathsR) (b0 b1 : Bool) {X : ℝ}
    (hX : ∀ e0 ∈ [3, 4, 5], ∀ e1 ∈ [1, 2, 5], Wv q.1 + Wv q.2.1 + Wv q.2.2 -
      (if b0 then Wv e0 else 0) - (if b1 then Wv e1 else 0) ≤ X) :
    Lo (W.pathY wl wu b0 b1 q) X := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := paths_ok q hq
  have f1 := Six.get_ok hok1
  have f2 := Six.get_ok hok2
  have hlo : ∀ e < 6, vl (wl.get e).1 ≤ Wv e := fun e he => (hwl e he (f1 e he)).2
  have hhi : ∀ e < 6, Wv e ≤ vl (wu.get e).1 := fun e he => (hwu e he (f2 e he)).2
  have hS : Lo (addLo (addLo (wl.get q.1) (wl.get q.2.1)) (wl.get q.2.2))
      (vl (wl.get q.1).1 + vl (wl.get q.2.1).1 + vl (wl.get q.2.2).1) :=
    lo_add (lo_add (lo_self (hwl _ ha)) (lo_self (hwl _ hb))) (lo_self (hwl _ hc))
  have m3 : (3 : ℕ) ∈ [3, 4, 5] := by simp
  have m1 : (1 : ℕ) ∈ [1, 2, 5] := by simp
  have l6 : ∀ e ∈ [3, 4, 5], e < 6 := by simp
  have l6' : ∀ e ∈ [1, 2, 5], e < 6 := by simp
  cases b0 <;> cases b1 <;> simp only [W.pathY]
  · refine hS.mono ?_
    have := hX 3 m3 1 m1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at this
    linarith [hlo _ ha, hlo _ hb, hlo _ hc]
  · refine lo_maxLoL (by simp) fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    refine (lo_sub hS (cost_hi wl wu hwl hwu _ (l6' e he))).mono ?_
    have h1 := cost_one (W := Wv) hlo hhi ha hb hc (l6' e he) hab hac hbc
    have h2 := hX 3 m3 e he
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h2
    split_ifs at h1 ⊢ <;> linarith
  · refine lo_maxLoL (by simp) fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    refine (lo_sub hS (cost_hi wl wu hwl hwu _ (l6 e he))).mono ?_
    have h1 := cost_one (W := Wv) hlo hhi ha hb hc (l6 e he) hab hac hbc
    have h2 := hX e he 1 m1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h2
    split_ifs at h1 ⊢ <;> linarith
  · refine lo_maxLoL (by simp) fun y hy => ?_
    obtain ⟨e0, he0, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    refine (lo_sub hS (hi_add (cost_hi wl wu hwl hwu _ (l6 e0 he0))
      (cost_hi wl wu hwl hwu _ (l6' e he)))).mono ?_
    have h1 := cost_two (W := Wv) hlo hhi ha hb hc (l6 e0 he0) (l6' e he) hab hac hbc
    have h2 := hX e0 he0 e he
    simp only [↓reduceIte] at h2
    split_ifs at h1 ⊢ <;> linarith


/-- The candidate flag of the point `f` as farthest point of `v`. -/
def candV (F : W.Far) (f : Fin 4) : Bool :=
  if f = 0 then F.v0 else if f = 1 then F.v1 else F.vz

/-- The candidate flag of the point `f` as farthest point of `z`. -/
def candZ (F : W.Far) (f : Fin 4) : Bool :=
  if f = 0 then F.z0 else if f = 1 then F.z1 else F.zv

theorem mem_tSets (F : W.Far) {f2 f3 : Fin 4} (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (h2 : candV F f2 = true) (h3 : candZ F f3 = true) :
    (decide (f2 = 0 ∨ f3 = 0), decide (f2 = 1 ∨ f3 = 1)) ∈ W.tSets F := by
  fin_cases f2 <;> fin_cases f3 <;> simp_all [W.tSets, candV, candZ]

theorem lo_minLoL_map {β : Type} {f : β → α × Bool} {l : List β} {b : β} (hb : b ∈ l) {x : ℝ}
    (h : Lo (f b) x) : Lo (W.minLoL (l.map f)) x :=
  lo_minLoL ⟨f b, List.mem_map_of_mem hb, h⟩

theorem hi_foldl_minHi {β : Type} (f : β → α × Bool) {x : ℝ} :
    ∀ (l : List β) (init : α × Bool), Hi init x → (∀ y ∈ l, Hi (f y) x) →
      Hi (l.foldl (fun acc y => minHi acc (f y)) init) x
  | [], _, h, _ => h
  | y :: l, init, h, hl => by
    simp only [List.foldl_cons]
    exact hi_foldl_minHi f l _ (hi_min h (hl y (by simp))) fun z hz => hl z (by simp [hz])

theorem degPairs_eq (y : ℕ) : W.degPairs y = degPairsR y := by
  rcases y with _ | _ | _ | _ <;> rfl

/-- `degHi` bounds the degree term of the point `y`, divided by `r`. -/
theorem degHi_hi (wl wu : W.Six (α × Bool)) (κ c r : ℝ) (hr : 0 < r) (x : Fin 4 → Pt)
    (hwl : ∀ e < 6, Lo (wl.get e) (W6 κ c x e / r))
    (hwu : ∀ e < 6, Hi (wu.get e) (W6 κ c x e / r)) (y : Fin 4) :
    Hi (W.degHi wl wu y.val) ((sampleNear (dm x)).degTerm (wPair κ c (dm x)) y / r) := by
  set m := minOn ((sampleNear (dm x)).n3 y).offDiag fun q =>
    wPair κ c (dm x) y q.1 - wPair κ c (dm x) q.1 q.2 with hm
  have lt6 : ∀ pq ∈ degPairsR y.val, pq.1 < 6 ∧ pq.2 < 6 := by
    fin_cases y <;> decide
  have cand : ∀ pq ∈ degPairsR y.val, Hi (subHi (wu.get pq.1) (wl.get pq.2)) (m / r) := by
    intro pq hpq
    refine (hi_sub (hwu _ (lt6 pq hpq).1) (hwl _ (lt6 pq hpq).2)).mono ?_
    obtain ⟨p, p', hp, hp', hpp, h1, h2⟩ := deg_code y pq hpq
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [← h1, ← h2, ← w_pidx κ c x _ _ (Ne.symm hp), ← w_pidx κ c x _ _ hpp]
    have hn : ∀ u, u ≠ y → u ∈ (sampleNear (dm x)).n3 y := fun u hu => by
      change u ∈ nearest (dm x) 3 y
      rw [nearest3_eq]
      exact mem_erase.mpr ⟨hu, mem_univ _⟩
    exact minOn_le (a := (p, p')) (f := fun q : Fin 4 × Fin 4 => wPair κ c (dm x) y q.1 -
      wPair κ c (dm x) q.1 q.2) (mem_offDiag.mpr ⟨hn p hp, hn p' hp', hpp⟩)
  have hne : (degPairsR y.val).headD (0, 0) ∈ degPairsR y.val := by
    fin_cases y <;> decide
  unfold W.degHi
  rw [degPairs_eq]
  have h1 := hi_foldl_minHi (fun pq : ℕ × ℕ => subHi (wu.get pq.1) (wl.get pq.2))
    (degPairsR y.val) _ (cand _ hne) cand
  have h2 := hi_divNat (hi_posHi h1) (le_max_right _ _) 2
  refine h2.mono (le_of_eq ?_)
  unfold NearData.degTerm
  rw [← hm, show max (m / r) 0 = max m 0 / r by rw [← max_div_div_right hr.le, zero_div]]
  push_cast
  ring


/-- The bound of the reduced term without the cheap tests of `fineL` (Lemma 8.43 with
Lemma 8.34 (d), (e) on `Fin 4`). -/
theorem core_lo {κ c r : ℝ} (hr : 0 < r) {x : Fin 4 → Pt} (hx : Distinct6 x)
    (hmax : ∀ i j, dm x i j ≤ dm x 0 1) (wl wu : W.Six (α × Bool))
    (hok : (wl.allOk && wu.allOk) = true)
    (hwl : ∀ e < 6, Lo (wl.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, Hi (wu.get e) (W6 κ c x e / r))
    (F : W.Far) (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) → candV F f2 = true ∧ candZ F f3 = true) :
    Lo (subLo (W.minLoL ((W.tSets F).map fun t => W.deltaT wl wu t.1 t.2))
      (addHi (addHi (W.degHi wl wu 0) (W.degHi wl wu 1))
        (addHi (W.degHi wl wu 2) (W.degHi wl wu 3)))) (chi4 κ c x / r) := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨f2, f3, hf2, hf3, hle2, hle3, hsub⟩ := famPlus_sub hx hmax
  obtain ⟨q, hq, hpm⟩ := pathMin_eq κ c x
  obtain ⟨hc2, hc3⟩ := hF f2 f3 hf2 hf3 hle2 hle3
  have hD : Lo (W.minLoL ((W.tSets F).map fun t => W.deltaT wl wu t.1 t.2))
      ((pathMin (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
        minExcess (dm x) (pot κ c (dm x)) S) / r) := by
    apply lo_minLoL_map (mem_tSets F hf2 hf3 hc2 hc3)
    apply lo_minLoL_map (by rw [paths_eq]; exact hq)
    apply pathY_lo wl wu hok.1 hok.2 hwl hwu hq
    intro e0 he0 e1 he1
    have h := famSum_le κ c x hsub he0 he1
    have key : W6 κ c x q.1 + W6 κ c x q.2.1 + W6 κ c x q.2.2 -
        (if decide (f2 = 0 ∨ f3 = 0) = true then W6 κ c x e0 else 0) -
        (if decide (f2 = 1 ∨ f3 = 1) = true then W6 κ c x e1 else 0) ≤
        pathMin (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
          minExcess (dm x) (pot κ c (dm x)) S := by
      rw [hpm]
      linarith
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right key hr.le)
    split_ifs <;> ring
  have hM := hi_add (hi_add (degHi_hi wl wu κ c r hr x hwl hwu 0)
    (degHi_hi wl wu κ c r hr x hwl hwu 1))
    (hi_add (degHi_hi wl wu κ c r hr x hwl hwu 2) (degHi_hi wl wu κ c r hr x hwl hwu 3))
  refine (lo_sub hD hM).mono (le_of_eq ?_)
  have hchi : chi4 κ c x = pathMin (wPair κ c (dm x)) univ -
      ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ), minExcess (dm x) (pot κ c (dm x)) S -
      ∑ i, (sampleNear (dm x)).degTerm (wPair κ c (dm x)) i := rfl
  rw [hchi, Fin.sum_univ_four]
  ring

/-- **Lemma 8.43 for one fine cell and one size interval**: `fineL` bounds `χ₄ / r` from below
for every configuration `x` with six different distances in which `o, e₁` have the largest
distance, when the cell bounds `a̲_e ≤ a_e ≤ ā_e` hold, `ς = -c/r` lies between `sm` and `sp`,
the excesses are `r (a_e - ς)₊` and the candidates contain the farthest points. -/
theorem fineL_sound {κ c r ς : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (hr : 0 < r)
    {x : Fin 4 → Pt} (hx : Distinct6 x) (hmax : ∀ i j, dm x i j ≤ dm x 0 1)
    {aR : ℕ → ℝ} (hW : ∀ e < 6, W6 κ c x e / r = max (aR e - ς) 0)
    (R : W.FineRec α) (hlo : ∀ e < 6, Lo (R.alo.get e) (aR e))
    (hhi : ∀ e < 6, Hi (R.ahi.get e) (aR e)) {sp sm : α × Bool} (hsp : Hi sp ς) (hsm : Lo sm ς)
    (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) → candV R.F f2 = true ∧ candZ R.F f3 = true) :
    Lo (W.fineL R sp sm) (chi4 κ c x / r) := by
  have hz : Lo (zLo : α × Bool) (chi4 κ c x / r) :=
    lo_zLo (div_nonneg (chi4_nonneg hκ hκ1 hc x) hr.le)
  have hwl : ∀ e < 6, Lo (posLo (subLo (R.alo.get e) sp)) (W6 κ c x e / r) := fun e he => by
    rw [hW e he]
    exact lo_posLo (lo_sub (hlo e he) hsp)
  have hwu : ∀ e < 6, Hi (posHi (subHi (R.ahi.get e) sm)) (W6 κ c x e / r) := fun e he => by
    rw [hW e he]
    exact hi_posHi (hi_sub (hhi e he) hsm)
  unfold W.fineL
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact hz
  · exact hz
  swap
  · exact hz
  swap
  · exact hz
  refine core_lo hr hx hmax _ _ h2 ?_ ?_ R.F hF
  · intro e he
    interval_cases e
    · exact hwl 0 (by norm_num)
    · exact hwl 1 (by norm_num)
    · exact hwl 2 (by norm_num)
    · exact hwl 3 (by norm_num)
    · exact hwl 4 (by norm_num)
    · exact hwl 5 (by norm_num)
  · intro e he
    interval_cases e
    · exact hwu 0 (by norm_num)
    · exact hwu 1 (by norm_num)
    · exact hwu 2 (by norm_num)
    · exact hwu 3 (by norm_num)
    · exact hwu 4 (by norm_num)
    · exact hwu 5 (by norm_num)

end Check


end

end TSPConstant.WP_N9
