/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Rank
import TSPConstantL2.Limit.Claim

/-!
# The level of the claim on a box (Lemmas 5.9 and 5.10, steps 1 to 5 of Proposition 5.12)

For a distance matrix `d`, a quadruple `t = (u, x₁, x₂, x₃)` on the event `DegE` (the three
nearest points of `u` are `x₁, x₂, x₃`, with `x₃` the farthest) and without ties at the points
of the quadruple (`QNT`), and a box `b` of Proposition 5.12 admissible at `(ξ₁, ξ₂, η, D)`:
if the third distances `T_j = d₃(x_j)` satisfy the class conditions of the box (class `A`:
`T_j < Dρ_j`; class `B`: `T_j = D`; classes `O`, `Cl`, `M`: `T_j > Dρ_j`; class `O`:
`T_j ≤ Dμ_j`) and the level conditions `Dσ_j ≤ T_j` and `T_j ≤ D U_{ij}` for the partners `i`
of `j` in the box, then `C(u) ≥ κDη` (`le_claimTerm_box`).

The proof follows the note: the class fixes the share (`share_eq_box`, Lemma 5.10(a)); every
partner of the claim is a partner of the box (`isPartner_of_mem_partners`, Lemma 5.10(b), (d)
with `partner_ok`); and Lemma 5.9(b) gives the level (`le_claimTerm`, `level_ineq1`,
`level_ineq2`).
-/

open Finset

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace ClaimS4

variable {n : ℕ}

/-! ### Lemma 5.9(b) for a claim -/

/-- **Lemma 5.9(b), abstract form**: if at every `p ∈ N₃(u)` some `sh > 0` is at most the share,
`s/sh ≤ w(u, p)` and every partner `p'` of `p` has `w(p, p') ≤ w(u, p) - s/sh`, then
`C(u) ≥ s`. -/
theorem le_claimTerm {N : NearData n} {w : Fin n → Fin n → ℝ} {u : Fin n} {s : ℝ}
    (hw0 : ∀ a b, 0 ≤ w a b) (hne : (N.n3 u).Nonempty)
    (h : ∀ p ∈ N.n3 u, ∃ sh : ℝ, 0 < sh ∧ sh ≤ N.share u p ∧ s / sh ≤ w u p ∧
      ∀ p' ∈ N.partners u p, w p p' ≤ w u p - s / sh) :
    s ≤ N.claimTerm w u := by
  unfold NearData.claimTerm TSPConstant.minOn
  simp only [hne, ↓reduceDIte]
  refine (Finset.le_inf'_iff hne _).mpr fun p hp => ?_
  obtain ⟨sh, hsh, hle, h1, h2⟩ := h p hp
  have htau : N.tauC w u p ≤ w u p - s / sh := by
    unfold NearData.tauC
    exact TSPConstant.maxOn_le (by linarith) fun p' hp' => (min_le_right _ _).trans (h2 p' hp')
  have hd : 0 ≤ w u p - N.tauC w u p := sub_nonneg.mpr (NearData.tauC_le hw0 u p)
  calc s = sh * (s / sh) := by field_simp
    _ ≤ sh * (w u p - N.tauC w u p) := mul_le_mul_of_nonneg_left (by linarith) hsh.le
    _ ≤ N.share u p * (w u p - N.tauC w u p) := mul_le_mul_of_nonneg_right hle hd

/-- The first inequality of Lemma 5.9: `Dσ ≤ T` gives `κDη/s ≤ φ`. -/
theorem level_ineq1 {κ c D η sh ρ T : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hsh : 0 < sh)
    (h : D * (η / sh + ρ / κ - 1 - c / (κ * D)) ≤ T) :
    κ * D * η / sh ≤ κ * D + c / 2 + (κ * T + c / 2) - D * ρ := by
  have e : κ * (D * (η / sh + ρ / κ - 1 - c / (κ * D))) =
      κ * D * η / sh + D * ρ - κ * D - c := by
    field_simp
  have := mul_le_mul_of_nonneg_left h hκ.le
  linarith

/-- The second inequality of Lemma 5.9: `T' ≤ D U` gives `φ_ij ≤ φ_i - κDη/s`. -/
theorem level_ineq2 {κ c D η sh ρ l T T' : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hsh : 0 < sh)
    (h : T' ≤ D * (1 + (l - ρ) / κ - η / sh)) :
    κ * T + c / 2 + (κ * T' + c / 2) - D * l ≤
      κ * D + c / 2 + (κ * T + c / 2) - D * ρ - κ * D * η / sh := by
  have e : κ * (D * (1 + (l - ρ) / κ - η / sh)) = κ * D + D * (l - ρ) - κ * D * η / sh := by
    field_simp
  have := mul_le_mul_of_nonneg_left h hκ.le
  linarith

/-! ### The box facts -/

/-- The conditions of `le_claimTerm_box` on the third distances `T j = d₃(x_j)`: the classes
and the levels of the box `b` at `(ξ₁, ξ₂, η, D)`. -/
structure BoxFacts (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η D : ℝ) (T : Fin 3 → ℝ) : Prop where
  sigma_le : ∀ j, D * ClaimBox.sigma κ c b ξ1 ξ2 η D j ≤ T j
  le_uPart : ∀ i j, b.IsPartner i j → T j ≤ D * ClaimBox.uPart κ b ξ1 ξ2 η i j
  clsA : ∀ j, b.cls j = .A → T j < D * ClaimBox.rhoC ξ1 ξ2 j
  clsB : ∀ j, b.cls j = .B → T j = D
  clsN : ∀ j, b.cls j ≠ .A → b.cls j ≠ .B → D * ClaimBox.rhoC ξ1 ξ2 j < T j
  clsO : ∀ j, b.cls j = .O → T j ≤ D * ClaimBox.muC ξ1 ξ2 j
  clsCl : ∀ j, b.cls j = .Cl → D * ClaimBox.muC ξ1 ξ2 j < T j

theorem rhoC_two (ξ1 ξ2 : Pt) : ClaimBox.rhoC ξ1 ξ2 2 = 1 := by
  simp [ClaimBox.rhoC, ClaimBox.pos, BHHBounds.euclidDist, BHHBounds.sqDist]

theorem muC_le_two {ξ1 ξ2 : Pt} {a : Fin 3} (ha : a ≠ 2) :
    ClaimBox.muC ξ1 ξ2 a ≤ max (ClaimBox.rhoC ξ1 ξ2 a) (ClaimBox.lamC ξ1 ξ2 2 a) := by
  fin_cases a
  · exact min_le_right _ _
  · exact min_le_left _ _
  · exact absurd rfl ha

theorem muC_two_le {ξ1 ξ2 : Pt} {a : Fin 3} (ha : a ≠ 2) :
    ClaimBox.muC ξ1 ξ2 2 ≤ max (ClaimBox.rhoC ξ1 ξ2 2) (ClaimBox.lamC ξ1 ξ2 a 2) := by
  fin_cases a
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact absurd rfl ha

theorem lamC_symm (ξ1 ξ2 : Pt) (i j : Fin 3) :
    ClaimBox.lamC ξ1 ξ2 i j = ClaimBox.lamC ξ1 ξ2 j i :=
  BHHBounds.euclidDist_symm _ _

theorem isPartner_symm {b : ClaimBox} {i j : Fin 3} (h : b.IsPartner i j) : b.IsPartner j i := by
  unfold ClaimBox.IsPartner at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2, h1, Ne.symm h3⟩
  · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)

/-- The setting of the box lemmas: a quadruple on `DegE` and `QNT` whose distances are `D` times
the distances of `0, ξ₁, ξ₂, (1, 0)`. -/
structure Quad (d : Fin n → Fin n → ℝ) (t : Tuple 3 n) (ξ1 ξ2 : Pt) (D : ℝ) : Prop where
  symm : ∀ a b, d a b = d b a
  deg : WP_T7.DegE d t
  qnt : QNT d t
  pos : 0 < D
  rho : ∀ j : Fin 3, d (t j.succ) (t 0) = D * ClaimBox.rhoC ξ1 ξ2 j
  lam : ∀ i j : Fin 3, d (t i.succ) (t j.succ) = D * ClaimBox.lamC ξ1 ξ2 i j

namespace Quad

variable {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} {ξ1 ξ2 : Pt} {D : ℝ}

theorem four_le (_h : Quad d t ξ1 ξ2 D) : 4 ≤ n := four_le_of_tuple t

theorem noTie (h : Quad d t ξ1 ξ2 D) {i j : Fin 4} (hij : i ≠ j) : NoTieAt d (t i) (t j) :=
  h.qnt i j hij

theorem n3_eq (h : Quad d t ξ1 ξ2 D) : nearest d 3 (t 0) = (Finset.univ.map t).erase (t 0) :=
  WP_T7.nearest_eq_of_degE h.deg

theorem n2_eq (h : Quad d t ξ1 ξ2 D) : nearest d 2 (t 0) = {t 1, t 2} := by
  classical
  obtain ⟨h1, h2, h3⟩ := h.deg
  refine nearest_eq_of_strict ?_ ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨t.injective.ne (by decide), t.injective.ne (by decide)⟩
  · rw [Finset.card_insert_of_notMem (by simp [t.injective.ne (show (1 : Fin 4) ≠ 2 by decide)]),
      Finset.card_singleton]
  · intro p hp q hq hq0
    have hpq : d (t 0) p < d (t 0) (t 3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h1
      · exact h2
    by_cases hm : q ∈ Finset.univ.map t
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hm
      fin_cases a
      · exact absurd rfl hq0
      · exact absurd (by simp) hq
      · exact absurd (by simp) hq
      · exact hpq
    · exact hpq.trans (h3 q hm)

theorem third_zero (h : Quad d t ξ1 ξ2 D) : third d (t 0) = D := by
  rw [WP_T7.third_eq_of_degE h.deg, h.symm, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, h.rho,
    rhoC_two, mul_one]

theorem mem_n2_zero (h : Quad d t ξ1 ξ2 D) {j : Fin 3} (hj : j ≠ 2) :
    t j.succ ∈ nearest d 2 (t 0) := by
  rw [h.n2_eq]
  fin_cases j
  · simp
  · simp
  · exact absurd rfl hj

theorem notMem_n2_zero (h : Quad d t ξ1 ξ2 D) : t (2 : Fin 3).succ ∉ nearest d 2 (t 0) := by
  rw [h.n2_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨t.injective.ne (by decide), t.injective.ne (by decide)⟩

theorem succ_ne_zero' (h : Quad d t ξ1 ξ2 D) (j : Fin 3) : t j.succ ≠ t 0 :=
  t.injective.ne (Fin.succ_ne_zero j)

theorem dist_zero (h : Quad d t ξ1 ξ2 D) (j : Fin 3) :
    d (t 0) (t j.succ) = D * ClaimBox.rhoC ξ1 ξ2 j := by
  rw [h.symm]; exact h.rho j

end Quad

/-- The share of `u` on `x_j` is the share of the class of `x_j` (Lemma 5.10(a)). -/
theorem share_eq_box {κ c η : ℝ} {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} {ξ1 ξ2 : Pt} {D : ℝ}
    {b : ClaimBox} {T : Fin 3 → ℝ} (hQ : Quad d t ξ1 ξ2 D)
    (hT : ∀ j, third d (t j.succ) = T j) (hF : BoxFacts κ c b ξ1 ξ2 η D T)
    (hB2 : ∀ j, b.cls j = .B → j = 2) (j : Fin 3) :
    (sampleNear d).share (t 0) (t j.succ) = ClaimBox.shareOf j (b.cls j) := by
  have hn := hQ.four_le
  have hnt : NoTieAt d (t j.succ) (t 0) := hQ.noTie (Fin.succ_ne_zero j)
  change (if t 0 ∈ nearest d 3 (t j.succ) then
      1 / 2 + 1 / 2 * ((if t j.succ ∈ nearest d 2 (t 0) then 0 else 1) -
        (if t 0 ∈ nearest d 2 (t j.succ) then 0 else 1)) else 1) = _
  rcases hc : b.cls j with _ | _ | _ | _ | _
  · -- class A
    have h1 : third d (t j.succ) < d (t j.succ) (t 0) := by
      rw [hT, hQ.rho]; exact hF.clsA j hc
    rw [if_neg (notMem_n3_of_third_lt h1)]
    simp [ClaimBox.shareOf]
  · -- class B
    have hj := hB2 j hc
    subst hj
    have h1 : third d (t (2 : Fin 3).succ) = d (t (2 : Fin 3).succ) (t 0) := by
      rw [hT, hQ.rho, rhoC_two, mul_one]; exact hF.clsB 2 hc
    rw [if_pos (mem_n3_of_le_third hn (hQ.succ_ne_zero' 2).symm hnt h1.ge),
      if_neg hQ.notMem_n2_zero, if_neg (notMem_n2_of_third_le hn hnt h1.le)]
    simp [ClaimBox.shareOf]
  all_goals
    have h1 : d (t j.succ) (t 0) < third d (t j.succ) := by
      rw [hT, hQ.rho]; exact hF.clsN j (by rw [hc]; decide) (by rw [hc]; decide)
    have h2 := mem_n2_of_lt_third hn (hQ.succ_ne_zero' j).symm hnt h1
    rw [if_pos (nearest_mono d (by norm_num) _ h2), if_pos h2]
    by_cases hj : j = 2
    · subst hj
      rw [if_neg hQ.notMem_n2_zero]
      simp [ClaimBox.shareOf]
      norm_num
    · rw [if_pos (hQ.mem_n2_zero hj)]
      simp [ClaimBox.shareOf, hj]

/-- **A triple `{u, x_a, x₃}` of `𝓕⁺` is a partner pair of the box** (Lemma 5.10(b), (d) and
`partner_ok`): both ends are closed, so neither is in class `A`, `B` or `O`, each is a nearest
star point of the other, and `partner_ok` gives class `Cl` at both ends and `pairF a`. -/
theorem pairF_of_famPlus {κ c η : ℝ} {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} {ξ1 ξ2 : Pt}
    {D : ℝ} {b : ClaimBox} {T : Fin 3 → ℝ} (hQ : Quad d t ξ1 ξ2 D)
    (hT : ∀ j, third d (t j.succ) = T j) (hF : BoxFacts κ c b ξ1 ξ2 η D T)
    (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D) {a : Fin 3} (ha : a ≠ 2)
    (hS : ({t 0, t a.succ, t (2 : Fin 3).succ} : Finset (Fin n)) ∈ (sampleNear d).famPlus) :
    b.pairF a = true := by
  classical
  have hn := hQ.four_le
  set S : Finset (Fin n) := {t 0, t a.succ, t (2 : Fin 3).succ} with hSdef
  have hD := hQ.pos
  obtain ⟨-, a', ha', b', hb', hab, hca, hcb⟩ := NearData.mem_famPlus.mp hS
  have h0a : t 0 ≠ t a.succ := (hQ.succ_ne_zero' a).symm
  have h03 : t 0 ≠ t (2 : Fin 3).succ := (hQ.succ_ne_zero' 2).symm
  have ha3 : t a.succ ≠ t (2 : Fin 3).succ :=
    t.injective.ne (fun e => ha (Fin.succ_injective _ e))
  -- `u` is not closed in `S`
  have hu : ¬ (sampleNear d).IsClosedIn (t 0) S := by
    intro hc
    have h3 : t (2 : Fin 3).succ ∈ insert (t 0) (nearest d 2 (t 0)) := by
      have : t (2 : Fin 3).succ ∈ S := by simp [hSdef]
      exact hc ▸ this
    rcases Finset.mem_insert.mp h3 with e | e
    · exact h03 e.symm
    · exact hQ.notMem_n2_zero e
  -- the closed vertices are `x_a` and `x₃`
  have hmemS : ∀ y ∈ S, y = t 0 ∨ y = t a.succ ∨ y = t (2 : Fin 3).succ := by
    intro y hy
    simpa [hSdef] using hy
  have hcl : (sampleNear d).IsClosedIn (t a.succ) S ∧
      (sampleNear d).IsClosedIn (t (2 : Fin 3).succ) S := by
    rcases hmemS a' ha' with rfl | rfl | rfl <;> rcases hmemS b' hb' with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact absurd hca hu
      | exact absurd hcb hu
      | exact ⟨hca, hcb⟩
      | exact ⟨hcb, hca⟩
  obtain ⟨hcA, hc3⟩ := hcl
  have hnA : ∀ y, y ∈ S → y ≠ t a.succ → y ∈ nearest d 2 (t a.succ) := by
    intro y hy hya
    have hy' : y ∈ insert (t a.succ) (nearest d 2 (t a.succ)) := hcA ▸ hy
    rcases Finset.mem_insert.mp hy' with e | e
    · exact absurd e hya
    · exact e
  have hn3 : ∀ y, y ∈ S → y ≠ t (2 : Fin 3).succ → y ∈ nearest d 2 (t (2 : Fin 3).succ) := by
    intro y hy hya
    have hy' : y ∈ insert (t (2 : Fin 3).succ) (nearest d 2 (t (2 : Fin 3).succ)) := hc3 ▸ hy
    rcases Finset.mem_insert.mp hy' with e | e
    · exact absurd e hya
    · exact e
  have hnotA : ∀ y, y ∉ S → y ∉ nearest d 2 (t a.succ) := by
    intro y hy hm
    exact hy (hcA ▸ Finset.mem_insert_of_mem hm)
  have hnot3 : ∀ y, y ∉ S → y ∉ nearest d 2 (t (2 : Fin 3).succ) := by
    intro y hy hm
    exact hy (hc3 ▸ Finset.mem_insert_of_mem hm)
  have huA : t 0 ∈ nearest d 2 (t a.succ) := hnA _ (by simp [hSdef]) h0a
  have h3A : t (2 : Fin 3).succ ∈ nearest d 2 (t a.succ) := hnA _ (by simp [hSdef]) ha3.symm
  have hu3 : t 0 ∈ nearest d 2 (t (2 : Fin 3).succ) := hn3 _ (by simp [hSdef]) h03
  have hA3 : t a.succ ∈ nearest d 2 (t (2 : Fin 3).succ) := hn3 _ (by simp [hSdef]) ha3
  -- the third star point
  have hother : ∀ l : Fin 3, l ≠ a → l ≠ 2 → t l.succ ∉ S := by
    intro l hla hl2 hm
    rcases hmemS _ hm with e | e | e
    · exact hQ.succ_ne_zero' l e
    · exact hla (Fin.succ_injective _ (t.injective e))
    · exact hl2 (Fin.succ_injective _ (t.injective e))
  -- strict distances at the closed vertices
  have hltA := lt_third_of_mem_n2 hn (hQ.noTie (Fin.succ_ne_zero a)) huA
  have hltA3 := lt_third_of_mem_n2 hn
    (hQ.noTie (i := a.succ) (j := (2 : Fin 3).succ) (fun e => ha (Fin.succ_injective _ e))) h3A
  have hlt3 := lt_third_of_mem_n2 hn (hQ.noTie (Fin.succ_ne_zero 2)) hu3
  have hlt3A := lt_third_of_mem_n2 hn
    (hQ.noTie (i := (2 : Fin 3).succ) (j := a.succ) (fun e => ha (Fin.succ_injective _ e).symm)) hA3
  rw [hT, hQ.rho] at hltA hlt3
  rw [hT, hQ.lam] at hltA3 hlt3A
  -- classes at `x_a`
  have hclsA : b.cls a = .Cl ∨ b.cls a = .M := by
    rcases hc : b.cls a with _ | _ | _ | _ | _
    · have := hF.clsA a hc; linarith
    · exact absurd (hadm.classB_ok a hc).1 ha
    · have h1 := hF.clsO a hc
      have h2 := muC_le_two (ξ1 := ξ1) (ξ2 := ξ2) ha
      have h3 : D * ClaimBox.muC ξ1 ξ2 a ≤
          D * max (ClaimBox.rhoC ξ1 ξ2 a) (ClaimBox.lamC ξ1 ξ2 2 a) :=
        mul_le_mul_of_nonneg_left h2 hD.le
      rw [lamC_symm] at h3
      rcases le_total (ClaimBox.rhoC ξ1 ξ2 a) (ClaimBox.lamC ξ1 ξ2 a 2) with h4 | h4
      · rw [max_eq_right h4] at h3; linarith
      · rw [max_eq_left h4] at h3; linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcls3 : b.cls 2 = .Cl ∨ b.cls 2 = .M := by
    rcases hc : b.cls 2 with _ | _ | _ | _ | _
    · have := hF.clsA 2 hc; linarith
    · have h1 : third d (t (2 : Fin 3).succ) = d (t (2 : Fin 3).succ) (t 0) := by
        rw [hT, hQ.rho, rhoC_two, mul_one]; exact hF.clsB 2 hc
      exact absurd hu3 (notMem_n2_of_third_le hn (hQ.noTie (Fin.succ_ne_zero 2)) h1.le)
    · have h1 := hF.clsO 2 hc
      have h2 := muC_two_le (ξ1 := ξ1) (ξ2 := ξ2) ha
      have h3 : D * ClaimBox.muC ξ1 ξ2 2 ≤
          D * max (ClaimBox.rhoC ξ1 ξ2 2) (ClaimBox.lamC ξ1 ξ2 a 2) :=
        mul_le_mul_of_nonneg_left h2 hD.le
      rw [lamC_symm] at h3
      rcases le_total (ClaimBox.rhoC ξ1 ξ2 2) (ClaimBox.lamC ξ1 ξ2 2 a) with h4 | h4
      · rw [max_eq_right h4] at h3; linarith
      · rw [max_eq_left h4] at h3; linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- nearest star points
  have hNS1 : ClaimBox.NearStar ξ1 ξ2 a 2 := by
    refine ⟨Ne.symm ha, fun l hla => ?_⟩
    by_cases hl2 : l = 2
    · subst hl2; exact le_rfl
    · have hle := le_of_mem_n2 h3A (hnotA _ (hother l hla hl2))
        (fun e => hla (Fin.succ_injective _ (t.injective e)))
      rw [hQ.lam, hQ.lam] at hle
      have := le_of_mul_le_mul_left hle hD
      rw [lamC_symm ξ1 ξ2 2 a, lamC_symm ξ1 ξ2 l a]
      exact this
  have hNS2 : ClaimBox.NearStar ξ1 ξ2 2 a := by
    refine ⟨ha, fun l hl2 => ?_⟩
    by_cases hla : l = a
    · subst hla; exact le_rfl
    · have hle := le_of_mem_n2 hA3 (hnot3 _ (hother l hla hl2))
        (fun e => hl2 (Fin.succ_injective _ (t.injective e)))
      rw [hQ.lam, hQ.lam] at hle
      have := le_of_mul_le_mul_left hle hD
      rw [lamC_symm ξ1 ξ2 a 2, lamC_symm ξ1 ξ2 l 2]
      exact this
  obtain ⟨hM1, hM2, hpair⟩ := hadm.partner_ok a ha hNS1 hNS2
  have e1 : b.cls a = .Cl := hclsA.resolve_right hM1
  have e2 : b.cls 2 = .Cl := hcls3.resolve_right hM2
  exact hpair e1 e2

/-- **Every partner of the claim is a partner of the box.** -/
theorem isPartner_of_mem_partners {κ c η : ℝ} {d : Fin n → Fin n → ℝ} {t : Tuple 3 n}
    {ξ1 ξ2 : Pt} {D : ℝ} {b : ClaimBox} {T : Fin 3 → ℝ} (hQ : Quad d t ξ1 ξ2 D)
    (hT : ∀ j, third d (t j.succ) = T j) (hF : BoxFacts κ c b ξ1 ξ2 η D T)
    (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D) {j k : Fin 3}
    (hk : t k.succ ∈ (sampleNear d).partners (t 0) (t j.succ)) : b.IsPartner j k := by
  classical
  obtain ⟨-, hkj, hor⟩ := NearData.mem_partners.mp hk
  have hjk : j ≠ k := fun e => hkj (by rw [e])
  by_cases hk2 : k = 2
  · subst hk2
    have hj2 : j ≠ 2 := hjk
    refine Or.inr (Or.inl ⟨rfl, hj2, ?_⟩)
    rcases hor with hS | ⟨-, h2⟩
    · exact pairF_of_famPlus hQ hT hF hadm hj2 hS
    · exact absurd h2 hQ.notMem_n2_zero
  · by_cases hj2 : j = 2
    · subst hj2
      refine Or.inr (Or.inr ⟨rfl, hk2, ?_⟩)
      rcases hor with hS | ⟨h2, -⟩
      · have hS' : ({t 0, t k.succ, t (2 : Fin 3).succ} : Finset (Fin n)) ∈
            (sampleNear d).famPlus := by
          have e : ({t 0, t (2 : Fin 3).succ, t k.succ} : Finset (Fin n)) =
              {t 0, t k.succ, t (2 : Fin 3).succ} := by
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [← e]; exact hS
        exact pairF_of_famPlus hQ hT hF hadm hk2 hS'
      · exact absurd h2 hQ.notMem_n2_zero
    · exact Or.inl ⟨hj2, hk2, hjk⟩

/-- **The claim on a box** (steps 1 to 5 of the proof of Proposition 5.12): on `DegE` and `QNT`
with the class and level conditions of an admissible box, `C(u) ≥ κDη`. -/
theorem le_claimTerm_box {κ c η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) {d : Fin n → Fin n → ℝ} {t : Tuple 3 n}
    {ξ1 ξ2 : Pt} {D : ℝ} {b : ClaimBox} {T : Fin 3 → ℝ} (hQ : Quad d t ξ1 ξ2 D)
    (hT : ∀ j, third d (t j.succ) = T j) (hF : BoxFacts κ c b ξ1 ξ2 η D T)
    (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D) :
    κ * D * η ≤ (sampleNear d).claimTerm (wPair κ c d) (t 0) := by
  classical
  have hD := hQ.pos
  have hB2 : ∀ j, b.cls j = .B → j = 2 := fun j h => (hadm.classB_ok j h).1
  have hne : ((sampleNear d).n3 (t 0)).Nonempty := by
    change (nearest d 3 (t 0)).Nonempty
    rw [hQ.n3_eq]
    exact ⟨t 1, Finset.mem_erase.mpr ⟨t.injective.ne (by decide),
      Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩⟩
  refine le_claimTerm (fun a b => excess_nonneg _ _ a b) hne fun p hp => ?_
  change p ∈ nearest d 3 (t 0) at hp
  rw [hQ.n3_eq] at hp
  obtain ⟨hp0, hpm⟩ := Finset.mem_erase.mp hp
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hpm
  have ha0 : a ≠ 0 := fun e => hp0 (by rw [e])
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ha0
  set sh := ClaimBox.shareOf j (b.cls j) with hsh
  have hsh0 : 0 < sh := hadm.share_pos j
  have hw : ∀ a b, wPair κ c d a b = max (κ * third d a + c / 2 + (κ * third d b + c / 2) -
      d a b) 0 := fun a b => rfl
  have h0 := hQ.third_zero
  -- the first inequality
  have hfirst : κ * D * η / sh ≤ κ * D + c / 2 + (κ * T j + c / 2) - D * ClaimBox.rhoC ξ1 ξ2 j :=
    level_ineq1 hκ hD hsh0 (hF.sigma_le j)
  have hw1 : κ * D * η / sh ≤ wPair κ c d (t 0) (t j.succ) := by
    rw [hw, h0, hT, hQ.dist_zero]
    exact hfirst.trans (le_max_left _ _)
  refine ⟨sh, hsh0, (share_eq_box hQ hT hF hB2 j).ge, hw1, fun p' hp' => ?_⟩
  -- the partners
  have hp'n3 : p' ∈ nearest d 3 (t 0) := (NearData.mem_partners.mp hp').1
  rw [hQ.n3_eq] at hp'n3
  obtain ⟨hp'0, hp'm⟩ := Finset.mem_erase.mp hp'n3
  obtain ⟨a', -, rfl⟩ := Finset.mem_map.mp hp'm
  have ha'0 : a' ≠ 0 := fun e => hp'0 (by rw [e])
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr ha'0
  have hpk := isPartner_of_mem_partners hQ hT hF hadm hp'
  have hU := hF.le_uPart j k hpk
  have hU' : T k ≤ D * (1 + (ClaimBox.lamC ξ1 ξ2 j k - ClaimBox.rhoC ξ1 ξ2 j) / κ - η / sh) := by
    simpa [ClaimBox.uPart, hsh] using hU
  have h2 := level_ineq2 (c := c) (T := T j) hκ hD hsh0 hU'
  rw [hw, hw, h0, hT, hT, hQ.dist_zero, hQ.lam, max_eq_left (le_trans
    (div_nonneg (mul_nonneg (mul_nonneg hκ.le hD.le) hη) hsh0.le) hfirst)]
  refine max_le (by linarith) (by linarith)

end ClaimS4

end

end TSPConstantL2
