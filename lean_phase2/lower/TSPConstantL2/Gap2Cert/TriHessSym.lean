/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriHessGrad
import TSPConstantL2.Gap2Cert.TriHessVert

/-!
# G12 (iii): the raw Hessian of the certificate is symmetric

* `vert_pair_sym`: at one breakpoint, the antisymmetric part of the two vertex terms is
  `-Σᵢ κₘᵢ ωᵢ(u, w)` (the vertex identity `vert_sym`);
* `hR_bil`: the bilinear form of `hR` in row block `i` is a sum of vertex terms `Tv` plus a part
  symmetric in `u` and `w`;
* **`hR_symm`**: on a configuration with the facts of the certificate, `hR` is symmetric, because the
  `ωᵢ` terms cancel by `Σₘ κₘᵢ = 0` (`sum_coef`).
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 crPair crSign ArrData coefI vPartner vSign pairIs)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The partner and sign of the two discs of a crossing. -/
theorem pair_facts {c : Fin 6} {a b : Fin 3} (hab : a ≠ b) (hp : pairIs c a b = true) :
    vPartner c a = b ∧ vPartner c b = a ∧ (vSign c b : ℝ) = -(vSign c a : ℝ) ∧
      (a = (crPair c).1 ∨ a = (crPair c).2) := by
  unfold pairIs at hp
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with h | h
  · refine ⟨by simp [vPartner, h], by simp [vPartner, h, Ne.symm hab], ?_, Or.inl (by rw [h])⟩
    unfold vSign
    rw [h]
    simp only [Ne.symm hab, ite_true, ite_false]
    push_cast
    ring
  · refine ⟨by simp [vPartner, h, hab], by simp [vPartner, h], ?_, Or.inr (by rw [h])⟩
    unfold vSign
    rw [h]
    simp only [hab, ite_true, ite_false]
    push_cast
    ring

/-- The coefficients of a breakpoint between two different discs. -/
theorem coef_ab {D : ArrData α} {m : ℕ} (hab : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0) :
    (coefI D m (D.idx.getD m 0) : ℝ) = 1 ∧ (coefI D m (D.idx.getD (m + 1) 0) : ℝ) = -1 ∧
      ∀ i, i ≠ D.idx.getD m 0 → i ≠ D.idx.getD (m + 1) 0 → (coefI D m i : ℝ) = 0 := by
  refine ⟨?_, ?_, fun i h1 h2 => ?_⟩
  · unfold coefI; rw [if_neg hab, if_pos rfl]; norm_num
  · unfold coefI; rw [if_neg hab, if_neg (Ne.symm hab), if_pos rfl]; norm_num
  · unfold coefI; rw [if_neg hab, if_neg h1, if_neg h2]; norm_num

/-- **One breakpoint**: `Σᵢ κₘᵢ (Tvᵢ(u, w) - Tvᵢ(w, u) + ωᵢ(u, w)) = 0`. -/
theorem vert_pair_sym (X u w : V9 ℝ) (D : ArrData α) (m : ℕ)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) :
    ∑ i, (coefI D m i : ℝ) *
      ((Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w -
        Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w u) + om i u w) = 0 := by
  by_cases hab : D.idx.getD m 0 = D.idx.getD (m + 1) 0
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : coefI D m i = 0 := by unfold coefI; rw [if_pos hab]
    rw [h0]; simp
  obtain ⟨k1, k2, k0⟩ := coef_ab hab
  obtain ⟨hpa, hpb, hsb, hia⟩ := pair_facts hab (hpair hab)
  rw [Fintype.sum_eq_add _ _ hab (fun i hi => by rw [k0 i hi.1 hi.2, zero_mul]), k1, k2, hpa, hpb,
    hsb]
  have hca := cross_ij (hcr (D.brk.getD m 0)) hia
  rw [hpa] at hca
  have hσ : (vSign (D.brk.getD m 0) (D.idx.getD m 0) : ℝ) ^ 2 = 1 := by
    rcases vSign_cases (D.brk.getD m 0) (D.idx.getD m 0) with e | e <;> rw [e] <;> norm_num
  linear_combination vert_sym X u w hσ hca

theorem gT0_eq {X : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) (i : Fin 3) :
    gT X zx zy D i 0 = ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
      pvy X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) := by
  unfold gT
  rw [if_pos rfl]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases h0 : coefI D m i = 0
  · rw [h0]; simp
  · congr 1
    exact (vert_rel (hcr _) (pair_of_coef h0 (hpair m (Finset.mem_range.mp hm)))).2

theorem gT1_eq {X : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true) (i : Fin 3) :
    gT X zx zy D i 1 = -∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
      pvx X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) := by
  unfold gT
  rw [if_neg (by decide), if_pos rfl]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases h0 : coefI D m i = 0
  · rw [h0]; simp
  · congr 1
    exact (vert_rel (hcr _) (pair_of_coef h0 (hpair m (Finset.mem_range.mp hm)))).1

theorem wR_0 (X : V9 ℝ) (D : ArrData α) (m : ℕ) (i : Fin 3) :
    wR X D m i 0 = pvx X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) / X.rr i := by
  unfold wR; rw [if_pos rfl]
theorem wR_1 (X : V9 ℝ) (D : ArrData α) (m : ℕ) (i : Fin 3) :
    wR X D m i 1 = pvy X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) / X.rr i := by
  unfold wR; rw [if_neg (by decide), if_pos rfl]
theorem wR_2 (X : V9 ℝ) (D : ArrData α) (m : ℕ) (i : Fin 3) : wR X D m i 2 = 1 := by
  unfold wR; rw [if_neg (by decide), if_neg (by decide)]

/-- **The bilinear form of `hR` in row block `i`.** -/
theorem hR_bil {X : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (u w : V9 ℝ) (i : Fin 3) :
    ∑ c, u.ent i c * ∑ i', ∑ c', hR X zx zy D i c i' c' * w.ent i' c' =
      ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w +
        u.ent i 2 * w.ent i 2 * gT X zx zy D i 2 / X.rr i := by
  simp only [hR_dot]
  rw [Fin.sum_univ_three, gT0_eq hcr hpair, gT1_eq hcr hpair]
  have hs : ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
      Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w =
      ∑ m ∈ Finset.range D.brk.length,
        (u.ent i 0 * X.rr i * ((coefI D m i : ℝ) * (wR X D m i 0 *
            dlin X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w)) +
          u.ent i 0 * w.rr i / X.rr i * ((coefI D m i : ℝ) *
            pvy X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i)) +
          u.ent i 1 * X.rr i * ((coefI D m i : ℝ) * (wR X D m i 1 *
            dlin X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w)) +
          -(u.ent i 1 * w.rr i / X.rr i) * ((coefI D m i : ℝ) *
            pvx X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i)) +
          u.ent i 2 * X.rr i * ((coefI D m i : ℝ) * (wR X D m i 2 *
            dlin X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w))) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wR_0, wR_1, wR_2]
    unfold Tv
    simp only [V9.cx, V9.cy, V9.rr]
    ring
  rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp only [V9.rr]
  ring

/-- **The bilinear form of `hR` is symmetric.** -/
theorem hR_bil_symm {X : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (u w : V9 ℝ) :
    ∑ i, ∑ c, u.ent i c * ∑ i', ∑ c', hR X zx zy D i c i' c' * w.ent i' c' =
      ∑ i, ∑ c, w.ent i c * ∑ i', ∑ c', hR X zx zy D i c i' c' * u.ent i' c' := by
  simp only [hR_bil hcr hpair]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have e : ∀ i, (∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w +
        u.ent i 2 * w.ent i 2 * gT X zx zy D i 2 / X.rr i) -
      (∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w u +
        w.ent i 2 * u.ent i 2 * gT X zx zy D i 2 / X.rr i) =
      ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
        ((Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w -
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w u) + om i u w) -
      om i u w * ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) := by
    intro i
    have h1 : ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
        ((Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w -
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w u) + om i u w) =
        ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) u w -
        ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) *
          Tv X i (vPartner (D.brk.getD m 0) i) (vSign (D.brk.getD m 0) i) w u +
        om i u w * ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h1]
    ring
  have hc : ∀ i, ∑ m ∈ Finset.range D.brk.length, (coefI D m i : ℝ) = 0 := fun i => sum_coef D i hI
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_comm,
    Finset.sum_eq_zero fun m hm => vert_pair_sym X u w D m hcr (hpair m (Finset.mem_range.mp hm))]
  simp [hc]

theorem basis_dot' (g : Fin 3 → Fin 3 → ℝ) (i c : Fin 3) :
    ∑ i', ∑ c', (V9.ofFn fun a b => if a = i ∧ b = c then (1 : ℝ) else 0).ent i' c' * g i' c' =
      g i c := by
  simp only [ent_ofFn]
  fin_cases i <;> fin_cases c <;> simp [Fin.sum_univ_three]

/-- **The raw Hessian is symmetric** on a configuration with the facts of the certificate. -/
theorem hR_symm {X : V9 ℝ} {zx zy : ℝ} {D : ArrData α}
    (hI : D.idx.getD 0 0 = D.idx.getD D.brk.length 0)
    (hcr : ∀ c : Fin 6,
      Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    (hpair : ∀ m < D.brk.length, D.idx.getD m 0 ≠ D.idx.getD (m + 1) 0 →
      pairIs (D.brk.getD m 0) (D.idx.getD m 0) (D.idx.getD (m + 1) 0) = true)
    (i c i' c' : Fin 3) : hR X zx zy D i c i' c' = hR X zx zy D i' c' i c := by
  have h := hR_bil_symm (zx := zx) (zy := zy) hI hcr hpair
    (V9.ofFn fun a b => if a = i ∧ b = c then (1 : ℝ) else 0)
    (V9.ofFn fun a b => if a = i' ∧ b = c' then (1 : ℝ) else 0)
  have e1 : ∀ (v : V9 ℝ) (j d : Fin 3),
      ∑ a, ∑ b, (V9.ofFn fun a b => if a = j ∧ b = d then (1 : ℝ) else 0).ent a b *
        ∑ a', ∑ b', hR X zx zy D a b a' b' * v.ent a' b' =
      ∑ a', ∑ b', hR X zx zy D j d a' b' * v.ent a' b' := fun v j d =>
    basis_dot' (fun a b => ∑ a', ∑ b', hR X zx zy D a b a' b' * v.ent a' b') j d
  rw [e1, e1, basis_dot (fun a' b' => hR X zx zy D i c a' b'),
    basis_dot (fun a' b' => hR X zx zy D i' c' a' b')] at h
  exact h

end T3

end Gap2

end

end TSPConstantL2
