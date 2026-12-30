/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivDeriv
import TSPConstantL2.Gap2Cert.TriDerivCert

/-!
# G12 (iii): the partial derivatives of the three-disc area

* `countable_cos_eq`: `{φ : A cos φ + B sin φ = C}` is countable for `(A, B) ≠ 0`;
* `ae_dist_ne`: a circle `|q - o| = r` (`r > 0`) meets a circle `|q - c| = s` other than itself in a null
  set of angles;
* **`hasDerivAt_triArea_coord`**: if `rᵢ > 0` and circle `i` differs from the two other circles, the
  derivative of the area in the coordinate `(i, c)` is
  `gradT x i c = ∫_{(-π, π)} 1_{Dⱼ ∩ Dₖ}(cᵢ + rᵢ e(φ)) rᵢ (eᶜ · e(φ) + [c = 2]) dφ`.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheckL2.Gap2.Tri (V9 nxt prv)

/-! ## Null sets of angles -/

theorem countable_cos_eq {A B : ℝ} (h : A ≠ 0 ∨ B ≠ 0) (C : ℝ) :
    {φ : ℝ | A * Real.cos φ + B * Real.sin φ = C}.Countable := by
  set z : ℂ := ⟨A, B⟩ with hzdef
  have hz : z ≠ 0 := by
    intro h0
    rcases h with h | h
    · exact h (by simpa [hzdef] using congrArg Complex.re h0)
    · exact h (by simpa [hzdef] using congrArg Complex.im h0)
  set a := Complex.arg z
  set ρ := ‖z‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  have hc : Real.cos a = A / ρ := Complex.cos_arg hz
  have hs : Real.sin a = B / ρ := Complex.sin_arg z
  set c0 := C / ρ
  refine ((Set.countable_range (fun k : ℤ => a + Real.arccos c0 - 2 * k * Real.pi)).union
    (Set.countable_range (fun k : ℤ => a - Real.arccos c0 + 2 * k * Real.pi))).mono ?_
  intro φ hφ
  have hφ' : A * Real.cos φ + B * Real.sin φ = C := hφ
  have h1 : A * Real.cos φ + B * Real.sin φ = ρ * Real.cos (φ - a) := by
    rw [Real.cos_sub, hc, hs]
    field_simp
  have h2 : Real.cos (φ - a) = c0 := by
    rw [eq_div_iff hρ.ne', mul_comm, ← h1, hφ']
  have hb1 : -1 ≤ c0 := h2 ▸ Real.neg_one_le_cos _
  have hb2 : c0 ≤ 1 := h2 ▸ Real.cos_le_one _
  have h3 : Real.cos (φ - a) = Real.cos (Real.arccos c0) := by rw [Real.cos_arccos hb1 hb2, h2]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h3
  · exact Or.inl ⟨k, by simp only; linarith⟩
  · exact Or.inr ⟨k, by simp only; linarith⟩

/-- **A circle meets another circle in a null set of its angles.** -/
theorem ae_dist_ne {o c : Pt} {r s : ℝ} (hr : 0 < r) (h : o ≠ c ∨ r ≠ s) :
    ∀ᵐ φ ∂volume, euclidDist (rayPt o r φ) c ≠ s := by
  by_cases hoc : o = c
  · have hrs : r ≠ s := h.resolve_left (not_not.mpr hoc)
    refine Filter.Eventually.of_forall fun φ => ?_
    subst hoc
    rw [dist_rayPt o hr.le φ]
    exact hrs
  · have hw : o.1 - c.1 ≠ 0 ∨ o.2 - c.2 ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact hoc (Prod.ext (by linarith [hne.1]) (by linarith [hne.2]))
    have hA : 2 * r * (o.1 - c.1) ≠ 0 ∨ 2 * r * (o.2 - c.2) ≠ 0 := by
      rcases hw with hw | hw
      · exact Or.inl (mul_ne_zero (by positivity) hw)
      · exact Or.inr (mul_ne_zero (by positivity) hw)
    have hcnt := countable_cos_eq hA (s ^ 2 - (o.1 - c.1) ^ 2 - (o.2 - c.2) ^ 2 - r ^ 2)
    filter_upwards [hcnt.ae_notMem volume] with φ hφ heq
    apply hφ
    show 2 * r * (o.1 - c.1) * Real.cos φ + 2 * r * (o.2 - c.2) * Real.sin φ =
      s ^ 2 - (o.1 - c.1) ^ 2 - (o.2 - c.2) ^ 2 - r ^ 2
    unfold euclidDist BHHBounds.sqDist rayPt at heq
    have hX : 0 ≤ (o.1 + r * Real.cos φ - c.1) ^ 2 + (o.2 + r * Real.sin φ - c.2) ^ 2 := by
      positivity
    have hsq := Real.sq_sqrt hX
    rw [heq] at hsq
    have := Real.sin_sq_add_cos_sq φ
    linear_combination (-1 : ℝ) * hsq - r ^ 2 * this

theorem continuous_dist_ray (o c : Pt) (φ : ℝ) :
    Continuous fun ρ => euclidDist (rayPt o ρ φ) c := by
  unfold euclidDist BHHBounds.sqDist rayPt
  fun_prop

/-- Off the two circles, the indicator of `Dⱼ ∩ Dₖ` is constant along the ray near `ρ = r`. -/
theorem ind_eventually_const {o cj ck : Pt} {r rj rk φ : ℝ}
    (hj : euclidDist (rayPt o r φ) cj ≠ rj) (hk : euclidDist (rayPt o r φ) ck ≠ rk) :
    ∀ᶠ ρ in 𝓝 r, (cdisk cj rj ∩ cdisk ck rk).indicator (1 : Pt → ℝ) (rayPt o ρ φ) =
      (cdisk cj rj ∩ cdisk ck rk).indicator 1 (rayPt o r φ) := by
  have tj := (continuous_dist_ray o cj φ).tendsto r
  have tk := (continuous_dist_ray o ck φ).tendsto r
  rcases lt_or_gt_of_ne hj with hj | hj
  · rcases lt_or_gt_of_ne hk with hk | hk
    · filter_upwards [tj.eventually_lt_const hj, tk.eventually_lt_const hk] with ρ h1 h2
      rw [indicator_of_mem (show rayPt o ρ φ ∈ cdisk cj rj ∩ cdisk ck rk from
          ⟨show euclidDist _ _ ≤ rj from h1.le, show euclidDist _ _ ≤ rk from h2.le⟩),
        indicator_of_mem (show rayPt o r φ ∈ cdisk cj rj ∩ cdisk ck rk from
          ⟨show euclidDist _ _ ≤ rj from hj.le, show euclidDist _ _ ≤ rk from hk.le⟩)]
      rfl
    · filter_upwards [tk.eventually_const_lt hk] with ρ h2
      rw [indicator_of_notMem (show rayPt o ρ φ ∉ cdisk cj rj ∩ cdisk ck rk from
          fun h => absurd (show euclidDist _ _ ≤ rk from h.2) (not_le.mpr h2)),
        indicator_of_notMem (show rayPt o r φ ∉ cdisk cj rj ∩ cdisk ck rk from
          fun h => absurd (show euclidDist _ _ ≤ rk from h.2) (not_le.mpr hk))]
  · filter_upwards [tj.eventually_const_lt hj] with ρ h1
    rw [indicator_of_notMem (show rayPt o ρ φ ∉ cdisk cj rj ∩ cdisk ck rk from
        fun h => absurd (show euclidDist _ _ ≤ rj from h.1) (not_le.mpr h1)),
      indicator_of_notMem (show rayPt o r φ ∉ cdisk cj rj ∩ cdisk ck rk from
        fun h => absurd (show euclidDist _ _ ≤ rj from h.1) (not_le.mpr hj))]

/-! ## The three-disc area in one coordinate -/

/-- `Dⱼ ∩ Dₖ` for `j = i + 1`, `k = i + 2`. -/
def Kof (x : V9 ℝ) (i : Fin 3) : Set Pt :=
  cdisk (csOf x (nxt i)) (x.rr (nxt i)) ∩ cdisk (csOf x (prv i)) (x.rr (prv i))

theorem Kof_0 (x : V9 ℝ) : Kof x 0 = cdisk (csOf x 1) (x.rr 1) ∩ cdisk (csOf x 2) (x.rr 2) := rfl
theorem Kof_1 (x : V9 ℝ) : Kof x 1 = cdisk (csOf x 2) (x.rr 2) ∩ cdisk (csOf x 0) (x.rr 0) := rfl
theorem Kof_2 (x : V9 ℝ) : Kof x 2 = cdisk (csOf x 0) (x.rr 0) ∩ cdisk (csOf x 1) (x.rr 1) := rfl

theorem triArea_eq_disc (x : V9 ℝ) (i : Fin 3) :
    triArea x = area (cdisk (csOf x i) (x.rr i) ∩ Kof x i) := by
  unfold triArea tri3
  congr 1
  fin_cases i
  · show _ = cdisk (csOf x 0) (x.rr 0) ∩ Kof x 0
    rw [Kof_0]; ext q; simp only [Set.mem_inter_iff]; tauto
  · show _ = cdisk (csOf x 1) (x.rr 1) ∩ Kof x 1
    rw [Kof_1]; ext q; simp only [Set.mem_inter_iff]; tauto
  · show _ = cdisk (csOf x 2) (x.rr 2) ∩ Kof x 2
    rw [Kof_2]; ext q; simp only [Set.mem_inter_iff]; tauto

theorem ent_ofFn9 {β : Type} (f : Fin 3 → Fin 3 → β) (i c : Fin 3) :
    (V9.ofFn f).ent i c = f i c := by
  fin_cases i <;> fin_cases c <;> rfl

/-- The configuration `x` with `s` added to the coordinate `(i, c)`. -/
def addE (x : V9 ℝ) (i c : Fin 3) (s : ℝ) : V9 ℝ :=
  V9.ofFn fun i' c' => if i' = i ∧ c' = c then x.ent i' c' + s else x.ent i' c'

/-- The unit vector of the centre coordinate `c` (`0` for the radius). -/
def eV (c : Fin 3) : Pt := if c.val = 0 then (1, 0) else if c.val = 1 then (0, 1) else (0, 0)

/-- `1` for the radius coordinate. -/
def eR (c : Fin 3) : ℝ := if c.val = 2 then 1 else 0

theorem csOf_addE_self (x : V9 ℝ) (i c : Fin 3) (s : ℝ) :
    csOf (addE x i c s) i = ((csOf x i).1 + s * (eV c).1, (csOf x i).2 + s * (eV c).2) := by
  unfold csOf addE eV V9.cx V9.cy
  rw [ent_ofFn9, ent_ofFn9]
  fin_cases c <;> simp

theorem rr_addE_self (x : V9 ℝ) (i c : Fin 3) (s : ℝ) :
    (addE x i c s).rr i = x.rr i + s * eR c := by
  unfold addE eR V9.rr
  rw [ent_ofFn9]
  fin_cases c <;> simp

theorem csOf_addE_ne (x : V9 ℝ) {i j : Fin 3} (h : j ≠ i) (c : Fin 3) (s : ℝ) :
    csOf (addE x i c s) j = csOf x j := by
  unfold csOf addE V9.cx V9.cy
  rw [ent_ofFn9, ent_ofFn9]
  simp [h]

theorem rr_addE_ne (x : V9 ℝ) {i j : Fin 3} (h : j ≠ i) (c : Fin 3) (s : ℝ) :
    (addE x i c s).rr j = x.rr j := by
  unfold addE V9.rr
  rw [ent_ofFn9]
  simp [h]

theorem nxt_ne (i : Fin 3) : nxt i ≠ i := by fin_cases i <;> decide

theorem prv_ne (i : Fin 3) : prv i ≠ i := by fin_cases i <;> decide

theorem Kof_addE (x : V9 ℝ) (i c : Fin 3) (s : ℝ) : Kof (addE x i c s) i = Kof x i := by
  unfold Kof
  rw [csOf_addE_ne x (nxt_ne i), csOf_addE_ne x (prv_ne i), rr_addE_ne x (nxt_ne i),
    rr_addE_ne x (prv_ne i)]

/-- **The partial derivative of the three-disc area**: `∫ 1_{Dⱼ ∩ Dₖ}(cᵢ + rᵢ e) rᵢ (eᶜ·e + [c = 2])`. -/
def gradT (x : V9 ℝ) (i c : Fin 3) : ℝ :=
  ∫ φ in Ioo (-Real.pi) Real.pi,
    (Kof x i).indicator 1 (rayPt (csOf x i) (x.rr i) φ) * x.rr i * (rayP (eV c) φ + eR c)

/-- Circle `i` differs from circle `j`. -/
def CircNe (x : V9 ℝ) (i j : Fin 3) : Prop := csOf x i ≠ csOf x j ∨ x.rr i ≠ x.rr j

/-- **The derivative of the area in the coordinate `(i, c)`** (`rᵢ > 0`, circle `i` different from
the two other circles). -/
theorem hasDerivAt_triArea_coord (x : V9 ℝ) (i c : Fin 3) (hr : 0 < x.rr i)
    (hj : CircNe x i (nxt i)) (hk : CircNe x i (prv i)) :
    HasDerivAt (fun s => triArea (addE x i c s)) (gradT x i c) 0 := by
  have e : (fun s => triArea (addE x i c s)) = fun s =>
      area (cdisk ((csOf x i).1 + s * (eV c).1, (csOf x i).2 + s * (eV c).2) (x.rr i + s * eR c) ∩
        Kof x i) := by
    funext s
    rw [triArea_eq_disc _ i, csOf_addE_self, rr_addE_self, Kof_addE]
  rw [e]
  refine hasDerivAt_area_move ((measurableSet_cdisk' _ _).inter (measurableSet_cdisk' _ _))
    (csOf x i) (eV c) hr (eR c) ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_dist_ne hr hj, ae_dist_ne hr hk] with φ h1 h2
  exact ind_eventually_const h1 h2

end T3

end Gap2

end

end TSPConstantL2
