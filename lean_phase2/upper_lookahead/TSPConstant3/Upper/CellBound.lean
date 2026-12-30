/-
Lookahead package (task B1, 16 December 2026): condition (E) of Definition 5 for the costs of the S1
family (Lemma Y1.9 of `THEOREM_Y1_v2.md`): `kappaBar` of the span's sub-grid bounds the expected
length of an edge between two height classes (phase-1 `kappaBar_isEdgeBound`), and `kappaBarF` bounds
it for an edge to the fine cell of the leaving height, whose law is the uniform mixture of the laws
on its `m / r` sub-intervals.

* `edgeBound_two`: phase-1 Lemma 9.6 (`kappaBar_isEdgeBound`) with the far height in a second grid
  `H` cut by a second sub-grid `S2` (the proof of `kappaBar_isEdgeBound` with `S2` at the far end).
* `fine_hSubMid`, `fine_hSubVar`: for an equal class grid and `r ∣ m`, the sub-interval `v` of the
  fine cell `b''` (the fine grid of `r Ny` cells cut into `m / r` parts by `equalSubGrid`) has the
  midpoint and variance of the sub-interval `fineSub S r b'' v` of the class `fineClass r b''`.
* `fine_edgeBound`: `kappaBarF` bounds the edge to a fine cell.
* `cell_edgeBound_lt`, `cell_edgeBound_fine`: the two cases with the height grids of the schedule
  transported to the class grid and the fine grid (`subst`, no rewriting inside a cell type).
-/
import TSPConstant3.Upper.LookFacts
import TSPConstant.Upper.EdgeBound

open MeasureTheory ProbabilityTheory Set Real

namespace TSPConstant3

open TSPConstant

namespace LookData

variable {D : LookData}

/-- `cellMod` is the identity on an index below the modulus. -/
theorem cellMod_eq_mk {N n : ℕ} (hn : 0 < n) (x : Fin N) (h : x.val < n) :
    cellMod n hn x = ⟨x.val, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

open WP_U1 in
/-- Phase-1 Lemma 9.6 with the far height in a second grid `H` with the sub-grid `S2`: the
expected length of the edge is at most the Jensen sum over the gap sub-classes of `S`, the `m`
sub-intervals of the near class `b` and the `S2.m` sub-intervals of the far class `b2`. -/
theorem edgeBound_two {G H : StripGrid} (S : SubGrid G) (S2 : SubGrid H) (k : ℕ)
    (gs : Fin k → Fin G.Ng) (b : Fin G.Ny) (b2 : Fin H.Ny) :
    ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
          ((G.heightClassLaw b).prod (H.heightClassLaw b2))) ≤
      ENNReal.ofReal (∑ i : (l : Fin k) → Fin (S.nSub (gs l)), ∑ u : Fin S.m, ∑ v : Fin S2.m,
        (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * (S2.m : ℝ)) *
          Real.sqrt ((∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
            (S.hSubMid b u - S2.hSubMid b2 v) ^ 2 + S.hSubVar b + S2.hSubVar b2)) := by
  have hGP : IsProbabilityMeasure G.gapLaw := isProbabilityMeasure_gapLaw G
  have hcl : ∀ a, IsFiniteMeasure (G.gapClassLaw a) := fun a => by
    unfold StripGrid.gapClassLaw
    infer_instance
  have hhl : ∀ c, IsFiniteMeasure (G.heightClassLaw c) := fun c => by
    unfold StripGrid.heightClassLaw
    infer_instance
  have hhl2 : ∀ c, IsFiniteMeasure (H.heightClassLaw c) := fun c => by
    unfold StripGrid.heightClassLaw
    infer_instance
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have hm2 : (0 : ℝ) < S2.m := Nat.cast_pos.mpr S2.m_pos
  have homega : ∀ a i, 0 ≤ S.omega a i := fun a i => ENNReal.toReal_nonneg
  have hsubVar : ∀ a i, 0 ≤ S.subVar a i := fun a i => integral_nonneg fun x => sq_nonneg _
  have hhv : ∀ c, 0 < S.hSubVar c := fun c => by
    have := heightClass_width_pos G c
    unfold SubGrid.hSubVar
    positivity
  have hhv2 : ∀ c, 0 < S2.hSubVar c := fun c => by
    have := heightClass_width_pos H c
    unfold SubGrid.hSubVar
    positivity
  -- the gaps: a mixture over the sub-classes `J`
  have hpi : (Measure.pi fun l => G.gapClassLaw (gs l)) =
      ∑ J : (l : Fin k) → Fin (S.nSub (gs l)),
        (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) •
          Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l)) :=
    pi_eq_sum_smul_pi _ (fun l i => G.gapClassLaw (gs l) (S.subSet (gs l) i))
      (fun l i => cond G.gapLaw (S.subSet (gs l) i)) fun l => gapClassLaw_eq_sum S (gs l)
  rw [hpi, prod_sum_smul_left _ _ _ _, lintegral_finsetSum_measure]
  rw [ENNReal.ofReal_sum_of_nonneg fun J _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (div_nonneg (Finset.prod_nonneg fun l _ =>
      homega _ _) (by positivity)) (Real.sqrt_nonneg _)]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mixture _ _ _ _ _
    (fun u => cond volume (hSubSet S b u)) (fun v => cond volume (hSubSet S2 b2 v))
    (heightClassLaw_eq_sum S b) (heightClassLaw_eq_sum S2 b2)]
  by_cases hJ : ∀ l, G.gapLaw (S.subSet (gs l) (J l)) ≠ 0
  · have : ∀ l, IsProbabilityMeasure (cond G.gapLaw (S.subSet (gs l) (J l))) := fun l =>
      cond_isProbabilityMeasure (hJ l)
    have hcell : ∀ u v,
        ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
            ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
            ∂((Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l))).prod
              ((cond volume (hSubSet S b u)).prod (cond volume (hSubSet S2 b2 v)))) ≤
          ENNReal.ofReal (Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 +
            ∑ l, S.subVar (gs l) (J l) + (S.hSubMid b u - S2.hSubMid b2 v) ^ 2 + S.hSubVar b +
              S2.hSubVar b2)) := by
      intro u v
      obtain ⟨hP₁, hM₁, hm₁, hv₁⟩ := hSubSet_moments S b u
      obtain ⟨hP₂, hM₂, hm₂, hv₂⟩ := hSubSet_moments S2 b2 v
      have hpos : 0 < (∑ l, S.subMean (gs l) (J l)) ^ 2 + ∑ l, S.subVar (gs l) (J l) +
          (S.hSubMid b u - S2.hSubMid b2 v) ^ 2 + S.hSubVar b + S2.hSubVar b2 := by
        have h1 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hsubVar (gs l) (J l)
        have h2 := hhv b
        have h3 := hhv2 b2
        positivity
      exact lintegral_sqrt_edge_le (fun l => cond G.gapLaw (S.subSet (gs l) (J l)))
        (cond volume (hSubSet S b u)) (cond volume (hSubSet S2 b2 v))
        (fun l => memLp_id_cond_gapLaw G (hJ l)) hM₁ hM₂ _ _ _ _ _ _ (fun l => rfl)
        (fun l => variance_cond_gapLaw S (gs l) (J l)) hm₁ hm₂ hv₁ hv₂ hpos
    have hw : ∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l)) =
        ENNReal.ofReal (∏ l, S.omega (gs l) (J l)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun l _ => homega _ _]
      exact Finset.prod_congr rfl fun l _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    calc (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) *
          ∑ u, ∑ v, ENNReal.ofReal (1 / S.m) * ENNReal.ofReal (1 / S2.m) *
            ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
              ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
              ∂((Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l))).prod
                ((cond volume (hSubSet S b u)).prod (cond volume (hSubSet S2 b2 v))))
        ≤ (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) *
          ∑ u, ∑ v, ENNReal.ofReal (1 / S.m) * ENNReal.ofReal (1 / S2.m) *
            ENNReal.ofReal (Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 +
              ∑ l, S.subVar (gs l) (J l) + (S.hSubMid b u - S2.hSubMid b2 v) ^ 2 +
                S.hSubVar b + S2.hSubVar b2)) := by
          gcongr with u _ v _
          exact hcell u v
      _ = ENNReal.ofReal (∑ u, ∑ v, (∏ l, S.omega (gs l) (J l)) / ((S.m : ℝ) * (S2.m : ℝ)) *
            Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 + ∑ l, S.subVar (gs l) (J l) +
              (S.hSubMid b u - S2.hSubMid b2 v) ^ 2 + S.hSubVar b + S2.hSubVar b2)) := by
          have hprod : 0 ≤ ∏ l, S.omega (gs l) (J l) := Finset.prod_nonneg fun l _ => homega _ _
          rw [hw, ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
            mul_nonneg (div_nonneg hprod (by positivity)) (Real.sqrt_nonneg _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
            mul_nonneg (div_nonneg hprod (by positivity)) (Real.sqrt_nonneg _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / S.m),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / S.m * (1 / S2.m)),
            ← ENNReal.ofReal_mul hprod]
          congr 1
          ring
  · push Not at hJ
    obtain ⟨l, hl⟩ := hJ
    have h0 : G.gapClassLaw (gs l) (S.subSet (gs l) (J l)) = 0 := cond_absolutelyContinuous hl
    rw [Finset.prod_eq_zero (Finset.mem_univ l) h0, zero_mul]
    exact zero_le

/-- The `t` of the equal grid `eqGridOf G n`. -/
theorem eqGridOf_t (G : StripGrid) (n : ℕ) (hn : 0 < n) (b : Fin (n + 1)) :
    (eqGridOf G n hn).t b = ((b : ℕ) : ℝ) * G.h / (n : ℝ) := rfl

/-- The midpoint of the sub-interval `v` of the fine cell `b''` (the fine grid cut into `m / r`
parts) is the midpoint of the sub-interval `fineSub S r b'' v` of the class of `b''`. -/
theorem fine_hSubMid (G : StripGrid)
    (hG : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * G.h / G.Ny) (S : SubGrid G) (r : ℕ)
    (hr : 0 < r) (hdvd : r ∣ S.m) (hM : 0 < S.m / r) (b'' : Fin (r * G.Ny))
    (v : Fin (S.m / r)) :
    (equalSubGrid G.h G.h_pos G.Ng (r * G.Ny) G.Ng_pos (Nat.mul_pos hr G.Ny_pos) (S.m / r) 0
        hM).hSubMid b'' v = S.hSubMid (fineClass r b'') (fineSub S r b'' v) := by
  have hm : (S.m : ℝ) = (r : ℝ) * ((S.m / r : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hb : ((b''.val : ℕ) : ℝ) = (r : ℝ) * ((b''.val / r : ℕ) : ℝ) + ((b''.val % r : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hNy : (G.Ny : ℝ) ≠ 0 := by exact_mod_cast G.Ny_pos.ne'
  have hM' : ((S.m / r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  show (eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).t b''.castSucc +
      (((v : ℕ) : ℝ) + 1 / 2) * ((eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).t b''.succ -
        (eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).t b''.castSucc) / ((S.m / r : ℕ) : ℝ) =
    G.t (fineClass r b'').castSucc + ((((fineSub S r b'' v) : ℕ) : ℝ) + 1 / 2) *
      (G.t (fineClass r b'').succ - G.t (fineClass r b'').castSucc) / (S.m : ℝ)
  rw [eqGridOf_t, eqGridOf_t, hG, hG]
  simp only [Fin.val_castSucc, Fin.val_succ, fineClass, fineSub]
  push_cast
  rw [hm, hb]
  field_simp
  ring

/-- The variance of a sub-interval of the fine cell `b''` is the variance of a sub-interval of the
class of `b''`. -/
theorem fine_hSubVar (G : StripGrid)
    (hG : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * G.h / G.Ny) (S : SubGrid G) (r : ℕ)
    (hr : 0 < r) (hdvd : r ∣ S.m) (hM : 0 < S.m / r) (b'' : Fin (r * G.Ny)) :
    (equalSubGrid G.h G.h_pos G.Ng (r * G.Ny) G.Ng_pos (Nat.mul_pos hr G.Ny_pos) (S.m / r) 0
        hM).hSubVar b'' = S.hSubVar (fineClass r b'') := by
  have hm : (S.m : ℝ) = (r : ℝ) * ((S.m / r : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hNy : (G.Ny : ℝ) ≠ 0 := by exact_mod_cast G.Ny_pos.ne'
  have hM' : ((S.m / r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  show ((eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).t b''.succ -
        (eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).t b''.castSucc) ^ 2 /
        (12 * ((S.m / r : ℕ) : ℝ) ^ 2) =
    (G.t (fineClass r b'').succ - G.t (fineClass r b'').castSucc) ^ 2 / (12 * (S.m : ℝ) ^ 2)
  rw [eqGridOf_t, eqGridOf_t, hG, hG]
  simp only [Fin.val_castSucc, Fin.val_succ, fineClass]
  push_cast
  rw [hm]
  field_simp
  ring

/-- **`kappaBarF` bounds the edge to a fine cell**: the law of the far height is uniform on the
fine cell `b''`, the uniform mixture of the laws on its `m / r` sub-intervals, which are the
sub-intervals `fineSub S r b'' v` of its class. -/
theorem fine_edgeBound (G : StripGrid)
    (hG : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * G.h / G.Ny) (S : SubGrid G) (r : ℕ)
    (hr : 0 < r) (hdvd : r ∣ S.m) (k : ℕ) (gs : Fin k → Fin G.Ng) (b : Fin G.Ny)
    (b'' : Fin (r * G.Ny)) :
    ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
          ((G.heightClassLaw b).prod
            ((eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos)).heightClassLaw b''))) ≤
      ENNReal.ofReal (kappaBarF S r k gs b b'') := by
  have hM : 0 < S.m / r := Nat.div_pos (Nat.le_of_dvd S.m_pos hdvd) hr
  refine (edgeBound_two S (equalSubGrid G.h G.h_pos G.Ng (r * G.Ny) G.Ng_pos
    (Nat.mul_pos hr G.Ny_pos) (S.m / r) 0 hM) k gs b b'').trans_eq (congrArg ENNReal.ofReal ?_)
  unfold kappaBarF
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  have hm2 : (((equalSubGrid G.h G.h_pos G.Ng (r * G.Ny) G.Ng_pos (Nat.mul_pos hr G.Ny_pos)
      (S.m / r) 0 hM).m : ℕ) : ℝ) = ((S.m / r : ℕ) : ℝ) := rfl
  rw [fine_hSubMid G hG S r hr hdvd hM b'' v, fine_hSubVar G hG S r hr hdvd hM b'', hm2]

/-- The case `j < w`: both height grids are the class grid. -/
theorem cell_edgeBound_lt (G : StripGrid) (S : SubGrid G) (k : ℕ) (gs : Fin k → Fin G.Ng)
    (G1 G2 : StripGrid) (h1 : G1 = G) (h2 : G2 = G) (x : Fin G1.Ny) (y : Fin G2.Ny) :
    ∫⁻ z : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l) ^ 2 + (z.2.1 - z.2.2) ^ 2))
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
          ((G1.heightClassLaw x).prod (G2.heightClassLaw y))) ≤
      ENNReal.ofReal (kappaBar S k gs (cellMod G.Ny G.Ny_pos x) (cellMod G.Ny G.Ny_pos y)) := by
  subst G1 G2
  rw [cellMod_eq_mk _ x x.isLt, cellMod_eq_mk _ y y.isLt]
  exact kappaBar_isEdgeBound S k gs _ _

/-- The case `j = w`: the near height grid is the class grid, the far one the fine grid. -/
theorem cell_edgeBound_fine (G : StripGrid)
    (hG : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * G.h / G.Ny) (S : SubGrid G) (r : ℕ)
    (hr : 0 < r) (hdvd : r ∣ S.m) (k : ℕ) (gs : Fin k → Fin G.Ng)
    (G1 G2 : StripGrid) (h1 : G1 = G) (h2 : G2 = eqGridOf G (r * G.Ny) (Nat.mul_pos hr G.Ny_pos))
    (x : Fin G1.Ny) (y : Fin G2.Ny) :
    ∫⁻ z : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l) ^ 2 + (z.2.1 - z.2.2) ^ 2))
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
          ((G1.heightClassLaw x).prod (G2.heightClassLaw y))) ≤
      ENNReal.ofReal (kappaBarF S r k gs (cellMod G.Ny G.Ny_pos x)
        (cellMod (r * G.Ny) (Nat.mul_pos hr G.Ny_pos) y)) := by
  subst G1 G2
  rw [cellMod_eq_mk _ x x.isLt, cellMod_eq_mk (n := r * G.Ny) _ y y.isLt]
  exact fine_edgeBound G hG S r hr hdvd k gs _ _

/-- **Condition (E) for the costs of the family**, for a problem whose classes are an equal grid
(`Represents`) and whose sub-grids have an `m` divisible by `r`. -/
theorem isCellEdgeBound_toRev {Y : TSPCheck3.Upper.YInst} (hY : RepresentsY Y D)
    (hdvd : ∀ k, D.r ∣ (D.sub k).m) : D.toRev.IsCellEdgeBound := by
  intro e κ
  have hj : e.1.2.val ≤ D.Q0.w := Nat.lt_succ_iff.mp e.1.2.isLt
  have hij : e.1.1.val < e.1.2.val := e.2
  show _ ≤ ENNReal.ofReal (D.cost e κ)
  unfold cost
  dsimp only
  split_ifs with hlt
  · refine cell_edgeBound_lt D.Q0.G _ _ _ _ _ ?_ ?_ _ _
    · exact D.Gy_mid _ (by show 1 ≤ 1 + e.1.1.val; omega)
        (by show 1 + e.1.1.val ≤ D.Q0.w; omega)
    · exact D.Gy_mid _ (by show 1 ≤ 1 + e.1.2.val; omega)
        (by show 1 + e.1.2.val ≤ D.Q0.w; omega)
  · refine cell_edgeBound_fine D.Q0.G hY.base.t_eq _ D.r D.r_pos (hdvd _) _ _ _ _ ?_ ?_ _ _
    · exact D.Gy_mid _ (by show 1 ≤ 1 + e.1.1.val; omega)
        (by show 1 + e.1.1.val ≤ D.Q0.w; omega)
    · exact D.Gy_last _ (by show 1 + e.1.2.val = D.Q0.w + 1; omega)

end LookData

end TSPConstant3
