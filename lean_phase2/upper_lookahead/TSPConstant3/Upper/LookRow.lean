/-
Lookahead package (task B1, 16 December 2026): the spur row of a decision configuration of the S1
family is the phase-1 row of the class configuration: the row exists exactly when the phase-1 row
exists (`rowY_eq_none`), and `R_J`, `Θ_J` are those of the phase-1 row (`RJY_eq`, `ThetaJY_eq`).
With `d = 2 ≤ w - 1` the row reads the classes of the heights of ages 1 and 2 and of the gaps of
ages 0 and 1, which the compatible decision configuration takes from the cell configuration and
the outcome.
-/
import TSPConstant3.Upper.LookFacts

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper TSPConstant.WP_U5

namespace LookData

variable {D : LookData}

/-! ## Helper lemmas -/

/-- A function of a `Fin` index takes the same value at two indices with equal values. -/
theorem lr_fin_congr {n : ℕ} {β : Sort*} (f : Fin n → β) {k l : ℕ} (hk : k < n) (hl : l < n)
    (h : k = l) : f ⟨k, hk⟩ = f ⟨l, hl⟩ := by
  subst h
  rfl

/-- `Finset.filter_congr` with the decidability instances read from the goal. -/
theorem lr_filter_congr {α : Type*} {p q : α → Prop} {ip : DecidablePred p}
    {iq : DecidablePred q} {s : Finset α} (H : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s :=
  Finset.filter_congr H

/-- The area of Definition 4 depends only on the piece width, the strip height, the sums of the
means and variances, the side distance and the height variance. -/
theorem lr_area_congr {A1 A2 H1 H2 M1 M2 V1 V2 O1 O2 T1 T2 θ : ℝ} (hA : A1 = A2) (hH : H1 = H2)
    (hM : M1 = M2) (hV : V1 = V2) (hO : O1 = O2) (hT : T1 = T2) :
    (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 A1 ∧ z.2 ∈ Icc 0 H1 ∧
      2 * Real.sqrt ((M1 + z.1) ^ 2 + V1 + (O1 + z.2) ^ 2 + T1) ≤ θ}).toReal =
    (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 A2 ∧ z.2 ∈ Icc 0 H2 ∧
      2 * Real.sqrt ((M2 + z.1) ^ 2 + V2 + (O2 + z.2) ^ 2 + T2) ≤ θ}).toReal := by
  subst hA hH hM hV hO hT
  rfl

/-- The left end of a height class lies in the class. -/
theorem lr_heightSet_left (G : StripGrid) (b : Fin G.Ny) : G.t b.castSucc ∈ G.heightSet b := by
  rw [StripGrid.heightSet, Set.mem_Ico]
  exact ⟨le_rfl, G.t_strictMono Fin.castSucc_lt_succ⟩

/-- If two indices have equal values, the height cells of `κ` at them have equal values. -/
theorem lr_kval_congr (κ : D.grids.DConf) {i j : Fin (D.grids.w + D.grids.Ly + 1)}
    (h : i.val = j.val) : (κ.1 i).val = (κ.1 j).val := by
  obtain rfl : i = j := Fin.ext h
  rfl

/-- A function of the height cell of `κ` at the index `j + 2` (age `j + 1 < w`): the grid there is
`Q0.G` and the cell is the class `(toP1 c).2 j`. -/
theorem lr_cell_fun {α : Sort*} (F : (G : StripGrid) → Fin G.Ny → α) {c : D.grids.Config}
    {κ : D.grids.DConf} (hc : D.grids.compat c κ) (j : ℕ) (hj : j + 1 < D.Q0.w)
    (I : Fin (D.grids.w + D.grids.Ly + 1)) (hI : I.val = j + 2) :
    F (D.grids.Gy I) (κ.1 I) = F D.Q0.G ((D.toP1 c).2 ⟨j, by omega⟩) := by
  have h1 : 1 ≤ I.val := by omega
  have h2 : I.val ≤ D.Q0.w := by omega
  have hG : D.grids.Gy I = D.Q0.G := D.Gy_mid I h1 h2
  have key : ∀ (G1 : StripGrid) (h : G1 = D.Q0.G) (x : Fin G1.Ny),
      F G1 x = F D.Q0.G ⟨x.val, lt_of_lt_of_eq x.isLt (congrArg StripGrid.Ny h)⟩ := by
    intro G1 h x
    subst h
    rfl
  refine (key _ hG (κ.1 I)).trans (congrArg (F D.Q0.G) (Fin.ext ?_))
  have e := congrArg Fin.val (height_eq hc (j + 1) hj)
  have e2 : (D.Q0.etaOf (D.toP1 c) (D.bOf κ) ⟨j + 1, by omega⟩).val =
      ((D.toP1 c).2 ⟨j, by omega⟩).val := by
    simp [SpurProblem.etaOf]
  have e3 : (κ.1 I).val = (κ.1 (D.grids.yIdx (j + 1) hj.le)).val :=
    lr_kval_congr κ (by show I.val = 1 + (j + 1); omega)
  have hlt : (κ.1 I).val < D.Q0.G.Ny := lt_of_lt_of_eq (κ.1 I).isLt (congrArg StripGrid.Ny hG)
  show (κ.1 I).val = ((D.toP1 c).2 ⟨j, by omega⟩).val
  rw [← e2, ← e]
  show (κ.1 I).val = (κ.1 (D.grids.yIdx (j + 1) hj.le)).val % D.Q0.G.Ny
  rw [← e3, Nat.mod_eq_of_lt hlt]

/-- The gap mean of age `k` of a compatible `κ` is the class mean of the phase-1 gap class. -/
theorem lr_gMean_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.grids.w) :
    D.grids.gMean κ k hk = D.Q0.G.classMean (D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨k, hk⟩) :=
  congrArg D.Q0.G.classMean (gap_eq hc k hk)

/-- The gap variance of age `k` of a compatible `κ` is the class variance of the phase-1 gap
class. -/
theorem lr_gVar_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.grids.w) :
    D.grids.gVar κ k hk = D.Q0.G.classVar (D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨k, hk⟩) :=
  congrArg D.Q0.G.classVar (gap_eq hc k hk)

/-- The lower end of the gap cell of age `k` of a compatible `κ` is that of the phase-1 gap
class. -/
theorem lr_gLo_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) (k : ℕ)
    (hk : k < D.grids.w) :
    D.grids.gLo κ k hk = D.Q0.G.q (D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨k, hk⟩) :=
  congrArg D.Q0.G.q (gap_eq hc k hk)

/-- A class lies in `[0, t_ke)` exactly when its index is below `ke`. -/
theorem lr_sub_lo_iff (b : Fin D.Q0.G.Ny) :
    D.Q0.G.heightSet b ⊆ Ico 0 D.tLo ↔ b.val < D.Q0.P.ke := by
  constructor
  · intro h
    by_contra hb
    have hm := h (lr_heightSet_left D.Q0.G b)
    have hle : D.tLo ≤ D.Q0.G.t b.castSucc := by
      unfold tLo
      exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
    exact absurd hm.2 (not_lt.mpr hle)
  · intro hb x hx
    unfold StripGrid.heightSet at hx
    refine ⟨le_trans (D.t_nonneg _) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    unfold tLo
    exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)

/-- A class lies in `[t_{Ny - ke}, h)` exactly when `Ny ≤ index + ke`. -/
theorem lr_sub_hi_iff (b : Fin D.Q0.G.Ny) :
    D.Q0.G.heightSet b ⊆ Ico D.tHi D.Q0.G.h ↔ D.Q0.G.Ny ≤ b.val + D.Q0.P.ke := by
  constructor
  · intro h
    by_contra hb
    have hm := h (lr_heightSet_left D.Q0.G b)
    have h1 : D.Q0.G.t b.succ ≤ D.tHi := by
      unfold tHi
      exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)
    have h2 : D.Q0.G.t b.castSucc < D.Q0.G.t b.succ := D.Q0.G.t_strictMono Fin.castSucc_lt_succ
    have h3 : D.tHi ≤ D.Q0.G.t b.castSucc := hm.1
    linarith
  · intro hb x hx
    unfold StripGrid.heightSet at hx
    refine ⟨le_trans ?_ hx.1, lt_of_lt_of_le hx.2 (D.t_le_h _)⟩
    unfold tHi
    exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)

/-- A class is disjoint from `[0, t_ke)` exactly when its index is at least `ke`. -/
theorem lr_disj_lo_iff (b : Fin D.Q0.G.Ny) :
    Disjoint (D.Q0.G.heightSet b) (Ico 0 D.tLo) ↔ ¬ b.val < D.Q0.P.ke := by
  constructor
  · intro h hb
    have hs := (lr_sub_lo_iff (D := D) b).mpr hb
    exact Set.disjoint_left.mp h (lr_heightSet_left D.Q0.G b) (hs (lr_heightSet_left D.Q0.G b))
  · intro hb
    rcases D.class_band_lo b with hs | hd
    · exact absurd ((lr_sub_lo_iff (D := D) b).mp hs) hb
    · exact hd

/-- A class is disjoint from `[t_{Ny - ke}, h)` exactly when `index + ke < Ny`. -/
theorem lr_disj_hi_iff (b : Fin D.Q0.G.Ny) :
    Disjoint (D.Q0.G.heightSet b) (Ico D.tHi D.Q0.G.h) ↔ ¬ D.Q0.G.Ny ≤ b.val + D.Q0.P.ke := by
  constructor
  · intro h hb
    have hs := (lr_sub_hi_iff (D := D) b).mpr hb
    exact Set.disjoint_left.mp h (lr_heightSet_left D.Q0.G b) (hs (lr_heightSet_left D.Q0.G b))
  · intro hb
    rcases D.class_band_hi b with hs | hd
    · exact absurd ((lr_sub_hi_iff (D := D) b).mp hs) hb
    · exact hd

theorem lr_dir_neg_iff (b : Fin D.Q0.G.Ny) : D.Q0.P.dir b = -1 ↔ b.val < D.Q0.P.ke := by
  unfold SpurParams.dir
  by_cases h1 : b.val < D.Q0.P.ke
  · rw [ite_eq_left h1]
    exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : D.Q0.G.Ny ≤ b.val + D.Q0.P.ke
    · rw [ite_eq_left h2]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd h h1⟩
    · rw [ite_eq_right h2]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd h h1⟩

theorem lr_dir_pos_iff (b : Fin D.Q0.G.Ny) : D.Q0.P.dir b = 1 ↔ D.Q0.G.Ny ≤ b.val + D.Q0.P.ke := by
  have hk := D.Q0.P.ke_le
  unfold SpurParams.dir
  by_cases h1 : b.val < D.Q0.P.ke
  · rw [ite_eq_left h1]
    exact ⟨fun h => absurd h (by norm_num), fun h => by omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : D.Q0.G.Ny ≤ b.val + D.Q0.P.ke
    · rw [ite_eq_left h2]
      exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [ite_eq_right h2]
      exact ⟨fun h => absurd h (by norm_num), fun h => absurd h h2⟩

/-- The designated height cell of `κ` (age 2) is the class `(toP1 c).2 1`. -/
theorem lr_dCell_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.params.dCell κ = D.Q0.G.heightSet ((D.toP1 c).2 ⟨1, by have := D.w3; omega⟩) :=
  lr_cell_fun (fun G x => StripGrid.heightSet G x) hc 1 (by have := D.w3; omega)
    (D.grids.yIdx D.params.d D.params.d_le) rfl

/-- `dir(κ^y_d)` is the phase-1 direction of the designated class. -/
theorem lr_dirY_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.params.dirY κ = D.Q0.P.dir ((D.toP1 c).2 ⟨1, by have := D.w3; omega⟩) := by
  have hw := D.w3
  have e1 : D.Q0.G.heightSet ((D.toP1 c).2 ⟨1, by omega⟩) ⊆ Ico 0 D.params.bLo ↔
      ((D.toP1 c).2 ⟨1, by omega⟩).val < D.Q0.P.ke := lr_sub_lo_iff _
  have e2 : D.Q0.G.heightSet ((D.toP1 c).2 ⟨1, by omega⟩) ⊆
      Ico (D.grids.h - D.params.bHi) D.grids.h ↔
      D.Q0.G.Ny ≤ ((D.toP1 c).2 ⟨1, by omega⟩).val + D.Q0.P.ke := by
    have hb : D.grids.h - D.params.bHi = D.tHi := by
      show D.Q0.G.h - (D.Q0.G.h - D.tHi) = D.tHi
      ring
    rw [hb]
    exact lr_sub_hi_iff _
  unfold RevSpurParams.dirY SpurParams.dir
  rw [lr_dCell_eq hc]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- With `dir y2 ≠ 0`, the class `y1` is disjoint from the band of `dir y2` exactly when
`dir y1 ≠ dir y2`. -/
theorem lr_disj_band_iff (y1 y2 : Fin D.Q0.G.Ny) (hne : D.Q0.P.dir y2 ≠ 0) :
    Disjoint (D.Q0.G.heightSet y1) (D.params.band (D.Q0.P.dir y2)) ↔
      D.Q0.P.dir y1 ≠ D.Q0.P.dir y2 := by
  unfold RevSpurParams.band
  by_cases h1 : y2.val < D.Q0.P.ke
  · have hm : D.Q0.P.dir y2 = -1 := (lr_dir_neg_iff y2).mpr h1
    rw [hm, ite_eq_left (show (-1 : ℤ) = -1 from rfl)]
    exact (lr_disj_lo_iff y1).trans (not_congr (lr_dir_neg_iff y1).symm)
  · have h2 : D.Q0.G.Ny ≤ y2.val + D.Q0.P.ke := by
      by_contra h2
      apply hne
      unfold SpurParams.dir
      rw [ite_eq_right h1, ite_eq_right h2]
    have hm : D.Q0.P.dir y2 = 1 := (lr_dir_pos_iff y2).mpr h2
    have hb : D.grids.h - D.params.bHi = D.tHi := by
      show D.Q0.G.h - (D.Q0.G.h - D.tHi) = D.tHi
      ring
    rw [hm, ite_eq_right (show (1 : ℤ) ≠ -1 by norm_num), hb]
    exact (lr_disj_hi_iff y1).trans (not_congr (lr_dir_pos_iff y1).symm)

/-- With a direction, the extension of `κ` is the phase-1 extension of the class configuration. -/
theorem lr_extY_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (hne : D.Q0.P.dir ((D.toP1 c).2 ⟨1, by have := D.w3; omega⟩) ≠ 0) :
    D.params.extY κ = D.Q0.ext (D.toP1 c) := by
  have hw := D.w3
  have hd := D.d2
  have hE : D.Q0.P.E < 2 := by have := D.Q0.P.E_lt; omega
  have hpE : D.params.E = D.Q0.P.E := rfl
  have hcell : ∀ h : D.params.d - 1 ≤ D.grids.w,
      (D.grids.Gy (D.grids.yIdx (D.params.d - 1) h)).heightSet
        (κ.1 (D.grids.yIdx (D.params.d - 1) h)) =
      D.Q0.G.heightSet ((D.toP1 c).2 ⟨0, by omega⟩) := fun h =>
    lr_cell_fun (fun G x => StripGrid.heightSet G x) hc 0 (by omega)
      (D.grids.yIdx (D.params.d - 1) h) rfl
  have hy1 : (D.toP1 c).2 ⟨D.Q0.P.d - 1 - 1, by omega⟩ = (D.toP1 c).2 ⟨0, by omega⟩ :=
    lr_fin_congr _ _ _ (by omega)
  have hy2 : (D.toP1 c).2 ⟨D.Q0.P.d - 1, by omega⟩ = (D.toP1 c).2 ⟨1, by omega⟩ :=
    lr_fin_congr _ _ _ (by omega)
  unfold RevSpurParams.extY SpurProblem.ext
  congr 1
  apply lr_filter_congr
  intro e he
  rw [Finset.mem_range] at he
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [Finset.mem_Icc] at hi
  obtain rfl : i = 1 := by omega
  rw [hcell, lr_dirY_eq hc, hy1, hy2]
  exact lr_disj_band_iff _ _ hne

theorem lr_rowY_none_iff (κ : D.grids.DConf) : D.params.rowY κ = none ↔ D.params.dirY κ = 0 := by
  unfold RevSpurParams.rowY
  split_ifs with h0 <;> simp [h0]

theorem lr_rowOf_none_iff (c' : D.Q0.Config) (a : Fin D.Q0.G.Ng) :
    D.Q0.rowOf c' a = none ↔
      D.Q0.P.dir (c'.2 ⟨D.Q0.P.d - 1, by have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩) = 0 := by
  simp only [SpurProblem.rowOf]
  split_ifs with h0 <;> simp [h0]

/-- The phase-1 row, when it exists, has a direction and is the row of `rowOf`. -/
theorem lr_rowOf_some {c' : D.Q0.Config} {a : Fin D.Q0.G.Ng} {ρ : Row D.Q0.G}
    (h : D.Q0.rowOf c' a = some ρ) :
    D.Q0.P.dir (c'.2 ⟨D.Q0.P.d - 1, by have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩) ≠ 0 ∧
      ρ = ⟨min (D.Q0.ext c') D.Q0.P.E, fun p => D.Q0.gammaOf c' a ⟨D.Q0.P.d - 1 - p.val, by
          have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩,
        c'.2 ⟨D.Q0.P.d - 1, by have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩⟩ := by
  simp only [SpurProblem.rowOf] at h
  split_ifs at h with h0
  exact ⟨h0, (Option.some.inj h).symm⟩

/-- The area of piece `p` of the row of `κ` is the area of piece `p` of the phase-1 row. -/
theorem lr_pieceAreaY_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    (p : ℕ) (hp : p < D.params.d) (e : ℕ) (hpe : p < e + 1) (θ : ℝ) :
    D.params.pieceAreaY κ (D.Q0.P.dir ((D.toP1 c).2 ⟨1, by have := D.w3; omega⟩)) p hp θ =
      D.Q0.P.pieceArea ⟨e, fun q => D.Q0.gammaOf (D.toP1 c) (D.aOf κ) ⟨D.Q0.P.d - 1 - q.val, by
          have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩,
        (D.toP1 c).2 ⟨D.Q0.P.d - 1, by have := D.Q0.P.d_le; have := D.Q0.P.d_pos; omega⟩⟩
        ⟨p, hpe⟩ θ := by
  have hw := D.w3
  have hd := D.d2
  have hpd : D.params.d = 2 := rfl
  have hy : (D.toP1 c).2 ⟨D.Q0.P.d - 1, by omega⟩ = (D.toP1 c).2 ⟨1, by omega⟩ :=
    lr_fin_congr _ _ _ (by omega)
  have hmid : (D.grids.Gy (D.grids.yIdx D.params.d D.params.d_le)).hMid
      (κ.1 (D.grids.yIdx D.params.d D.params.d_le)) =
      D.Q0.G.hMid ((D.toP1 c).2 ⟨1, by omega⟩) :=
    lr_cell_fun (fun G x => StripGrid.hMid G x) hc 1 (by omega)
      (D.grids.yIdx D.params.d D.params.d_le) rfl
  have hcv : (D.grids.Gy (D.grids.yIdx D.params.d D.params.d_le)).hClassVar
      (κ.1 (D.grids.yIdx D.params.d D.params.d_le)) =
      D.Q0.G.hClassVar ((D.toP1 c).2 ⟨1, by omega⟩) :=
    lr_cell_fun (fun G x => StripGrid.hClassVar G x) hc 1 (by omega)
      (D.grids.yIdx D.params.d D.params.d_le) rfl
  unfold RevSpurParams.pieceAreaY SpurParams.pieceArea SpurParams.sideDist
  dsimp only
  refine lr_area_congr ?_ rfl ?_ ?_ ?_ ?_
  · rw [lr_gLo_eq hc]
    exact congrArg D.Q0.G.q (lr_fin_congr (D.Q0.gammaOf (D.toP1 c) (D.aOf κ)) _ _
      (by show D.params.d - 1 - p = D.Q0.P.d - 1 - p; omega))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lr_gMean_eq hc]
    exact congrArg D.Q0.G.classMean (lr_fin_congr (D.Q0.gammaOf (D.toP1 c) (D.aOf κ)) _ _
      (by show D.params.d - 1 - i.val = D.Q0.P.d - 1 - i.val; omega))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lr_gVar_eq hc]
    exact congrArg D.Q0.G.classVar (lr_fin_congr (D.Q0.gammaOf (D.toP1 c) (D.aOf κ)) _ _
      (by show D.params.d - 1 - i.val = D.Q0.P.d - 1 - i.val; omega))
  · rw [hmid, hy]
    rfl
  · rw [hcv, hy]

/-! ## The row of a decision configuration -/

theorem rowY_eq_none {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.params.rowY κ = none ↔ D.Q0.rowOf (D.toP1 c) (D.aOf κ) = none := by
  have hw := D.w3
  have hd := D.d2
  rw [lr_rowY_none_iff, lr_rowOf_none_iff, lr_dirY_eq hc,
    lr_fin_congr (D.toP1 c).2 (by omega) (show 1 < D.Q0.w by omega)
      (show D.Q0.P.d - 1 = 1 by omega)]

theorem RJY_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) {ρ : Row D.Q0.G}
    (hρ : D.Q0.rowOf (D.toP1 c) (D.aOf κ) = some ρ) (J : ℕ) :
    D.params.RJY κ J = D.Q0.P.RJ ρ J := by
  have hw := D.w3
  have hd := D.d2
  have hE : D.Q0.P.E < 2 := by have := D.Q0.P.E_lt; omega
  have hpd : D.params.d = 2 := rfl
  have hpE : D.params.E = D.Q0.P.E := rfl
  obtain ⟨hne, rfl⟩ := lr_rowOf_some hρ
  rw [lr_fin_congr (D.toP1 c).2 (by omega) (show 1 < D.Q0.w by omega)
    (show D.Q0.P.d - 1 = 1 by omega)] at hne
  have hrow : D.params.rowY κ =
      some (D.Q0.P.dir ((D.toP1 c).2 ⟨1, by omega⟩), D.Q0.ext (D.toP1 c)) := by
    unfold RevSpurParams.rowY
    rw [lr_dirY_eq hc, ite_eq_right hne, lr_extY_eq hc hne]
  unfold RevSpurParams.RJY SpurParams.RJ
  rw [hrow]
  dsimp only
  by_cases hJ : J = 0
  · simp [hJ]
  rw [ite_eq_right hJ, ite_eq_right hJ]
  refine congrArg (fun S : ℝ => 1 - Real.exp (-S)) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp2 : p.val < D.params.d := by have := p.isLt; omega
  rw [dite_eq_left hp2]
  exact lr_pieceAreaY_eq hc p.val hp2 _ p.isLt _

theorem ThetaJY_eq {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ)
    {ρ : Row D.Q0.G} (hρ : D.Q0.rowOf (D.toP1 c) (D.aOf κ) = some ρ) (J : ℕ) :
    D.params.ThetaJY κ J = D.Q0.P.ThetaJ ρ J := by
  unfold RevSpurParams.ThetaJY SpurParams.ThetaJ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RJY_eq hc hρ j, RJY_eq hc hρ (j - 1)]
  rfl

end LookData

end TSPConstant3
