/-
Lookahead package (task B1, 16 December 2026): the fine table bounds `kappaBarF`.

`kappaBarF_le_fineRow` is phase-1 `kappaBar_le_costRow` (`TSPConstant/Upper/TablesSound.lean`) for an
edge from a height class `b` (`m` sub-intervals) to a fine cell `b''` of the leaving height (`m / r`
sub-intervals of its class `b'' / r`): the gap part is the same, the height part of a pair of
sub-intervals is phase-1 `height_le` with the sub-interval `(b'' mod r) (m / r) + v` of the class
`b'' / r`, and its index difference `|b m + u - (b'' (m / r) + v)|` is the index of `innerSumF` at
`e = r b + r Ny - b''`.
-/
import TSPConstant.Upper.TablesSound
import TSPConstant3.Upper.Look
import TSPCheck3.Upper.TablesY

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper TSPConstant.WP_U5

/-! ## The sums of the fine row -/

lemma innerVF_eq (rr : Array ℕ) (x y0 : ℕ) : ∀ n acc,
    innerVF rr x y0 n acc = acc + ∑ v ∈ Finset.range n, rr.getD (absDiff x (y0 + v)) 0
  | 0, acc => by simp [innerVF]
  | n + 1, acc => by rw [innerVF, innerVF_eq rr x y0 n, Finset.sum_range_succ]; ring

lemma innerUF_eq (rr : Array ℕ) (mr e y0 : ℕ) : ∀ n acc,
    innerUF rr mr e y0 n acc = acc + ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range mr,
      rr.getD (absDiff (e * mr + u) (y0 + v)) 0
  | 0, acc => by simp [innerUF]
  | n + 1, acc => by
    rw [innerUF, innerUF_eq rr mr e y0 n, innerVF_eq, Finset.sum_range_succ]; ring

lemma innerSumF_eq (rr : Array ℕ) (m mr y0 e : ℕ) : innerSumF rr m mr y0 e =
    ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range mr, rr.getD (absDiff (e * mr + u) (y0 + v)) 0 := by
  simp [innerSumF, innerUF_eq]

lemma leafAddF_size (rr : Array ℕ) (m mr y0 wt : ℕ) :
    ∀ n acc, (leafAddF rr m mr y0 wt n acc).size = acc.size
  | 0, _ => rfl
  | n + 1, acc => by rw [leafAddF, leafAddF_size]; simp

lemma leafAddF_getD (rr : Array ℕ) (m mr y0 wt : ℕ) : ∀ n (acc : Array ℕ), n ≤ acc.size → ∀ e,
    (leafAddF rr m mr y0 wt n acc).getD e 0 =
      acc.getD e 0 + if e < n then wt * innerSumF rr m mr y0 e else 0
  | 0, acc, _, e => by simp [leafAddF]
  | n + 1, acc, hn, e => by
    rw [leafAddF, leafAddF_getD rr m mr y0 wt n _ (by simp; omega), getD_set! acc n e _ (by omega)]
    by_cases h : e = n
    · subst h; simp
    · simp only [h, ite_false]
      by_cases h2 : e < n
      · simp [h2, show e < n + 1 by omega]
      · simp [h2, show ¬ e < n + 1 by omega]

variable (cd : ClassData) (Ny m mr y0 NE : ℕ)

/-- The term of one tuple of sub-class indices in the fine row (exact, in `ℕ`). -/
noncomputable def tupleTermF {k : ℕ} (gs : Fin k → ℕ) (MU VAR W e : ℕ)
    (i : (l : Fin k) → Fin (cd.nS.getD (gs l) 0)) : ℕ :=
  W * (∏ l, (cd.wN.getD (gs l) #[]).getD (i l) 0) *
    innerSumF (rrOf cd.hU (Ny * m) ((MU + ∑ l, (cd.mu.getD (gs l) #[]).getD (i l) 0) *
      (MU + ∑ l, (cd.mu.getD (gs l) #[]).getD (i l) 0) +
        (VAR + ∑ l, (cd.var.getD (gs l) #[]).getD (i l) 0))) m mr y0 e

theorem kSumF_spec : ∀ (k : ℕ) (gs : Fin k → ℕ) (MU VAR W : ℕ) (acc : Array ℕ), acc.size = NE →
    (kSumF cd Ny m mr y0 NE (List.ofFn gs) MU VAR W acc).size = NE ∧
    ∀ e < NE, (kSumF cd Ny m mr y0 NE (List.ofFn gs) MU VAR W acc).getD e 0 = acc.getD e 0 +
      ∑ i, tupleTermF cd Ny m mr y0 gs MU VAR W e i
  | 0, gs, MU, VAR, W, acc, h => by
    simp only [List.ofFn_zero, kSumF]
    refine ⟨by rw [leafAddF_size, h], fun e he => ?_⟩
    rw [leafAddF_getD _ _ _ _ _ _ _ h.ge, if_pos he]
    simp [tupleTermF]
  | k + 1, gs, MU, VAR, W, acc, h => by
    rw [List.ofFn_succ, kSumF]
    have IH := fun MU' VAR' W' acc' h' =>
      kSumF_spec k (fun l => gs l.succ) MU' VAR' W' acc' h'
    obtain ⟨hs, hv⟩ := fold_vec NE _ (fun i e => ∑ i', tupleTermF cd Ny m mr y0 (fun l => gs l.succ)
        (MU + (cd.mu.getD (gs 0) #[]).getD i 0) (VAR + (cd.var.getD (gs 0) #[]).getD i 0)
        (W * (cd.wN.getD (gs 0) #[]).getD i 0) e i')
      (fun i acc h' => (IH _ _ _ acc h').1) (fun i acc h' => (IH _ _ _ acc h').2)
      (cd.nS.getD (gs 0) 0) acc h
    refine ⟨hs, fun e he => ?_⟩
    rw [hv e he]
    congr 1
    rw [← (Fin.consEquiv (fun l : Fin (k + 1) => Fin (cd.nS.getD (gs l) 0))).sum_comp,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [tupleTermF, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    ring_nf

/-! ## The index identity -/

lemma absDiff_eq_of_int {x y x' y' : ℕ} (h : (x : ℤ) - y = (x' : ℤ) - y') :
    absDiff x y = absDiff x' y' := by
  unfold absDiff
  split_ifs <;> omega

variable {P : UInst} {G : StripGrid}

set_option maxHeartbeats 1000000 in
-- the sum over the tuples of sub-classes, with several rewrites under binders
/-- **The fine table bounds `kappaBarF`**: for the classes and sub-classes of an instance and
`r ∣ m`, `kappaBarF(k; gs; b, b'') ≤ fineRow[r b + r Ny - b''] / S`. -/
theorem kappaBarF_le_fineRow (hG : EqGrid P G) (S : SubGrid G) (hS : EqSub P S)
    (hok : (classData P).ok = true) {r : ℕ} (hr : 0 < r) (hdvd : r ∣ P.m) (k : ℕ)
    (gs : Fin k → Fin G.Ng) (b : Fin G.Ny) (b'' : Fin (r * G.Ny)) :
    kappaBarF S r k gs b b'' ≤
      ((fineRow (classData P) P.Ng P.Ny P.m r k (encList P.Ng (gsList gs))).getD
        (r * b + r * P.Ny - b'') 0 : ℝ) / 10 ^ P.scaleExp := by
  set cd := classData P with hcd
  have hm : 0 < P.m := hS.m_eq ▸ S.m_pos
  have hNy0 : 0 < P.Ny := hG.Ny_eq ▸ G.Ny_pos
  have hS10 : (0 : ℝ) < 10 ^ P.scaleExp := by positivity
  have hga : ∀ l, ((gs l : ℕ)) < P.Ng := fun l => hG.Ng_eq ▸ (gs l).isLt
  obtain ⟨mr, hmr⟩ := hdvd
  have hmr' : P.m / r = mr := by rw [hmr, Nat.mul_div_cancel_left _ hr]
  have hmr0 : 0 < mr := by rcases Nat.eq_zero_or_pos mr with h | h <;> [simp [h] at hmr; exact h]; omega
  have hSm : S.m = P.m := hS.m_eq
  have hSmr : S.m / r = mr := by rw [hSm, hmr']
  have hdig : digitsOf P.Ng k (encList P.Ng (gsList gs)) = gsList gs := by
    have := digitsOf_encList P.Ng (gsList gs) (by
      intro d hd
      simp only [gsList, List.mem_ofFn] at hd
      obtain ⟨l, rfl⟩ := hd
      exact hga l)
    simpa [gsList] using this
  have hb'' : (b'' : ℕ) < r * P.Ny := hG.Ny_eq ▸ b''.isLt
  have hbN : (b : ℕ) < P.Ny := hG.Ny_eq ▸ b.isLt
  set e := r * (b : ℕ) + r * P.Ny - b'' with he_def
  have he : e < 2 * r * P.Ny := by
    have h1 : r * (b : ℕ) < r * P.Ny := Nat.mul_lt_mul_of_pos_left hbN hr
    have h2 : 2 * r * P.Ny = r * P.Ny + r * P.Ny := by ring
    rw [he_def]; omega
  set y0 := r * P.Ny * (P.m / r) with hy0
  -- the row of the table
  obtain ⟨hsz, hval⟩ := kSumF_spec cd P.Ny P.m (P.m / r) y0 (2 * r * P.Ny) k (fun l => (gs l : ℕ))
    0 0 1 (Array.replicate (2 * r * P.Ny) 0) (by simp)
  set N := ∑ i, tupleTermF cd P.Ny P.m (P.m / r) y0 (fun l => (gs l : ℕ)) 0 0 1 e i with hN
  set Dw : ℕ := ∏ l, wDenOf P.Ng P.m P.T (gs l) with hDw
  have hwD0 : ∀ a, 0 < wDenOf P.Ng P.m P.T a := by
    intro a; unfold wDenOf; split_ifs with h
    · exact hm
    · have : P.T ≠ 0 := by tauto
      positivity
  have hDw0 : 0 < Dw := Finset.prod_pos fun l _ => hwD0 _
  have hrow : (fineRow cd P.Ng P.Ny P.m r k (encList P.Ng (gsList gs))).getD e 0 =
      ceilDivN N (Dw * (P.m * (P.m / r))) := by
    unfold fineRow
    simp only
    rw [hdig]
    simp only [gsList]
    rw [getD_map_of_lt _ _ (by rw [hsz]; exact he), hval e he]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, he, ite_true,
      Option.getD_some, zero_add]
    congr 1
    rw [← List.prod_eq_foldl, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    rw [hDw]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by
      rw [← Array.getD_eq_getD_getElem?]; exact cd_wD P (hga l)
  rw [hrow]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (ceilDivN_ge N (Nat.mul_pos hDw0 (Nat.mul_pos hm (by rw [hmr']; exact hmr0)))) hS10.le)
  -- reindex the tuples of `kappaBarF` by the tuples of the table
  have hnS : ∀ l, S.nSub (gs l) = cd.nS.getD (gs l) 0 := fun l => by
    rw [hS.n_eq, cd_nS P (hga l)]
  let eq : ((l : Fin k) → Fin (S.nSub (gs l))) ≃ ((l : Fin k) → Fin (cd.nS.getD (gs l) 0)) :=
    Equiv.piCongrRight fun l => finCongr (hnS l)
  have heq : ∀ i l, ((eq i l : ℕ)) = (i l : ℕ) := fun _ _ => rfl
  rw [hN, Nat.cast_sum, Finset.sum_div, Finset.sum_div, ← eq.sum_comp]
  unfold kappaBarF
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : ∀ l, ((i l : ℕ)) < nSubOf P.Ng P.m P.T (gs l) := fun l => by
    have h1 := (i l).isLt
    have h2 := hS.n_eq (gs l)
    omega
  have hokl := fun l => cd_ok P hok (hga l) (hi l)
  have hspec := fun l => subMom_spec hG S hS (gs l) (i l) (hokl l)
  have hom := fun l => omega_spec hG S hS (gs l) (i l) (hokl l)
  set MU := ∑ l, (cd.mu.getD (gs l) #[]).getD (eq i l) 0 with hMU
  set VAR := ∑ l, (cd.var.getD (gs l) #[]).getD (eq i l) 0 with hVAR
  set W := ∏ l, (cd.wN.getD (gs l) #[]).getD (eq i l) 0 with hW
  have hMU' : (MU : ℝ) = ∑ l, ((subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T (gs l) (i l))
      (survNum P.Ng P.m P.T (gs l) (i l + 1)) (survDen P.Ng P.m P.T (gs l))).mu : ℝ) := by
    rw [hMU]; push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [heq, cd_mu P (hga l) (hi l)]
  have hVAR' : (VAR : ℝ) = ∑ l, ((subMom P.hNum P.hExp P.scaleExp
      (survNum P.Ng P.m P.T (gs l) (i l)) (survNum P.Ng P.m P.T (gs l) (i l + 1))
        (survDen P.Ng P.m P.T (gs l))).var : ℝ) := by
    rw [hVAR]; push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [heq, cd_var P (hga l) (hi l)]
  have hW' : (∏ l, S.omega (gs l) (i l)) = (W : ℝ) / Dw := by
    rw [hW, hDw]; push_cast
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [hom l, heq, cd_wN P (hga l) (hi l)]
  -- the gap part
  set A := (∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) with hA
  set X := (0 + MU) * (0 + MU) + (0 + VAR) with hX
  have hAX : A ≤ (X : ℝ) / (10 ^ P.scaleExp) ^ 2 := by
    have h1 : 0 ≤ ∑ l, S.subMean (gs l) (i l) :=
      Finset.sum_nonneg fun l _ => (hspec l).2.1
    have h2 : ∑ l, S.subMean (gs l) (i l) ≤ (MU : ℝ) / 10 ^ P.scaleExp := by
      rw [hMU', Finset.sum_div]
      exact Finset.sum_le_sum fun l _ => (hspec l).2.2.1
    have h3 : ∑ l, S.subVar (gs l) (i l) ≤ (VAR : ℝ) / (10 ^ P.scaleExp) ^ 2 := by
      rw [hVAR', Finset.sum_div]
      exact Finset.sum_le_sum fun l _ => (hspec l).2.2.2
    have h4 : (∑ l, S.subMean (gs l) (i l)) ^ 2 ≤ ((MU : ℝ) / 10 ^ P.scaleExp) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    rw [hA, hX]
    push_cast
    rw [show ((0 + (MU : ℝ)) * (0 + MU) + (0 + VAR)) / (10 ^ P.scaleExp) ^ 2 =
      ((MU : ℝ) / 10 ^ P.scaleExp) ^ 2 + (VAR : ℝ) / (10 ^ P.scaleExp) ^ 2 by
        field_simp; ring]
    linarith
  -- one square root per pair of height sub-intervals
  set rr := rrOf cd.hU (P.Ny * P.m) X with hrr
  have hmR : (S.m : ℝ) = P.m := by exact_mod_cast hSm
  set y := fineClass r b'' with hy
  have hyv : (y : ℕ) = (b'' : ℕ) / r := rfl
  -- the index of a pair of sub-intervals
  have hidx : ∀ (u : Fin S.m) (v : Fin (S.m / r)),
      absDiff ((b : ℕ) * P.m + u) ((y : ℕ) * P.m + (fineSub S r b'' v : ℕ)) =
        absDiff (e * (P.m / r) + u) (y0 + v) := by
    intro u v
    apply absDiff_eq_of_int
    have h1 : (fineSub S r b'' v : ℕ) = (b'' : ℕ) % r * (S.m / r) + v := rfl
    rw [h1]
    generalize (u : ℕ) = uu
    generalize (v : ℕ) = vv
    rw [hSmr, he_def, hy0, hmr', hyv]
    have h2 : r * ((b'' : ℕ) / r) + (b'' : ℕ) % r = b'' := Nat.div_add_mod _ _
    have h3 : (b'' : ℕ) ≤ r * b + r * P.Ny := by omega
    generalize hq : (b'' : ℕ) / r = q at h2 ⊢
    generalize hrm : (b'' : ℕ) % r = rm at h2 ⊢
    rw [hmr]
    push_cast [Nat.cast_sub h3]
    have h2z : ((b'' : ℕ) : ℤ) = r * q + rm := by exact_mod_cast h2.symm
    rw [h2z]
    ring
  have hsq : ∀ (u : Fin S.m) (v : Fin (S.m / r)),
      Real.sqrt (A + ((S.hSubMid b u - S.hSubMid y (fineSub S r b'' v)) ^ 2 + S.hSubVar b +
        S.hSubVar y)) ≤
        (rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ) / 10 ^ P.scaleExp := by
    intro u v
    have hu : (u : ℕ) < P.m := hSm ▸ u.isLt
    have hv : (v : ℕ) < mr := lt_of_lt_of_eq v.isLt hSmr
    have hn : absDiff ((b : ℕ) * P.m + u) ((y : ℕ) * P.m + (fineSub S r b'' v : ℕ)) < P.Ny * P.m := by
      have hyN : (y : ℕ) < P.Ny := hG.Ny_eq ▸ y.isLt
      have hfs : (fineSub S r b'' v : ℕ) < P.m := hSm ▸ (fineSub S r b'' v).isLt
      apply absDiff_lt
      · nlinarith
      · nlinarith
    rw [← hidx u v, hrr]
    unfold rrOf
    rw [getD_map_range _ hn, cd_hU P hn]
    apply sqrt_le_isqrtUp hS10
    have hH := height_le hG S hSm b y u (fineSub S r b'' v)
    push_cast
    rw [add_div]
    linarith
  -- the sum over the height sub-intervals is `innerSumF`
  have hsum : ∑ u : Fin S.m, ∑ v : Fin (S.m / r),
      (rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ) =
        (innerSumF rr P.m (P.m / r) y0 e : ℝ) := by
    rw [innerSumF_eq]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun u => ∑ v : Fin (S.m / r),
      (rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ)) S.m]
    rw [Finset.sum_congr rfl fun (u : ℕ) _ => Fin.sum_univ_eq_sum_range (fun v =>
      (rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ)) (S.m / r)]
    rw [hSm]
  -- combine
  have hc0 : 0 ≤ (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * ((S.m / r : ℕ) : ℝ)) := by
    rw [hW']; positivity
  have hmrR : ((S.m / r : ℕ) : ℝ) = ((P.m / r : ℕ) : ℝ) := by rw [hSm]
  calc ∑ u : Fin S.m, ∑ v : Fin (S.m / r),
        (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * ((S.m / r : ℕ) : ℝ)) *
        Real.sqrt ((∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
          (S.hSubMid b u - S.hSubMid y (fineSub S r b'' v)) ^ 2 + S.hSubVar b + S.hSubVar y)
      ≤ ∑ u : Fin S.m, ∑ v : Fin (S.m / r),
          (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * ((S.m / r : ℕ) : ℝ)) *
          ((rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ) / 10 ^ P.scaleExp) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have := hsq u v
        rw [show (∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
          (S.hSubMid b u - S.hSubMid y (fineSub S r b'' v)) ^ 2 + S.hSubVar b + S.hSubVar y =
            A + ((S.hSubMid b u - S.hSubMid y (fineSub S r b'' v)) ^ 2 + S.hSubVar b +
              S.hSubVar y) by rw [hA]; ring]
        exact this
    _ = (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * ((S.m / r : ℕ) : ℝ)) / 10 ^ P.scaleExp *
          ∑ u : Fin S.m, ∑ v : Fin (S.m / r),
            (rr.getD (absDiff (e * (P.m / r) + u) (y0 + v)) 0 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = (tupleTermF cd P.Ny P.m (P.m / r) y0 (fun l => (gs l : ℕ)) 0 0 1 e (eq i) : ℝ) /
          ((Dw * (P.m * (P.m / r)) : ℕ) : ℝ) / 10 ^ P.scaleExp := by
        rw [hsum, hW', hmR, hmrR]
        unfold tupleTermF
        have hDwR : (0 : ℝ) < Dw := by exact_mod_cast hDw0
        have hmR0 : (0 : ℝ) < P.m := by exact_mod_cast hm
        have hmr0R : (0 : ℝ) < ((P.m / r : ℕ) : ℝ) := by rw [hmr']; exact_mod_cast hmr0
        push_cast
        field_simp
        rw [hW]
        push_cast
        rfl

end TSPConstant3
