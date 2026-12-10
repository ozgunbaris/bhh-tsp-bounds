/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.Upper.Spur.Forest
import TSPCheck.Upper.DP
import TSPConstant.Upper.TablesSound

/-!
# Soundness of the certificate check

Frozen definitions and statements (BLUEPRINT.md Sections 2.4 and 5.6-5.7, BC:270-283), owned by
WP-U5. `Represents P Q` states that the integer instance `P` describes the problem `Q`: the strip
height, the classes and sub-classes of paper:3150-3153 with the cost `kappaBar` of these
sub-classes, the automaton tables (equal to `FrontierAutomaton.trans` and `spurTo` up to a
numbering of the frontier states) and the spur parameters. These data determine `Q.certOp`, so
`certify P = true` gives a table for `Q`.

* `certOp_le_of_certify`: a passed check gives a table with the certificate inequality (BC:274),
  proved for every instance: `TSPCheck.Upper.certify` returns `false` for `ke > 0`, and for
  `ke = 0` (Theorem 9.1(a), the rule without spurs) the proof reads the check state by state.
* `upper_of_certify`: the M5a-L and M5b-L shape (BC:280), with a complete proof.

The proof (helpers in the namespace `TSPConstant.WP_U5`): the loops of the check cover every state
(`checkPar_spec`, from `checkF_spec`, `checkHi_spec`, `checkL_spec`, `exists_chunk`); a state's sum
is the sum of the minima `minCand`, each the candidate of one choice (`minCand_spec`,
`exists_choice`); the configuration index `cIdx` of the mixed radix of `radList` decodes to the
digits of the configuration and gives the index of the next configuration (`decode_cIdx`,
`cIdx_next`); every edge cost is bounded by the table of `TSPConstant/Upper/TablesSound.lean`
(`window_bound`, `new_bound`, `choiceCost_le`); and for `ke = 0` every term of (9.3) is the minimum
over the choices (`term_eq_bestValue`) with the class probabilities `1/N_g`, `1/N_y`
(`pGap_eq_inv`, `pHeight_eq_inv`). The theorem without spurs for `β` and the bridges for problems
built from `equalStripGrid` are in `TSPConstant/Upper/CertSound/NoSpur.lean`.
-/

namespace TSPConstant

open TSPCheck.Upper

/-- `e^{-h q_{a,i}}` at the edge `q_{a,i}` of the gap sub-classes of paper:3150-3153, for
`Ng` classes of equal probability: a bounded class, and the last class when `T = 0`, is cut into
`m` pieces of equal probability; for `T ≥ 1` the last class is cut at
`e^{-h q_{a,j}} = e^{-h q_a} (1 - j/T)^3`. The value `0` is the edge `∞`. -/
noncomputable def subEdgeSurv (Ng m T a i : ℕ) : ℝ :=
  let sa : ℝ := 1 - (a : ℝ) / Ng
  let sa1 : ℝ := 1 - ((a : ℝ) + 1) / Ng
  if a + 1 < Ng ∨ T = 0 then sa - (sa - sa1) * i / m else sa * (1 - (i : ℝ) / T) ^ 3

/-- The number of sub-classes of the gap class `a` (paper:3150-3153). -/
def subCount (Ng m T a : ℕ) : ℕ := if a + 1 < Ng ∨ T = 0 then m else T

/-- **The integer instance `P` describes the problem `Q`.** -/
structure Represents (P : UInst) (Q : SpurProblem) : Prop where
  w_eq : Q.w = P.aut.w
  h_eq : Q.G.h = (P.hNum : ℝ) / 2 ^ P.hExp
  Ng_eq : Q.G.Ng = P.Ng
  Ny_eq : Q.G.Ny = P.Ny
  q_eq : ∀ a : Fin Q.G.Ng, Q.G.q a = -Real.log (1 - ((a : ℕ) : ℝ) / Q.G.Ng) / Q.G.h
  t_eq : ∀ b : Fin (Q.G.Ny + 1), Q.G.t b = ((b : ℕ) : ℝ) * Q.G.h / Q.G.Ny
  cost_eq : ∃ S : SubGrid Q.G, S.m = P.m ∧ (∀ a, S.nSub a = subCount P.Ng P.m P.T a) ∧
    (∀ a (i : Fin (S.nSub a)), S.subSet a i = {x : ℝ | 0 ≤ x ∧
      subEdgeSurv P.Ng P.m P.T a (i.val + 1) < Real.exp (-(Q.G.h * x)) ∧
      Real.exp (-(Q.G.h * x)) ≤ subEdgeSurv P.Ng P.m P.T a i.val}) ∧
    Q.cost = kappaBar S
  aut_eq : ∃ e : Q.A.F ≃ Fin P.aut.nF,
    (∀ f, (Q.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
      P.aut.choices (e f).val) ∧
    ∀ f, (Q.A.spurTo f).map (fun f' => (e f').val) = P.aut.spur (e f).val
  d_eq : Q.P.d = P.d
  E_eq : Q.P.E = P.E
  ke_eq : Q.P.ke = P.ke
  Ntheta_eq : Q.P.Nθ = P.Ntheta
  theta_eq : ∀ j ∈ Finset.Icc 1 P.Ntheta, Q.P.θ j = (P.theta0 : ℝ) + j * (P.thetaStep : ℝ)

namespace WP_U5


/-! ## Mixed-radix encoding of configurations -/

/-- The number with the digits `ds` in the mixed radix `rs` (least significant first). -/
def mixEnc : List ℕ → List ℕ → ℕ
  | d :: ds, r :: rs => d + r * mixEnc ds rs
  | _, _ => 0

/-- The digits are below their radices. -/
def ValidDigits (ds rs : List ℕ) : Prop :=
  ds.length = rs.length ∧ ∀ k (h1 : k < ds.length) (h2 : k < rs.length), ds[k] < rs[k]

lemma ValidDigits.tail {d r : ℕ} {ds rs : List ℕ} (h : ValidDigits (d :: ds) (r :: rs)) :
    d < r ∧ ValidDigits ds rs := by
  refine ⟨h.2 0 (by simp) (by simp), ?_, ?_⟩
  · have := h.1; simpa using this
  · intro k h1 h2
    exact h.2 (k + 1) (by simp; omega) (by simp; omega)

lemma decodeList_mixEnc : ∀ ds rs, ValidDigits ds rs → decodeList (mixEnc ds rs) rs = ds
  | [], [], _ => rfl
  | d :: ds, r :: rs, h => by
    obtain ⟨hd, h'⟩ := h.tail
    have hr : 0 < r := by omega
    simp only [mixEnc, decodeList]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt hd, zero_add, decodeList_mixEnc ds rs h']
  | [], _ :: _, h => by have := h.1; simp at this
  | _ :: _, [], h => by have := h.1; simp at this

lemma mixEnc_lt : ∀ ds rs, ValidDigits ds rs → mixEnc ds rs < rs.prod
  | [], [], _ => by simp [mixEnc]
  | d :: ds, r :: rs, h => by
    obtain ⟨hd, h'⟩ := h.tail
    have ih := mixEnc_lt ds rs h'
    simp only [mixEnc, List.prod_cons]
    have : r * mixEnc ds rs + r ≤ r * rs.prod := by
      have := Nat.mul_le_mul_left r ih
      rw [Nat.mul_succ] at this
      exact this
    nlinarith
  | [], _ :: _, h => by have := h.1; simp at this
  | _ :: _, [], h => by have := h.1; simp at this

lemma add_mul_mod_mul {d r x y : ℕ} (hd : d < r) (hy : 0 < y) :
    (d + r * x) % (r * y) = d + r * (x % y) := by
  have h1 := Nat.div_add_mod x y
  have h2 := Nat.mod_lt x hy
  have h3 : d + r * (x % y) < r * y := by
    have : r * (x % y) + r ≤ r * y := by
      have := Nat.mul_le_mul_left r h2
      rw [Nat.mul_succ] at this; exact this
    omega
  conv_lhs => rw [← h1]
  rw [show d + r * (y * (x / y) + x % y) = (d + r * (x % y)) + r * y * (x / y) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]

lemma mixEnc_mod : ∀ n ds rs, ValidDigits ds rs → (∀ r ∈ rs, 0 < r) →
    mixEnc ds rs % (rs.take n).prod = mixEnc (ds.take n) (rs.take n)
  | 0, ds, rs, _, _ => by simp [mixEnc, Nat.mod_one]
  | n + 1, [], [], _, _ => by simp [mixEnc]
  | n + 1, d :: ds, r :: rs, h, hpos => by
    obtain ⟨hd, h'⟩ := h.tail
    simp only [List.take_succ_cons, List.prod_cons, mixEnc]
    have hpos' : ∀ r ∈ rs, 0 < r := fun r' hr' => hpos r' (by simp [hr'])
    have hy : 0 < (rs.take n).prod :=
      List.prod_pos fun r' hr' => hpos' r' (List.mem_of_mem_take hr')
    rw [add_mul_mod_mul hd hy, mixEnc_mod n ds rs h' hpos']
  | _ + 1, [], _ :: _, h, _ => by have := h.1; simp at this
  | _ + 1, _ :: _, [], h, _ => by have := h.1; simp at this

/-! ## The radices of the configurations -/

lemma radList_length (Ng Ny w : ℕ) : (radList Ng Ny w).length = 2 * w - 1 := by
  simp [radList]

lemma radList_getElem (Ng Ny w p : ℕ) (hp : p < (radList Ng Ny w).length) :
    (radList Ng Ny w)[p] = if p % 2 = 0 then Ny else Ng := by
  simp [radList]

lemma radList_pos {Ng Ny w : ℕ} (hNg : 0 < Ng) (hNy : 0 < Ny) : ∀ r ∈ radList Ng Ny w, 0 < r := by
  intro r hr
  simp only [radList, List.mem_map, List.mem_range] at hr
  obtain ⟨p, _, rfl⟩ := hr
  split_ifs <;> assumption

lemma prod_range_alt (Ng Ny : ℕ) : ∀ k, ((List.range (2 * k + 1)).map
    (fun p => if p % 2 = 0 then Ny else Ng)).prod = Ny * (Ng * Ny) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.prod_append, List.prod_append, prod_range_alt Ng Ny k]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega]
    simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, ite_true, pow_succ]
    ring

lemma radList_prod (Ng Ny w : ℕ) (hw : 1 ≤ w) :
    (radList Ng Ny w).prod = Ny * (Ng * Ny) ^ (w - 1) := by
  unfold radList
  rw [show 2 * w - 1 = 2 * (w - 1) + 1 by omega, prod_range_alt]

lemma radList_take_prod (Ng Ny w : ℕ) (hw : 2 ≤ w) :
    ((radList Ng Ny w).take (2 * w - 3)).prod = Ny * (Ng * Ny) ^ (w - 2) := by
  unfold radList
  rw [← List.map_take, List.take_range, show min (2 * w - 3) (2 * w - 1) = 2 * (w - 2) + 1 by omega,
    prod_range_alt]

lemma radList_cons (Ng Ny w : ℕ) (hw : 2 ≤ w) :
    radList Ng Ny w = Ny :: Ng :: (radList Ng Ny w).take (2 * w - 3) := by
  apply List.ext_getElem
  · simp [radList_length]; omega
  · intro p h1 h2
    rcases p with _ | _ | p
    · simp [radList]
    · simp [radList]
    · simp only [List.getElem_cons_succ, List.getElem_take]
      rw [radList_getElem, radList_getElem]
      rw [show (p + 1 + 1) % 2 = p % 2 by omega]

/-! ## Survival values -/

/-- The survival values of the sub-class edges are `survNum / survDen`. -/
lemma subEdgeSurv_eq {Ng m T a i : ℕ} (hm : 0 < m) (ha : a < Ng) (hi : i ≤ nSubOf Ng m T a) :
    subEdgeSurv Ng m T a i = (survNum Ng m T a i : ℝ) / survDen Ng m T a := by
  have hN : (0 : ℝ) < Ng := by exact_mod_cast Nat.zero_lt_of_lt ha
  unfold subEdgeSurv survNum survDen
  unfold nSubOf at hi
  split_ifs with h1
  · rw [ite_eq_left h1] at hi
    have hle : i ≤ m * (Ng - a) := le_trans hi (Nat.le_mul_of_pos_right m (by omega))
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub ha.le]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  · rw [ite_eq_right h1] at hi
    have hT : T ≠ 0 := by tauto
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    push_cast [Nat.cast_sub ha.le, Nat.cast_sub hi]
    field_simp


/-! ## Configurations of a problem -/

variable {Q : SpurProblem}

/-- The digits `y_1, g_1, y_2, …, g_{w-1}, y_w` of a configuration (0-based in Lean:
`c.2 0, c.1 0, c.2 1, …`). -/
def cfgDigits (Q : SpurProblem) (c : Q.Config) : List ℕ :=
  (List.range (2 * Q.w - 1)).map fun p =>
    if p % 2 = 0 then (if h : p / 2 < Q.w then (c.2 ⟨p / 2, h⟩ : ℕ) else 0)
    else (if h : p / 2 < Q.w - 1 then (c.1 ⟨p / 2, h⟩ : ℕ) else 0)

lemma cfgDigits_length (c : Q.Config) : (cfgDigits Q c).length = 2 * Q.w - 1 := by
  simp [cfgDigits]

lemma cfgDigits_valid {Ng Ny : ℕ} (hNg : Q.G.Ng = Ng) (hNy : Q.G.Ny = Ny) (c : Q.Config) :
    ValidDigits (cfgDigits Q c) (radList Ng Ny Q.w) := by
  refine ⟨by rw [cfgDigits_length, radList_length], fun p h1 h2 => ?_⟩
  rw [radList_getElem]
  simp only [cfgDigits, List.getElem_map, List.getElem_range]
  split_ifs with h3 h4 h4
  · exact hNy ▸ (c.2 _).isLt
  · simp [cfgDigits] at h1; omega
  · exact hNg ▸ (c.1 _).isLt
  · simp [cfgDigits] at h1; omega

/-- The index of a configuration in the tables of the checker. -/
def cIdx (Q : SpurProblem) (Ng Ny : ℕ) (c : Q.Config) : ℕ :=
  mixEnc (cfgDigits Q c) (radList Ng Ny Q.w)

lemma cfgDigits_getD_y (c : Q.Config) {l : ℕ} (hl : l < Q.w) :
    (cfgDigits Q c).getD (2 * l) 0 = (c.2 ⟨l, hl⟩ : ℕ) := by
  have h1 : 2 * l < (cfgDigits Q c).length := by rw [cfgDigits_length]; omega
  rw [List.getD_eq_getElem _ _ h1]
  simp [cfgDigits, show 2 * l / 2 = l by omega, hl]

lemma cfgDigits_getD_g (c : Q.Config) {l : ℕ} (hl : l < Q.w - 1) :
    (cfgDigits Q c).getD (2 * l + 1) 0 = (c.1 ⟨l, hl⟩ : ℕ) := by
  have h1 : 2 * l + 1 < (cfgDigits Q c).length := by rw [cfgDigits_length]; omega
  rw [List.getD_eq_getElem _ _ h1]
  simp [cfgDigits, show (2 * l + 1) / 2 = l by omega, show (2 * l + 1) % 2 = 1 by omega, hl]

lemma cfgDigits_next (hw : 2 ≤ Q.w) (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    cfgDigits Q (Q.nextConfig c a b) =
      (b : ℕ) :: (a : ℕ) :: (cfgDigits Q c).take (2 * Q.w - 3) := by
  apply List.ext_getElem
  · simp [cfgDigits_length]; omega
  · intro p h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
    simp only [cfgDigits_length] at h1
    rcases Nat.even_or_odd' p with ⟨l, rfl | rfl⟩
    · rw [cfgDigits_getD_y _ (by omega)]
      rcases l with _ | l
      · simp [SpurProblem.nextConfig, SpurProblem.etaOf]
      · simp only [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
          ← List.getD_eq_getElem?_getD, cfgDigits_getD_y _ (by omega)]
        simp [SpurProblem.nextConfig, SpurProblem.etaOf]
    · rw [cfgDigits_getD_g _ (by omega)]
      rcases l with _ | l
      · simp [SpurProblem.nextConfig, SpurProblem.gammaOf]
      · simp only [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
          ← List.getD_eq_getElem?_getD, cfgDigits_getD_g _ (by omega)]
        simp [SpurProblem.nextConfig, SpurProblem.gammaOf]

theorem cIdx_lt {Ng Ny : ℕ} (hNg : Q.G.Ng = Ng) (hNy : Q.G.Ny = Ny) (c : Q.Config) :
    cIdx Q Ng Ny c < Ny * (Ng * Ny) ^ (Q.w - 1) := by
  rw [← radList_prod Ng Ny Q.w Q.w_pos]
  exact mixEnc_lt _ _ (cfgDigits_valid hNg hNy c)

theorem decode_cIdx {Ng Ny : ℕ} (hNg : Q.G.Ng = Ng) (hNy : Q.G.Ny = Ny) (c : Q.Config) :
    decodeList (cIdx Q Ng Ny c) (radList Ng Ny Q.w) = cfgDigits Q c :=
  decodeList_mixEnc _ _ (cfgDigits_valid hNg hNy c)

theorem cIdx_next {Ng Ny : ℕ} (hNg : Q.G.Ng = Ng) (hNy : Q.G.Ny = Ny) (hw : 2 ≤ Q.w)
    (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    cIdx Q Ng Ny (Q.nextConfig c a b) =
      (cIdx Q Ng Ny c % (Ny * (Ng * Ny) ^ (Q.w - 2))) * (Ng * Ny) + (a : ℕ) * Ny + b := by
  have hNg0 : 0 < Ng := hNg ▸ Q.G.Ng_pos
  have hNy0 : 0 < Ny := hNy ▸ Q.G.Ny_pos
  unfold cIdx
  rw [cfgDigits_next hw]
  conv_lhs => rw [radList_cons Ng Ny Q.w hw]
  simp only [mixEnc]
  rw [← mixEnc_mod _ _ _ (cfgDigits_valid hNg hNy c) (radList_pos hNg0 hNy0),
    radList_take_prod Ng Ny Q.w hw]
  generalize mixEnc (cfgDigits Q c) (radList Ng Ny Q.w) % (Ny * (Ng * Ny) ^ (Q.w - 2)) = M
  ring


/-! ## Loops -/

theorem minLoop_spec (I : Inst) (cf : Cfg) (V : ByteArray) (vb ab : ℕ) :
    ∀ n q best, ∃ r, (minLoop I cf V vb ab q n best = best ∨
      (q ≤ r ∧ r < q + n ∧ minLoop I cf V vb ab q n best = candAt I cf V vb ab r))
  | 0, q, best => ⟨0, Or.inl rfl⟩
  | n + 1, q, best => by
    obtain ⟨r, hr⟩ := minLoop_spec I cf V vb ab n (q + 1)
      (if candAt I cf V vb ab q < best then candAt I cf V vb ab q else best)
    rw [minLoop]
    rcases hr with h | ⟨h1, h2, h3⟩
    · rw [h]
      split_ifs
      · exact ⟨q, Or.inr ⟨le_rfl, by omega, rfl⟩⟩
      · exact ⟨0, Or.inl rfl⟩
    · exact ⟨r, Or.inr ⟨by omega, by omega, h3⟩⟩

/-- `minCand` is the candidate of one of the choices of `f`. -/
theorem minCand_spec (I : Inst) (cf : Cfg) (V : ByteArray) (f ab : ℕ)
    (hlt : I.chPtr.getD f 0 < I.chPtr.getD (f + 1) 0) :
    ∃ q, I.chPtr.getD f 0 ≤ q ∧ q < I.chPtr.getD (f + 1) 0 ∧
      minCand I cf V f ab = candAt I cf V ((cf.L * I.P + ab) * I.F) ab q := by
  unfold minCand
  obtain ⟨r, hr⟩ := minLoop_spec I cf V ((cf.L * I.P + ab) * I.F) ab
    (I.chPtr.getD (f + 1) 0 - I.chPtr.getD f 0 - 1) (I.chPtr.getD f 0 + 1)
    (candAt I cf V ((cf.L * I.P + ab) * I.F) ab (I.chPtr.getD f 0))
  rcases hr with h | ⟨h1, h2, h3⟩
  · exact ⟨_, le_rfl, hlt, h⟩
  · exact ⟨r, by omega, by omega, h3⟩

theorem sumAB_eq (I : Inst) (cf : Cfg) (V : ByteArray) (f : ℕ) :
    ∀ n ab acc, sumAB I cf V f ab n acc = acc + ∑ x ∈ Finset.range n, minCand I cf V f (ab + x)
  | 0, ab, acc => by simp [sumAB]
  | n + 1, ab, acc => by
    rw [sumAB, sumAB_eq I cf V f n (ab + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Finset.sum_congr rfl fun x _ => show minCand I cf V f (ab + 1 + x) =
      minCand I cf V f (ab + (x + 1)) by rw [show ab + 1 + x = ab + (x + 1) by omega]]
    ring

theorem stateSum_eq (I : Inst) (cf : Cfg) (V : ByteArray) (f : ℕ) :
    stateSum I cf V f = ∑ ab ∈ Finset.range I.P, minCand I cf V f ab := by
  simp [stateSum, sumAB_eq]

theorem checkF_spec (I : Inst) (cf : Cfg) (V : ByteArray) (G c : ℕ) :
    ∀ n f0, checkF I cf V G c f0 n = true → ∀ f, f0 ≤ f → f < f0 + n →
      stateSum I cf V f ≤ I.P * (rd32 V (c * I.F + f) + G)
  | 0, _, _, f, h1, h2 => by omega
  | n + 1, f0, h, f, h1, h2 => by
    rw [checkF, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkF_spec I cf V G c n (f0 + 1) h.2 f (by omega) (by omega)

theorem checkHi_spec (I : Inst) (V : ByteArray) (G L : ℕ) :
    ∀ n hi0, checkHi I V G L hi0 n = true → ∀ hi, hi0 ≤ hi → hi < hi0 + n →
      checkCfg I V G (hi * I.NL + L) = true
  | 0, _, _, hi, h1, h2 => by omega
  | n + 1, hi0, h, hi, h1, h2 => by
    rw [checkHi, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkHi_spec I V G L n (hi0 + 1) h.2 hi (by omega) (by omega)

theorem checkL_spec (I : Inst) (V : ByteArray) (G : ℕ) :
    ∀ n L0, checkL I V G L0 n = true → ∀ L, L0 ≤ L → L < L0 + n → checkHi I V G L 0 I.P = true
  | 0, _, _, L, h1, h2 => by omega
  | n + 1, L0, h, L, h1, h2 => by
    rw [checkL, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkL_spec I V G n (L0 + 1) h.2 L (by omega) (by omega)

/-- Every low group lies in one chunk. -/
theorem exists_chunk {NL T L : ℕ} (hT : 0 < T) (hL : L < NL) :
    ∃ t < T, chunkLo NL T t ≤ L ∧ L < chunkHi NL T t := by
  set cs := (NL + T - 1) / T with hcs
  have hcs0 : 0 < cs := by
    rw [hcs]; exact Nat.div_pos (by omega) hT
  have hcover : NL ≤ T * cs := by
    have h1 := Nat.div_add_mod (NL + T - 1) T
    have h2 := Nat.mod_lt (NL + T - 1) hT
    rw [hcs]
    generalize T * ((NL + T - 1) / T) = X at *
    omega
  refine ⟨L / cs, ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hcs0]
    calc L < NL := hL
      _ ≤ T * cs := hcover
  · unfold chunkLo
    rw [← hcs]
    have := Nat.div_mul_le_self L cs
    omega
  · unfold chunkHi
    rw [← hcs]
    have := Nat.lt_div_mul_add (a := L) hcs0
    rw [Nat.min_def]
    split_ifs <;> nlinarith

/-- **The check in tasks** covers every state. -/
theorem checkPar_spec (I : Inst) (V : ByteArray) (G T : ℕ) (h : checkPar I V G T = true) :
    ∀ c < I.NL * I.P, ∀ f < I.F,
      stateSum I (prepCfg I c) V f ≤ I.P * (rd32 V (c * I.F + f) + G) := by
  intro c hc f hf
  have hNL : 0 < I.NL := by
    rcases Nat.eq_zero_or_pos I.NL with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  have hP : 0 < I.P := by
    rcases Nat.eq_zero_or_pos I.P with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  unfold checkPar at h
  rw [List.all_eq_true] at h
  obtain ⟨t, ht, h1, h2⟩ := exists_chunk (T := max T 1) (by omega)
    (Nat.mod_lt c hNL)
  have hslice := h _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  simp only [Task.spawn] at hslice
  unfold checkSlice at hslice
  have hL := checkL_spec I V G _ _ hslice (c % I.NL) h1 (by omega)
  have hhi := checkHi_spec I V G (c % I.NL) I.P 0 hL (c / I.NL) (Nat.zero_le _) (by
    rw [Nat.zero_add, Nat.div_lt_iff_lt_mul hNL]; rw [Nat.mul_comm]; exact hc)
  rw [show c / I.NL * I.NL + c % I.NL = c from Nat.div_add_mod' c I.NL] at hhi
  unfold checkCfg at hhi
  exact checkF_spec I _ V G c I.F 0 hhi f (Nat.zero_le _) (by omega)


/-! ## Facts from `setup` and `Represents` -/

variable {P : UInst}

lemma arr_getD {β : Type*} (l : List β) (i : ℕ) (d : β) : l.toArray.getD i d = l.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

lemma listMin_le' {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (h : l ≠ []) (x : α), x ∈ l → SpurProblem.listMin f l h ≤ f x
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp [SpurProblem.listMin]
  | a :: b :: rest, _, x, hx => by
    simp only [SpurProblem.listMin]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le' f (b :: rest) _ x hx')

lemma le_foldl_max : ∀ (l : List ℕ) (init x : ℕ), (x ∈ l ∨ x = init) → x ≤ l.foldl max init
  | [], init, x, h => by simp at h; simp [h]
  | y :: l, init, x, h => by
    simp only [List.foldl_cons]
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (le_max_right init x).trans (le_foldl_max l _ _ (Or.inr rfl))
      · exact le_foldl_max l _ _ (Or.inl h)
    · subst h
      exact (le_max_left x y).trans (le_foldl_max l _ _ (Or.inr rfl))

lemma getD_le_foldl_max (a : Array ℕ) (i : ℕ) : a.getD i 0 ≤ a.foldl max 0 := by
  rw [← Array.foldl_toList]
  by_cases hi : i < a.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact le_foldl_max _ _ _ (Or.inl (by simp))
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

lemma setup_spec {I : Inst} (h : setup P = some I) : setupOk P = true ∧ I = setupInst P := by
  unfold setup at h
  split_ifs at h with h1
  exact ⟨h1, (Option.some.inj h).symm⟩

lemma setupOk_spec (h : setupOk P = true) : 2 ≤ P.aut.w ∧ 0 < P.Ng ∧ 0 < P.Ny ∧ 0 < P.m ∧
    (classData P).ok = true ∧ ∀ q < P.aut.chPtr.foldl max 0,
      ((pairsOf P.aut q).filter (fun p => p.1 = 0)).length ≤ 1 := by
  simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun q hq => ?_⟩
  rw [Array.all_eq_true] at h6
  have := h6 q (by simpa using hq)
  simpa using this

lemma eqGrid_of (hP : Represents P Q) : EqGrid P Q.G :=
  ⟨hP.Ng_eq, hP.Ny_eq, hP.h_eq, hP.q_eq, hP.t_eq⟩

lemma eqSub_of (hP : Represents P Q) : ∃ S : SubGrid Q.G, EqSub P S ∧ Q.cost = kappaBar S := by
  obtain ⟨S, hm, hn, hset, hc⟩ := hP.cost_eq
  have hm0 : 0 < P.m := hm ▸ S.m_pos
  refine ⟨S, ⟨hm, fun a => hn a, fun a i => ?_⟩, hc⟩
  have ha : (a : ℕ) < P.Ng := hP.Ng_eq ▸ a.isLt
  have hi : (i : ℕ) < nSubOf P.Ng P.m P.T a := by
    have h1 := i.isLt
    have h2 := hn a
    unfold subCount at h2
    unfold nSubOf
    omega
  rw [hset a i, subEdgeSurv_eq hm0 ha hi, subEdgeSurv_eq hm0 ha hi.le]

/-- Every choice index of the table of a state is a choice of the automaton. -/
lemma exists_choice (e : Q.A.F ≃ Fin P.aut.nF)
    (he : ∀ f, (Q.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val),
      (e p.2).val)) = P.aut.choices (e f).val) (f : Q.A.F) {q : ℕ}
    (hq1 : P.aut.chPtr.getD (e f) 0 ≤ q) (hq2 : q < P.aut.chPtr.getD ((e f : ℕ) + 1) 0) :
    ∃ p ∈ Q.A.trans f, p.1.map (fun x => (x.1.1.val, x.1.2.val)) = pairsOf P.aut q ∧
      (e p.2 : ℕ) = P.aut.chNext.getD q 0 := by
  have h := he f
  set lo := P.aut.chPtr.getD (e f) 0
  set hi := P.aut.chPtr.getD ((e f : ℕ) + 1) 0
  have hlen : (Q.A.trans f).length = hi - lo := by
    have := congrArg List.length h
    simp only [List.length_map, AutTables.choices, List.length_range'] at this
    exact this
  have hk : q - lo < (Q.A.trans f).length := by omega
  refine ⟨(Q.A.trans f)[q - lo], List.getElem_mem hk, ?_⟩
  have hk' : q - lo < ((Q.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val),
      (e p.2).val))).length := by simpa using hk
  have h3 := List.getElem_of_eq h hk'
  simp only [List.getElem_map, AutTables.choices, List.getElem_range'] at h3
  have hq' : P.aut.chPtr.getD (e f) 0 + 1 * (q - lo) = q := by simp only [one_mul]; omega
  rw [hq'] at h3
  simp only [Prod.mk.injEq] at h3
  exact ⟨h3.1, h3.2⟩

/-- A state of the table has a choice. -/
lemma chPtr_lt (e : Q.A.F ≃ Fin P.aut.nF)
    (he : ∀ f, (Q.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val),
      (e p.2).val)) = P.aut.choices (e f).val) (f : Q.A.F) :
    P.aut.chPtr.getD (e f) 0 < P.aut.chPtr.getD ((e f : ℕ) + 1) 0 := by
  have h := congrArg List.length (he f)
  simp only [List.length_map, AutTables.choices, List.length_range'] at h
  have hne := Q.A.trans_ne f
  have : 0 < (Q.A.trans f).length := List.length_pos_of_ne_nil hne
  omega

/-! ## The edge costs -/

lemma encFrom_eq (dg : Array ℕ) (Ng : ℕ) : ∀ k s, encFrom dg Ng s k =
    encList Ng (List.ofFn fun l : Fin k => dg.getD (2 * (s + l) + 1) 0)
  | 0, _ => rfl
  | k + 1, s => by
    rw [encFrom, List.ofFn_succ, encList, encFrom_eq dg Ng k (s + 1)]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ,
      show ∀ l : ℕ, s + 1 + l = s + (l + 1) from fun l => by ring]

lemma encList_ofFn_pos (Ng : ℕ) : ∀ {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ),
    encList Ng (List.ofFn f) = f ⟨0, by omega⟩ + Ng * encList Ng
      (List.ofFn fun l : Fin (k - 1) => f ⟨l + 1, by have := l.isLt; omega⟩)
  | k + 1, _, f => by rw [List.ofFn_succ, encList]; rfl

/-- The bound of a window edge `(i, j)`, `1 ≤ i < j ≤ w`, by the entry `pairCost`. -/
theorem window_bound (hP : Represents P Q) (hok : (classData P).ok = true) {S : SubGrid Q.G}
    (hS : EqSub P S) (hc : Q.cost = kappaBar S) (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (e : Edge Q.w) (h1 : 1 ≤ (e.1.1 : ℕ)) :
    Q.edgeCostAt c a b e ≤ (pairCost (setupInst P) (cfgDigits Q c).toArray
      ((e.1.1 : ℕ) * (P.aut.w + 1) + e.1.2) : ℝ) / 10 ^ P.scaleExp := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  simp only at h1 ⊢
  have hij' : (i : ℕ) < j := hij
  have hjw : (j : ℕ) < Q.w + 1 := j.isLt
  have hw := hP.w_eq
  have hc1 : ((i : ℕ) * (P.aut.w + 1) + j) / (P.aut.w + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  have hc2 : ((i : ℕ) * (P.aut.w + 1) + j) % (P.aut.w + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold pairCost Inst.lookup
  simp only [show (setupInst P).w = P.aut.w from rfl, show (setupInst P).Ng = P.Ng from rfl,
    show (setupInst P).tbl = costTable (classData P) P.aut.w P.Ng P.Ny P.m from rfl, hc1, hc2]
  rw [ite_eq_left ⟨h1, hij'⟩]
  have henc : encFrom (cfgDigits Q c).toArray P.Ng (i - 1) (j - i) =
      encList P.Ng (gsList (fun l : Fin ((j : ℕ) - i) => Q.gammaOf c a ⟨(i : ℕ) + l, by
        have := l.isLt; omega⟩)) := by
    rw [encFrom_eq]
    unfold gsList
    congr 1
    congr 1
    funext l
    have hl := l.isLt
    rw [arr_getD, cfgDigits_getD_g c (by omega)]
    simp only [SpurProblem.gammaOf, show (i : ℕ) + l ≠ 0 by omega, dite_false,
      show (i : ℕ) + l - 1 = i - 1 + l by omega]
  have hy1 : (cfgDigits Q c).toArray.getD (2 * ((i : ℕ) - 1)) 0 = (Q.etaOf c b i : ℕ) := by
    rw [arr_getD, cfgDigits_getD_y c (by omega)]
    simp only [SpurProblem.etaOf, show (i : ℕ) ≠ 0 by omega, dite_false]
  have hy2 : (cfgDigits Q c).toArray.getD (2 * ((j : ℕ) - 1)) 0 = (Q.etaOf c b j : ℕ) := by
    rw [arr_getD, cfgDigits_getD_y c (by omega)]
    simp only [SpurProblem.etaOf, show (j : ℕ) ≠ 0 by omega, dite_false]
  rw [henc, hy1, hy2, costTable_getD _ _ _ _ _ (by omega) (encList_gsList_lt (eqGrid_of hP) _)]
  unfold SpurProblem.edgeCostAt
  rw [hc]
  exact kappaBar_le_costRow (eqGrid_of hP) S hS hok _ _ _ _

lemma encList_ofFn_congr (Ng : ℕ) {k k' : ℕ} (hk : k = k') (f : Fin k → ℕ) (g : Fin k' → ℕ)
    (h : ∀ (l : ℕ) (h1 : l < k) (h2 : l < k'), f ⟨l, h1⟩ = g ⟨l, h2⟩) :
    encList Ng (List.ofFn f) = encList Ng (List.ofFn g) := by
  subst hk
  congr 2
  funext l
  exact h l l.isLt l.isLt

/-- The bound of an edge `(0, j)` of the new point by the entry `rowCost`. -/
theorem new_bound (hP : Represents P Q) (hok : (classData P).ok = true) {S : SubGrid Q.G}
    (hS : EqSub P S) (hc : Q.cost = kappaBar S) (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny)
    (e : Edge Q.w) (h0 : (e.1.1 : ℕ) = 0) :
    Q.edgeCostAt c a b e ≤ (rowCost (setupInst P) (cfgDigits Q c).toArray
      ((Array.range (P.aut.w + 1)).map fun j => encFrom (cfgDigits Q c).toArray P.Ng 0 (j - 1))
      ((e.1.2 : ℕ) * (P.Ng * P.Ny) + ((a : ℕ) * P.Ny + b)) : ℝ) / 10 ^ P.scaleExp := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  simp only at h0 ⊢
  have hj : (i : ℕ) < j := hij
  have hjw : (j : ℕ) < Q.w + 1 := j.isLt
  have hw := hP.w_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  have ha : (a : ℕ) < P.Ng := hNg ▸ a.isLt
  have hb : (b : ℕ) < P.Ny := hNy ▸ b.isLt
  have hab : (a : ℕ) * P.Ny + b < P.Ng * P.Ny := by nlinarith
  have hP0 : 0 < P.Ng * P.Ny := by omega
  have hr1 : ((j : ℕ) * (P.Ng * P.Ny) + ((a : ℕ) * P.Ny + b)) / (P.Ng * P.Ny) = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP0, Nat.div_eq_of_lt hab]; simp
  have hr2 : ((j : ℕ) * (P.Ng * P.Ny) + ((a : ℕ) * P.Ny + b)) % (P.Ng * P.Ny) = a * P.Ny + b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hab]
  have hr3 : ((a : ℕ) * P.Ny + b) / P.Ny = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]; simp
  have hr4 : ((a : ℕ) * P.Ny + b) % P.Ny = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  unfold rowCost Inst.lookup
  simp only [show (setupInst P).w = P.aut.w from rfl, show (setupInst P).Ng = P.Ng from rfl,
    show (setupInst P).Ny = P.Ny from rfl, show (setupInst P).P = P.Ng * P.Ny from rfl,
    show (setupInst P).tbl = costTable (classData P) P.aut.w P.Ng P.Ny P.m from rfl, hr1, hr2,
    hr3, hr4]
  rw [ite_eq_left ⟨by omega, by omega⟩, getD_map_range _ (by omega),
    costTable_getD _ _ _ _ _ (by omega) (by
      have := encList_gsList_lt (eqGrid_of hP) (fun l : Fin (j : ℕ) => Q.gammaOf c a
        ⟨l, by have := l.isLt; omega⟩)
      have h2 : encList P.Ng (gsList fun l : Fin (j : ℕ) => Q.gammaOf c a
          ⟨l, by have := l.isLt; omega⟩) =
          (a : ℕ) + P.Ng * encFrom (cfgDigits Q c).toArray P.Ng 0 ((j : ℕ) - 1) := by
        unfold gsList
        rw [encList_ofFn_pos P.Ng (by omega), encFrom_eq]
        refine congrArg₂ (· + ·) (by simp [SpurProblem.gammaOf]) (congrArg (P.Ng * ·) ?_)
        apply encList_ofFn_congr _ rfl
        intro l h1 h2
        rw [arr_getD, Nat.zero_add, cfgDigits_getD_g c (by omega)]
        simp [SpurProblem.gammaOf]
      rw [← h2]; exact this)]
  unfold SpurProblem.edgeCostAt
  simp only
  rw [hc]
  refine le_of_le_of_eq (kappaBar_le_costRow (eqGrid_of hP) S hS hok _ _ _ _) ?_
  have hg : encList P.Ng (gsList (fun l : Fin ((j : ℕ) - i) => Q.gammaOf c a
      ⟨(i : ℕ) + l, by have := l.isLt; omega⟩)) =
      (a : ℕ) + P.Ng * encFrom (cfgDigits Q c).toArray P.Ng 0 ((j : ℕ) - 1) := by
    unfold gsList
    rw [encList_ofFn_pos P.Ng (by omega), encFrom_eq]
    refine congrArg₂ (· + ·) ?_ (congrArg (P.Ng * ·) ?_)
    · simp [SpurProblem.gammaOf, h0]
    · apply encList_ofFn_congr _ (by omega)
      intro l h1 h2
      rw [arr_getD, Nat.zero_add, cfgDigits_getD_g c (by omega)]
      simp only [SpurProblem.gammaOf, show (i : ℕ) + (l + 1) ≠ 0 by omega, dite_false,
        show (i : ℕ) + (l + 1) - 1 = l by omega]
  have hδ : absDiff (Q.etaOf c b i : ℕ) (Q.etaOf c b j : ℕ) =
      absDiff (b : ℕ) ((cfgDigits Q c).toArray.getD (2 * ((j : ℕ) - 1)) 0) := by
    simp only [SpurProblem.etaOf, h0, dite_true]
    rw [arr_getD, cfgDigits_getD_y c (by omega)]
    simp only [show (j : ℕ) ≠ 0 by omega, dite_false]
  rw [hg, hδ, show (j : ℕ) - i = j by omega]

/-! ## The cost of a choice -/

lemma sum_map_split {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => ¬ p x).map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x
    · simp [hx, ih]; ring
    · simp [hx, ih]; ring

lemma sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

lemma foldl_add_eq (g : ℕ → ℕ) : ∀ (l : List ℕ) (init : ℕ),
    l.foldl (fun s code => s + g code) init = init + (l.map g).sum
  | [], _ => by simp
  | x :: l, init => by rw [List.foldl_cons, foldl_add_eq g l]; simp; ring

/-- The per-configuration data of the configuration `cIdx c`. -/
lemma prepCfg_spec (hP : Represents P Q) (c : Q.Config) :
    let I := setupInst P
    let dg := (cfgDigits Q c).toArray
    let cf := prepCfg I (cIdx Q P.Ng P.Ny c)
    (∀ q < I.nch, cf.cw.getD q 0 = ((I.winC.getD q []).map fun code =>
      ((Array.range ((I.w + 1) * (I.w + 1))).map fun code => pairCost I dg code).getD code 0).sum) ∧
    (∀ idx < (I.w + 1) * I.P, cf.rows.getD idx 0 = rowCost I dg
      ((Array.range (P.aut.w + 1)).map fun j => encFrom dg P.Ng 0 (j - 1)) idx) ∧
    cf.L = cIdx Q P.Ng P.Ny c % I.NL := by
  intro I dg cf
  have hdec : decodeList (cIdx Q P.Ng P.Ny c) I.rad = cfgDigits Q c := by
    rw [show I.rad = radList P.Ng P.Ny Q.w by rw [hP.w_eq]; rfl]
    exact decode_cIdx hP.Ng_eq hP.Ny_eq c
  refine ⟨fun q hq => ?_, fun idx hidx => ?_, rfl⟩
  · simp only [cf, prepCfg, hdec]
    rw [getD_map_range _ hq, foldl_add_eq, zero_add]
  · simp only [cf, prepCfg, hdec]
    rw [getD_map_range _ hidx]
    rfl

/-- The cost of a choice is at most `cw[q] + rows[rowB[q] + ab]` at the scale `S`. -/
theorem choiceCost_le (hP : Represents P Q) (hok : (classData P).ok = true) {S : SubGrid Q.G}
    (hS : EqSub P S) (hc : Q.cost = kappaBar S)
    (hshape : ∀ q < P.aut.chPtr.foldl max 0,
      ((pairsOf P.aut q).filter (fun p => p.1 = 0)).length ≤ 1)
    (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) {q : ℕ} (hq : q < (setupInst P).nch)
    (ch : List (Edge Q.w)) (hch : ch.map (fun x => (x.1.1.val, x.1.2.val)) = pairsOf P.aut q) :
    Q.choiceCost c a b ch ≤ (((prepCfg (setupInst P) (cIdx Q P.Ng P.Ny c)).cw.getD q 0 +
      (prepCfg (setupInst P) (cIdx Q P.Ng P.Ny c)).rows.getD
        ((setupInst P).rowB.getD q 0 + ((a : ℕ) * P.Ny + b)) 0 : ℕ) : ℝ) / 10 ^ P.scaleExp := by
  obtain ⟨hcw, hrows, -⟩ := prepCfg_spec hP c
  set I := setupInst P
  set dg := (cfgDigits Q c).toArray
  set encJ := (Array.range (P.aut.w + 1)).map fun j => encFrom dg P.Ng 0 (j - 1)
  set ab := (a : ℕ) * P.Ny + b
  have hw := hP.w_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  have hab : ab < P.Ng * P.Ny := by
    have : (a : ℕ) < P.Ng := hNg ▸ a.isLt
    have : (b : ℕ) < P.Ny := hNy ▸ b.isLt
    simp only [ab]; nlinarith
  -- the bound of every edge
  let B : Edge Q.w → ℕ := fun e => if 1 ≤ (e.1.1 : ℕ) then
    pairCost I dg ((e.1.1 : ℕ) * (P.aut.w + 1) + e.1.2) else rowCost I dg encJ ((e.1.2 : ℕ) *
      (P.Ng * P.Ny) + ab)
  have hB : ∀ e ∈ ch, Q.edgeCostAt c a b e ≤ (B e : ℝ) / 10 ^ P.scaleExp := by
    intro e _
    simp only [B]
    split_ifs with h1
    · exact window_bound hP hok hS hc c a b e h1
    · exact new_bound hP hok hS hc c a b e (by omega)
  unfold SpurProblem.choiceCost
  refine (sum_map_le ch _ _ hB).trans (le_of_eq ?_)
  have hdiv : ∀ l : List (Edge Q.w), (l.map fun x => (B x : ℝ) / 10 ^ P.scaleExp).sum =
      ((l.map B).sum : ℝ) / 10 ^ P.scaleExp := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => simp [ih, add_div]
  rw [hdiv]
  congr 2
  -- the window part
  have hwin : I.winC.getD q [] = ((ch.filter fun x => 1 ≤ (x.1.1 : ℕ)).map fun x =>
      (x.1.1 : ℕ) * (P.aut.w + 1) + x.1.2) := by
    have hq' : q < P.aut.chPtr.foldl max 0 := hq
    simp only [I, setupInst]
    rw [getD_map_of_lt _ _ (by simp only [Array.size_map, Array.size_range]; exact hq') (d' := []),
      getD_map_range _ hq', ← hch, List.filter_map, List.map_map]
    rfl
  have hcode : ∀ x ∈ ch.filter (fun x => 1 ≤ (x.1.1 : ℕ)),
      (x.1.1 : ℕ) * (P.aut.w + 1) + x.1.2 < (I.w + 1) * (I.w + 1) := by
    intro x _
    have h1 := x.2
    have h2 := x.1.2.isLt
    change (x.1.1 : ℕ) * (P.aut.w + 1) + x.1.2 < (P.aut.w + 1) * (P.aut.w + 1)
    have : (x.1.1 : ℕ) < x.1.2 := h1
    rw [← hw]
    nlinarith
  have hcw' : (prepCfg I (cIdx Q P.Ng P.Ny c)).cw.getD q 0 =
      ((ch.filter fun x => 1 ≤ (x.1.1 : ℕ)).map B).sum := by
    rw [hcw q hq, hwin, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have h1 : 1 ≤ (x.1.1 : ℕ) := by simpa using (List.mem_filter.mp hx).2
    simp only [Function.comp_apply, B, h1, ite_true]
    exact getD_map_range _ (hcode x hx) 0
  -- the edge of the new point
  have hnew : ((ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map B).sum =
      (prepCfg I (cIdx Q P.Ng P.Ny c)).rows.getD (I.rowB.getD q 0 + ab) 0 := by
    have hq' : q < P.aut.chPtr.foldl max 0 := hq
    have hrowB : I.rowB.getD q 0 = newJOf (pairsOf P.aut q) * (P.Ng * P.Ny) := by
      simp only [I, setupInst]
      rw [getD_map_of_lt _ _ (by simp only [Array.size_map, Array.size_range]; exact hq')
        (d' := []), getD_map_range _ hq']
    have hf : (pairsOf P.aut q).filter (fun p => p.1 = 0) =
        (ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ)) := by
      rw [← hch, List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      by_cases h : (x.1.1 : ℕ) = 0 <;> simp [h]
    have hlen := hshape q hq'
    rw [hf, List.length_map] at hlen
    have hJ : newJOf (pairsOf P.aut q) = newJOf ((ch.filter fun x => ¬ 1 ≤ (x.1.1 : ℕ)).map
        fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ))) := by
      unfold newJOf
      rw [hf]
      congr 1
      symm
      rw [List.filter_eq_self]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at this ⊢
      omega
    have hrowsI : ∀ idx < (P.aut.w + 1) * (P.Ng * P.Ny),
        (prepCfg I (cIdx Q P.Ng P.Ny c)).rows.getD idx 0 = rowCost I dg encJ idx :=
      fun idx h => hrows idx h
    rw [hrowB, hJ]
    have hsub : ∀ x ∈ ch.filter (fun x => ¬ 1 ≤ (x.1.1 : ℕ)), ¬ 1 ≤ (x.1.1 : ℕ) := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    generalize ch.filter (fun x => ¬ 1 ≤ (x.1.1 : ℕ)) = L at hlen hsub ⊢
    rcases L with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp only [List.map_nil, List.sum_nil]
      rw [show newJOf [] = 0 from rfl, zero_mul, zero_add, hrowsI ab (by nlinarith)]
      unfold rowCost
      have : ab / I.P = 0 := Nat.div_eq_of_lt hab
      simp [this]
    · have hx0 : ¬ 1 ≤ (x.1.1 : ℕ) := hsub x (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, B, hx0,
        ite_false]
      rw [show newJOf [((x.1.1 : ℕ), (x.1.2 : ℕ))] = x.1.2 by
        simp [newJOf, show (x.1.1 : ℕ) = 0 by omega]]
      rw [hrowsI _ (by
        have := x.1.2.isLt
        rw [← hw]
        nlinarith)]
    · simp at hlen
  rw [sum_map_split ch (fun x => 1 ≤ (x.1.1 : ℕ)) B, hcw', hnew]

/-! ## The certificate inequality at one state -/

lemma pHeight_eq_inv (hP : Represents P Q) (b : Fin Q.G.Ny) : Q.G.pHeight b = 1 / Q.G.Ny := by
  have hN : (0 : ℝ) < Q.G.Ny := by exact_mod_cast Q.G.Ny_pos
  have hh := Q.G.h_pos
  rw [WP_U1.pHeight_eq, hP.t_eq, hP.t_eq]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  field_simp
  ring

lemma term_eq_bestValue (hke : Q.P.ke = 0) (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng)
    (b : Fin Q.G.Ny) : Q.term V s a b = Q.bestValue V s.1 s.2 a b := by
  have hdir : ∀ y : Fin Q.G.Ny, Q.P.dir y = 0 := by
    intro y
    unfold SpurParams.dir
    have := y.isLt
    simp only [hke]
    split_ifs <;> omega
  have hrow : Q.rowOf s.2 a = none := by
    unfold SpurProblem.rowOf
    simp only [hdir, ite_true]
  unfold SpurProblem.term
  rw [hrow]
  cases Q.A.spurTo s.1 <;> rfl

lemma sum_fin_fin (m n : ℕ) (F : ℕ → ℝ) :
    ∑ a : Fin m, ∑ b : Fin n, F ((a : ℕ) * n + b) = ∑ x ∈ Finset.range (m * n), F x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun b => F (m * n + b)) n]

end WP_U5

open WP_U5 in
/-- Soundness of the integer value iteration and check (BC:274). The table is
`V s = rd32 Vt (cIdx s.2 · F + e s.1) / 10^E` for the table `Vt` of the value iteration; for
`ke = 0` the certificate operator is the left side of (9.1) summed over the `N_g N_y` class
pairs of probability `1/(N_g N_y)`, and the check bounds it state by state. For `ke > 0`
`certify` returns `false`. -/
theorem certOp_le_of_certify (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (sweeps tasks gNum : ℕ) (h : certify P sweeps tasks gNum = true) :
    ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + (gNum : ℝ) / 10 ^ P.scaleExp := by
  unfold certify at h
  split_ifs at h with hke
  rcases hsetup : setup P with _ | I
  · rw [hsetup] at h; exact absurd h (by simp)
  rw [hsetup] at h
  simp only at h
  obtain ⟨hok0, rfl⟩ := setup_spec hsetup
  obtain ⟨hw2, hNg0, hNy0, hm0, hok, hshape⟩ := setupOk_spec hok0
  set I := setupInst P with hI
  set Vt := iterate I sweeps tasks
  have hchk := checkPar_spec I Vt gNum tasks h
  obtain ⟨e, he, -⟩ := hP.aut_eq
  obtain ⟨S, hS, hc⟩ := eqSub_of hP
  have hw := hP.w_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  have hke' : Q.P.ke = 0 := hP.ke_eq.trans hke
  set E := P.scaleExp
  have hS10 : (0 : ℝ) < 10 ^ E := by positivity
  refine ⟨fun s => (rd32 Vt (cIdx Q P.Ng P.Ny s.2 * P.aut.nF + e s.1) : ℝ) / 10 ^ E,
    fun s => ?_⟩
  obtain ⟨f, c⟩ := s
  set cf := prepCfg I (cIdx Q P.Ng P.Ny c)
  have hcL : cf.L = cIdx Q P.Ng P.Ny c % I.NL := (prepCfg_spec hP c).2.2
  -- the class probabilities and the term without spurs
  have hNgR : (Q.G.Ng : ℝ) = P.Ng := by exact_mod_cast hNg
  have hNyR : (Q.G.Ny : ℝ) = P.Ny := by exact_mod_cast hNy
  -- the bound of one class pair
  have hbest : ∀ (a : Fin Q.G.Ng) (b : Fin Q.G.Ny),
      Q.bestValue (fun s => (rd32 Vt (cIdx Q P.Ng P.Ny s.2 * P.aut.nF + e s.1) : ℝ) / 10 ^ E)
        f c a b ≤ (minCand I cf Vt (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E := by
    intro a b
    have hlt := chPtr_lt e he f
    obtain ⟨q, hq1, hq2, hq3⟩ := minCand_spec I cf Vt (e f) ((a : ℕ) * P.Ny + b) hlt
    obtain ⟨p, hp, hp1, hp2⟩ := exists_choice e he f hq1 hq2
    have hqn : q < I.nch :=
      lt_of_lt_of_le hq2 (getD_le_foldl_max P.aut.chPtr ((e f : ℕ) + 1))
    have hcost := choiceCost_le hP hok hS hc hshape c a b hqn p.1 hp1
    have hnext := cIdx_next hNg hNy (hw ▸ hw2) c a b
    unfold SpurProblem.bestValue
    refine (listMin_le' _ _ _ p hp).trans ?_
    rw [hq3]
    unfold candAt
    simp only
    rw [show (cf.L * I.P + ((a : ℕ) * P.Ny + b)) * I.F + I.chNext.getD q 0 =
        cIdx Q P.Ng P.Ny (Q.nextConfig c a b) * P.aut.nF + e p.2 by
      rw [hcL, hnext, hp2]
      show _ = _
      simp only [I, setupInst]
      rw [hw]
      ring]
    push_cast
    rw [add_div]
    exact add_le_add (by exact_mod_cast hcost) le_rfl
  -- the sum over the class pairs
  have hw2' : 2 ≤ Q.w := by rw [hw]; exact hw2
  have hstate := hchk (cIdx Q P.Ng P.Ny c) (by
      have := cIdx_lt hNg hNy c
      change cIdx Q P.Ng P.Ny c < P.Ny * (P.Ng * P.Ny) ^ (P.aut.w - 2) * (P.Ng * P.Ny)
      rw [← hw]
      calc cIdx Q P.Ng P.Ny c < P.Ny * (P.Ng * P.Ny) ^ (Q.w - 1) := this
        _ = P.Ny * (P.Ng * P.Ny) ^ (Q.w - 2) * (P.Ng * P.Ny) := by
          rw [show Q.w - 1 = Q.w - 2 + 1 by omega, pow_succ]; ring)
    (e f) (e f).isLt
  rw [stateSum_eq] at hstate
  unfold SpurProblem.certOp
  calc ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b *
        Q.term (fun s => (rd32 Vt (cIdx Q P.Ng P.Ny s.2 * P.aut.nF + e s.1) : ℝ) / 10 ^ E)
          (f, c) a b
      ≤ ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((minCand I cf Vt (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [term_eq_bestValue hke', pGap_eq_inv (eqGrid_of hP), pHeight_eq_inv hP, hNgR, hNyR]
        have h1 : (1 : ℝ) / P.Ng * (1 / P.Ny) = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hbest a b) (by positivity)
    _ = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
          (minCand I cf Vt (e f) ab : ℝ)) / 10 ^ E) := by
        rw [Finset.sum_div, Finset.mul_sum]
        have := sum_fin_fin Q.G.Ng Q.G.Ny (fun x => 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((minCand I cf Vt (e f) x : ℝ) / 10 ^ E))
        rw [← hNg, ← hNy]
        rw [← hNg, ← hNy] at this
        exact this
    _ ≤ (rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) / 10 ^ E + (gNum : ℝ) / 10 ^ E := by
        have hP0 : (0 : ℝ) < ((P.Ng * P.Ny : ℕ) : ℝ) := by
          have : 0 < P.Ng * P.Ny := Nat.mul_pos hNg0 hNy0
          exact_mod_cast this
        have h1 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (minCand I cf Vt (e f) ab : ℝ)) ≤
            ((P.Ng * P.Ny : ℕ) : ℝ) * ((rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) +
              gNum) := by
          have := hstate
          exact_mod_cast this
        have h2 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (minCand I cf Vt (e f) ab : ℝ)) /
            ((P.Ng * P.Ny : ℕ) : ℝ) ≤
              (rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) + gNum := by
          rw [div_le_iff₀ hP0]; linarith
        calc 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
              (minCand I cf Vt (e f) ab : ℝ)) / 10 ^ E)
            = ((∑ ab ∈ Finset.range (P.Ng * P.Ny), (minCand I cf Vt (e f) ab : ℝ)) /
                ((P.Ng * P.Ny : ℕ) : ℝ)) / 10 ^ E := by ring
          _ ≤ ((rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) + gNum) / 10 ^ E :=
            div_le_div_of_nonneg_right h2 hS10.le
          _ = _ := add_div _ _ _

/-- M5a-L and M5b-L shape: a checked instance bounds `β` (BC:280). -/
theorem upper_of_certify (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost) (P : UInst)
    (hP : Represents P Q) (sweeps tasks gNum : ℕ) (h : certify P sweeps tasks gNum = true)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ P.scaleExp :=
  upper_of_table Q hcost _ (certOp_le_of_certify Q P hP sweeps tasks gNum h) β hβ

end TSPConstant
