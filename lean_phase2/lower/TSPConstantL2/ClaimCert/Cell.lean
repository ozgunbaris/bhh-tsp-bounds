/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Value

/-!
# Soundness of the claim checker: the value of a cell

`cellC` folds `boxStep` over the class vectors of the cell and adds the positive values of the
usable boxes. `fold_lo`: the result is a lower bound of the sum, over the boxes that the fold adds
(`selB`), of any numbers that the box values bound from below.
-/

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b TSPConstant.WP_N8c
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

variable {α : Type} [DirArith α]

/-- The boxes of a cell whose value `cellC` adds. -/
def selB (ops : Ops α) (a1x a1y a2x a2y n0 n1 : α) (C : CGeo α)
    (T0 T1 T2 : Array (Thunk (WP_N8c.SiteR α))) (dlo : Ival α) (dhi : Option (Ival α))
    (val : Bool) (cs : ℕ × ℕ × ℕ) : Bool :=
  (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).1 == 2 && val &&
    !(skipU n0 n1 (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2) &&
    ((boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi).2 &&
      Elem.pos (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi).1)

theorem boxStep_snd (ops : Ops α) (a1x a1y a2x a2y n0 n1 : α) (C : CGeo α)
    (T0 T1 T2 : Array (Thunk (WP_N8c.SiteR α))) (dlo : Ival α) (dhi : Option (Ival α))
    (val : Bool) (acc : ℕ × Option (α × Bool)) (cs : ℕ × ℕ × ℕ) :
    (boxStep ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val acc cs).2 =
      if selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val cs then
        some (match acc.2 with
          | none => boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi
          | some s => Elem.addLo s
              (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi))
      else acc.2 := by
  unfold boxStep selB
  dsimp only
  by_cases h1 : ((boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).1 == 2 && val &&
      !(skipU n0 n1 (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2)) = true
  · rw [if_pos h1]
    by_cases h2 : ((boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi).2 &&
        Elem.pos (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi).1) = true
    · rw [if_pos h2, if_pos (by rw [h1, h2]; rfl)]
      try rfl
    · rw [if_neg h2, if_neg (by rw [h1]; simpa using h2)]
      try rfl
  · rw [if_neg h1, if_neg (by
      intro h
      simp only [Bool.and_eq_true] at h
      exact h1 (by simp only [Bool.and_eq_true]; exact h.1))]
    try rfl

variable [DirArithModel α]

/-- An optional lower bound: every value present is a lower bound of `X`. -/
def LoOpt (o : Option (α × Bool)) (X : ℝ) : Prop := ∀ s, o = some s → Elem.Lo s X

/-- **The fold of a cell**: the sum of the values that the fold adds is a lower bound of `X` plus
the sum of `P` over the boxes that it adds, when each added value is a lower bound of a
nonnegative `P`. -/
theorem fold_lo (ops : Ops α) (a1x a1y a2x a2y n0 n1 : α) (C : CGeo α)
    (T0 T1 T2 : Array (Thunk (WP_N8c.SiteR α))) (dlo : Ival α) (dhi : Option (Ival α))
    (val : Bool) (P : ℕ × ℕ × ℕ → ℝ) :
    ∀ (l : List (ℕ × ℕ × ℕ)),
    (∀ cs ∈ l, selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val cs = true →
      Elem.Lo (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi) (P cs) ∧
        0 ≤ P cs) →
    ∀ (acc : ℕ × Option (α × Bool)) (X : ℝ), LoOpt acc.2 X → 0 ≤ X →
    LoOpt (l.foldl (boxStep ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) acc).2
      (X + ((l.filter (selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val)).map P).sum)
  | [], _, acc, X, h, _ => by simpa using h
  | cs :: l, hP, acc, X, h, hX => by
    rw [List.foldl_cons]
    have hl : ∀ c ∈ l, selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val c = true →
        Elem.Lo (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 c.1 c.2.1 c.2.2).2 dlo dhi) (P c) ∧
          0 ≤ P c := fun c hc => hP c (List.mem_cons_of_mem _ hc)
    by_cases hs : selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val cs = true
    · obtain ⟨hv, hp⟩ := hP cs List.mem_cons_self hs
      rw [List.filter_cons_of_pos hs, List.map_cons, List.sum_cons, ← add_assoc]
      refine fold_lo ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val P l hl _ _ ?_ (by linarith)
      intro s hs'
      rw [boxStep_snd, if_pos hs] at hs'
      cases hacc : acc.2 with
      | none =>
        rw [hacc] at hs'
        simp only [Option.some.injEq] at hs'
        subst hs'
        exact hv.mono (by linarith)
      | some s0 =>
        rw [hacc] at hs'
        simp only [Option.some.injEq] at hs'
        subst hs'
        exact Elem.lo_add (h s0 hacc) hv
    · rw [List.filter_cons_of_neg hs]
      refine fold_lo ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val P l hl _ _ ?_ hX
      intro s hs'
      rw [boxStep_snd, if_neg hs] at hs'
      exact h s hs'

/-! ## The boxes of a cell are exclusive -/

omit [DirArithModel α] in
theorem classList_nodup (C : CGeo α) (j : ℕ) : (classList 1 C j).Nodup := by
  simp only [classList, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> decide

omit [DirArithModel α] in
theorem boxList_nodup (C : CGeo α) : (boxList 1 C).Nodup := by
  unfold boxList
  rw [List.nodup_flatMap]
  refine ⟨fun c0 _ => ?_, (classList_nodup C 0).imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c1 _ => (classList_nodup C 2).map fun x y h => by simpa using h,
      (classList_nodup C 1).imp fun {a b} hab => ?_⟩
    intro x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, h⟩ := hy
    simp only [Prod.mk.injEq] at h
    exact hab h.2.1.symm
  · intro x hx hy
    simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨_, -, _, -, rfl⟩ := hx
    obtain ⟨_, -, _, -, h⟩ := hy
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

omit [DirArithModel α] in
theorem mem_boxList {C : CGeo α} {cs : ℕ × ℕ × ℕ} (h : cs ∈ boxList 1 C) :
    cs.1 ∈ classList 1 C 0 ∧ cs.2.1 ∈ classList 1 C 1 ∧ cs.2.2 ∈ classList 1 C 2 := by
  simp only [boxList, List.mem_flatMap, List.mem_map] at h
  obtain ⟨c0, h0, c1, h1, c2, h2, rfl⟩ := h
  exact ⟨h0, h1, h2⟩

/-- `clsOf` of a code of a class list. -/
theorem codes_ok {C : CGeo α} {j c : ℕ} (h : c ∈ classList 1 C j) : IsC c ∨ c = cB := by
  rcases mem_classList h with e | ⟨-, e⟩ | ⟨-, e | e⟩ | ⟨-, e⟩
  · exact Or.inl (Or.inl e)
  · exact Or.inr e
  · exact Or.inl (Or.inr (Or.inl e))
  · exact Or.inl (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr e)))

/-- **The boxes that a cell selects are `Exclusive`.** -/
theorem exclusive_sel (a1x a1y a2x a2y : α) (C : CGeo α) (R : ℕ × ℕ × ℕ → RadV α)
    (sel : ℕ × ℕ × ℕ → Bool) :
    ClaimBox.Exclusive (((boxList 1 C).filter sel).map
      fun cs => boxOf a1x a1y a2x a2y C cs (R cs)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [List.map_map]
    refine ((boxList_nodup C).sublist List.filter_sublist).map_on fun x hx y hy hxy => ?_
    have hx' := mem_boxList (List.mem_of_mem_filter hx)
    have hy' := mem_boxList (List.mem_of_mem_filter hy)
    have e0 := congrFun hxy 0
    have e1 := congrFun hxy 1
    have e2 := congrFun hxy 2
    simp only [Function.comp, boxOf, clsV, sel3] at e0 e1 e2
    obtain ⟨x0, x1, x2⟩ := x
    obtain ⟨y0, y1, y2⟩ := y
    simp only at e0 e1 e2 hx' hy'
    rw [clsOf_inj (codes_ok hx'.1) (codes_ok hy'.1) (by simpa using e0),
      clsOf_inj (codes_ok hx'.2.1) (codes_ok hy'.2.1) (by simpa using e1),
      clsOf_inj (codes_ok hx'.2.2) (codes_ok hy'.2.2) (by simpa using e2)]
  · have key : ∀ cs ∈ boxList 1 C, sel3 cs.1 cs.2.1 cs.2.2 j.val ∈ classList 1 C j.val := by
      intro cs hcs
      obtain ⟨h0, h1, h2⟩ := mem_boxList hcs
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    cases hr : rel C j.val
    · right
      intro b hb
      simp only [List.mem_map, List.mem_filter] at hb
      obtain ⟨cs, ⟨hcs, -⟩, rfl⟩ := hb
      have hm := key cs hcs
      rcases mem_classList hm with e | ⟨-, e⟩ | ⟨h', -⟩ | ⟨-, e⟩
      · simp [boxOf, clsV, e, clsOf, cA, cO, cCl]
      · simp [boxOf, clsV, e, clsOf, cA, cB, cO, cCl]
      · rw [hr] at h'; exact absurd h' (by decide)
      · simp [boxOf, clsV, e, clsOf, cA, cB, cO, cCl, cM]
    · left
      intro b hb
      simp only [List.mem_map, List.mem_filter] at hb
      obtain ⟨cs, ⟨hcs, -⟩, rfl⟩ := hb
      have hm := key cs hcs
      exact clsOf_ne_M (codes_ok hm) (ne_cM_of_rel hm hr)

/-! ## The level and bin parts of `PointOK` -/

/-- The enclosures `z1 = l w`, `z2 = 2 l w` of `levelLoopC` and the site enclosures
`sH = z2 + 2bϑ + ρ̄/κ - 1`, `sF = z1 + 2bϑ + ρ̄/κ - 1` of `binLoopC` bound `η`, `2η` and `σ_j` for
`η ≤ l w` and `D ≥ D_b`. -/
theorem level_bin_encl {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) {θ w : ℚ}
    (hθ : 0 < θ) {l b : ℕ} (hb : 1 ≤ b) {η Dsz : ℝ} (hlw : η ≤ (l : ℝ) * w)
    (hD : Dr θ b ≤ Dsz) {rh : α} {ρ : ℝ} (hρ : ρ ≤ val rh) :
    let z1 : Ival α := (Ival.ofNat l).mul (Ival.ofRat w)
    let z2 : Ival α := (Ival.ofNat (2 * l)).mul (Ival.ofRat w)
    let sh : Ival α := (Ival.ofNat (2 * b)).mul (Ival.ofRat θ)
    let rk : Ival α := (pt rh).div (pt κ)
    (∃ Z1, Encl z1 Z1 ∧ η ≤ Z1) ∧ (∃ Z2, Encl z2 Z2 ∧ 2 * η ≤ Z2) ∧
    (∃ S, Encl (((z2.add sh).add rk).sub Ival.one) S ∧
      2 * η + ρ / val κ - 1 - val c / (val κ * Dsz) ≤ S) ∧
    (∃ S, Encl (((z1.add sh).add rk).sub Ival.one) S ∧
      η + ρ / val κ - 1 - val c / (val κ * Dsz) ≤ S) := by
  intro z1 z2 sh rk
  have hz1 : Encl z1 ((l : ℝ) * (w : ℝ)) := (Encl.ofNat l).mul (Encl.ofRat w)
  have hz2 : Encl z2 (((2 * l : ℕ) : ℝ) * (w : ℝ)) := (Encl.ofNat _).mul (Encl.ofRat w)
  have hsh : Encl sh (((2 * b : ℕ) : ℝ) * (θ : ℝ)) := (Encl.ofNat _).mul (Encl.ofRat θ)
  have hrk : Encl rk (val rh / val κ) := (pt_sound rh).div (pt_sound κ)
  have ht := tau_le hθ hb hD
  have hk : 0 < val κ := by rw [hκ]; exact kappa0_pos
  have hρk : ρ / val κ ≤ val rh / val κ := div_le_div_of_nonneg_right hρ hk.le
  have hcD : -(val c / (val κ * Dsz)) ≤ 2 * b * θ := by
    rw [hκ, hc, ← neg_div]; exact ht
  refine ⟨⟨_, hz1, hlw⟩, ⟨_, hz2, by push_cast; linarith⟩,
    ⟨_, ((hz2.add hsh).add hrk).sub Encl.one, by push_cast; linarith⟩,
    ⟨_, ((hz1.add hsh).add hrk).sub Encl.one, by push_cast; linarith⟩⟩

/-- The site enclosure of `binLoopC` for the share `1/2` (`z = z2`) or `1` (`z = z1`). -/
def sEnc (κ : α) (z sh : Ival α) (rh : α) : Ival α := ((z.add sh).add ((pt rh).div (pt κ))).sub Ival.one

/-- **`PointOK` at every point of a cell** whose bounds `geo`, `cgeo` are valid, for `η ≤ l w` and
`D ≥ D_b`. -/
theorem pointOK_of {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (h0 : val (DirArith.zeroDn : α) = 0)
    {a1x a1y a2x a2y δ : α} (hδ : 0 ≤ val δ) (hgok : (Mbar.geo a1x a1y a2x a2y δ).ok = true)
    (hcok : (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ
      (geoV (Mbar.geo a1x a1y a2x a2y δ))).ok = true) {ξ1 ξ2 : Pt}
    (hdl : ∀ j < 3, nrm (xiN ξ1 ξ2 j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j))
    {θ w : ℚ} (hθ : 0 < θ) {l b : ℕ} (hb : 1 ≤ b) {η Dsz : ℝ} (hlw : η ≤ (l : ℝ) * w)
    (hD : Dr θ b ≤ Dsz) :
    let G := Mbar.geo a1x a1y a2x a2y δ
    let z1 : Ival α := (Ival.ofNat l).mul (Ival.ofRat w)
    let z2 : Ival α := (Ival.ofNat (2 * l)).mul (Ival.ofRat w)
    let sh : Ival α := (Ival.ofNat (2 * b)).mul (Ival.ofRat θ)
    PointOK κ (val c) a1x a1y a2x a2y δ z1 z2
      (fun j => sel3 (sEnc κ z2 sh (G.rh 0)) (sEnc κ z2 sh (G.rh 1)) (sEnc κ z2 sh (G.rh 2)) j)
      (fun j => sel3 (sEnc κ z1 sh (G.rh 0)) (sEnc κ z1 sh (G.rh 1)) (sEnc κ z1 sh (G.rh 2)) j)
      ξ1 ξ2 η Dsz := by
  intro G z1 z2 sh
  have hG := geo_sound h1 h0 hδ hgok hdl
  have hρ : ∀ j : Fin 3, ClaimBox.rhoC ξ1 ξ2 j ≤ val (G.rh j.val) := fun j => by
    rw [rhoC_eq]; exact (hG.rh j.val j.2).2
  have hk : 0 < val κ := by rw [hκ]; exact kappa0_pos
  have E := fun (j : Fin 3) => level_bin_encl (c := c) hκ hc hθ hb hlw hD (hρ j)
  refine ⟨hG, cgeo_sound h1 h0 hδ hgok hcok hdl, hdl, hk, h1, h0, (E 0).1, (E 0).2.1,
    fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact (E 0).2.2.1
    · exact (E 1).2.2.1
    · exact (E 2).2.2.1
  · fin_cases j
    · exact (E 0).2.2.2
    · exact (E 1).2.2.2
    · exact (E 2).2.2.2

/-! ## One cell -/

theorem siteOf_nn (V : GeoV α) (C : CGeo α) (W : LevU α) (sH sF : Ival α) (j c : ℕ)
    (fa pf : Bool) (hK : C.K3 ≤ 2) (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1)
    (hok : (siteOf V C W sH sF j c fa pf).ok = true) : SiteNN (siteOf V C W sH sF j c fa pf) := by
  unfold siteOf at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢
  all_goals first
    | exact siteC_nn hok
    | exact siteB_nn hK h1

theorem code_lt {C : CGeo α} {j c : ℕ} (h : c ∈ classList 1 C j) : c < 6 := by
  rcases codes_ok h with (e | e | e | e) | e <;> subst e <;> decide

set_option maxRecDepth 8000 in
/-- **One cell of the claim checker** (Proposition 5.12, one level and one bin): the value `v`
of `cellC` with its flag gives a `ClaimCell` with `Ψ = v`. -/
theorem claimCell_of_bin {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0)
    {a1x a1y a2x a2y δ : α} {x1 y1 x2 y2 h μ1 μ2 : ℝ} (hh : 0 < h)
    (hμ1 : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1))
    (hμ2 : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1))
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) (hδ : 0 ≤ val δ)
    (hc1 : ∀ ξ ∈ csqr x1 y1 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 0) ≤ val δ)
    (hc2 : ∀ ξ ∈ csqr x2 y2 h, nrm (ξ - WP_N8b.siteR a1x a1y a2x a2y 1) ≤ val δ)
    (hG : (Mbar.geo a1x a1y a2x a2y δ).ok = true)
    (hC : (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ
      (geoV (Mbar.geo a1x a1y a2x a2y δ))).ok = true)
    {θ w : ℚ} (hθ : 0 < θ) (hw : 0 < w) {l b : ℕ} (hl : 1 ≤ l) (hb : 1 ≤ b)
    {ops : Ops α} (hops : OpsOK ops) (n0 n1 : α) (vl : Bool) {v : α × Bool}
    (hv : (cellC ops a1x a1y a2x a2y n0 n1 (geoV (Mbar.geo a1x a1y a2x a2y δ))
      (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ)))
      (levU (pairK κ (geoV (Mbar.geo a1x a1y a2x a2y δ))
        (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
        ((Ival.ofNat l).mul (Ival.ofRat w)) ((Ival.ofNat (2 * l)).mul (Ival.ofRat w)))
      (boxList 1 (TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ (geoV (Mbar.geo a1x a1y a2x a2y δ))))
      (sEnc κ ((Ival.ofNat (2 * l)).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 0))
      (sEnc κ ((Ival.ofNat (2 * l)).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 1))
      (sEnc κ ((Ival.ofNat (2 * l)).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 2))
      (sEnc κ ((Ival.ofNat l).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 0))
      (sEnc κ ((Ival.ofNat l).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 1))
      (sEnc κ ((Ival.ofNat l).mul (Ival.ofRat w)) ((Ival.ofNat (2 * b)).mul (Ival.ofRat θ))
        ((Mbar.geo a1x a1y a2x a2y δ).rh 2))
      (binEdge κ c θ b) (dhiIv κ c θ b) vl).2 = some v) (hvok : v.2 = true) :
    ∃ Cc : ClaimCell kappa0 c0, Cc.x1 = x1 ∧ Cc.y1 = y1 ∧ Cc.x2 = x2 ∧ Cc.y2 = y2 ∧ Cc.h = h ∧
      Cc.μ1 = μ1 ∧ Cc.μ2 = μ2 ∧ Cc.ηlo = w * ((l : ℝ) - 1) ∧ Cc.ηhi = w * l ∧
      Cc.Dlo = Dr θ b ∧ Cc.Dhi = DrHi θ b ∧ Cc.Ψ = val v.1 := by
  set G := Mbar.geo a1x a1y a2x a2y δ
  set V := geoV G
  set C := TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ V with hCdef
  set z1 : Ival α := (Ival.ofNat l).mul (Ival.ofRat w)
  set z2 : Ival α := (Ival.ofNat (2 * l)).mul (Ival.ofRat w)
  set sh : Ival α := (Ival.ofNat (2 * b)).mul (Ival.ofRat θ)
  set W := levU (pairK κ V C) z1 z2
  set sH : ℕ → Ival α := fun j => sel3 (sEnc κ z2 sh (G.rh 0)) (sEnc κ z2 sh (G.rh 1))
    (sEnc κ z2 sh (G.rh 2)) j with hsH
  set sF : ℕ → Ival α := fun j => sel3 (sEnc κ z1 sh (G.rh 0)) (sEnc κ z1 sh (G.rh 1))
    (sEnc κ z1 sh (G.rh 2)) j with hsF
  set T0 := siteTab V C W (sH 0) (sF 0) 0
  set T1 := siteTab V C W (sH 1) (sF 1) 1
  set T2 := siteTab V C W (sH 2) (sF 2) 2
  set dlo := binEdge κ c θ b
  set dhi := dhiIv κ c θ b
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hDpos := Dr_pos hθ hb
  have hDD : ∀ D ∈ DrHi θ b, Dr θ b < D := by
    intro D hD
    by_cases hb1 : b = 1
    · simp [DrHi, hb1] at hD
    · simp only [DrHi, hb1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hD
      rw [← hD]
      exact Dr_lt hθ (by omega)
  have hdhi : Option.Rel Encl dhi (DrHi θ b) := by
    simp only [dhi]
    unfold dhiIv DrHi
    by_cases hb1 : b = 1
    · simp only [hb1, beq_self_eq_true, ↓reduceIte]
      exact Option.Rel.none
    · have : (b == 1) = false := by simpa using hb1
      simp only [this, hb1, Bool.false_eq_true, ↓reduceIte]
      exact Option.Rel.some (binEdge_encl hκ hc θ (b - 1))
  have hK : C.K3 ≤ 2 := K3_le C a1x a1y a2x a2y δ V hCdef
  -- the boxes that the cell adds
  set R : ℕ × ℕ × ℕ → RadV α := fun cs => (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2
  set sel := selB ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi vl
  set P : ℕ × ℕ × ℕ → ℝ := fun cs =>
    (boxOf a1x a1y a2x a2y C cs (R cs)).D.Psi (Dr θ b) (DrHi θ b)
  have hsites : ∀ cs ∈ boxList 1 C, sel cs = true →
      let r := boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2
      r.2.s0 = siteOf V C W (sH 0) (sF 0) 0 cs.1 (cs.2.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).1 ∧
      r.2.s1 = siteOf V C W (sH 1) (sF 1) 1 cs.2.1 (cs.1 == cA) (pfl C cs.1 cs.2.1 cs.2.2).2 ∧
      r.2.s2 = siteOf V C W (sH 2) (sF 2) 2 cs.2.2 (pfl C cs.1 cs.2.1 cs.2.2).1
        (pfl C cs.1 cs.2.1 cs.2.2).2 ∧
      (r.2.s0.ok = true ∧ r.2.s1.ok = true ∧ r.2.s2.ok = true) ∧
      (r.2.s0.ku ≤ r.2.s0.kl ∧ r.2.s1.ku ≤ r.2.s1.kl ∧ r.2.s2.ku ≤ r.2.s2.kl) := by
    intro cs hcs hs
    obtain ⟨m0, m1, m2⟩ := mem_boxList hcs
    have hst : (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).1 = 2 := by
      simp only [sel, selB, Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1.1.1
    exact boxC_sites V C W sH sF (code_lt m0) (code_lt m1) (code_lt m2) hst
  have hP : ∀ cs ∈ boxList 1 C, sel cs = true →
      Elem.Lo (boxVal ops a1x a1y a2x a2y (boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2).2 dlo dhi) (P cs) ∧
        0 ≤ P cs := by
    intro cs hcs hs
    obtain ⟨e0, e1, e2, ⟨k0, k1, k2⟩, -⟩ := hsites cs hcs hs
    have n0' : SiteNN (R cs).s0 := by
      simp only [R]; rw [e0] at k0 ⊢; exact siteOf_nn _ _ _ _ _ _ _ _ _ hK h1 k0
    have n1' : SiteNN (R cs).s1 := by
      simp only [R]; rw [e1] at k1 ⊢; exact siteOf_nn _ _ _ _ _ _ _ _ _ hK h1 k1
    have n2' : SiteNN (R cs).s2 := by
      simp only [R]; rw [e2] at k2 ⊢; exact siteOf_nn _ _ _ _ _ _ _ _ _ hK h1 k2
    have hbv := boxVal_sound (a1x := a1x) (a1y := a1y) (a2x := a2x) (a2y := a2y) (R := R cs)
      (dlo := dlo) (dhi := dhi) hops hz h1 (radOK_of n0' n1' n2') (binEdge_encl hκ hc θ b) hdhi
      hDpos.le (fun D hD => (hDD D hD).le)
    refine ⟨hbv, ?_⟩
    show (0 : ℝ) ≤ MDisks.Psi _ _ _
    unfold MDisks.Psi
    exact le_max_left _ _
  have hfold := fold_lo ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi vl P (boxList 1 C) hP
    (0, none) 0 (fun s hs => by simp at hs) le_rfl
  have hΨ : val v.1 ≤ (((boxList 1 C).filter sel).map P).sum := by
    have := (hfold v hv hvok).2
    simpa using this
  refine ⟨⟨x1, y1, x2, y2, h, μ1, μ2, w * ((l : ℝ) - 1), w * l, Dr θ b, DrHi θ b, val v.1, hh,
    ⟨by nlinarith, by nlinarith⟩, ⟨hDpos, hDD⟩, hμ1, hμ2, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 hξ1 ξ2 hξ2 η hη
  have ha2 : WP_N8b.siteR a1x a1y a2x a2y 2 = (1, 0) := by
    simp [WP_N8b.siteR, siteX, siteY, h1, hz.2]
  have hdl : ∀ j < 3, nrm (xiN ξ1 ξ2 j - WP_N8b.siteR a1x a1y a2x a2y j) ≤ val (dlv δ j) := by
    intro j hj
    interval_cases j
    · simp only [dlv, xiN]; exact hc1 ξ1 hξ1.1
    · simp only [dlv, xiN]; exact hc2 ξ2 hξ2.1
    · simp only [dlv, xiN, ha2]; simp [hz.2, nrm]
  have hlw : η ≤ (l : ℝ) * w := by linarith [hη.2, mul_comm (w : ℝ) l]
  refine ⟨((boxList 1 C).filter sel).map fun cs => boxOf a1x a1y a2x a2y C cs (R cs),
    exclusive_sel a1x a1y a2x a2y C R sel, fun bx hbx Dsz hD1 _ => ?_, ?_⟩
  · simp only [List.mem_map, List.mem_filter] at hbx
    obtain ⟨cs, ⟨hcs, hs⟩, rfl⟩ := hbx
    obtain ⟨e0, e1, e2, hok, hk⟩ := hsites cs hcs hs
    have hPt := pointOK_of (c := c) hκ hc h1 hz.2 hδ hG hC hdl hθ hb hlw hD1
    rw [hc] at hPt
    rw [← hκ]
    exact box_adm hPt hcs e0 e1 e2 hok hk
  · rw [List.map_map]
    exact hΨ

end

end ClaimCert

end TSPConstantL2
