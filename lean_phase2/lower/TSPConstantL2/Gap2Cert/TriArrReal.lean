/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriDeriv
import TSPConstantL2.Gap2Cert.TriPairReal

/-!
# G12 (iii): a sufficient condition for `Arrangement`

`Arrangement cs rs z n Φ idx` of `TSPConstantL2/Gap2/TriDeriv.lean` asks that on every angular piece
`[Φ k, Φ (k + 1)]` the ray from `z` leaves disc `idx k` first. This file reduces it to finitely
many strict inequalities that an interval check can certify (`arrangement_of_cond`):

* `z` strictly inside the three discs, the three pairs of circles crossing;
* breakpoints `-π = Φ 0 < Φ 1 < … < Φ n = π`, and the direction from `z` of each of the six
  crossing points `X_ij^±` (`crossPt`) is one of `Φ 1, …, Φ (n - 1)` (`dirArg`, the principal
  argument);
* on each piece one test angle `t` with `R_(idx k)(t) < R_j(t)` for `j ≠ idx k`.

The argument: two exit distances `R_i`, `R_j` are equal at a direction `ψ` only if the common exit
point lies on both circles (`exitPt_on_circle`), that is, is a crossing point
(`eq_crossPt_of_on_circles`), so `ψ` is a crossing direction (`dirArg_rayPt`); inside a piece
`R_j - R_i` has no zero and keeps the sign of the test (`piece_nonneg`, intermediate value
theorem).
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

open TSPConstant
open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

/-! ## Crossing points -/

/-- The distance of two points. -/
def pdist (p q : Pt) : ℝ := √((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)

theorem pdist_comm (p q : Pt) : pdist p q = pdist q p := by
  unfold pdist; congr 1; ring

/-- The crossing point `X_ij^s = cᵢ + a u + s h u⊥` of the circles `(cᵢ, rᵢ)`, `(cⱼ, rⱼ)`, with
`u = (cⱼ - cᵢ)/d`, `u⊥ = (-u₂, u₁)`, `a = trA d rᵢ rⱼ`, `h = trH d rᵢ rⱼ`. -/
def crossPt (ci cj : Pt) (ri rj s : ℝ) : Pt :=
  (ci.1 + trA (pdist ci cj) ri rj * ((cj.1 - ci.1) / pdist ci cj) -
      s * trH (pdist ci cj) ri rj * ((cj.2 - ci.2) / pdist ci cj),
    ci.2 + trA (pdist ci cj) ri rj * ((cj.2 - ci.2) / pdist ci cj) +
      s * trH (pdist ci cj) ri rj * ((cj.1 - ci.1) / pdist ci cj))

theorem pdist_sq (p q : Pt) : pdist p q ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem unit_sq {p q : Pt} (hd : 0 < pdist p q) :
    ((q.1 - p.1) / pdist p q) ^ 2 + ((q.2 - p.2) / pdist p q) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, ← pdist_sq, div_self (by positivity)]

/-- `X_ij^±` lies on both circles. -/
theorem crossPt_on_circles {ci cj : Pt} {ri rj s : ℝ} (hc : Cross (pdist ci cj) ri rj)
    (hs : s ^ 2 = 1) :
    ((crossPt ci cj ri rj s).1 - ci.1) ^ 2 + ((crossPt ci cj ri rj s).2 - ci.2) ^ 2 = ri ^ 2 ∧
      ((crossPt ci cj ri rj s).1 - cj.1) ^ 2 + ((crossPt ci cj ri rj s).2 - cj.2) ^ 2 = rj ^ 2 := by
  set d := pdist ci cj with hd
  have hd0 : 0 < d := hc.1
  have hu := unit_sq hd0
  set ux := (cj.1 - ci.1) / d with hux
  set uy := (cj.2 - ci.2) / d with huy
  have ex : cj.1 = ci.1 + d * ux := by rw [hux]; field_simp; ring
  have ey : cj.2 = ci.2 + d * uy := by rw [huy]; field_simp; ring
  have h2 := trH_sq hc
  have h2' := trH_sq hc.symm
  rw [← trH_symm] at h2'
  have hadd := trA_add d ri rj hd0.ne'
  unfold crossPt
  simp only [← hd, ← hux, ← huy]
  constructor
  · have : (ci.1 + trA d ri rj * ux - s * trH d ri rj * uy - ci.1) ^ 2 +
        (ci.2 + trA d ri rj * uy + s * trH d ri rj * ux - ci.2) ^ 2
        = (trA d ri rj ^ 2 + s ^ 2 * trH d ri rj ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
    rw [this, hu, hs, one_mul, mul_one, h2]; ring
  · rw [ex, ey]
    have : (ci.1 + trA d ri rj * ux - s * trH d ri rj * uy - (ci.1 + d * ux)) ^ 2 +
        (ci.2 + trA d ri rj * uy + s * trH d ri rj * ux - (ci.2 + d * uy)) ^ 2 =
        ((d - trA d ri rj) ^ 2 + s ^ 2 * trH d ri rj ^ 2) * (ux ^ 2 + uy ^ 2) := by ring
    have hda : d - trA d ri rj = trA d rj ri := by linarith
    rw [this, hu, hs, one_mul, mul_one, hda, h2']; ring

/-- A point on both circles of a crossing pair is `X_ij^+` or `X_ij^-`. -/
theorem eq_crossPt_of_on_circles {ci cj P : Pt} {ri rj : ℝ} (hc : Cross (pdist ci cj) ri rj)
    (hi : (P.1 - ci.1) ^ 2 + (P.2 - ci.2) ^ 2 = ri ^ 2)
    (hj : (P.1 - cj.1) ^ 2 + (P.2 - cj.2) ^ 2 = rj ^ 2) :
    P = crossPt ci cj ri rj 1 ∨ P = crossPt ci cj ri rj (-1) := by
  set d := pdist ci cj with hd
  have hd0 : 0 < d := hc.1
  have hu := unit_sq hd0
  have hdsq := pdist_sq ci cj
  rw [← hd] at hdsq
  set ux := (cj.1 - ci.1) / d with hux
  set uy := (cj.2 - ci.2) / d with huy
  have ex : cj.1 - ci.1 = d * ux := by rw [hux]; field_simp
  have ey : cj.2 - ci.2 = d * uy := by rw [huy]; field_simp
  set p1 := P.1 - ci.1
  set p2 := P.2 - ci.2
  -- `p · u = a`
  have hpa : p1 * ux + p2 * uy = trA d ri rj := by
    have e : (P.1 - cj.1) = p1 - d * ux := by rw [← ex]; ring
    have e' : (P.2 - cj.2) = p2 - d * uy := by rw [← ey]; ring
    rw [e, e'] at hj
    have : 2 * d * (p1 * ux + p2 * uy) = d ^ 2 + ri ^ 2 - rj ^ 2 := by
      have : (p1 - d * ux) ^ 2 + (p2 - d * uy) ^ 2 =
          (p1 ^ 2 + p2 ^ 2) - 2 * d * (p1 * ux + p2 * uy) + d ^ 2 * (ux ^ 2 + uy ^ 2) := by ring
      rw [this, hu, hi] at hj
      linarith
    unfold trA
    field_simp
    linarith
  set t := -p1 * uy + p2 * ux with ht
  have hp1 : p1 = trA d ri rj * ux - t * uy := by
    rw [← hpa, ht]; linear_combination (-p1) * hu
  have hp2 : p2 = trA d ri rj * uy + t * ux := by
    rw [← hpa, ht]; linear_combination (-p2) * hu
  have ht2 : t ^ 2 = trH d ri rj ^ 2 := by
    rw [trH_sq hc]
    have : p1 ^ 2 + p2 ^ 2 = (trA d ri rj ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2) := by
      rw [hp1, hp2]; ring
    rw [hu, mul_one, hi] at this
    linarith
  have e1 : P.1 = ci.1 + p1 := by ring
  have e2 : P.2 = ci.2 + p2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht2 with h | h
  · refine Or.inl (Prod.ext ?_ ?_)
    · simp only [crossPt, ← hd, ← hux, ← huy]; rw [e1, hp1, h]; ring
    · simp only [crossPt, ← hd, ← hux, ← huy]; rw [e2, hp2, h]; ring
  · refine Or.inr (Prod.ext ?_ ?_)
    · simp only [crossPt, ← hd, ← hux, ← huy]; rw [e1, hp1, h]; ring
    · simp only [crossPt, ← hd, ← hux, ← huy]; rw [e2, hp2, h]; ring

/-! ## Exit points and directions -/

/-- The exit point of the ray from `z` in direction `ψ` for the disc `B(c, r)`. -/
def exitPt (z c : Pt) (r ψ : ℝ) : Pt := rayPt z (radOf z c r ψ) ψ

/-- The exit point lies on the circle. -/
theorem exitPt_on_circle {z c : Pt} {r : ℝ} (hz : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < r ^ 2)
    (ψ : ℝ) : ((exitPt z c r ψ).1 - c.1) ^ 2 + ((exitPt z c r ψ).2 - c.2) ^ 2 = r ^ 2 := by
  set w : Pt := (z.1 - c.1, z.2 - c.2) with hwdef
  have hw' : w.1 ^ 2 + w.2 ^ 2 < r ^ 2 := hz
  have hS := rayP_sq_add_rayS_sq w ψ
  have hq : 0 ≤ r ^ 2 - rayS w ψ ^ 2 := by nlinarith [sq_nonneg (rayP w ψ)]
  have hsq := Real.sq_sqrt hq
  have hcs := Real.sin_sq_add_cos_sq ψ
  unfold exitPt rayPt radOf radR
  simp only [← hwdef]
  set R := -rayP w ψ + √(r ^ 2 - rayS w ψ ^ 2) with hR
  have e : (z.1 + R * Real.cos ψ - c.1) ^ 2 + (z.2 + R * Real.sin ψ - c.2) ^ 2 =
      R ^ 2 + 2 * R * rayP w ψ + (w.1 ^ 2 + w.2 ^ 2) := by
    simp only [hwdef, rayP]
    linear_combination R ^ 2 * hcs
  rw [e]
  have : (R + rayP w ψ) ^ 2 = r ^ 2 - rayS w ψ ^ 2 := by rw [hR]; ring_nf; rw [hsq]
  nlinarith

/-- The principal direction of `P` seen from `z`. -/
def dirArg (z P : Pt) : ℝ := Complex.arg ⟨P.1 - z.1, P.2 - z.2⟩

/-- The direction of `z + ρ e(ψ)` is `ψ` for `ρ > 0` and `ψ ∈ (-π, π]`. -/
theorem dirArg_rayPt (z : Pt) {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : ψ ∈ Ioc (-Real.pi) Real.pi) :
    dirArg z (rayPt z ρ ψ) = ψ := by
  unfold dirArg rayPt
  have : (⟨z.1 + ρ * Real.cos ψ - z.1, z.2 + ρ * Real.sin ψ - z.2⟩ : ℂ) =
      (ρ : ℂ) * (Complex.cos ψ + Complex.sin ψ * Complex.I) := by
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
  rw [this, Complex.arg_real_mul _ hρ, Complex.arg_cos_add_sin_mul_I hψ]

/-- **Equal exit distances happen only at crossing directions.** -/
theorem dir_of_radOf_eq {z ci cj : Pt} {ri rj ψ : ℝ} (hc : Cross (pdist ci cj) ri rj)
    (hzi : (z.1 - ci.1) ^ 2 + (z.2 - ci.2) ^ 2 < ri ^ 2)
    (hzj : (z.1 - cj.1) ^ 2 + (z.2 - cj.2) ^ 2 < rj ^ 2) (hψ : ψ ∈ Ioc (-Real.pi) Real.pi)
    (he : radOf z ci ri ψ = radOf z cj rj ψ) :
    ψ = dirArg z (crossPt ci cj ri rj 1) ∨ ψ = dirArg z (crossPt ci cj ri rj (-1)) := by
  have hP : exitPt z ci ri ψ = exitPt z cj rj ψ := by unfold exitPt; rw [he]
  have h1 := exitPt_on_circle hzi ψ
  have h2 := exitPt_on_circle hzj ψ
  rw [← hP] at h2
  have hpos : 0 < radOf z ci ri ψ := radR_pos hzi ψ
  rcases eq_crossPt_of_on_circles hc h1 h2 with e | e
  · left; rw [← e]; unfold exitPt; rw [dirArg_rayPt z hpos hψ]
  · right; rw [← e]; unfold exitPt; rw [dirArg_rayPt z hpos hψ]

/-! ## One piece -/

/-- A continuous function on `[a, b]` without zero in `(a, b)` and positive at one point of `[a, b]`
is nonnegative on `[a, b]`. -/
theorem piece_nonneg {g : ℝ → ℝ} {a b t : ℝ} (hg : Continuous g) (hz : ∀ ψ ∈ Ioo a b, g ψ ≠ 0)
    (ht : t ∈ Icc a b) (hpos : 0 < g t) : ∀ ψ ∈ Icc a b, 0 ≤ g ψ := by
  -- first the open interval
  have hopen : ∀ ψ ∈ Ioo a b, 0 < g ψ := by
    intro ψ hψ
    by_contra hneg
    push Not at hneg
    have hlt : g ψ < 0 := lt_of_le_of_ne hneg (hz ψ hψ)
    -- a zero between `t` and `ψ`
    rcases le_total t ψ with htψ | hψt
    · obtain ⟨ζ, hζ, hgζ⟩ := intermediate_value_Icc' htψ hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g ψ) (g t) from ⟨hlt.le, hpos.le⟩)
      have hζt : ζ ≠ t := fun e => by rw [e] at hgζ; linarith
      have hζψ : ζ ≠ ψ := fun e => by rw [e] at hgζ; linarith
      exact hz ζ ⟨lt_of_le_of_lt ht.1 (lt_of_le_of_ne hζ.1 (Ne.symm hζt)),
        lt_of_lt_of_le (lt_of_le_of_ne hζ.2 hζψ) hψ.2.le⟩ hgζ
    · obtain ⟨ζ, hζ, hgζ⟩ := intermediate_value_Icc hψt hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g ψ) (g t) from ⟨hlt.le, hpos.le⟩)
      have hζt : ζ ≠ t := fun e => by rw [e] at hgζ; linarith
      have hζψ : ζ ≠ ψ := fun e => by rw [e] at hgζ; linarith
      exact hz ζ ⟨lt_of_le_of_lt hψ.1.le (lt_of_le_of_ne hζ.1 (Ne.symm hζψ)),
        lt_of_lt_of_le (lt_of_le_of_ne hζ.2 hζt) ht.2⟩ hgζ
  intro ψ hψ
  rcases eq_or_lt_of_le hψ.1 with h1 | h1
  · rcases eq_or_lt_of_le ht.1 with h2 | h2
    · rw [← h1, h2]; exact hpos.le
    · -- `ψ = a < t`: the limit from the right
      have hab : a < b := h2.trans_le ht.2
      have hcl : IsClosed {x | 0 ≤ g x} := isClosed_le continuous_const hg
      have hsub : Ioo a b ⊆ {x | 0 ≤ g x} := fun x hx => (hopen x hx).le
      have := hcl.closure_subset_iff.mpr hsub
      rw [closure_Ioo hab.ne] at this
      exact this hψ
  · rcases eq_or_lt_of_le hψ.2 with h3 | h3
    · rcases eq_or_lt_of_le ht.2 with h4 | h4
      · rw [h3, ← h4]; exact hpos.le
      · have hab : a < b := ht.1.trans_lt h4
        have hcl : IsClosed {x | 0 ≤ g x} := isClosed_le continuous_const hg
        have hsub : Ioo a b ⊆ {x | 0 ≤ g x} := fun x hx => (hopen x hx).le
        have := hcl.closure_subset_iff.mpr hsub
        rw [closure_Ioo hab.ne] at this
        exact this hψ
    · exact (hopen ψ ⟨h1, h3⟩).le

/-! ## The arrangement -/

theorem brk_le {Φ : ℕ → ℝ} {n : ℕ} (hm : ∀ k < n, Φ k < Φ (k + 1)) {m k : ℕ} (hmk : m ≤ k)
    (hk : k ≤ n) : Φ m ≤ Φ k := by
  induction k with
  | zero => rw [Nat.le_zero.mp hmk]
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hm k (by omega)).le
    · rw [show m = k + 1 by omega]

/-- Every crossing point `X_ab^s` lies strictly outside the third disc `l` or its direction is a
breakpoint. -/
def CrossCovered (cs : Fin 3 → Pt) (rs : Fin 3 → ℝ) (z : Pt) (n : ℕ) (Φ : ℕ → ℝ) : Prop :=
  ∀ a b l : Fin 3, a < b → l ≠ a → l ≠ b → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    rs l ^ 2 < ((crossPt (cs a) (cs b) (rs a) (rs b) s).1 - (cs l).1) ^ 2 +
        ((crossPt (cs a) (cs b) (rs a) (rs b) s).2 - (cs l).2) ^ 2 ∨
      ∃ m, 0 < m ∧ m < n ∧ dirArg z (crossPt (cs a) (cs b) (rs a) (rs b) s) = Φ m

/-- Equal exit distances `R_a = R_b ≤ R_l` at `ψ`: the common exit point is a crossing point of
`a`, `b` in the closed disc `l`, in direction `ψ`. -/
theorem cross_of_radOf_eq {z : Pt} {cs : Fin 3 → Pt} {rs : Fin 3 → ℝ} {a b l : Fin 3} {ψ : ℝ}
    (hr : ∀ i, 0 < rs i) (hz : ∀ i, (z.1 - (cs i).1) ^ 2 + (z.2 - (cs i).2) ^ 2 < rs i ^ 2)
    (hc : Cross (pdist (cs a) (cs b)) (rs a) (rs b)) (hψ : ψ ∈ Ioc (-Real.pi) Real.pi)
    (he : radOf z (cs a) (rs a) ψ = radOf z (cs b) (rs b) ψ)
    (hl : radOf z (cs a) (rs a) ψ ≤ radOf z (cs l) (rs l) ψ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ψ = dirArg z (crossPt (cs a) (cs b) (rs a) (rs b) s) ∧
      ((crossPt (cs a) (cs b) (rs a) (rs b) s).1 - (cs l).1) ^ 2 +
        ((crossPt (cs a) (cs b) (rs a) (rs b) s).2 - (cs l).2) ^ 2 ≤ rs l ^ 2 := by
  have hP : exitPt z (cs a) (rs a) ψ = exitPt z (cs b) (rs b) ψ := by unfold exitPt; rw [he]
  have h1 := exitPt_on_circle (hz a) ψ
  have h2 := exitPt_on_circle (hz b) ψ
  rw [← hP] at h2
  have hpos : 0 < radOf z (cs a) (rs a) ψ := radR_pos (hz a) ψ
  have hdir : dirArg z (exitPt z (cs a) (rs a) ψ) = ψ := dirArg_rayPt z hpos hψ
  have hin : exitPt z (cs a) (rs a) ψ ∈ cdisk (cs l) (rs l) :=
    (mem_cdisk_ray_iff (hr l) (hz l) hpos.le ψ).mpr hl
  have hin' : ((exitPt z (cs a) (rs a) ψ).1 - (cs l).1) ^ 2 +
      ((exitPt z (cs a) (rs a) ψ).2 - (cs l).2) ^ 2 ≤ rs l ^ 2 := by
    have h := (Real.sqrt_le_left (hr l).le).mp hin
    exact h
  rcases eq_crossPt_of_on_circles hc h1 h2 with e | e
  · exact ⟨1, Or.inl rfl, by rw [← e, hdir], by rw [← e]; exact hin'⟩
  · exact ⟨-1, Or.inr rfl, by rw [← e, hdir], by rw [← e]; exact hin'⟩

theorem exists_third : ∀ I j : Fin 3, j ≠ I → ∃ l : Fin 3, l ≠ I ∧ l ≠ j := by decide

/-- **The arrangement from strict, finitely many conditions.** -/
theorem arrangement_of_cond {cs : Fin 3 → Pt} {rs : Fin 3 → ℝ} {z : Pt} {n : ℕ} {Φ : ℕ → ℝ}
    {idx : ℕ → Fin 3} (hr : ∀ i, 0 < rs i)
    (hz : ∀ i, (z.1 - (cs i).1) ^ 2 + (z.2 - (cs i).2) ^ 2 < rs i ^ 2)
    (hc : ∀ i j : Fin 3, i < j → Cross (pdist (cs i) (cs j)) (rs i) (rs j))
    (h0 : Φ 0 = -Real.pi) (hn : Φ n = Real.pi) (hm : ∀ k < n, Φ k < Φ (k + 1))
    (hdir : CrossCovered cs rs z n Φ)
    (htest : ∀ k < n, ∃ t ∈ Icc (Φ k) (Φ (k + 1)), ∀ j, j ≠ idx k →
      radOf z (cs (idx k)) (rs (idx k)) t < radOf z (cs j) (rs j) t) :
    Arrangement cs rs z n Φ idx := by
  refine ⟨hr, hz, h0, hn, fun k hk => (hm k hk).le, ?_⟩
  intro k hk ψ hψ
  obtain ⟨t, ht, hlt⟩ := htest k hk
  have hpi : ∀ ψ' ∈ Ioo (Φ k) (Φ (k + 1)), ψ' ∈ Ioc (-Real.pi) Real.pi := by
    intro ψ' hψ'
    have a1 := brk_le hm (Nat.zero_le k) hk.le
    have a2 := brk_le hm (show k + 1 ≤ n by omega) le_rfl
    rw [h0] at a1
    rw [hn] at a2
    exact ⟨by linarith [hψ'.1], by linarith [hψ'.2]⟩
  -- breakpoints are not inside the piece
  have hnot : ∀ ψ' ∈ Ioo (Φ k) (Φ (k + 1)), ∀ m, 0 < m → m < n → Φ m ≠ ψ' := by
    intro ψ' hψ' m _ hmn e
    rcases Nat.lt_or_ge k m with h | h
    · have := brk_le hm (show k + 1 ≤ m by omega) hmn.le
      linarith [hψ'.2]
    · have := brk_le hm h hk.le
      linarith [hψ'.1]
  generalize hI : idx k = I at hlt ⊢
  -- a crossing of `I` and `j` in the closed disc `l` is not inside the piece
  have hcr : ∀ j l : Fin 3, j ≠ I → l ≠ I → l ≠ j → ∀ ψ' ∈ Ioo (Φ k) (Φ (k + 1)),
      radOf z (cs I) (rs I) ψ' = radOf z (cs j) (rs j) ψ' →
      radOf z (cs I) (rs I) ψ' ≤ radOf z (cs l) (rs l) ψ' → False := by
    intro j l hj hl hlj ψ' hψ' he hle
    have go : ∀ a b : Fin 3, a < b → l ≠ a → l ≠ b →
        radOf z (cs a) (rs a) ψ' = radOf z (cs b) (rs b) ψ' →
        radOf z (cs a) (rs a) ψ' ≤ radOf z (cs l) (rs l) ψ' → False := by
      intro a b hab hla hlb hab' hal
      obtain ⟨s, hs, hψs, hin⟩ := cross_of_radOf_eq hr hz (hc a b hab) (hpi ψ' hψ') hab' hal
      rcases hdir a b l hab hla hlb s hs with hout | ⟨m, hm0, hmn, hme⟩
      · linarith
      · exact hnot ψ' hψ' m hm0 hmn (by rw [← hme, ← hψs])
    rcases lt_or_gt_of_ne hj with h | h
    · exact go j I h hlj hl he.symm (he ▸ hle)
    · exact go I j h hl hlj he hle
  have hle : ∀ j, radOf z (cs I) (rs I) ψ ≤ radOf z (cs j) (rs j) ψ := by
    -- the two other discs
    have pairs : ∀ j l : Fin 3, j ≠ I → l ≠ I → l ≠ j →
        radOf z (cs I) (rs I) ψ ≤ radOf z (cs j) (rs j) ψ := by
      intro j l hj hl hlj
      have hcont : Continuous fun x =>
          min (radOf z (cs j) (rs j) x) (radOf z (cs l) (rs l) x) - radOf z (cs I) (rs I) x := by
        unfold radOf
        exact ((continuous_radR _ _).min (continuous_radR _ _)).sub (continuous_radR _ _)
      have hz0 : ∀ ψ' ∈ Ioo (Φ k) (Φ (k + 1)),
          min (radOf z (cs j) (rs j) ψ') (radOf z (cs l) (rs l) ψ') - radOf z (cs I) (rs I) ψ' ≠ 0 := by
        intro ψ' hψ' h0'
        have e := sub_eq_zero.mp h0'
        rcases le_total (radOf z (cs j) (rs j) ψ') (radOf z (cs l) (rs l) ψ') with hjl | hjl
        · rw [min_eq_left hjl] at e
          exact hcr j l hj hl hlj ψ' hψ' e.symm (e ▸ hjl)
        · rw [min_eq_right hjl] at e
          exact hcr l j hl hj hlj.symm ψ' hψ' e.symm (e ▸ hjl)
      have hpos : 0 < min (radOf z (cs j) (rs j) t) (radOf z (cs l) (rs l) t) -
          radOf z (cs I) (rs I) t := by
        have := hlt j hj
        have := hlt l hl
        rw [sub_pos, lt_min_iff]; exact ⟨by assumption, by assumption⟩
      have := piece_nonneg hcont hz0 ht hpos ψ hψ
      have := min_le_left (radOf z (cs j) (rs j) ψ) (radOf z (cs l) (rs l) ψ)
      linarith
    intro j
    by_cases hj : j = I
    · rw [hj]
    -- the third index
    obtain ⟨l, hl, hlj⟩ := exists_third I j hj
    exact pairs j l hj hl hlj
  have e0 := hle 0
  have e1 := hle 1
  have e2 := hle 2
  apply le_antisymm
  · fin_cases I
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  · exact le_min (le_min e0 e1) e2

end T3

end Gap2

end

end TSPConstantL2
