/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WFastSound
import TSPCheckL2.WC.Fast
import TSPConstantL2.GroupC.Restrict
import TSPConstantL2.WCCert.Decide

/-!
# The claims of a closed group of four points (W3, real part)

For four plane points with six different distances in which `o, e₁` have the largest distance
(the shapes of `𝒟₄` without the null set of ties), the nearest points, shares and partners of the
claims of Definition 5.1 are functions of the farthest points `f(v) = f₂`, `f(z) = f₃`
(`f(o) = e₁`, `f(e₁) = o`; `farF` of `Decide.lean`):

* `n2_eq`: `N₂(y) = G \ {y, f(y)}`; `mem_n3`: `N₃(y) = G \ {y}`;
* `share_eq`: `s_y(p) = (1 + [f(y) = p] - [f(p) = y]) / 2`;
* `mem_partners_n2`, `mem_partners_fam`: `p'` is a partner of `p` at `y` when `f(y)` is the fourth
  point, or when two points of `{y, p, p'}` have the fourth point as farthest point (then the
  triple lies in `𝓕⁺`);
* `claim_le`, `T_le_w`, `T_le_pair`, `T_nonneg`: `C(y) ≤ s_y(p) T_y(p)` with
  `T_y(p) = w(y, p) - τ_y(p)`, `T_y(p) ≤ w(y, p)`, and `T_y(p) ≤ (w(y, p) - w(p, p'))₊` for a partner.

This is the bound `Ĉ_y(f)` of `mft/impl/group/README.md` Section 3 on the real side; the checker side
is `TSPConstantL2/WCCert/Rule.lean`.
-/

open Finset

namespace TSPConstantL2.WCCert

open TSPConstant TSPConstant.WP_N9
open BHHBounds (Pt euclidDist)

noncomputable section

variable {x : Fin 4 → Pt}

/-- The farthest point of `y` is strictly farthest when the six distances differ. -/
theorem strict_far (hx : Distinct6 x) {y f : Fin 4} (hf : f ≠ y)
    (hle : ∀ q, q ≠ y → dm x y q ≤ dm x y f) : ∀ q, q ≠ y → q ≠ f → dm x y q < dm x y f :=
  fun q hq hqf => lt_of_le_of_ne (hle q hq) (dist_ne hx (Ne.symm hq) (Ne.symm hf) (by tauto))

/-- `N₂(y) = G \ {y, f(y)}`. -/
theorem n2_eq (hx : Distinct6 x) (hmax : ∀ i j, dm x i j ≤ dm x 0 1) {f2 f3 : Fin 4}
    (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3) (hle2 : ∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2)
    (hle3 : ∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) (y : Fin 4) :
    (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y) := by
  have h01 : ∀ q, q ≠ 0 → dm x 0 q ≤ dm x 0 1 := fun q _ => hmax 0 q
  have h10 : ∀ q, q ≠ 1 → dm x 1 q ≤ dm x 1 0 := fun q _ => by
    rw [dm_symm x 1 0]; exact hmax 1 q
  change nearest (dm x) 2 y = _
  fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · show nearest (dm x) 2 0 = (univ.erase 0).erase 1
    exact nearest2_eq (by decide) (strict_far hx (by decide) h01)
  · show nearest (dm x) 2 1 = (univ.erase 1).erase 0
    exact nearest2_eq (by decide) (strict_far hx (by decide) h10)
  · show nearest (dm x) 2 2 = (univ.erase 2).erase f2
    exact nearest2_eq hf2 (strict_far hx hf2 hle2)
  · show nearest (dm x) 2 3 = (univ.erase 3).erase f3
    exact nearest2_eq hf3 (strict_far hx hf3 hle3)

theorem mem_n3 {y p : Fin 4} (h : p ≠ y) : p ∈ (sampleNear (dm x)).n3 y := by
  change p ∈ nearest (dm x) 3 y
  rw [nearest3_eq]
  exact mem_erase.mpr ⟨h, mem_univ _⟩

section Far

variable {F : Fin 4 → Fin 4} (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (F y))
include hn2

theorem mem_n2_iff {y p : Fin 4} : p ∈ (sampleNear (dm x)).n2 y ↔ p ≠ F y ∧ p ≠ y := by
  rw [hn2, mem_erase, mem_erase]
  simp

/-- `s_y(p) = (1 + [f(y) = p] - [f(p) = y]) / 2` for `p ≠ y`. -/
theorem share_eq {y p : Fin 4} (h : p ≠ y) :
    (sampleNear (dm x)).share y p =
      1 / 2 + 1 / 2 * ((if F y = p then 1 else 0) - (if F p = y then 1 else 0)) := by
  unfold NearData.share
  have hm : y ∈ (sampleNear (dm x)).n3 p := mem_n3 (Ne.symm h)
  simp only [hm, ↓reduceIte]
  have e1 : p ∈ (sampleNear (dm x)).n2 y ↔ ¬ F y = p := by
    rw [mem_n2_iff hn2]; exact ⟨fun h' => fun h'' => h'.1 h''.symm, fun h' => ⟨fun h'' => h' h''.symm, h⟩⟩
  have e2 : y ∈ (sampleNear (dm x)).n2 p ↔ ¬ F p = y := by
    rw [mem_n2_iff hn2]
    exact ⟨fun h' => fun h'' => h'.1 h''.symm, fun h' => ⟨fun h'' => h' h''.symm, Ne.symm h⟩⟩
  by_cases c1 : F y = p <;> by_cases c2 : F p = y <;> simp [e1, e2, c1, c2]

/-- `p'` is a partner of `p` at `y` when neither is the farthest point of `y`. -/
theorem mem_partners_n2 {y p p' : Fin 4} (hpy : p ≠ y) (hp'y : p' ≠ y) (hpp : p' ≠ p)
    (h1 : p ≠ F y) (h2 : p' ≠ F y) : p' ∈ (sampleNear (dm x)).partners y p :=
  NearData.mem_partners.mpr ⟨mem_n3 hp'y, hpp,
    Or.inr ⟨(mem_n2_iff hn2).mpr ⟨h1, hpy⟩, (mem_n2_iff hn2).mpr ⟨h2, hp'y⟩⟩⟩

/-- A vertex `a ≠ q` with `f(a) = q` is closed in `G \ {q}`. -/
theorem closedIn_erase {q a : Fin 4} (ha : a ≠ q) (hF : F a = q) :
    (sampleNear (dm x)).IsClosedIn a (univ.erase q) := by
  unfold NearData.IsClosedIn
  rw [hn2, hF]
  ext b
  simp only [mem_erase, mem_univ, and_true, mem_insert]
  constructor
  · intro hb
    by_cases hba : b = a
    · exact Or.inl hba
    · exact Or.inr ⟨hb, hba⟩
  · rintro (rfl | ⟨hb, -⟩)
    · exact ha
    · exact hb

/-- `G \ {q} ∈ 𝓕⁺` when two of its points have `q` as farthest point. -/
theorem erase_mem_famPlus {q a b : Fin 4} (ha : a ≠ q) (hb : b ≠ q) (hab : a ≠ b)
    (hFa : F a = q) (hFb : F b = q) : univ.erase q ∈ (sampleNear (dm x)).famPlus := by
  refine NearData.mem_famPlus.mpr ⟨?_, a, mem_erase.mpr ⟨ha, mem_univ _⟩, b,
    mem_erase.mpr ⟨hb, mem_univ _⟩, hab, closedIn_erase hn2 ha hFa, closedIn_erase hn2 hb hFb⟩
  rw [card_erase_of_mem (mem_univ _)]
  simp

/-- `p'` is a partner of `p` at `y` when `{y, p, p'} = G \ {q}` and two points of it have `q`
as farthest point. -/
theorem mem_partners_fam {y p p' q a b : Fin 4} (_hpy : p ≠ y) (hp'y : p' ≠ y) (hpp : p' ≠ p)
    (hS : ({y, p, p'} : Finset (Fin 4)) = univ.erase q) (ha : a ≠ q) (hb : b ≠ q) (hab : a ≠ b)
    (hFa : F a = q) (hFb : F b = q) : p' ∈ (sampleNear (dm x)).partners y p := by
  refine NearData.mem_partners.mpr ⟨mem_n3 hp'y, hpp, Or.inl ?_⟩
  rw [hS]
  exact erase_mem_famPlus hn2 ha hb hab hFa hFb

end Far

/-! ### The claim of one point against one other point -/

/-- `T_y(p) = w(y, p) - τ_y(p)`. -/
def Tc (κ c : ℝ) (x : Fin 4 → Pt) (y p : Fin 4) : ℝ :=
  wPair κ c (dm x) y p - (sampleNear (dm x)).tauC (wPair κ c (dm x)) y p

section Claim

variable {κ c : ℝ}

theorem wPair_nonneg' (a b : Fin 4) : 0 ≤ wPair κ c (dm x) a b := excess_nonneg _ _ _ _

theorem claim_le {y p : Fin 4} (h : p ≠ y) :
    (sampleNear (dm x)).claimTerm (wPair κ c (dm x)) y ≤
      (sampleNear (dm x)).share y p * Tc κ c x y p :=
  minOn_le (f := fun p => (sampleNear (dm x)).share y p *
    (wPair κ c (dm x) y p - (sampleNear (dm x)).tauC (wPair κ c (dm x)) y p)) (mem_n3 h)

theorem T_le_w (y p : Fin 4) : Tc κ c x y p ≤ wPair κ c (dm x) y p := by
  have := NearData.tauC_nonneg (N := sampleNear (dm x)) (wPair_nonneg' (κ := κ) (c := c) (x := x))
    y p
  unfold Tc; linarith

theorem T_nonneg (y p : Fin 4) : 0 ≤ Tc κ c x y p := by
  have := NearData.tauC_le (N := sampleNear (dm x)) (wPair_nonneg' (κ := κ) (c := c) (x := x)) y p
  unfold Tc; linarith

theorem T_le_pair {y p p' : Fin 4} (hp : p' ∈ (sampleNear (dm x)).partners y p) :
    Tc κ c x y p ≤ max (wPair κ c (dm x) y p - wPair κ c (dm x) p p') 0 := by
  have h := le_maxOn (f := fun p' => min (wPair κ c (dm x) y p) (wPair κ c (dm x) p p')) hp
  have h' : min (wPair κ c (dm x) y p) (wPair κ c (dm x) p p') ≤
      (sampleNear (dm x)).tauC (wPair κ c (dm x)) y p := h
  unfold Tc
  rcases le_total (wPair κ c (dm x) y p) (wPair κ c (dm x) p p') with hw | hw
  · rw [min_eq_left hw] at h'
    exact (by linarith : _ ≤ (0 : ℝ)).trans (le_max_right _ _)
  · rw [min_eq_right hw] at h'
    exact (by linarith : _ ≤ _).trans (le_max_left _ _)

theorem claim_nonneg (y : Fin 4) : 0 ≤ (sampleNear (dm x)).claimTerm (wPair κ c (dm x)) y :=
  NearData.claimTerm_nonneg (wPair_nonneg' (κ := κ) (c := c) (x := x)) y

end Claim

end

end TSPConstantL2.WCCert
