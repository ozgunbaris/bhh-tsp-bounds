/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Coupling
import TSPConstantL2.Prob.Harris

/-!
# G7: Harris bounds of the far part and the bonus (Lemma 3.5 (b), (c) of the proof note)

* `atomProb_and_le_mul`, `atomProb_mul_le_and`: H1 (`Prob/Harris.lean`) for events of the set
  counts `N j = #(S j \ O)` of the atom law: a decreasing and an increasing event are negatively
  correlated, two increasing events positively.
* **G7(b)** `pBad23_le_mul`: `P(x bad, E₂, E₃ | F, x) ≤ P(x bad | F, x) · P(E₂E₃ | F, x)`, both
  factors in the three-set atom model of `(X, B₂, B₃)`.
* **G7(c)** `pE123_ge_mul`: `P(E₁E₂E₃ | F) ≥ P(E₁ | F) · P(E₂E₃ | F)`, both factors in the
  three-set atom model of `(B₁, B₂, B₃)`.
* Closed forms: the factors equal `Q(k_x, A_x)`, `J(e(x), i(p₁))`, `P(E₁ | F)`, `J(00, i(p₁))` once
  the marginal identities of the seven-atom model (G5) hold: `MargX`, `MargB23x`, `MargB1`,
  `MargB23p` state them (targets of the G5 agent), and `pBad23_le_Qf_mul_Jg`,
  `PE1_mul_Jg_le_pE123` give the hypotheses `hbad` of G8 (`p1Avg_farTerm_le`) and `hE` of G10
  (`p1Avg_pE123_ge`) from them.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Harris for the atom law -/

theorem setCount_mono {m : ℕ} {k k' : AtomIdx m → ℕ} (h : k ≤ k') (j : Fin m) :
    setCount k j ≤ setCount k' j :=
  Finset.sum_le_sum fun I _ => h I

/-- **H1 for the atom law**: a decreasing event `D` and an increasing event `I` of the set counts
satisfy `P(D ∧ I) ≤ P(D) P(I)`. -/
theorem atomProb_and_le_mul {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    {D I : (Fin m → ℕ) → Prop} (hD : ∀ N N', N' ≤ N → D N → D N')
    (hI : ∀ N N', N ≤ N' → I N → I N') :
    atomProb S O (fun N => D N ∧ I N) ≤ atomProb S O D * atomProb S O I := by
  have hDs : IsLowerSet {k : AtomIdx m → ℕ | D (setCount k)} := fun k k' hk' hk =>
    hD _ _ (fun j => setCount_mono hk' j) hk
  have hIs : IsUpperSet {k : AtomIdx m → ℕ | I (setCount k)} := fun k k' hk hk' =>
    hI _ _ (fun j => setCount_mono hk j) hk'
  have h := Harris.poisson_inter_le_mul (fun J : AtomIdx m => (area (vennAtom S O J.1)).toNNReal)
    hDs hIs
  simp only [atomProb_eq_real, setOf_and]
  unfold atomLaw
  exact h

/-- **H1 for the atom law**: two increasing events satisfy `P(I) P(I') ≤ P(I ∧ I')`. -/
theorem atomProb_mul_le_and {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    {I I' : (Fin m → ℕ) → Prop} (hI : ∀ N N', N ≤ N' → I N → I N')
    (hI' : ∀ N N', N ≤ N' → I' N → I' N') :
    atomProb S O I * atomProb S O I' ≤ atomProb S O (fun N => I N ∧ I' N) := by
  have hIs : IsUpperSet {k : AtomIdx m → ℕ | I (setCount k)} := fun k k' hk hk' =>
    hI _ _ (fun j => setCount_mono hk j) hk'
  have hIs' : IsUpperSet {k : AtomIdx m → ℕ | I' (setCount k)} := fun k k' hk hk' =>
    hI' _ _ (fun j => setCount_mono hk j) hk'
  have h := Harris.poisson_mul_le_inter (fun J : AtomIdx m => (area (vennAtom S O J.1)).toNNReal)
    hIs hIs'
  simp only [atomProb_eq_real, setOf_and]
  unfold atomLaw
  exact h

/-! ## G7(b): the far part -/

/-- **G7(b), atom form.** `P(x bad, E₂, E₃ | F, x) ≤ P(x bad | F, x) · P(E₂E₃ | F, x)`. -/
theorem pBad23_le_mul (κ c t : ℝ) (p1 p2 p3 x : Pt) :
    pBad23 κ c t p1 p2 p3 x ≤
      atomProb ![gdisk κ c t (nrm p3) x, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
          (fun N => N 0 + known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) ≤ 2) *
        atomProb ![gdisk κ c t (nrm p3) x, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3]
          (Od p3) (fun N => 3 ≤ N 1 + known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) ∧
            3 ≤ N 2 + known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3)) := by
  rw [pBad23_eq]
  refine atomProb_and_le_mul _ _ (fun N N' h hN => le_trans (Nat.add_le_add_right (h 0) _) hN)
    fun N N' h hN => ⟨le_trans hN.1 (Nat.add_le_add_right (h 1) _),
      le_trans hN.2 (Nat.add_le_add_right (h 2) _)⟩

/-! ## G7(c): the bonus -/

/-- `pE123` with the discs written as `gdisk`. -/
theorem pE123_eq (κ c t : ℝ) (p1 p2 p3 : Pt) :
    pE123 κ c t p1 p2 p3 =
      atomProb ![gdisk κ c t (nrm p3) p1, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3]
        (Od p3) fun N => 3 ≤ N 0 + known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) p1) ∧
          3 ≤ N 1 + known [(0, 0), p1, p3] (gdisk κ c t (nrm p3) p2) ∧
            3 ≤ N 2 + known [(0, 0), p1, p2] (gdisk κ c t (nrm p3) p3) := rfl

/-- **G7(c), atom form.** `P(E₁ | F) · P(E₂E₃ | F) ≤ P(E₁E₂E₃ | F)`. -/
theorem pE123_ge_mul (κ c t : ℝ) (p1 p2 p3 : Pt) :
    atomProb ![gdisk κ c t (nrm p3) p1, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
        (fun N => 3 ≤ N 0 + known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) p1)) *
      atomProb ![gdisk κ c t (nrm p3) p1, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3]
        (Od p3) (fun N => 3 ≤ N 1 + known [(0, 0), p1, p3] (gdisk κ c t (nrm p3) p2) ∧
          3 ≤ N 2 + known [(0, 0), p1, p2] (gdisk κ c t (nrm p3) p3)) ≤
      pE123 κ c t p1 p2 p3 := by
  rw [pE123_eq]
  exact atomProb_mul_le_and _ _ (fun N N' h hN => le_trans hN (Nat.add_le_add_right (h 0) _))
    fun N N' h hN => ⟨le_trans hN.1 (Nat.add_le_add_right (h 1) _),
      le_trans hN.2 (Nat.add_le_add_right (h 2) _)⟩

/-! ## Closed forms through the marginal identities of G5 -/

/-- G5 target: the count of `X \ O` in the three-set family `(X, B₂, B₃)` is Poisson of mean
`A_x = |X \ O|`. -/
def MargX (κ c t : ℝ) (p2 p3 x : Pt) : Prop :=
  ∀ n : ℕ,
    atomProb ![gdisk κ c t (nrm p3) x, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
      (fun N => N 0 + n ≤ 2) = Qf n (Ax κ c t p3 x)

/-- G5 target: the counts of `B₂ \ O`, `B₃ \ O` in the family `(X, B₂, B₃)` have the law of the
two-set family `(B₂, B₃)`. -/
def MargB23x (κ c t : ℝ) (p2 p3 x : Pt) : Prop :=
  ∀ n2 n3 : ℕ,
    atomProb ![gdisk κ c t (nrm p3) x, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
      (fun N => 3 ≤ N 1 + n2 ∧ 3 ≤ N 2 + n3) = Jg κ c t p2 p3 n2 n3

/-- G5 target: the count of `B₁ \ O` in the family `(B₁, B₂, B₃)` is Poisson of mean
`A₁ = |B₁ \ O|`. -/
def MargB1 (κ c t : ℝ) (p1 p2 p3 : Pt) : Prop :=
  ∀ n : ℕ,
    atomProb ![gdisk κ c t (nrm p3) p1, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
      (fun N => 3 ≤ N 0 + n) = Sf n (Ax κ c t p3 p1)

/-- G5 target: the counts of `B₂ \ O`, `B₃ \ O` in the family `(B₁, B₂, B₃)` have the law of the
two-set family `(B₂, B₃)`. -/
def MargB23p (κ c t : ℝ) (p1 p2 p3 : Pt) : Prop :=
  ∀ n2 n3 : ℕ,
    atomProb ![gdisk κ c t (nrm p3) p1, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
      (fun N => 3 ≤ N 1 + n2 ∧ 3 ≤ N 2 + n3) = Jg κ c t p2 p3 n2 n3

/-- **G7(b), closed form** (the hypothesis `hbad` of `p1Avg_farTerm_le`):
`P(x bad, E₂, E₃ | F, x) ≤ Q(k₀ + 1{p₁ ∈ X}, A_x) J(e(x), i(p₁))`. -/
theorem pBad23_le_Qf_mul_Jg (κ c t : ℝ) (p1 p2 p3 x : Pt) (hX : MargX κ c t p2 p3 x)
    (hB : MargB23x κ c t p2 p3 x) :
    pBad23 κ c t p1 p2 p3 x ≤
      Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
        Jg κ c t p2 p3
          (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1) := by
  have h := pBad23_le_mul κ c t p1 p2 p3 x
  have e1 : known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) =
      k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1 := by
    unfold k0x; rw [known_four, known_three]; omega
  have e2 : known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) =
      k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1 := by
    unfold k2c; rw [known_four, known_two]; omega
  have e3 : known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3) =
      k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1 := by
    unfold k3c; rw [known_four, known_two]; omega
  rw [e1, e2, e3, hX, hB] at h
  exact h

/-- **G7(c), closed form** (the hypothesis `hE` of `p1Avg_pE123_ge`):
`P(E₁ | F) J(00, i(p₁)) ≤ P(E₁E₂E₃ | F)`. -/
theorem PE1_mul_Jg_le_pE123 (κ c t : ℝ) (p1 p2 p3 : Pt) (h1 : MargB1 κ c t p1 p2 p3)
    (hB : MargB23p κ c t p1 p2 p3) :
    PE1 κ c t p1 p2 p3 *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) ≤ pE123 κ c t p1 p2 p3 := by
  have h := pE123_ge_mul κ c t p1 p2 p3
  have e2 : known [(0, 0), p1, p3] (gdisk κ c t (nrm p3) p2) =
      k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1 := by
    unfold k2c; rw [known_three, known_two]; omega
  have e3 : known [(0, 0), p1, p2] (gdisk κ c t (nrm p3) p3) =
      k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1 := by
    unfold k3c; rw [known_three, known_two]; omega
  rw [e2, e3, h1, hB] at h
  exact h

/-- **G8 with G7 and the G5 targets.** The far bound of Lemma 3.6 from the marginal identities. -/
theorem p1Avg_farTerm_le_of_marg (κ c t : ℝ) (p2 p3 : Pt) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr2 : 0 < nrm p2) (hX : ∀ x, MargX κ c t p2 p3 x) (hB : ∀ x, MargB23x κ c t p2 p3 x) :
    p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) ≤
      ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) :=
  p1Avg_farTerm_le c t p2 p3 hκ hκ1 hr2 fun p1 x _ _ _ _ =>
    pBad23_le_Qf_mul_Jg κ c t p1 p2 p3 x (hX x) (hB x)

/-- **G10 with G7 and the G5 targets.** The bonus bound of Lemma 3.8 from the marginal
identities and the integrability of `p₁ ↦ P(E₁E₂E₃ | F)` on `D₁`. -/
theorem p1Avg_pE123_ge_of_marg (κ c t : ℝ) (p2 p3 : Pt) (h1 : ∀ p1, MargB1 κ c t p1 p2 p3)
    (hB : ∀ p1, MargB23p κ c t p1 p2 p3)
    (hint : IntegrableOn (fun p1 => pE123 κ c t p1 p2 p3) (D1d p2)) :
    ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b ≤
      p1Avg (nrm p2) (fun p1 => pE123 κ c t p1 p2 p3) :=
  p1Avg_pE123_ge κ c t p2 p3 (fun p1 _ => PE1_mul_Jg_le_pE123 κ c t p1 p2 p3 (h1 p1) (hB p1)) hint

end Gap2

end

end TSPConstantL2
