/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Mixture
import Mathlib.Probability.Independence.Basic

/-!
# Lemma O0: the seven-atom law, against `Gap2.atomProb`

Lemma O0 of `gap2/overlap/DESIGN_OVERLAP.md` (plan label G5 in its seven-atom form) identifies the
`atomProb` of `TSPConstantL2/Limit/Gap2.lean` for the three sets `(X, B₂, B₃)` with the model `Phi`
of `Overlap/Model.lean`. The seven means are the areas of the Venn atoms of `(X, B₂, B₃)` outside `O`
(`means7Of`), in the order of `Means7`: `X` only, `X ∩ B₂`, `X ∩ B₃`, `X ∩ B₂ ∩ B₃`, `B₂` only,
`B₃` only, `B₂ ∩ B₃ \ X`.

* `map_peel`: under `Measure.pi` of Poisson laws, one coordinate and a function of other coordinates
  have the product law (independence of the coordinates, as in `Gap2Prob/Atoms.lean`).
* `map_seven`: the seven atom counts have the product of seven Poisson laws.
* `integral_seven`: the probability of `{N_X ≤ K, N₂ ≥ m₂, N₃ ≥ m₃}` under that product is `Phi`
  (Fubini in the order of `E3 (phiCond …)`).
* `atomProb_eq_Phi`, `phiAtomLaw`: Lemma O0, for all sets (no measurability is needed, because
  `atomLaw` uses the areas only through the means); `pBad23_eq_Phi`: `Gap2.pBad23` is `Phi` at the
  thresholds `K = 2 - k₀`, `m₂ = 3 - k₂'`, `m₃ = 3 - k₃'` of the known points.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2.Overlap

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Gap2
open TSPConstant (cdisk area)

/-- The seven atom means of `(X, B₂, B₃)` outside `O`, in the order of `Means7`. -/
def means7Of (X B2 B3 O : Set Pt) : Means7 :=
  ⟨(area (vennAtom ![X, B2, B3] O {0})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {0, 1})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {0, 2})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {0, 1, 2})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {1})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {2})).toNNReal,
    (area (vennAtom ![X, B2, B3] O {1, 2})).toNNReal⟩

/-! ### Independent coordinates -/

section Peel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ≥0)

omit [DecidableEq ι] in
/-- The coordinates of the product of Poisson laws are independent (as `Gap2.iIndepFun_coord`). -/
theorem iIndepFun_coord' :
    ProbabilityTheory.iIndepFun (fun i (k : ι → ℕ) => k i)
      (Measure.pi fun i => ProbabilityTheory.poissonMeasure (a i)) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

/-- One coordinate and a function of the coordinates in `s ∌ i` have the product law. -/
theorem map_peel {β : Type*} [MeasurableSpace β] (i : ι) (s : Finset ι) (hi : i ∉ s)
    (G : (ι → ℕ) → β) (hG : ∀ k k' : ι → ℕ, (∀ j ∈ s, k j = k' j) → G k = G k') :
    (Measure.pi fun j => ProbabilityTheory.poissonMeasure (a j)).map (fun k => (k i, G k)) =
      (ProbabilityTheory.poissonMeasure (a i)).prod
        ((Measure.pi fun j => ProbabilityTheory.poissonMeasure (a j)).map G) := by
  let g : (s → ℕ) → β := fun v => G (fun j => if h : j ∈ s then v ⟨j, h⟩ else 0)
  have hGg : ∀ k, G k = g (fun j : s => k j) := fun k =>
    hG _ _ fun j hj => by simp [hj]
  have h := (iIndepFun_coord' a).indepFun_finset {i} s (Finset.disjoint_singleton_left.2 hi)
    fun j => measurable_pi_apply j
  have h2 := h.comp (φ := fun v : ({i} : Finset ι) → ℕ => v ⟨i, Finset.mem_singleton_self i⟩)
    (ψ := g) Measurable.of_discrete Measurable.of_discrete
  have key := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mp h2
  have e1 : (fun k : ι → ℕ => (k i, G k)) = fun ω =>
      (((fun v : ({i} : Finset ι) → ℕ => v ⟨i, Finset.mem_singleton_self i⟩) ∘
        fun k (j : ({i} : Finset ι)) => k j) ω, (g ∘ fun k (j : s) => k j) ω) := by
    funext k; exact Prod.ext rfl (hGg k)
  have e3 : (g ∘ fun k (j : s) => k j) = G := by funext k; exact (hGg k).symm
  have e2 : (Measure.pi fun j => ProbabilityTheory.poissonMeasure (a j)).map
      ((fun v : ({i} : Finset ι) → ℕ => v ⟨i, Finset.mem_singleton_self i⟩) ∘
        fun k (j : ({i} : Finset ι)) => k j) = ProbabilityTheory.poissonMeasure (a i) :=
    (measurePreserving_eval _ i).map_eq
  rw [e1, key, e2, e3]

end Peel

/-! ### The seven atoms of three sets -/

def aXo : AtomIdx 3 := ⟨{0}, by decide⟩
def aS2 : AtomIdx 3 := ⟨{0, 1}, by decide⟩
def aS3 : AtomIdx 3 := ⟨{0, 2}, by decide⟩
def aS23 : AtomIdx 3 := ⟨{0, 1, 2}, by decide⟩
def aYa : AtomIdx 3 := ⟨{1}, by decide⟩
def aYb : AtomIdx 3 := ⟨{2}, by decide⟩
def aYs : AtomIdx 3 := ⟨{1, 2}, by decide⟩

theorem setCount_atoms0 (k : AtomIdx 3 → ℕ) :
    setCount k 0 = k aXo + (k aS2 + (k aS3 + k aS23)) := by
  have h : Finset.univ.filter (fun I : AtomIdx 3 => (0 : Fin 3) ∈ I.1) = {aXo, aS2, aS3, aS23} := by
    decide
  rw [setCount, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

theorem setCount_atoms1 (k : AtomIdx 3 → ℕ) :
    setCount k 1 = k aYa + (k aS2 + (k aYs + k aS23)) := by
  have h : Finset.univ.filter (fun I : AtomIdx 3 => (1 : Fin 3) ∈ I.1) = {aYa, aS2, aYs, aS23} := by
    decide
  rw [setCount, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

theorem setCount_atoms2 (k : AtomIdx 3 → ℕ) :
    setCount k 2 = k aYb + (k aS3 + (k aYs + k aS23)) := by
  have h : Finset.univ.filter (fun I : AtomIdx 3 => (2 : Fin 3) ∈ I.1) = {aYb, aS3, aYs, aS23} := by
    decide
  rw [setCount, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- The seven atom counts, in the order `(X∩B₂, X∩B₃, X∩B₂∩B₃, X only, B₂∩B₃ \ X, B₂ only, B₃ only)`. -/
def tuple7 (k : AtomIdx 3 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (k aS2, k aS3, k aS23, k aXo, k aYs, k aYa, k aYb)

/-- **The seven atom counts are independent Poisson counts.** -/
theorem map_seven (m : AtomIdx 3 → ℝ≥0) :
    (Measure.pi fun I => ProbabilityTheory.poissonMeasure (m I)).map tuple7 =
      (ProbabilityTheory.poissonMeasure (m aS2)).prod
        ((ProbabilityTheory.poissonMeasure (m aS3)).prod
          ((ProbabilityTheory.poissonMeasure (m aS23)).prod
            ((ProbabilityTheory.poissonMeasure (m aXo)).prod
              ((ProbabilityTheory.poissonMeasure (m aYs)).prod
                ((ProbabilityTheory.poissonMeasure (m aYa)).prod
                  (ProbabilityTheory.poissonMeasure (m aYb))))))) := by
  have hev : (Measure.pi fun I => ProbabilityTheory.poissonMeasure (m I)).map
      (fun k : AtomIdx 3 → ℕ => k aYb) = ProbabilityTheory.poissonMeasure (m aYb) :=
    (measurePreserving_eval _ aYb).map_eq
  unfold tuple7
  rw [map_peel m aS2 {aS3, aS23, aXo, aYs, aYa, aYb} (by decide)
      (fun k => (k aS3, k aS23, k aXo, k aYs, k aYa, k aYb)) (fun k k' h => by
        rw [h aS3 (by decide), h aS23 (by decide), h aXo (by decide), h aYs (by decide),
          h aYa (by decide), h aYb (by decide)]),
    map_peel m aS3 {aS23, aXo, aYs, aYa, aYb} (by decide)
      (fun k => (k aS23, k aXo, k aYs, k aYa, k aYb)) (fun k k' h => by
        rw [h aS23 (by decide), h aXo (by decide), h aYs (by decide), h aYa (by decide),
          h aYb (by decide)]),
    map_peel m aS23 {aXo, aYs, aYa, aYb} (by decide)
      (fun k => (k aXo, k aYs, k aYa, k aYb)) (fun k k' h => by
        rw [h aXo (by decide), h aYs (by decide), h aYa (by decide), h aYb (by decide)]),
    map_peel m aXo {aYs, aYa, aYb} (by decide)
      (fun k => (k aYs, k aYa, k aYb)) (fun k k' h => by
        rw [h aYs (by decide), h aYa (by decide), h aYb (by decide)]),
    map_peel m aYs {aYa, aYb} (by decide)
      (fun k => (k aYa, k aYb)) (fun k k' h => by rw [h aYa (by decide), h aYb (by decide)]),
    map_peel m aYa {aYb} (by decide) (fun k => k aYb) (fun k k' h => h aYb (by decide)), hev]

/-! ### The probability of the event under the seven Poisson laws -/

/-- The event `{N_X ≤ K, N₂ ≥ m₂, N₃ ≥ m₃}` in the coordinates of `tuple7`. -/
def S7z (K m2 m3 : ℤ) : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {p | ((p.2.2.2.1 : ℕ) : ℤ) ≤ K - p.1 - p.2.1 - p.2.2.1 ∧
    m2 - p.1 - p.2.2.1 - p.2.2.2.2.1 ≤ ((p.2.2.2.2.2.1 : ℕ) : ℤ) ∧
    m3 - p.2.1 - p.2.2.1 - p.2.2.2.2.1 ≤ ((p.2.2.2.2.2.2 : ℕ) : ℤ)}

theorem integral_prod_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace (α × β)] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : α × β → ℝ} {C : ℝ} (hf : ∀ p, |f p| ≤ C) :
    ∫ p, f p ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f (integrable_bdd hf)

theorem abs_indicator_one_le {α : Type*} (S : Set α) (p : α) :
    |S.indicator (1 : α → ℝ) p| ≤ 1 := by
  by_cases h : p ∈ S <;> simp [h]

/-- **`Phi` is the probability of the event under the seven independent Poisson laws.** -/
theorem integral_seven (s2 s3 s23 xo ys ya yb : ℝ≥0) (K m2 m3 : ℤ) :
    ∫ p, (S7z K m2 m3).indicator (1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ) p
        ∂((ProbabilityTheory.poissonMeasure s2).prod
          ((ProbabilityTheory.poissonMeasure s3).prod
            ((ProbabilityTheory.poissonMeasure s23).prod
              ((ProbabilityTheory.poissonMeasure xo).prod
                ((ProbabilityTheory.poissonMeasure ys).prod
                  ((ProbabilityTheory.poissonMeasure ya).prod
                    (ProbabilityTheory.poissonMeasure yb))))))) =
      Phi K m2 m3 ⟨xo, s2, s3, s23, ya, yb, ys⟩ := by
  set F := (S7z K m2 m3).indicator (1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ)
  have hb : ∀ p, |F p| ≤ 1 := abs_indicator_one_le _
  have hpt : ∀ (j2 j3 j23 x y a b : ℕ), F (j2, j3, j23, x, y, a, b) =
      (if (x : ℤ) ≤ K - j2 - j3 - j23 then (1 : ℝ) else 0) *
        ((if m2 - j2 - j23 - y ≤ (a : ℤ) then (1 : ℝ) else 0) *
          (if m3 - j3 - j23 - y ≤ (b : ℤ) then (1 : ℝ) else 0)) := by
    intro j2 j3 j23 x y a b
    simp only [F, Set.indicator_apply, S7z, mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp_all
  unfold Phi E3 phiCond
  refine (integral_prod_bdd _ _ hb).trans (integral_congr_ae (ae_of_all _ fun j2 => ?_))
  refine (integral_prod_bdd _ _ (f := fun q => F (j2, q)) fun _ => hb _).trans
    (integral_congr_ae (ae_of_all _ fun j3 => ?_))
  refine (integral_prod_bdd _ _ (f := fun q => F (j2, j3, q)) fun _ => hb _).trans
    (integral_congr_ae (ae_of_all _ fun j23 => ?_))
  refine (integral_prod_bdd _ _ (f := fun q => F (j2, j3, j23, q)) fun _ => hb _).trans ?_
  have hx : ∀ x : ℕ, ∫ q, F (j2, j3, j23, x, q) ∂((ProbabilityTheory.poissonMeasure ys).prod
      ((ProbabilityTheory.poissonMeasure ya).prod (ProbabilityTheory.poissonMeasure yb))) =
      (if (x : ℤ) ≤ K - j2 - j3 - j23 then (1 : ℝ) else 0) *
        Jf ya yb ys (m2 - j2 - j23) (m3 - j3 - j23) := by
    intro x
    refine (integral_prod_bdd _ _ (f := fun q => F (j2, j3, j23, x, q)) fun _ => hb _).trans ?_
    have hy : ∀ y : ℕ, ∫ q, F (j2, j3, j23, x, y, q) ∂((ProbabilityTheory.poissonMeasure ya).prod
        (ProbabilityTheory.poissonMeasure yb)) =
        (if (x : ℤ) ≤ K - j2 - j3 - j23 then (1 : ℝ) else 0) *
          (sf ya (m2 - j2 - j23 - y) * sf yb (m3 - j3 - j23 - y)) := by
      intro y
      rw [integral_prod_bdd _ _ (f := fun q => F (j2, j3, j23, x, y, q)) fun _ => hb _]
      simp only [hpt, integral_const_mul, integral_mul_const, sf]
    simp only [hy, integral_const_mul, Jf]
  simp only [hx, integral_mul_const, cdf]

/-- **Lemma O0**: for any sets `X, B₂, B₃, O` and known counts `k₀, n₂, n₃`,
`P(N_X + k₀ ≤ 2, N₂ + n₂ ≥ 3, N₃ + n₃ ≥ 3) = Φ(2 - k₀, 3 - n₂, 3 - n₃)` with the atom means of
`(X, B₂, B₃)` outside `O`. -/
theorem atomProb_eq_Phi (X B2 B3 O : Set Pt) (k0 n2 n3 : ℕ) :
    atomProb ![X, B2, B3] O (fun N => N 0 + k0 ≤ 2 ∧ 3 ≤ N 1 + n2 ∧ 3 ≤ N 2 + n3) =
      Phi (2 - (k0 : ℤ)) (3 - (n2 : ℤ)) (3 - (n3 : ℤ)) (means7Of X B2 B3 O) := by
  set m : AtomIdx 3 → ℝ≥0 := fun I => (area (vennAtom ![X, B2, B3] O I.1)).toNNReal
  have hlaw : atomLaw ![X, B2, B3] O =
      Measure.pi fun I => ProbabilityTheory.poissonMeasure (m I) := rfl
  have hset : {k : AtomIdx 3 → ℕ | (setCount k 0 + k0 ≤ 2 ∧ 3 ≤ setCount k 1 + n2 ∧
      3 ≤ setCount k 2 + n3)} = tuple7 ⁻¹' S7z (2 - (k0 : ℤ)) (3 - (n2 : ℤ)) (3 - (n3 : ℤ)) := by
    ext k
    simp only [mem_ofPred_eq, mem_preimage, tuple7, S7z, setCount_atoms0, setCount_atoms1,
      setCount_atoms2]
    omega
  unfold atomProb
  rw [hset, hlaw, ← Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete),
    map_seven, ← measureReal_def, ← integral_indicator_one MeasurableSet.of_discrete,
    integral_seven]
  rfl

/-- **Lemma O0** in the form with the hypotheses of the plan (they are not needed). -/
def PhiAtomLaw : Prop :=
  ∀ (X B2 B3 O : Set Pt), MeasurableSet X → MeasurableSet B2 → MeasurableSet B3 →
    MeasurableSet O → volume X ≠ ∞ → volume B2 ≠ ∞ → volume B3 ≠ ∞ → ∀ k0 n2 n3 : ℕ,
      atomProb ![X, B2, B3] O (fun N => N 0 + k0 ≤ 2 ∧ 3 ≤ N 1 + n2 ∧ 3 ≤ N 2 + n3) =
        Phi (2 - (k0 : ℤ)) (3 - (n2 : ℤ)) (3 - (n3 : ℤ)) (means7Of X B2 B3 O)

theorem phiAtomLaw : PhiAtomLaw := fun X B2 B3 O _ _ _ _ _ _ _ k0 n2 n3 =>
  atomProb_eq_Phi X B2 B3 O k0 n2 n3

/-- **`Gap2.pBad23` is `Φ`** with the thresholds of the known points `o, p₁, p₂, p₃, x`. -/
theorem pBad23_eq_Phi (κ c t : ℝ) (p1 p2 p3 x : Pt) :
    pBad23 κ c t p1 p2 p3 x =
      Phi (2 - (known [(0, 0), p1, p2, p3] (cdisk x (wR κ c t (nrm x) (nrm p3))) : ℤ))
        (3 - (known [(0, 0), p1, p3, x] (cdisk p2 (wR κ c t (nrm p2) (nrm p3))) : ℤ))
        (3 - (known [(0, 0), p1, p2, x] (cdisk p3 (wR κ c t (nrm p3) (nrm p3))) : ℤ))
        (means7Of (cdisk x (wR κ c t (nrm x) (nrm p3))) (cdisk p2 (wR κ c t (nrm p2) (nrm p3)))
          (cdisk p3 (wR κ c t (nrm p3) (nrm p3))) (cdisk (0, 0) (nrm p3))) :=
  atomProb_eq_Phi _ _ _ _ _ _ _

end

end TSPConstantL2.Overlap
