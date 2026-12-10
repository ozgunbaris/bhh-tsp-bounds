/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Ring.Area
import TSPConstant.Geom.Lens
import TSPCheck.Geom.Ring

/-!
# Ring bounds

Owned by WP-N3 (BLUEPRINT.md Sections 4.2 and 5.6), written by its second part WP-N3b: the
soundness of `TSPCheck/Geom/Ring.lean` for every model `TSPConstant.DirArithModel` of a
`TSPCheck.DirArith` instance. The real facts are in the helper module
`TSPConstant/Geom/Ring/Area.lean`: Lemma 6.6 (`lem:ring`, paper:928-957) as `ring_area_ge`, with
`ringPsi` (the half-width `ψ(ρ; ℓ, b)`) and `arcOmega` (`Ω`) and its monotonicity
`arcOmega_mono`.

Main results (namespace `TSPConstant.Ring`; `Encl` is WP-N1's enclosure, `Lo`, `Hi` are WP-N2a's
one-sided bounds):

* `psiHi_sound : Encl lam ℓ → Hi (psiHi s b lam) (ringPsi (val s) ℓ (val b))`, with `s > 0` and
  `ℓ > 0` when the flag is set;
* `omegaIv_sound`, `arcThetaLo_sound : Hi a A → Hi b B → Hi w W →
  Lo (arcThetaLo a b w) (2π - arcOmega A B W)`;
* `ringLo_sound`: `0 ≤ Δ̲ ≤ ½ (s'² - s²) Θ` from a lower bound of `Θ`;
* `stripRingLo_sound`: for a triangle `v, v', v''` with enclosed sides, a bounded angle at `v` and
  `|v' - v| ≤ b'`, `|v'' - v| ≤ b''`, the value of `stripRingLo` lies between `0` and the area of
  the ring outside the two disks (Proposition 6.7 (iv)-(vi));
* `stripRingLo_triV`: the same for the ring at the vertex `i` of `triV z`, in the form of
  `TData.Admissible.strip_ok`.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck TSPCheck.Ring DirArithModel Elem WP_N3b

namespace Ring

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **`psiHi` bounds `ψ(s; λ, b)`** for every `λ` that `lam` encloses; its flag also gives
`s > 0` and `λ > 0`. -/
theorem psiHi_sound (s b : α) {lam : Ival α} {ℓ : ℝ} (hlam : Encl lam ℓ) :
    Hi (psiHi s b lam) (ringPsi (val s) ℓ (val b)) ∧
      ((psiHi s b lam).2 = true → 0 < val s ∧ 0 < ℓ) := by
  have hsp := Encl.point (α := α) s
  have hc := (hlam.div (hsp.add hsp)).add ((hsp.sqr.sub (Encl.point b).sqr).div
    (hlam.mul (hsp.add hsp)))
  have hpos : (psiHi s b lam).2 = true → 0 < val s ∧ 0 < ℓ := by
    intro h
    simp only [psiHi, Bool.and_eq_true] at h
    exact ⟨(hsp.pos_of_certPos h.2), hlam.pos_of_certPos h.1.2⟩
  refine ⟨fun h => ?_, hpos⟩
  obtain ⟨hs, hl⟩ := hpos h
  have he : val s ^ 2 + ℓ ^ 2 - val b ^ 2 = 2 * val s * ℓ * (ℓ / (val s + val s) +
      (val s ^ 2 - val b ^ 2) / (ℓ * (val s + val s))) := by
    field_simp
    ring
  have hr := hi_min (acosHi_sound (lo_hi_of_encl hc).1)
    (piHi_sound.mono (Real.arccos_le_pi (ℓ / (val s + val s) +
      (val s ^ 2 - val b ^ 2) / (ℓ * (val s + val s)))))
  simp only [psiHi, Bool.and_eq_true] at h
  obtain ⟨hf, hv⟩ := hr h.1.1
  refine ⟨hf, le_trans (le_of_eq ?_) hv⟩
  rw [ringPsi, he, mul_div_cancel_left₀ _ (by positivity)]

/-- `omegaIv` encloses `Ω`. -/
theorem omegaIv_sound {a b w : Ival α} {A B W : ℝ} (ha : Encl a A) (hb : Encl b B)
    (hw : Encl w W) : Encl (omegaIv a b w) (arcOmega A B W) := by
  have h2π : Encl (Lens.piIv.add Lens.piIv : Ival α) (2 * Real.pi) :=
    (Lens.piIv_sound.add Lens.piIv_sound).congr (by ring)
  refine (h2π.min ((((ha.add ha).add (hb.add hb)).sub (Encl.zero.max ((ha.add hb).sub hw))).max
    ((ha.add ha).max (hb.add hb)))).congr ?_
  rw [arcOmega]
  ring_nf

/-- **`arcThetaLo` bounds `2π - Ω` from below** from upper bounds of `ψ'`, `ψ''`, `ω` (Lemma 6.6:
`Ω` is nondecreasing). -/
theorem arcThetaLo_sound {a b w : α × Bool} {A B W : ℝ} (ha : Hi a A) (hb : Hi b B) (hw : Hi w W) :
    Lo (arcThetaLo a b w) (2 * Real.pi - arcOmega A B W) := by
  intro h
  simp only [arcThetaLo, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha2, hb2⟩, hw2⟩, hok⟩ := h
  have h2π : Encl (Lens.piIv.add Lens.piIv : Ival α) (2 * Real.pi) :=
    (Lens.piIv_sound.add Lens.piIv_sound).congr (by ring)
  have ht := h2π.sub (omegaIv_sound (Lens.ptIv_sound a) (Lens.ptIv_sound b) (Lens.ptIv_sound w))
  refine ⟨ht.fin_lo hok, (ht.lo_le hok).trans ?_⟩
  have hmono := WP_N3b.arcOmega_mono (ha ha2).2 (hb hb2).2 (hw hw2).2
  linarith

/-- **`ringLo` bounds `½ (s'² - s²) θ` from below** for `0 ≤ s ≤ s'`, and its flag certifies
`0 ≤ Δ̲`. -/
theorem ringLo_sound (s s' : α) {th : α × Bool} {Θ : ℝ} (hth : Lo th Θ) (hs : 0 ≤ val s)
    (hss : val s ≤ val s') :
    (ringLo s s' th).2 = true → 0 ≤ val (ringLo s s' th).1 ∧
      val (ringLo s s' th).1 ≤ (val s' ^ 2 - val s ^ 2) / 2 * Θ := by
  intro h
  simp only [ringLo, Bool.and_eq_true] at h
  obtain ⟨⟨hth2, hok⟩, hnn⟩ := h
  have hr := (((Encl.ofDyadic (α := α) 1 1).mul ((Encl.point s').sqr.sub
    (Encl.point s).sqr)).mul (Lens.ptIv_sound th))
  refine ⟨(nonneg_spec hnn).2, (hr.lo_le hok).trans ?_⟩
  have hθ := (hth hth2).2
  have hds : 0 ≤ val s' ^ 2 - val s ^ 2 := by nlinarith
  have : ((1 : ℤ) : ℝ) / 2 ^ 1 * (val s' ^ 2 - val s ^ 2) = (val s' ^ 2 - val s ^ 2) / 2 := by
    push_cast
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hθ (by linarith)

/-- **The ring bound of a strip is sound** (Proposition 6.7 (iv)-(vi) with Lemma 6.6): if the flag
of `stripRingLo` is set, its value `Δ̲` satisfies `0 ≤ Δ̲` and is at most the area of the ring
`s < |q - v| ≤ s'` outside `B(v', b') ∪ B(v'', b'')`, for every triangle `v, v', v''` whose sides
`|v' - v|`, `|v'' - v|` are enclosed by `lj`, `lk`, whose angle at `v` is at most `om`, and with
`|v' - v| ≤ b'`, `|v'' - v| ≤ b''`. -/
theorem stripRingLo_sound {s s' bj bk : α} {lj lk : Ival α} {om : α × Bool} {v v' v'' : Pt}
    (hlj : Encl lj (euclidDist v' v)) (hlk : Encl lk (euclidDist v'' v))
    (hom : Hi om (vAngle v v' v'')) (hbj : euclidDist v' v ≤ val bj)
    (hbk : euclidDist v'' v ≤ val bk) (hss : val s ≤ val s') :
    (stripRingLo s s' bj bk lj lk om).2 = true →
      0 ≤ val (stripRingLo s s' bj bk lj lk om).1 ∧
      val (stripRingLo s s' bj bk lj lk om).1 ≤
        area (annulus v (val s) (val s') \ (cdisk v' (val bj) ∪ cdisk v'' (val bk))) := by
  intro h
  obtain ⟨hpj, hpj'⟩ := psiHi_sound s bj hlj
  obtain ⟨hpk, hpk'⟩ := psiHi_sound s bk hlk
  have hth := arcThetaLo_sound hpj hpk hom
  have hth2 : (arcThetaLo (psiHi s bj lj) (psiHi s bk lk) om).2 = true := by
    simp only [stripRingLo, ringLo, Bool.and_eq_true] at h
    exact h.1.1
  have hflags := hth2
  simp only [arcThetaLo, Bool.and_eq_true] at hflags
  obtain ⟨hs, hl'⟩ := hpj' hflags.1.1.1
  obtain ⟨_, hl''⟩ := hpk' hflags.1.1.2
  obtain ⟨h0, h1⟩ := ringLo_sound s s' hth hs.le hss h
  exact ⟨h0, h1.trans (ring_area_ge hs hss hl' hl'' hbj hbk)⟩

/-- **The ring bound of a strip of `triV z`** (Proposition 6.7 (iv)-(vi)): the form of
`stripRingLo_sound` for the ring at the vertex `i` of the triangle `(0, 0), (1, 0), z`, the disks
at the vertices `i + 1` and `i + 2`, as `TData.Admissible.strip_ok` asks for it. -/
theorem stripRingLo_triV {s s' bj bk : α} {lj lk : Ival α} {om : α × Bool} {z : Pt} {i : Fin 3}
    (hlj : Encl lj (side z i (i + 1))) (hlk : Encl lk (side z i (i + 2)))
    (hom : Hi om (triAngle z i)) (hbj : side z i (i + 1) ≤ val bj)
    (hbk : side z i (i + 2) ≤ val bk) (hss : val s ≤ val s') :
    (stripRingLo s s' bj bk lj lk om).2 = true →
      0 ≤ val (stripRingLo s s' bj bk lj lk om).1 ∧
      val (stripRingLo s s' bj bk lj lk om).1 ≤
        area (annulus (triV z i) (val s) (val s') \
          (cdisk (triV z (i + 1)) (val bj) ∪ cdisk (triV z (i + 2)) (val bk))) := by
  have e : ∀ j, side z i j = euclidDist (triV z j) (triV z i) := fun j => by
    rw [side, BHHBounds.euclidDist_symm]
  rw [e] at hlj hlk hbj hbk
  exact stripRingLo_sound hlj hlk hom hbj hbk hss

end Ring

end TSPConstant
