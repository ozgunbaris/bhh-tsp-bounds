/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Box

/-!
# Soundness of the claim checker: the boxes of a cell and their values

`boxC_sites` reads the radii of a box of status `2` from the site tables of the cell (`siteTab`),
so that `box_adm` applies; `boxVal_sound` shows that the value `boxVal` of a usable box is a lower
bound of `MDisks.Psi` of the disks of the box (phase-1 `cellQ_eq` and `cellVal_sound`, with the
table of the box computed afresh).
-/

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c TSPCheckL2.Claim
open TSPConstant TSPConstant.DirArithModel TSPConstant.WP_N8b TSPConstant.WP_N8c
open BHHBounds (Pt euclidDist)

namespace TSPConstantL2

namespace ClaimCert

noncomputable section

variable {α : Type} [DirArith α]

omit [DirArith α] in
theorem sIdx_lt {c : ℕ} (hc : c < 6) (fa pf : Bool) : sIdx c fa pf < 24 := by
  unfold sIdx; split_ifs <;> omega

/-- An entry of the site table of a cell is the site of its class and flags. -/
theorem siteTab_get (V : GeoV α) (C : CGeo α) (W : LevU α) (sH sF : Ival α) (j : ℕ) {c : ℕ}
    (hc : c < 6) (fa pf : Bool) :
    ((siteTab V C W sH sF j).getD (sIdx c fa pf) default).get = siteOf V C W sH sF j c fa pf := by
  unfold siteTab
  rw [getD_map_range 24 _ _ (sIdx_lt hc fa pf)]
  have h1 : sIdx c fa pf / 4 = c := by unfold sIdx; split_ifs <;> omega
  have h2 : ((sIdx c fa pf / 2) % 2 == 1) = fa := by
    unfold sIdx; cases fa <;> cases pf <;> simp <;> omega
  have h3 : (sIdx c fa pf % 2 == 1) = pf := by
    unfold sIdx; cases fa <;> cases pf <;> simp <;> omega
  simp only [Thunk.get, h1, h2, h3]

/-- **The sites of a box of status `2`**: its radii are the entries of the site tables, every
site has `ok`, and `ku ≤ kl` at every site. -/
theorem boxC_sites (V : GeoV α) (C : CGeo α) (W : LevU α) (sH sF : ℕ → Ival α)
    {c0 c1 c2 : ℕ} (h0 : c0 < 6) (h1 : c1 < 6) (h2 : c2 < 6)
    (hst : (boxC C (siteTab V C W (sH 0) (sF 0) 0) (siteTab V C W (sH 1) (sF 1) 1)
      (siteTab V C W (sH 2) (sF 2) 2) c0 c1 c2).1 = 2) :
    let R := (boxC C (siteTab V C W (sH 0) (sF 0) 0) (siteTab V C W (sH 1) (sF 1) 1)
      (siteTab V C W (sH 2) (sF 2) 2) c0 c1 c2).2
    R.s0 = siteOf V C W (sH 0) (sF 0) 0 c0 (c1 == cA) (pfl C c0 c1 c2).1 ∧
    R.s1 = siteOf V C W (sH 1) (sF 1) 1 c1 (c0 == cA) (pfl C c0 c1 c2).2 ∧
    R.s2 = siteOf V C W (sH 2) (sF 2) 2 c2 (pfl C c0 c1 c2).1 (pfl C c0 c1 c2).2 ∧
    (R.s0.ok = true ∧ R.s1.ok = true ∧ R.s2.ok = true) ∧
    (R.s0.ku ≤ R.s0.kl ∧ R.s1.ku ≤ R.s1.kl ∧ R.s2.ku ≤ R.s2.kl) := by
  intro R
  have e0 := siteTab_get V C W (sH 0) (sF 0) 0 h0 (c1 == cA) (pfl C c0 c1 c2).1
  have e1 := siteTab_get V C W (sH 1) (sF 1) 1 h1 (c0 == cA) (pfl C c0 c1 c2).2
  have e2 := siteTab_get V C W (sH 2) (sF 2) 2 h2 (pfl C c0 c1 c2).1 (pfl C c0 c1 c2).2
  have hR : R = ⟨siteOf V C W (sH 0) (sF 0) 0 c0 (c1 == cA) (pfl C c0 c1 c2).1,
      siteOf V C W (sH 1) (sF 1) 1 c1 (c0 == cA) (pfl C c0 c1 c2).2,
      siteOf V C W (sH 2) (sF 2) 2 c2 (pfl C c0 c1 c2).1 (pfl C c0 c1 c2).2⟩ := by
    simp only [R, boxC]
    split_ifs <;> simp only [e0, e1, e2]
  unfold boxC at hst
  simp only [e0, e1, e2] at hst
  split_ifs at hst with ha hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    rw [hR]
    exact ⟨rfl, rfl, rfl, ⟨ha.1.1, ha.1.2, ha.2⟩, ⟨hb.1.1, hb.1.2, hb.2⟩⟩
  all_goals simp at hst

/-! ## The value of a box -/

variable [DirArithModel α]

/-- The facts of a site that the value uses (`RadOK` at one index). -/
def SiteNN (S : WP_N8c.SiteR α) : Prop :=
  (S.pres = true → 0 ≤ val S.rlo) ∧ 0 ≤ val S.rup ∧ 0 ≤ S.kl

theorem siteC_nn {sj : Ival α} {rh dl rl llA llB lhA lhB mub mul : α} {c : ℕ}
    {U : Option (Ival α)} (hok : (siteC sj rh dl rl llA llB lhA lhB mub mul c U).ok = true) :
    SiteNN (siteC sj rh dl rl llA llB lhA lhB mub mul c U) := by
  rw [siteC_eq] at hok ⊢
  simp only [okC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨-, -⟩, hpos⟩, hpr⟩, hkl⟩ := hok
  refine ⟨fun hp => ?_, (isPos_sound hpos).2.le, hkl⟩
  rcases hpr with h | h
  · simp only at hp; rw [hp] at h; exact absurd h (by decide)
  · exact (isPos_sound h.1.2).2.le

theorem siteB_nn {sj : Ival α} {rl : α} {k3ok : Bool} {K3 : ℕ} (hK : K3 ≤ 2)
    (h1 : val (ofDyadicDn 1 0 : α) = 1) : SiteNN (siteB sj rl k3ok K3) := by
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · simp [siteB, h1]
  · simp [siteB, h1]
  · simp only [siteB]; omega

omit [DirArithModel α] in
theorem K3_le (C : CGeo α) (a1x a1y a2x a2y δ : α) (V : GeoV α)
    (h : C = TSPCheckL2.Claim.cgeo a1x a1y a2x a2y δ V) : C.K3 ≤ 2 := by
  subst h
  simp only [TSPCheckL2.Claim.cgeo]
  split_ifs <;> omega

/-- `RadOK` of a box from the three sites. -/
theorem radOK_of {R : RadV α} (h0 : SiteNN R.s0) (h1 : SiteNN R.s1) (h2 : SiteNN R.s2) :
    RadOK (radOf R) := by
  refine ⟨fun j hj hp => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    interval_cases j
  · exact h0.1 hp
  · exact h1.1 hp
  · exact h2.1 hp
  · exact h0.2.1
  · exact h1.2.1
  · exact h2.2.1
  · exact h0.2.2
  · exact h1.2.2
  · exact h2.2.2

/-- **The value of a usable box is a lower bound of `Ψ` of its disks** (phase-1 `cellQ_eq` and
`cellVal_sound`, with the table of the box computed afresh). -/
theorem boxVal_sound {ops : Ops α} (hops : OpsOK ops)
    (hz : DirArith.isFin (DirArith.zeroDn : α) = true ∧ val (DirArith.zeroDn : α) = 0)
    (h1 : val (DirArith.ofDyadicDn 1 0 : α) = 1) {a1x a1y a2x a2y : α} {R : RadV α}
    (hR : RadOK (radOf R)) {dlo : Ival α} {dhi : Option (Ival α)} {Dlo : ℝ} {Dhi : Option ℝ}
    (hdlo : Encl dlo Dlo) (hdhi : Option.Rel Encl dhi Dhi) (hD : 0 ≤ Dlo)
    (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    Elem.Lo (boxVal ops a1x a1y a2x a2y R dlo dhi)
      ((toMD a1x a1y a2x a2y (radOf R)).Psi Dlo Dhi) := by
  unfold boxVal
  rw [cellQ_eq hops.2.1 hops.2.2 R (radOf R) a1x a1y a2x a2y dlo dhi _
    (fun j _ => ⟨rfl, rfl⟩) (fun c hc => ?_)]
  · exact cellVal_sound hz h1 hR hdlo hdhi hD hDD
  · unfold freshTab
    rw [getD_map_range 27 _ _ hc, refEntry_eq hops.1 _ _ _ c hc]
    rfl

end

end ClaimCert

end TSPConstantL2
