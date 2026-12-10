/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Cell
import TSPCheck.Lower.MbarQuick.Cell
import TSPConstant.Cert.MbarQuickSound.Gamma

/-!
# The cells of the quick check equal the reference cells
-/

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4 TSPCheck.Mbar DirArith WP_N8b

variable {α : Type} [DirArith α]

/-! ## Radii -/

section Radii

variable (κ : α) (G : Geo α) (s2 z2 : Ival α)

/-- The sites of `radiiV` at the values of `G`. -/
def siteRef (j : Nat) : SiteR α :=
  ⟨presB κ G s2 j, rloV κ G s2 j, rupV κ G z2 j, 2 - cntLN κ G s2 j, 2 - cntUN κ G z2 j,
    okjB κ G s2 z2 j⟩

/-- `radiiV` at `geoV G`, written with the reference parts of `Mbar.radii`. -/
theorem radiiV_eq : radiiV κ (geoV G) s2 z2 =
    if okjB κ G s2 z2 0 && okjB κ G s2 z2 1 && okjB κ G s2 z2 2 then
      (if decide (2 - cntUN κ G z2 0 ≤ 2 - cntLN κ G s2 0) &&
          decide (2 - cntUN κ G z2 1 ≤ 2 - cntLN κ G s2 1) &&
          decide (2 - cntUN κ G z2 2 ≤ 2 - cntLN κ G s2 2) then 2 else 1,
        ⟨siteRef κ G s2 z2 0, siteRef κ G s2 z2 1, siteRef κ G s2 z2 2⟩)
    else (0, ⟨siteRef κ G s2 z2 0, siteRef κ G s2 z2 1, siteRef κ G s2 z2 2⟩) := rfl

theorem range3 : List.range 3 = [0, 1, 2] := rfl

/-- **The status of `radiiV` is that of `Mbar.radii`.** -/
theorem radiiV_fst : (radiiV κ (geoV G) s2 z2).1 = (radii κ G s2 z2).1 := by
  rw [radiiV_eq, radii_eq]
  simp only [range3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  split_ifs <;> rfl

/-- The fields of `radiiV` at `j < 3` are those of `Mbar.radii`. -/
theorem radiiV_snd (j : Nat) (hj : j < 3) :
    (radiiV κ (geoV G) s2 z2).2.pres j = (radii κ G s2 z2).2.pres j ∧
    (radiiV κ (geoV G) s2 z2).2.rlo j = (radii κ G s2 z2).2.rlo j ∧
    (radiiV κ (geoV G) s2 z2).2.rup j = (radii κ G s2 z2).2.rup j ∧
    (radiiV κ (geoV G) s2 z2).2.kl j = (radii κ G s2 z2).2.kl j ∧
    (radiiV κ (geoV G) s2 z2).2.ku j = (radii κ G s2 z2).2.ku j := by
  have e : (radiiV κ (geoV G) s2 z2).2 =
      ⟨siteRef κ G s2 z2 0, siteRef κ G s2 z2 1, siteRef κ G s2 z2 2⟩ := by
    rw [radiiV_eq]
    split_ifs <;> rfl
  rw [e, radii_snd]
  match j, hj with
  | 0, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Radii

end WP_N8c

end TSPConstant

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4 TSPCheck.Mbar DirArith WP_N8b

variable {α : Type} [DirArith α]

/-! ## The codes -/

omit [DirArith α] in
/-- `codeDisks` reads the lower disks and presence flags only at the digits `1` and the upper
disks only at the digits `2` of the code. -/
theorem codeDisks_ext {L U L' U' : Nat → Dk α} {pres pres' : Nat → Bool} {c : Nat} (hc : c < 27)
    (hL : ∀ j < 3, (c / 3 ^ j) % 3 = 1 → L j = L' j ∧ pres j = pres' j)
    (hU : ∀ j < 3, (c / 3 ^ j) % 3 = 2 → U j = U' j) :
    codeDisks L U pres c = codeDisks L' U' pres' c := by
  have hL0 := hL 0 (by omega)
  have hL1 := hL 1 (by omega)
  have hL2 := hL 2 (by omega)
  have hU0 := hU 0 (by omega)
  have hU1 := hU 1 (by omega)
  have hU2 := hU 2 (by omega)
  clear hL hU
  interval_cases c <;>
    simp_all only [codeDisks, range3, List.foldl_cons, List.foldl_nil, Nat.reducePow,
      Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true,
      forall_const, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      zero_ne_one, Nat.reduceEqDiff]

/-- The reference entry of the code `c`. -/
def refEntry (L U : Nat → Dk α) (pres : Nat → Bool) (c : Nat) : Ival α × Ival α :=
  (interTables L U pres).getD c (Ival.zero, Ival.zero)

theorem refEntry_eq {ops : Ops α} (hinter : ∀ ds, ops.inter ds = interIv ds)
    (L U : Nat → Dk α) (pres : Nat → Bool) (c : Nat) (hc : c < 27) :
    refEntry L U pres c = codeVal ops L U pres c := by
  unfold refEntry interTables codeVal
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some]
  have e : ops.inter = @interIv α _ := funext hinter
  rw [e]
  rfl

theorem codeVal_ext {ops : Ops α} {L U L' U' : Nat → Dk α}
    {pres pres' : Nat → Bool} {c : Nat} (hc : c < 27)
    (hL : ∀ j < 3, (c / 3 ^ j) % 3 = 1 → L j = L' j ∧ pres j = pres' j)
    (hU : ∀ j < 3, (c / 3 ^ j) % 3 = 2 → U j = U' j) :
    codeVal ops L U pres c = codeVal ops L' U' pres' c := by
  unfold codeVal
  rw [codeDisks_ext hc hL hU]

theorem up_digit {c : Nat} (h : isUpCode c = true) (j : Nat) (hj : j < 3) :
    (c / 3 ^ j) % 3 ≠ 1 := by
  simp only [isUpCode, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  match j, hj with
  | 0, _ => simpa using h.1.1
  | 1, _ => simpa using h.1.2
  | 2, _ => simpa using h.2

theorem low_digit {c : Nat} (h : isLowCode c = true) (j : Nat) (hj : j < 3) :
    (c / 3 ^ j) % 3 ≠ 2 := by
  simp only [isLowCode, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  match j, hj with
  | 0, _ => simpa using h.1.1
  | 1, _ => simpa using h.1.2
  | 2, _ => simpa using h.2

/-- An entry of the level table. -/
theorem levTab_get (ops : Ops α) (U L : Nat → Dk α) (pres : Nat → Bool)
    (c : Nat) (hc : c < 27) (hup : isUpCode c = true) (d : Thunk (Ival α × Ival α)) :
    ((levTab ops U).getD c d).get = codeVal ops L U pres c := by
  unfold levTab
  rw [getD_map_range 27 _ c hc]
  exact codeVal_ext hc (fun j hj h => absurd h (up_digit hup j hj)) (fun _ _ _ => rfl)

/-- An entry of the table of lower disks, for lower disks and flags equal at the sites. -/
theorem lowTab_get (ops : Ops α) (L L' U : Nat → Dk α)
    (pres pres' : Nat → Bool) (c : Nat) (hc : c < 27)
    (hlow : isLowCode c = true) (hL : ∀ j < 3, L j = L' j ∧ pres j = pres' j)
    (d : Thunk (Ival α × Ival α)) :
    ((lowTab ops L pres).getD c d).get = codeVal ops L' U pres' c := by
  unfold lowTab
  rw [getD_map_range 27 _ c hc]
  exact codeVal_ext hc (fun j hj _ => hL j hj) (fun j hj h => absurd h (low_digit hlow j hj))

/-- An entry of the table of a cell. -/
theorem cellTab_get (ops : Ops α) (lt lw : Tab α) (L U : Nat → Dk α)
    (pres : Nat → Bool) (c : Nat) (hc : c < 27)
    (hlt : isUpCode c = true → (lt.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      codeVal ops L U pres c)
    (hlw : isLowCode c = true → (lw.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      codeVal ops L U pres c) (d : Thunk (Ival α × Ival α)) :
    ((cellTab ops lt lw L U pres).getD c d).get = codeVal ops L U pres c := by
  unfold cellTab
  rw [getD_map_range 27 _ c hc]
  split_ifs with h1 h2
  · exact hlt h1
  · exact hlw h2
  · rfl

/-! ## The value of a cell -/

theorem code_eq (e : Nat) :
    Mbar.code e [0] = code1 e 0 ∧ Mbar.code e [1] = code1 e 1 ∧ Mbar.code e [2] = code1 e 2 ∧
    Mbar.code e [0, 1] = code1 e 0 + code1 e 1 ∧ Mbar.code e [0, 2] = code1 e 0 + code1 e 2 ∧
    Mbar.code e [1, 2] = code1 e 1 + code1 e 2 ∧
    Mbar.code e [0, 1, 2] = code1 e 0 + code1 e 1 + code1 e 2 := by
  simp [Mbar.code, code1]

theorem code1_lt (e j : Nat) (hj : j < 3) : code1 e j ≤ 2 * 3 ^ j := by
  unfold code1
  have : (e >>> j) % 2 < 2 := Nat.mod_lt _ (by omega)
  match j, hj with
  | 0, _ => simp; omega
  | 1, _ => simp; omega
  | 2, _ => simp; omega

/-- **The term of the quick check is the reference term** (`termM` of WP-N8b's proof), when the
limits agree at the sites and the table holds the reference entries. -/
theorem termQ_eq {ops : Ops α}
    (hlo : ∀ u d dh, ops.gLo u d dh = Gamma.ipBinSeqOptLo 7 6 u d dh)
    (hhi : ∀ u d dh, ops.gHi u d dh = Gamma.ipBinSeqOptHi 7 6 u d dh)
    (R : RadV α) (R' : Rad α) (a1x a1y a2x a2y : α) (dlo : Ival α)
    (dhi : Option (Ival α)) (T : Tab α)
    (hk : ∀ j < 3, R.kl j = R'.kl j ∧ R.ku j = R'.ku j)
    (hT : ∀ c < 27, (T.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      refEntry (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R'.rlo j⟩ : Dk α))
        (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R'.rup j⟩ : Dk α)) R'.pres c)
    (e : Nat) : termQ ops R dlo dhi T e = termM a1x a1y a2x a2y R' dlo dhi e := by
  obtain ⟨c0, c1, c2, c01, c02, c12, c012⟩ := code_eq e
  have b0 := code1_lt e 0 (by omega)
  have b1 := code1_lt e 1 (by omega)
  have b2 := code1_lt e 2 (by omega)
  simp only [pow_zero, pow_one, Nat.reducePow] at b0 b1 b2
  obtain ⟨k0, u0⟩ := hk 0 (by omega)
  obtain ⟨k1, u1⟩ := hk 1 (by omega)
  obtain ⟨k2, u2⟩ := hk 2 (by omega)
  unfold termQ termM
  simp only [nT, nIv, c0, c1, c2, c01, c02, c12, c012, k0, k1, k2, u0, u1, u2,
    hT _ (by omega : code1 e 0 < 27), hT _ (by omega : code1 e 1 < 27),
    hT _ (by omega : code1 e 2 < 27), hT _ (by omega : code1 e 0 + code1 e 1 < 27),
    hT _ (by omega : code1 e 0 + code1 e 2 < 27), hT _ (by omega : code1 e 1 + code1 e 2 < 27),
    hT _ (by omega : code1 e 0 + code1 e 1 + code1 e 2 < 27), refEntry, hlo, hhi]

/-- **The value of a cell of the quick check is `Mbar.cellVal`.** -/
theorem cellQ_eq {ops : Ops α}
    (hlo : ∀ u d dh, ops.gLo u d dh = Gamma.ipBinSeqOptLo 7 6 u d dh)
    (hhi : ∀ u d dh, ops.gHi u d dh = Gamma.ipBinSeqOptHi 7 6 u d dh)
    (R : RadV α) (R' : Rad α) (a1x a1y a2x a2y : α) (dlo : Ival α)
    (dhi : Option (Ival α)) (T : Tab α)
    (hk : ∀ j < 3, R.kl j = R'.kl j ∧ R.ku j = R'.ku j)
    (hT : ∀ c < 27, (T.getD c (Thunk.pure (Ival.zero, Ival.zero))).get =
      refEntry (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R'.rlo j⟩ : Dk α))
        (fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R'.rup j⟩ : Dk α)) R'.pres c) :
    cellQ ops R dlo dhi T = cellVal a1x a1y a2x a2y R' dlo dhi := by
  rw [cellVal_eq]
  simp only [cellQ, termQ_eq hlo hhi R R' a1x a1y a2x a2y dlo dhi T hk hT]

/-- The operations passed to the quick check are WP-N8b's areas and WP-N2b's bins. -/
def OpsOK (ops : Ops α) : Prop :=
  (∀ ds, ops.inter ds = interIv ds) ∧
  (∀ u d dh, ops.gLo u d dh = Gamma.ipBinSeqOptLo 7 6 u d dh) ∧
  (∀ u d dh, ops.gHi u d dh = Gamma.ipBinSeqOptHi 7 6 u d dh)

end WP_N8c

end TSPConstant
