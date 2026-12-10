/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.MonoArea
import TSPConstant.Cert.MbarQuickSound.Area
import Mathlib.Tactic.SplitIfs
import TSPConstant.Cert.MbarQuickSound.Attr

/-!
# The monomorphic operations equal the generic ones at `instFast`
-/

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4

/-! ## Conversions -/

@[simp] theorem toD_ofD (d : Dk Float) : (DkF.ofD d).toD = d := rfl
@[simp] theorem toD_x (d : DkF) : d.toD.x = d.x := rfl
@[simp] theorem toD_y (d : DkF) : d.toD.y = d.y := rfl
@[simp] theorem toD_r (d : DkF) : d.toD.r = d.r := rfl
@[simp] theorem toI_lo (I : IvF) : I.toI.lo = I.lo := rfl
@[simp] theorem toI_hi (I : IvF) : I.toI.hi = I.hi := rfl
@[simp] theorem toI_ok (I : IvF) : I.toI.ok = I.ok := rfl
@[simp] theorem toV_i (v : VtF) : v.toV.i = v.i := rfl
@[simp] theorem toV_j (v : VtF) : v.toV.j = v.j := rfl
@[simp] theorem toV_px (v : VtF) : v.toV.px = v.px.toI := rfl
@[simp] theorem toV_py (v : VtF) : v.toV.py = v.py.toI := rfl
@[simp] theorem toP_fst (a : FB) : a.toP.1 = a.v := rfl
@[simp] theorem toP_snd (a : FB) : a.toP.2 = a.ok := rfl

local notation "IF" => FloatDir.instFast

/-! ## Scalars -/

theorem zeroDn_F : @DirArith.zeroDn Float IF = zDnF := rfl

attribute [wpn8c_close] Bool.false_eq_true Bool.not_eq_true not_false_eq_true zeroDn_F
theorem zeroUp_F : @DirArith.zeroUp Float IF = zUpF := rfl
theorem addDn_F : @DirArith.addDn Float IF = FloatDir.addDn := rfl
theorem addUp_F : @DirArith.addUp Float IF = FloatDir.addUp := rfl
theorem mulDn_F : @DirArith.mulDn Float IF = FloatDir.mulDn := rfl
theorem mulUp_F : @DirArith.mulUp Float IF = FloatDir.mulUp := rfl
theorem divDn_F : @DirArith.divDn Float IF = FloatDir.divDn := rfl
theorem divUp_F : @DirArith.divUp Float IF = FloatDir.divUp := rfl
theorem le_F : @DirArith.le Float IF = FloatDir.le := rfl
theorem isFin_F : @DirArith.isFin Float IF = FloatDir.isFin := rfl
theorem neg_F (a : Float) : @DirArith.neg Float IF a = -a := rfl
theorem ofDyadicDn_F : @DirArith.ofDyadicDn Float IF = FloatDir.ofDyadicDnF := rfl
theorem ofDyadicUp_F : @DirArith.ofDyadicUp Float IF = FloatDir.ofDyadicUpF := rfl
theorem subDn_F (a b : Float) : @DirArith.subDn Float IF a b = subDnF a b := rfl
theorem subUp_F (a b : Float) : @DirArith.subUp Float IF a b = subUpF a b := rfl
theorem isPos_F : @DirArith.isPos Float IF = isPosF := rfl

/-! ## Intervals -/

theorem point_F (x : Float) : @Ival.point Float IF x = (IvF.point x).toI := rfl
theorem pt_F (x : Float) : @pt Float IF x = (IvF.point x).toI := rfl
theorem mkChk_F (l h : Float) (o : Bool) : @Ival.mkChk Float IF l h o = (IvF.mkChk l h o).toI :=
  rfl
theorem ofDyadic_F (m : Int) (k : Nat) : @Ival.ofDyadic Float IF m k = (IvF.ofDyadic m k).toI :=
  rfl
theorem zero_F : @Ival.zero Float IF = IvF.zero.toI := rfl
theorem one_F : @Ival.one Float IF = IvF.one.toI := rfl
theorem neg_I (I : IvF) : @Ival.neg Float IF I.toI = I.neg.toI := rfl
theorem add_I (I J : IvF) : @Ival.add Float IF I.toI J.toI = (I.add J).toI := rfl
theorem sub_I (I J : IvF) : @Ival.sub Float IF I.toI J.toI = (I.sub J).toI := rfl
theorem sgn_I (I : IvF) : @Ival.sgn Float IF I.toI = I.sgn := rfl
theorem mul_I (I J : IvF) : @Ival.mul Float IF I.toI J.toI = (I.mul J).toI := by
  unfold Ival.mul IvF.mul
  rw [sgn_I, sgn_I]
  cases I.sgn <;> cases J.sgn <;> rfl
theorem sqr_I (I : IvF) : @Ival.sqr Float IF I.toI = I.sqr.toI := by
  unfold Ival.sqr IvF.sqr
  rw [sgn_I]
  cases I.sgn <;> rfl
theorem div_I (I J : IvF) : @Ival.div Float IF I.toI J.toI = (I.div J).toI := by
  unfold Ival.div IvF.div
  simp only [isPos_F, toI_lo, toI_hi, toI_ok]
  split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
theorem sqrt_I (I : IvF) : @Ival.sqrt Float IF I.toI = I.sqrt.toI := rfl
theorem abs_I (I : IvF) : @Ival.abs Float IF I.toI = I.abs.toI := by
  unfold Ival.abs IvF.abs
  rw [sgn_I]
  cases I.sgn <;> rfl
theorem min_I (I J : IvF) : @Ival.min Float IF I.toI J.toI = (I.min J).toI := rfl
theorem max_I (I J : IvF) : @Ival.max Float IF I.toI J.toI = (I.max J).toI := rfl
theorem meet_I (I J : IvF) : @Ival.meet Float IF I.toI J.toI = (I.meet J).toI := rfl
theorem certLeIv_I (I J : IvF) : @Ival.certLeIv Float IF I.toI J.toI = I.certLeIv J := rfl
theorem certNonneg_I (I : IvF) : @Ival.certNonneg Float IF I.toI = I.certNonneg := rfl
theorem certNonpos_I (I : IvF) : @Ival.certNonpos Float IF I.toI = I.certNonpos := rfl
theorem certPos_I (I : IvF) : @Ival.certPos Float IF I.toI = I.certPos := rfl
theorem crossIv_I (a b c d : IvF) : @crossIv Float IF a.toI b.toI c.toI d.toI =
    (crossF a b c d).toI := by
  unfold crossIv crossF
  rw [mul_I, mul_I, sub_I]

theorem sumLoop_I (f : Nat → IvF) :
    ∀ (i n : Nat) (acc : IvF),
      @Ival.sumLoop Float IF (fun k => (f k).toI) i n acc.toI = (IvF.sumLoop f i n acc).toI
  | _, 0, _ => rfl
  | i, n + 1, acc => by
    simp only [Ival.sumLoop, IvF.sumLoop, add_I, sumLoop_I f (i + 1) n]

theorem sum_I (f : Nat → IvF) (lo n : Nat) :
    @Ival.sum Float IF (fun k => (f k).toI) lo n = (IvF.sum f lo n).toI :=
  sumLoop_I f lo n IvF.zero

/-! ## Bounds -/

theorem chk_P (x : Float) : @Elem.chk Float IF x = (FB.chk x).toP := rfl
theorem withFlag_P (b : Bool) (p : FB) : @Elem.withFlag Float b p.toP = (FB.withFlag b p).toP :=
  rfl
theorem cDn_P (m : Int) (k : Nat) : @Elem.cDn Float IF m k = (FB.cDn m k).toP := rfl
theorem cUp_P (m : Int) (k : Nat) : @Elem.cUp Float IF m k = (FB.cUp m k).toP := rfl
theorem zLo_P : @Elem.zLo Float IF = FB.zLo.toP := rfl
theorem zHi_P : @Elem.zHi Float IF = FB.zHi.toP := rfl
theorem nonneg_P (a : Float) : @Elem.nonneg Float IF a = FB.nonneg a := rfl
theorem nonpos_P (a : Float) : @Elem.nonpos Float IF a = FB.nonpos a := rfl
theorem pos_P (a : Float) : @Elem.pos Float IF a = FB.pos a := rfl
theorem leC_P (a b : Float) : @Elem.leC Float IF a b = FB.leC a b := rfl
theorem addLo_P (a b : FB) : @Elem.addLo Float IF a.toP b.toP = (FB.addLo a b).toP := rfl
theorem addHi_P (a b : FB) : @Elem.addHi Float IF a.toP b.toP = (FB.addHi a b).toP := rfl
theorem subLo_P (a b : FB) : @Elem.subLo Float IF a.toP b.toP = (FB.subLo a b).toP := rfl
theorem subHi_P (a b : FB) : @Elem.subHi Float IF a.toP b.toP = (FB.subHi a b).toP := rfl
theorem mulLo_P (a b : FB) : @Elem.mulLo Float IF a.toP b.toP = (FB.mulLo a b).toP := by
  unfold Elem.mulLo FB.mulLo
  simp only [nonneg_P, toP_fst, toP_snd]
  split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
theorem mulHi_P (a b : FB) : @Elem.mulHi Float IF a.toP b.toP = (FB.mulHi a b).toP := rfl
theorem divLo_P (a b : FB) : @Elem.divLo Float IF a.toP b.toP = (FB.divLo a b).toP := rfl
theorem divHi_P (a b : FB) : @Elem.divHi Float IF a.toP b.toP = (FB.divHi a b).toP := by
  unfold Elem.divHi FB.divHi
  simp only [pos_P, toP_fst, toP_snd]
  split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
theorem divNatLo_P (a : FB) (n : Nat) :
    @Elem.divNatLo Float IF a.toP n = (FB.divNatLo a n).toP := rfl
theorem divNatHi_P (a : FB) (n : Nat) :
    @Elem.divNatHi Float IF a.toP n = (FB.divNatHi a n).toP := by
  unfold Elem.divNatHi FB.divNatHi
  exact divHi_P a (FB.cDn n 0)
theorem sqrtLo_P (a : FB) : @Elem.sqrtLo Float IF a.toP = (FB.sqrtLo a).toP := by
  unfold Elem.sqrtLo FB.sqrtLo
  simp only [nonneg_P, toP_fst, toP_snd]
  split_ifs with h <;> simp only [h, ↓reduceIte] <;> rfl
theorem sqrtHi_P (a : FB) : @Elem.sqrtHi Float IF a.toP = (FB.sqrtHi a).toP := rfl
theorem maxLo_P (a b : FB) : @Elem.maxLo Float IF a.toP b.toP = (FB.maxLo a b).toP := by
  unfold Elem.maxLo FB.maxLo
  simp only [toP_fst, toP_snd, le_F, apply_ite FB.toP]
  rfl
theorem minHi_P (a b : FB) : @Elem.minHi Float IF a.toP b.toP = (FB.minHi a b).toP := by
  unfold Elem.minHi FB.minHi
  simp only [toP_fst, toP_snd, le_F, apply_ite FB.toP]
  rfl
theorem dblLo_P : ∀ (k : Nat) (a : FB), @Elem.dblLo Float IF k a.toP = (FB.dblLo k a).toP
  | 0, _ => rfl
  | k + 1, a => by simp only [Elem.dblLo, FB.dblLo, addLo_P, dblLo_P k]
theorem dblHi_P : ∀ (k : Nat) (a : FB), @Elem.dblHi Float IF k a.toP = (FB.dblHi k a).toP
  | 0, _ => rfl
  | k + 1, a => by simp only [Elem.dblHi, FB.dblHi, addHi_P, dblHi_P k]


/-! ## The area functions -/

/-- Splits the conditionals of both sides and reduces them with the split hypotheses. -/
macro "mono_close" : tactic => `(tactic| (split_ifs <;>
  (try simp_all only [↓reduceIte, wpn8c_close]) <;> (try rfl)))

theorem eighthUpF_def : FloatDir.ofDyadicUpF 1 3 = eighthUpF := rfl
theorem halfDnF_def : FloatDir.ofDyadicDnF 1 1 = halfDnF := rfl
theorem mOneDnF_def : FloatDir.ofDyadicDnF (-1) 0 = mOneDnF := rfl
theorem acosMinF_def : FloatDir.ofDyadicUpF (-18446744073709551615) 64 = acosMinF := rfl
theorem oneDnF_def : FloatDir.ofDyadicDnF 1 0 = oneDnF := rfl
theorem oneUpF_def : FloatDir.ofDyadicUpF 1 0 = oneUpF := rfl
theorem piLo_P : @Elem.piLo Float IF = piLoF.toP := rfl
theorem piHi_P : @Elem.piHi Float IF = piHiF.toP := rfl
theorem piHalfHi_P : @Elem.piHalfHi Float IF = piHalfHiF.toP := rfl
theorem piIv_F : @Lens.piIv Float IF = piIvF.toI := rfl
theorem halfIv_F : @Ival.ofDyadic Float IF 1 1 = halfIvF.toI := rfl
theorem halfIvF_def : IvF.ofDyadic 1 1 = halfIvF := rfl

attribute [wpn8c_mono] zeroDn_F zeroUp_F addDn_F addUp_F mulDn_F mulUp_F divDn_F divUp_F le_F
  isFin_F neg_F subDn_F subUp_F isPos_F halfIv_F point_F pt_F mkChk_F ofDyadic_F zero_F one_F
  neg_I add_I sub_I mul_I sqr_I div_I sqrt_I abs_I min_I max_I meet_I certLeIv_I certNonneg_I
  certNonpos_I certPos_I crossIv_I chk_P withFlag_P cDn_P cUp_P zLo_P zHi_P nonneg_P nonpos_P
  pos_P leC_P addLo_P addHi_P subLo_P subHi_P mulLo_P mulHi_P divLo_P divHi_P divNatLo_P
  divNatHi_P sqrtLo_P sqrtHi_P maxLo_P minHi_P dblLo_P dblHi_P toD_x toD_y toD_r toI_lo toI_hi
  toI_ok toP_fst toP_snd piLo_P piHi_P piHalfHi_P piIv_F ofDyadicDn_F ofDyadicUp_F halfIvF_def
  eighthUpF_def halfDnF_def mOneDnF_def acosMinF_def oneDnF_def oneUpF_def

/-- The rewriting of generic operations at `instFast` into monomorphic ones. -/
macro "mono_simp" : tactic => `(tactic| simp only [wpn8c_mono])

theorem invOddLoQ_P (j : Nat) : @invOddLoQ Float IF j = (invOddLoF j).toP := by
  unfold invOddLoQ invOddLoF invOddLoTab invOddLoTabF
  split
  · next h => rw [getD_map_range 13 _ j h, getD_map_range 13 _ j h]; rfl
  · simp only [Elem.invOddLo]
    mono_simp

theorem invOddHiQ_P (j : Nat) : @invOddHiQ Float IF j = (invOddHiF j).toP := by
  unfold invOddHiQ invOddHiF invOddHiTab invOddHiTabF
  split
  · next h => rw [getD_map_range 13 _ j h, getD_map_range 13 _ j h]; rfl
  · simp only [Elem.invOddHi]
    mono_simp

theorem atanHornerF_P (wl wh : FB) : ∀ (n : Nat) (lower : Bool) (b : FB),
    @atanHornerQ Float IF wl.toP wh.toP n lower b.toP = (atanHornerF wl wh n lower b).toP
  | 0, _, _ => rfl
  | n + 1, lower, b => by
    simp only [atanHornerQ, atanHornerF]
    cases lower <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, invOddLoQ_P,
        invOddHiQ_P, mulHi_P, mulLo_P, subLo_P, subHi_P, atanHornerF_P wl wh n]

theorem atanSerLoQ_P (q : Float) : @atanSerLoQ Float IF q = (atanSerLoF q).toP := by
  unfold atanSerLoQ atanSerLoF
  simp only [chk_P, mulLo_P, mulHi_P, zLo_P, atanHornerF_P]

theorem atanSerHiQ_P (q : Float) : @atanSerHiQ Float IF q = (atanSerHiF q).toP := by
  unfold atanSerHiQ atanSerHiF
  simp only [chk_P, mulLo_P, mulHi_P, zLo_P, atanHornerF_P]

theorem atanRedLoF_P : ∀ (f : Nat) (z : FB) (k : Nat),
    @Elem.atanRedLo Float IF f z.toP k = ((atanRedLoF f z k).1.toP, (atanRedLoF f z k).2)
  | 0, _, _ => rfl
  | f + 1, z, k => by
    simp only [Elem.atanRedLo, atanRedLoF]
    mono_simp
    simp only [atanRedLoF_P f]
    mono_close

theorem atanRedHiF_P : ∀ (f : Nat) (z : FB) (k : Nat),
    @Elem.atanRedHi Float IF f z.toP k = ((atanRedHiF f z k).1.toP, (atanRedHiF f z k).2)
  | 0, _, _ => rfl
  | f + 1, z, k => by
    simp only [Elem.atanRedHi, atanRedHiF]
    mono_simp
    simp only [atanRedHiF_P f]
    mono_close

theorem atanLoQ_P (z : FB) : @atanLoQ Float IF z.toP = (atanLoF z).toP := by
  unfold atanLoQ atanLoF
  mono_simp
  simp only [atanRedLoF_P, atanSerLoQ_P, dblLo_P, withFlag_P, toP_fst, toP_snd]
  mono_close

theorem atanHiQ_P (z : FB) : @atanHiQ Float IF z.toP = (atanHiF z).toP := by
  unfold atanHiQ atanHiF
  mono_simp
  simp only [atanRedHiF_P, atanSerHiQ_P, dblHi_P, withFlag_P, minHi_P, toP_fst, toP_snd]
  mono_close

theorem acosLoQ_P (x : FB) : @acosLoQ Float IF x.toP = (acosLoF x).toP := by
  unfold acosLoQ acosLoF acosArgOkF
  simp only [Elem.acosArgOk]
  mono_simp
  simp only [atanLoQ_P, addLo_P, withFlag_P]
  mono_close

theorem acosHiQ_P (x : FB) : @acosHiQ Float IF x.toP = (acosHiF x).toP := by
  unfold acosHiQ acosHiF acosArgOkF
  simp only [Elem.acosArgOk]
  mono_simp
  simp only [atanHiQ_P, addHi_P, withFlag_P, minHi_P]
  mono_close

theorem acosIvQ_F (k : Lens.Side) (c : IvF) : @acosIvQ Float IF k c.toI = (acosIvF k c).toI := by
  have e1 : ((c.hi, c.ok) : Float × Bool) = FB.toP ⟨c.hi, c.ok⟩ := rfl
  have e2 : ((c.lo, c.ok) : Float × Bool) = FB.toP ⟨c.lo, c.ok⟩ := rfl
  unfold acosIvQ acosIvF
  cases k <;> simp only [toI_lo, toI_hi, toI_ok, e1, e2, acosLoQ_P, acosHiQ_P, piHi_P, zLo_P,
    toP_fst, toP_snd, mkChk_F]

theorem lensCap_F (s t : IvF) : @Lens.capIv Float IF s.toI t.toI = (lensCapF s t).toI := by
  unfold Lens.capIv lensCapF
  mono_simp

theorem formIvQ_F (k : Lens.Side) (s t r : IvF) :
    @formIvQ Float IF k s.toI t.toI r.toI = (formIvF k s t r).toI := by
  unfold formIvQ formIvF
  mono_simp
  simp only [acosIvQ_F, mul_I, add_I, sub_I]

theorem lensSideQ_F (k : Lens.Side) (s t ρ : IvF) :
    @lensSideQ Float IF k s.toI t.toI ρ.toI = (lensSideF k s t ρ).toI := by
  unfold lensSideQ lensSideF
  mono_simp
  simp only [formIvQ_F, lensCap_F, meet_I, toI_ok]
  mono_close


/-! ## Disks, vertices and lists -/

theorem default_DkF : (default : DkF).toD = @default (Dk Float) (@instInhabitedDk Float IF) := rfl
theorem default_VtF : (default : VtF).toV = @default (Vt Float) (@instInhabitedVt Float IF) := rfl

theorem getElem!_toD (ds : List DkF) (i : Nat) :
    @getElem! (List (Dk Float)) Nat (Dk Float) _ _ (@instInhabitedDk Float IF) (ds.map DkF.toD) i =
      (ds[i]!).toD := by
  simp only [getElem!_def, List.getElem?_map]
  cases ds[i]? <;> rfl

theorem map_eraseIdx' {β γ : Type} (f : β → γ) :
    ∀ (l : List β) (i : Nat), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp only [List.map, List.eraseIdx, map_eraseIdx' f l i]

theorem getElem!_toV (vs : List VtF) (i : Nat) :
    @getElem! (List (Vt Float)) Nat (Vt Float) _ _ (@instInhabitedVt Float IF) (vs.map VtF.toV) i =
      (vs[i]!).toV := by
  simp only [getElem!_def, List.getElem?_map]
  cases vs[i]? <;> rfl

theorem pwIv_F (d : DkF) (zx zy : IvF) :
    @pwIv Float IF d.toD zx.toI zy.toI = (pwF d zx zy).toI := by
  unfold pwIv pwF
  mono_simp

theorem d2Iv_F (d e : DkF) : @d2Iv Float IF d.toD e.toD = (d2F d e).toI := by
  unfold d2Iv d2F
  mono_simp

theorem inside_F (d e : DkF) : @inside Float IF d.toD e.toD = insideF d e := by
  unfold inside insideF
  mono_simp
  simp only [d2Iv_F, certLeIv_I]

theorem diskIv_F (d : DkF) : @diskIv Float IF d.toD = (diskF d).toI := by
  unfold diskIv diskF
  mono_simp

theorem lens2Q_F (d e : DkF) : @lens2Q Float IF d.toD e.toD = (lens2F d e).toI := by
  unfold lens2Q lens2F
  mono_simp
  simp only [d2Iv_F, sqrt_I, lensSideQ_F]

theorem pruneStep_F (ds : List DkF) :
    @pruneStep Float IF (ds.map DkF.toD) = (pruneStepF ds).map (List.map DkF.toD) := by
  unfold pruneStep pruneStepF
  simp only [List.length_map, getElem!_toD, inside_F]
  cases (List.range ds.length).find? (fun m => (List.range ds.length).any fun i =>
    i != m && insideF ds[i]! ds[m]!) with
  | none => rfl
  | some m => simp only [Option.map_some, map_eraseIdx']

theorem prune_F : ∀ (f : Nat) (ds : List DkF),
    @prune Float IF f (ds.map DkF.toD) = (pruneF f ds).map DkF.toD
  | 0, _ => rfl
  | f + 1, ds => by
    simp only [prune, pruneF, pruneStep_F]
    cases pruneStepF ds with
    | none => rfl
    | some ds' => simp only [Option.map_some, prune_F f ds']

theorem vtxIv_F (d e : DkF) :
    @vtxIv Float IF d.toD e.toD = ((vtxF d e).1.toI, (vtxF d e).2.toI) := by
  unfold vtxIv vtxF
  mono_simp
  rfl

theorem sptIv_F (d : DkF) (wx wy : Float) :
    @sptIv Float IF d.toD wx wy = ((sptF d wx wy).1.toI, (sptF d wx wy).2.toI) := by
  unfold sptIv sptF
  mono_simp

theorem keptVerts_F (ds : List DkF) :
    @keptVerts Float IF (ds.map DkF.toD) = (keptVertsF ds).map VtF.toV := by
  unfold keptVerts keptVertsF
  simp only [List.length_map, getElem!_toD, vtxIv_F, pwIv_F, certNonpos_I, toI_ok,
    List.map_flatMap, List.map_filterMap, zeroDn_F]
  congr 1
  funext i
  congr 1
  funext j
  split_ifs <;> rfl

theorem splitAfter_F (ds : List DkF) (v : VtF) :
    @splitAfter Float IF (ds.map DkF.toD) v.toV = (splitAfterF ds v).toV := by
  unfold splitAfter splitAfterF
  simp only [toV_i, toV_j, getElem!_toD, toD_x, toD_y, subDn_F, sptIv_F]
  rfl

theorem structVerts_F (ds : List DkF) :
    @structVerts Float IF (ds.map DkF.toD) = (structVertsF ds).map VtF.toV := by
  unfold structVerts structVertsF
  rw [keptVerts_F]
  rcases keptVertsF ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map_cons, List.map_nil, splitAfter_F]
  · rfl

theorem sumLo_F : ∀ (vs : List VtF), @sumLo Float IF (vs.map VtF.toV) = sumLoF vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, sumLo, sumLoF, sumLo_F vs, toV_px, toV_py, toI_lo,
      addDn_F]

theorem centre_F (vs : List VtF) : @centre Float IF (vs.map VtF.toV) = centreF vs := by
  unfold centre centreF
  simp only [sumLo_F, List.length_map, ofDyadicDn_F, divDn_F]

theorem before_F (p : Float × Float) (v w : VtF) :
    @before Float IF p v.toV w.toV = beforeF p v w := rfl

theorem mergeSort_F (p : Float × Float) (vs : List VtF) :
    (vs.map VtF.toV).mergeSort (@before Float IF p) = (vs.mergeSort (beforeF p)).map VtF.toV :=
  (List.map_mergeSort (fun a _ b _ => (before_F p a b).symm)).symm


/-! ## The certificates -/

theorem coneOK_F (a b c d e f : IvF) :
    @coneOK Float IF a.toI b.toI c.toI d.toI e.toI f.toI = coneOKF a b c d e f := by
  unfold coneOK coneOKF
  mono_simp

theorem kktOK_none (d : DkF) (vx vy wx wy cx cy gx gy : IvF) :
    @kktOK Float IF d.toD vx.toI vy.toI wx.toI wy.toI cx.toI cy.toI gx.toI gy.toI none =
      kktOKF d vx vy wx wy cx cy gx gy none := by
  unfold kktOK kktOKF
  mono_simp
  simp only [coneOK_F]

theorem kktOK_some (d : DkF) (vx vy wx wy cx cy gx gy g : IvF) :
    @kktOK Float IF d.toD vx.toI vy.toI wx.toI wy.toI cx.toI cy.toI gx.toI gy.toI (some g.toI) =
      kktOKF d vx vy wx wy cx cy gx gy (some g) := by
  unfold kktOK kktOKF
  mono_simp
  simp only [coneOK_F]

theorem kktOK_ite (d : DkF) (vx vy wx wy cx cy gx gy g : IvF) (c : Bool) :
    @kktOK Float IF d.toD vx.toI vy.toI wx.toI wy.toI cx.toI cy.toI gx.toI gy.toI
      (if c = true then none else some g.toI) =
      kktOKF d vx vy wx wy cx cy gx gy (if c = true then none else some g) := by
  cases c
  · exact kktOK_some d vx vy wx wy cx cy gx gy g
  · exact kktOK_none d vx vy wx wy cx cy gx gy

theorem parOK_F (vx vy wx wy gx gy : IvF) :
    @parOK Float IF vx.toI vy.toI wx.toI wy.toI gx.toI gy.toI = parOKF vx vy wx wy gx gy := by
  unfold parOK parOKF
  mono_simp

theorem slabOK_F (d : DkF) (vx vy wx wy gx gy gv gw : IvF) :
    @slabOK Float IF d.toD vx.toI vy.toI wx.toI wy.toI gx.toI gy.toI gv.toI gw.toI =
      slabOKF d vx vy wx wy gx gy gv gw := by
  unfold slabOK slabOKF
  mono_simp

theorem diskOK_F (d : DkF) (gx gy gc : IvF) :
    @diskOK Float IF d.toD gx.toI gy.toI gc.toI = diskOKF d gx gy gc := by
  unfold diskOK diskOKF
  mono_simp

theorem capOK_F (ds : List DkF) (v w : VtF) (dvx dvy dwx dwy : IvF) :
    @capOK Float IF (ds.map DkF.toD) v.toV w.toV dvx.toI dvy.toI dwx.toI dwy.toI =
      capOKF ds v w dvx dvy dwx dwy := by
  unfold capOK capOKF
  simp only [toV_i, toV_j, toV_px, toV_py, getElem!_toD, List.length_map]
  mono_simp
  simp only [pwIv_F, kktOK_none, kktOK_ite, parOK_F, slabOK_F, diskOK_F, add_I]

theorem sepOK_F (a b c d e f g h i j : IvF) :
    @sepOK Float IF a.toI b.toI c.toI d.toI e.toI f.toI g.toI h.toI i.toI j.toI =
      sepOKF a b c d e f g h i j := by
  unfold sepOK sepOKF
  mono_simp

theorem sepDir_F (a b c d e f g h : Float) :
    @sepDir Float IF a b c d e f g h = sepDirF a b c d e f g h := rfl

theorem certAll_F (ds : List DkF) (p : Float × Float) (vs : List VtF) :
    @certAll Float IF (ds.map DkF.toD) p (vs.map VtF.toV) = certAllF ds p vs := by
  unfold certAll certAllF
  simp only [List.length_map, getElem!_toD, getElem!_toV, toV_i, toV_j, toV_px, toV_py]
  mono_simp
  simp only [sepDir_F, sepOK_F, capOK_F, pwIv_F, certNonpos_I]

/-! ## The formula and the intersection -/

theorem capIvQ_F (d : DkF) (vx vy wx wy : IvF) :
    @capIvQ Float IF d.toD vx.toI vy.toI wx.toI wy.toI = (capIvF d vx vy wx wy).toI := by
  have e1 : ∀ q : IvF, ((q.lo, q.ok) : Float × Bool) = FB.toP ⟨q.lo, q.ok⟩ := fun _ => rfl
  have e2 : ∀ q : IvF, ((q.hi, q.ok) : Float × Bool) = FB.toP ⟨q.hi, q.ok⟩ := fun _ => rfl
  unfold capIvQ capIvF
  mono_simp
  simp only [e1, e2, atanLoQ_P, atanHiQ_P, toP_fst, toP_snd]

theorem formulaIvQ_F (ds : List DkF) (p : Float × Float) (vs : List VtF) :
    @formulaIvQ Float IF (ds.map DkF.toD) p (vs.map VtF.toV) = (formulaIvF ds p vs).toI := by
  unfold formulaIvQ formulaIvF
  simp only [List.length_map, getElem!_toD, getElem!_toV, toV_j, toV_px, toV_py]
  mono_simp
  simp only [capIvQ_F, add_I, sum_I]

theorem emptySums_F : ∀ (ws : List (Float × DkF)),
    @emptySums Float IF (ws.map fun q => (q.1, q.2.toD)) =
      ((emptySumsF ws).1.toI, (emptySumsF ws).2.1.toI, (emptySumsF ws).2.2.1.toI,
        (emptySumsF ws).2.2.2.toI)
  | [] => rfl
  | (l, d) :: ws => by
    simp only [List.map_cons, emptySums, emptySumsF, emptySums_F ws]
    mono_simp

theorem emptyOK_F (ds : List DkF) (lam : List Float) :
    @emptyOK Float IF (ds.map DkF.toD) lam = emptyOKF ds lam := by
  unfold emptyOK emptyOKF
  have hz : List.zip lam (ds.map DkF.toD) = (List.zip lam ds).map fun q => (q.1, q.2.toD) := by
    rw [List.zip_map_right]
    rfl
  simp only [hz, emptySums_F, List.length_map, List.all_map]
  mono_simp
  rfl

theorem radWeights_F (d e f : DkF) :
    @radWeights Float IF d.toD e.toD f.toD = radWeightsF d e f := by
  unfold radWeights radWeightsF
  mono_simp

theorem emptyOK3_F (a b c : DkF) (lam : List Float) :
    @emptyOK Float IF [a.toD, b.toD, c.toD] lam = emptyOKF [a, b, c] lam :=
  emptyOK_F [a, b, c] lam

theorem emptyAny_F (ds : List DkF) : @emptyAny Float IF (ds.map DkF.toD) = emptyAnyF ds := by
  unfold emptyAny emptyAnyF
  simp only [List.length_map, getElem!_toD, radWeights_F, emptyOK3_F]

theorem fallbackFold_F (Is : List IvF) (acc : IvF) :
    (Is.map IvF.toI).foldl (fun acc J => @Ival.mkChk Float IF (@DirArith.zeroDn Float IF)
      (if @DirArith.le Float IF acc.hi J.hi then acc.hi else J.hi) (acc.ok && J.ok)) acc.toI =
    (Is.foldl (fun acc J => IvF.mkChk zDnF (if FloatDir.le acc.hi J.hi then acc.hi else J.hi)
      (acc.ok && J.ok)) acc).toI := by
  induction Is generalizing acc with
  | nil => rfl
  | cons J Is ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    rfl

theorem fallbackIvQ_F (ds : List DkF) :
    @fallbackIvQ Float IF (ds.map DkF.toD) = (fallbackF ds).toI := by
  unfold fallbackIvQ fallbackF
  simp only [List.length_map, getElem!_toD, lens2Q_F]
  have hl : ((List.range ds.length).flatMap fun i => (List.range ds.length).filterMap fun j =>
      if decide (i < j) = true then some (lens2F ds[i]! ds[j]!).toI else none) =
      ((List.range ds.length).flatMap fun i => (List.range ds.length).filterMap fun j =>
        if decide (i < j) = true then some (lens2F ds[i]! ds[j]!) else none).map IvF.toI := by
    simp only [List.map_flatMap, List.map_filterMap]
    congr 1
    funext i
    congr 1
    funext j
    split <;> rfl
  simp only [hl]
  generalize ((List.range ds.length).flatMap fun i => (List.range ds.length).filterMap fun j =>
    if decide (i < j) = true then some (lens2F ds[i]! ds[j]!) else none) = L
  cases L with
  | nil => rfl
  | cons I Is =>
    simp only [List.map_cons]
    exact fallbackFold_F Is (IvF.mkChk zDnF I.hi I.ok)

theorem generalIvQ_F (R : List DkF) :
    @generalIvQ Float IF (R.map DkF.toD) = (generalF R).toI := by
  unfold generalIvQ generalF
  simp only [structVerts_F, List.length_map, emptyAny_F, centre_F, mergeSort_F, certAll_F,
    formulaIvQ_F]
  mono_close

/-- **The monomorphic intersection is `interIvQ` at `instFast`.** -/
theorem interIvQ_F (ds : List DkF) :
    @interIvQ Float IF (ds.map DkF.toD) = (interIvF ds).toI := by
  rcases ds with _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩
  · rfl
  · exact diskIv_F d
  · exact lens2Q_F d e
  · unfold interIvQ interIvF
    simp only [List.map_cons, List.length_cons, List.length_map]
    have hp := prune_F (rest.length + 1 + 1 + 1) (d :: e :: f :: rest)
    simp only [List.map_cons] at hp
    rw [hp]
    rcases pruneF (rest.length + 1 + 1 + 1) (d :: e :: f :: rest) with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, rest'⟩⟩⟩
    · rfl
    · exact diskIv_F a
    · exact lens2Q_F a b
    · have hg := generalIvQ_F (a :: b :: c :: rest')
      have hf := fallbackIvQ_F (d :: e :: f :: rest)
      simp only [List.map_cons] at hg hf
      simp only [List.map_cons, hg, hf, toI_ok]
      mono_close

/-- `interIvQ` at `instFast` computed by the monomorphic function, for any list of disks. -/
theorem interIvQ_eq_F (ds : List (Dk Float)) :
    @interIvQ Float IF ds = (interIvF (ds.map DkF.ofD)).toI := by
  have e : (DkF.toD ∘ DkF.ofD) = id := funext fun _ => rfl
  rw [← interIvQ_F, List.map_map, e, List.map_id]

end WP_N8c

end TSPConstant
