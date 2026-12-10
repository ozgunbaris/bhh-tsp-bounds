/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.OKeefe.Defs

/-!
# Statements of the upper bound (Section 9 of the paper)

Frozen definitions (BLUEPRINT.md Section 5.7, PU:70-436, :458-462, :484-494, FX:238-245), owned by
WP0. The statement layer is O'Keefe's `BHHBounds` (`TSPConstant/OKeefe/Defs.lean`), so that the
lower and the upper bound use one definition of `β`.

* `StripGrid`, the class laws, `classMean`, `classVar`, `SubGrid` (Section 9.2, paper:3103-3155).
* `EdgeCost`, `kappaBar`, `IsEdgeBound` (Definition 9.5 `ub:def:kappa`, Lemma 9.6 `ub:lem:U2`).
* `Lab`, `Edge`, `labJoin`, `applyChoice`, `FrontierAutomaton`, `FrontierAutomaton.Sound` with the
  instance `instDecSound` (Lemma 9.7 `ub:lem:join`, Definition 9.9 `ub:def:rule`, (A4), (A4')).
* `SpurParams`, `Row`, `pieceArea`, `RJ`, `ThetaJ` ((9.5), Lemma 9.14 `ub:lem:area`).
* `SpurProblem`, `bestValue`, `term`, `certOp` ((9.1), (9.3), Definition 9.10 `ub:def:chain`).
* `hFinal`, `θFinal`, `pathLen`, `cycleLen`.

The theorems about these objects are in the files of the packages that prove them:
`Upper/EdgeBound` (WP-U1), `Upper/Coupling` (WP-U4), `Upper/Spur/Forest` (WP-U6),
`Upper/CertSound` (WP-U5) and `Upper/Final` (WP-U2).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-! ## Classes and sub-classes (Section 9.2) -/

/-- The strip height and the classes of Section 9.2 (`paper:3126-3135`). The gap classes are
`[q a, q (a+1))` with `q 0 = 0` and `q Ng = ∞`; the height classes are `[t b, t (b+1))`. -/
structure StripGrid where
  h : ℝ
  h_pos : 0 < h
  Ng : ℕ
  Ny : ℕ
  Ng_pos : 0 < Ng
  Ny_pos : 0 < Ny
  q : Fin Ng → ℝ
  q_first : q ⟨0, Ng_pos⟩ = 0
  q_strictMono : StrictMono q
  t : Fin (Ny + 1) → ℝ
  t_first : t 0 = 0
  t_last : t (Fin.last Ny) = h
  t_strictMono : StrictMono t

namespace StripGrid

variable (G : StripGrid)

/-- Gap class `a` as a set of gap lengths. -/
def gapSet (a : Fin G.Ng) : Set ℝ :=
  if ha : a.val + 1 < G.Ng then Ico (G.q a) (G.q ⟨a.val + 1, ha⟩) else Ici (G.q a)

/-- Height class `b` as a set of heights. -/
def heightSet (b : Fin G.Ny) : Set ℝ := Ico (G.t b.castSucc) (G.t b.succ)

/-- Law of a gap: exponential with rate `h` (Lemma 9.2). -/
def gapLaw : Measure ℝ := ProbabilityTheory.expMeasure G.h

/-- Law of a height: uniform on `[0, h)` (Lemma 9.2). -/
def heightLaw : Measure ℝ := ProbabilityTheory.cond volume (Ico 0 G.h)

/-- `p_a` of `paper:3133`. -/
def pGap (a : Fin G.Ng) : ℝ := (G.gapLaw (G.gapSet a)).toReal

/-- `π_b` of `paper:3133`. -/
def pHeight (b : Fin G.Ny) : ℝ := (G.heightLaw (G.heightSet b)).toReal

/-- Law of a gap given its class. -/
def gapClassLaw (a : Fin G.Ng) : Measure ℝ := ProbabilityTheory.cond G.gapLaw (G.gapSet a)

/-- Law of a height given its class. -/
def heightClassLaw (b : Fin G.Ny) : Measure ℝ := ProbabilityTheory.cond G.heightLaw (G.heightSet b)

/-- `μ̄_a`, the mean of a gap given its class (Lemma 9.3 gives the closed form). -/
def classMean (a : Fin G.Ng) : ℝ := ∫ x, x ∂(G.gapClassLaw a)

/-- `σ̄²_a`, the variance of a gap given its class. -/
def classVar (a : Fin G.Ng) : ℝ := ∫ x, (x - G.classMean a) ^ 2 ∂(G.gapClassLaw a)

/-- Midpoint of height class `b`. -/
def hMid (b : Fin G.Ny) : ℝ := (G.t b.castSucc + G.t b.succ) / 2

/-- `τ̄²_b`, the variance of a height given its class. -/
def hClassVar (b : Fin G.Ny) : ℝ := (G.t b.succ - G.t b.castSucc) ^ 2 / 12

end StripGrid

/-- Sub-classes of Section 9.2 (`paper:3137-3147`): gap class `a` is cut into `nSub a` measurable
pieces, every height class into `m` intervals of equal length. -/
structure SubGrid (G : StripGrid) where
  nSub : Fin G.Ng → ℕ
  nSub_pos : ∀ a, 0 < nSub a
  subSet : (a : Fin G.Ng) → Fin (nSub a) → Set ℝ
  subSet_measurable : ∀ a i, MeasurableSet (subSet a i)
  subSet_disjoint : ∀ a, Pairwise fun i j => Disjoint (subSet a i) (subSet a j)
  subSet_union : ∀ a, (⋃ i, subSet a i) = G.gapSet a
  m : ℕ
  m_pos : 0 < m

namespace SubGrid

variable {G : StripGrid} (S : SubGrid G)

/-- `ω_{a,i}`. -/
def omega (a : Fin G.Ng) (i : Fin (S.nSub a)) : ℝ := (G.gapClassLaw a (S.subSet a i)).toReal

/-- `μ_{a,i}`. -/
def subMean (a : Fin G.Ng) (i : Fin (S.nSub a)) : ℝ :=
  ∫ x, x ∂(ProbabilityTheory.cond G.gapLaw (S.subSet a i))

/-- `σ²_{a,i}`. -/
def subVar (a : Fin G.Ng) (i : Fin (S.nSub a)) : ℝ :=
  ∫ x, (x - S.subMean a i) ^ 2 ∂(ProbabilityTheory.cond G.gapLaw (S.subSet a i))

/-- `c_{b,u}`, the midpoint of height sub-class `(b, u)`. -/
def hSubMid (b : Fin G.Ny) (u : Fin S.m) : ℝ :=
  G.t b.castSucc + ((u.val : ℝ) + 1 / 2) * (G.t b.succ - G.t b.castSucc) / S.m

/-- `τ²_b`, the variance of the uniform law on a height sub-class of class `b`. -/
def hSubVar (b : Fin G.Ny) : ℝ := (G.t b.succ - G.t b.castSucc) ^ 2 / (12 * (S.m : ℝ) ^ 2)

end SubGrid

/-- An edge cost: span `k`, the classes of the `k` gaps between the two ends, and the height
classes of the two ends. -/
abbrev EdgeCost (G : StripGrid) := (k : ℕ) → (Fin k → Fin G.Ng) → Fin G.Ny → Fin G.Ny → ℝ

/-- `κ̄` of Definition 9.5 (`paper:3230-3239`). -/
def kappaBar {G : StripGrid} (S : SubGrid G) : EdgeCost G := fun k gs b b' =>
  ∑ i : (l : Fin k) → Fin (S.nSub (gs l)), ∑ u : Fin S.m, ∑ v : Fin S.m,
    (∏ l, S.omega (gs l) (i l)) / (S.m : ℝ) ^ 2 *
      Real.sqrt ((∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
        (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b')

/-- The conclusion of Lemma 9.6 for a cost `c`: under independent class laws, the expected length
of an edge over `k` gaps is at most `c`. The lower Lebesgue integral avoids an integrability side
condition. -/
def IsEdgeBound (G : StripGrid) (c : EdgeCost G) : Prop :=
  ∀ (k : ℕ) (gs : Fin k → Fin G.Ng) (b b' : Fin G.Ny),
    ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
          ((G.heightClassLaw b).prod (G.heightClassLaw b'))) ≤ ENNReal.ofReal (c k gs b b')

/-! ## Frontier labels and automata (Sections 9.5 and 9.6) -/

/-- Label of a vertex among `n` positions (`paper:3302-3309`); `sec p` is an end of a secondary
path whose other end is at position `p`. -/
inductive Lab (n : ℕ) where
  | closed
  | isolated
  | main
  | sec (p : Fin n)
  deriving DecidableEq

/-- An edge between present vertices `i < j`; present vertex `0` is the new point and present
vertex `k ≥ 1` is window position `k` (`paper:3338-3346`). -/
abbrev Edge (w : ℕ) := {e : Fin (w + 1) × Fin (w + 1) // e.1 < e.2}

/-- The label update of Lemma 9.7, cases (a) to (e) (`paper:3313-3324`); `none` when the edge is
not allowed. (`join` of PU:216, renamed, BLUEPRINT.md Section 1.4, item 13.) -/
def labJoin {n : ℕ} (lab : Fin n → Lab n) (i j : Fin n) : Option (Fin n → Lab n) :=
  if i = j then none else
  match lab i, lab j with
  | .isolated, .isolated => some (Function.update (Function.update lab i (.sec j)) j (.sec i))
  | .isolated, .main => some (Function.update (Function.update lab i .main) j .closed)
  | .main, .isolated => some (Function.update (Function.update lab j .main) i .closed)
  | .isolated, .sec p =>
      some (Function.update (Function.update (Function.update lab j .closed) i (.sec p)) p (.sec i))
  | .sec p, .isolated =>
      some (Function.update (Function.update (Function.update lab i .closed) j (.sec p)) p (.sec j))
  | .main, .sec p =>
      some (Function.update (Function.update (Function.update lab i .closed) j .closed) p .main)
  | .sec p, .main =>
      some (Function.update (Function.update (Function.update lab j .closed) i .closed) p .main)
  | .sec p, .sec p' =>
      if p = j then none else
        some (Function.update (Function.update (Function.update (Function.update lab i .closed)
          j .closed) p (.sec p')) p' (.sec p))
  | _, _ => none

/-- A window label seen as a present label (positions shift by one). -/
def liftLab {w : ℕ} : Lab w → Lab (w + 1)
  | .closed => .closed
  | .isolated => .isolated
  | .main => .main
  | .sec p => .sec p.succ

/-- A present label of a vertex that stays in the window. -/
def lowerLab {w : ℕ} : Lab (w + 1) → Option (Lab w)
  | .closed => some .closed
  | .isolated => some .isolated
  | .main => some .main
  | .sec p => if h : p.val < w then some (.sec ⟨p.val, h⟩) else none

/-- Present labels at an arrival: the new vertex is isolated. -/
def present {w : ℕ} (lab : Fin w → Lab w) : Fin (w + 1) → Lab (w + 1) :=
  fun i => Fin.cases Lab.isolated (fun k => liftLab (lab k)) i

/-- The oldest present vertex must be closed; the others form the new window. -/
def shiftOut {w : ℕ} (lab : Fin (w + 1) → Lab (w + 1)) : Option (Fin w → Lab w) :=
  if hc : lab (Fin.last w) = Lab.closed ∧ ∀ i : Fin w, (lowerLab (lab i.castSucc)).isSome then
    some fun i => (lowerLab (lab i.castSucc)).get (hc.2 i)
  else none

/-- Apply a choice (a list of edges added one after the other) at an arrival. -/
def applyChoice {w : ℕ} (lab : Fin w → Lab w) (c : List (Edge w)) : Option (Fin w → Lab w) :=
  (c.foldlM (fun l e => labJoin l e.1.1 e.1.2) (present lab)) >>= shiftOut

/-- Frontier automaton of window `w` (Definition 9.9, `paper:3349-3359`, `paper:3570-3588`):
frontier states with labels, the allowed choices with their next states, and the frontier state
after the spur of the designated vertex. -/
structure FrontierAutomaton (w : ℕ) where
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  label : F → Fin w → Lab w
  start : F
  trans : F → List (List (Edge w) × F)
  trans_ne : ∀ f, trans f ≠ []
  spurTo : F → Option F

attribute [instance] FrontierAutomaton.fintypeF FrontierAutomaton.decEqF

/-- Assumptions (A4) and (A4') of Section 10 as a decidable property of the tables, for the late
family (start `(I, ..., I, M)`, `paper:3352`) and the designated index `d`. -/
def FrontierAutomaton.Sound {w : ℕ} (A : FrontierAutomaton w) (d : ℕ) : Prop :=
  (∀ f, ∀ p ∈ A.trans f, applyChoice (A.label f) p.1 = some (A.label p.2)) ∧
  (∀ f f', A.spurTo f = some f' → ∃ hd : d - 1 < w,
      A.label f ⟨d - 1, hd⟩ = Lab.isolated ∧
      A.label f' = Function.update (A.label f) ⟨d - 1, hd⟩ Lab.closed) ∧
  A.label A.start = fun i => if i.val + 1 = w then Lab.main else Lab.isolated

/-- `Sound` is decidable, so that `decide` proves it for the tables of `w = 4` and `w = 5`
(FX:238-245, BLUEPRINT.md Section 1.4, item 10). Declared once, here. -/
instance instDecSound {w : ℕ} (A : FrontierAutomaton w) (d : ℕ) : Decidable (A.Sound d) :=
  inferInstanceAs (Decidable
    ((∀ f, ∀ p ∈ A.trans f, applyChoice (A.label f) p.1 = some (A.label p.2)) ∧
    (∀ f f', A.spurTo f = some f' → ∃ hd : d - 1 < w,
      A.label f ⟨d - 1, hd⟩ = Lab.isolated ∧
      A.label f' = Function.update (A.label f) ⟨d - 1, hd⟩ Lab.closed) ∧
    A.label A.start = fun i => if i.val + 1 = w then Lab.main else Lab.isolated))

/-! ## Spur parameters, rows, `R_J` and `Θ_J` (Section 9.6) -/

/-- Designated index `d`, extension number `E ≤ d - 1`, side classes `k_e`, thresholds
`θ 1 < ... < θ Nθ` (Theorem 9.11, `paper:3414-3424`). -/
structure SpurParams (G : StripGrid) (w : ℕ) where
  d : ℕ
  d_pos : 1 ≤ d
  d_le : d ≤ w
  E : ℕ
  E_lt : E < d
  ke : ℕ
  ke_le : 2 * ke ≤ G.Ny
  Nθ : ℕ
  θ : ℕ → ℝ
  θ_pos : 0 < θ 1
  θ_strictMono : StrictMonoOn θ (Icc 1 Nθ)

namespace SpurParams

variable {G : StripGrid} {w : ℕ} (P : SpurParams G w)

/-- `dir(b)` of `paper:3494`. -/
def dir (b : Fin G.Ny) : ℤ :=
  if b.val < P.ke then -1 else if G.Ny ≤ b.val + P.ke then 1 else 0

/-- `o_b`, the distance of the midpoint of class `b` from the common side (`paper:3496-3497`). -/
def sideDist (b : Fin G.Ny) : ℝ :=
  if P.dir b = -1 then G.hMid b else G.h - G.hMid b

end SpurParams

/-- A row `(e; a_1, ..., a_{e+1}; b)` of `paper:3508`, with `gaps p = a_{p+1}`. -/
structure Row (G : StripGrid) where
  e : ℕ
  gaps : Fin (e + 1) → Fin G.Ng
  b : Fin G.Ny

namespace SpurParams

variable {G : StripGrid} {w : ℕ} (P : SpurParams G w)

/-- `area {ζ ∈ D_{a_{p+1}} : ψ_p(ζ) ≤ θ}` of (9.5), `paper:3502-3516`. -/
def pieceArea (ρ : Row G) (p : Fin (ρ.e + 1)) (θ : ℝ) : ℝ :=
  let mp : ℝ := ∑ i : Fin p.val, G.classMean (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩)
  let vp : ℝ := ∑ i : Fin p.val, G.classVar (ρ.gaps ⟨i.val, by have := i.isLt; omega⟩)
  (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 (G.q (ρ.gaps p)) ∧ z.2 ∈ Icc 0 G.h ∧
      2 * Real.sqrt ((mp + z.1) ^ 2 + vp + (P.sideDist ρ.b + z.2) ^ 2 + G.hClassVar ρ.b) ≤
        θ}).toReal

/-- `R_J(ρ)` of (9.5); `R_0 = 0`. -/
def RJ (ρ : Row G) (J : ℕ) : ℝ :=
  if J = 0 then 0 else 1 - Real.exp (-(∑ p : Fin (ρ.e + 1), P.pieceArea ρ p (P.θ J)))

/-- `Θ_J(ρ)` of (9.5); `Θ_0 = 0`. -/
def ThetaJ (ρ : Row G) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, (P.RJ ρ j - P.RJ ρ (j - 1)) * P.θ j

end SpurParams

/-! ## The certificate operator -/

/-- Everything that the certificate (9.3) refers to. -/
structure SpurProblem where
  G : StripGrid
  w : ℕ
  w_pos : 1 ≤ w
  A : FrontierAutomaton w
  P : SpurParams G w
  sound : A.Sound P.d
  cost : EdgeCost G

namespace SpurProblem

variable (Q : SpurProblem)

/-- Class configuration `(g_1, ..., g_{w-1}; y_1, ..., y_w)` of Definition 9.9, 0-based. -/
abbrev Config := (Fin (Q.w - 1) → Fin Q.G.Ng) × (Fin Q.w → Fin Q.G.Ny)

/-- A state `(f, c)`. -/
abbrev State := Q.A.F × Q.Config

/-- `γ_0 = a`, `γ_k = g_k` (Definition 9.10). -/
def gammaOf (c : Q.Config) (a : Fin Q.G.Ng) : Fin Q.w → Fin Q.G.Ng :=
  fun k => if hk : k.val = 0 then a else c.1 ⟨k.val - 1, by have := k.isLt; omega⟩

/-- `η_0 = b`, `η_k = y_k` (Definition 9.10). -/
def etaOf (c : Q.Config) (b : Fin Q.G.Ny) : Fin (Q.w + 1) → Fin Q.G.Ny :=
  fun k => if hk : k.val = 0 then b else c.2 ⟨k.val - 1, by have := k.isLt; omega⟩

/-- The class configuration after the arrival of a point with classes `(a, b)` (`paper:3391`). -/
def nextConfig (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : Q.Config :=
  (fun k => Q.gammaOf c a ⟨k.val, by have := k.isLt; omega⟩,
   fun k => Q.etaOf c b ⟨k.val, by have := k.isLt; omega⟩)

/-- Cost bound of one edge of present vertices (`paper:3397`). -/
def edgeCostAt (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (e : Edge Q.w) : ℝ :=
  Q.cost (e.1.2.val - e.1.1.val)
    (fun l => Q.gammaOf c a ⟨e.1.1.val + l.val, by
      have h1 := l.isLt
      have h2 : e.1.1.val < e.1.2.val := e.2
      have h3 := e.1.2.isLt
      omega⟩)
    (Q.etaOf c b e.1.1) (Q.etaOf c b e.1.2)

/-- `c̄` of a choice. -/
def choiceCost (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (ch : List (Edge Q.w)) : ℝ :=
  (ch.map (Q.edgeCostAt c a b)).sum

/-- Minimum of a real function over a non-empty list (O'Keefe, `DP.lean:169`). -/
def listMin {α : Type*} (f : α → ℝ) : (l : List α) → l ≠ [] → ℝ
  | [a], _ => f a
  | a :: b :: rest, _ => min (f a) (listMin f (b :: rest) (List.cons_ne_nil _ _))

/-- `min over the allowed choices of f of [c̄ + V(next state)]`. -/
def bestValue (V : Q.State → ℝ) (f : Q.A.F) (c : Q.Config) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    ℝ :=
  listMin (fun p : List (Edge Q.w) × Q.A.F => Q.choiceCost c a b p.1 + V (p.2, Q.nextConfig c a b))
    (Q.A.trans f) (Q.A.trans_ne f)

/-- `e`, the number of extension pieces of the designated point (`paper:3593`). -/
def ext (c : Q.Config) : ℕ := by
  classical
  exact ((Finset.range (Q.P.E + 1)).filter fun e => ∀ i ∈ Finset.Icc 1 e,
      Q.P.dir (c.2 ⟨Q.P.d - 1 - i, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩) ≠
        Q.P.dir (c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩)).sup id

/-- The row `ρ(s, a)` of `paper:3590-3599`, or `none` when the designated point has no
direction. -/
def rowOf (c : Q.Config) (a : Fin Q.G.Ng) : Option (Row Q.G) :=
  let y := c.2 ⟨Q.P.d - 1, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩
  if Q.P.dir y = 0 then none else
    some ⟨min (Q.ext c) Q.P.E, fun p => Q.gammaOf c a ⟨Q.P.d - 1 - p.val, by
      have := Q.P.d_le; have := Q.P.d_pos; omega⟩, y⟩

/-- The term of `(a, b)` in (9.3), minimised over the threshold index and the two choices.
For a rule `(J, σ⁰, σ¹)` the bracket of (9.3) is at least this term, so a rule that satisfies (9.3)
gives `certOp V s ≤ V s + g`. -/
def term (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : ℝ :=
  match Q.A.spurTo s.1, Q.rowOf s.2 a with
  | some f', some ρ =>
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ fun J =>
        (1 - Q.P.RJ ρ J) * Q.bestValue V s.1 s.2 a b + Q.P.RJ ρ J * Q.bestValue V f' s.2 a b +
          Q.P.ThetaJ ρ J
  | _, _ => Q.bestValue V s.1 s.2 a b

/-- The left side of (9.3), minimised over the rule. -/
def certOp (V : Q.State → ℝ) (s : Q.State) : ℝ :=
  ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b * Q.term V s a b

end SpurProblem

/-! ## The parameters of Theorem 9.1(b) and closed walks -/

/-- The strip height of Theorem 9.1(b): the double nearest to `√5`, `0x1.1e3779b97f4a8p+1`. -/
def hFinal : ℝ := 629397181890197 / 2 ^ 48

/-- The thresholds of Theorem 9.1(b): `θ_j = 1/10 + j/100`. -/
def θFinal (j : ℕ) : ℝ := 1 / 10 + (j : ℝ) / 100

/-- Length of an open path through a list of points. -/
def pathLen : List Pt → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => euclidDist a b + pathLen (b :: rest)

/-- Length of the closed walk through a list of points. -/
def cycleLen : List Pt → ℝ
  | [] => 0
  | a :: rest => pathLen (a :: rest) + euclidDist ((a :: rest).getLast (List.cons_ne_nil _ _)) a

end

end TSPConstant
