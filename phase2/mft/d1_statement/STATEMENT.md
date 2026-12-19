# The three-star claim MfT in phase 2: definition, tour inequality and Mecke integral

Task d1_statement, 7 December 2026. Everything below was written in `mft/d1_statement`; nothing else was changed.
References of the form `lem:...`, `thm:...`, `prop:...` and `eq:...` are labels of the frozen phase-1 paper
`bhh_bound/paper/bhh_bounds.tex`. Numbers are labelled run (with the file) or estimate (with the basis);
counts that follow from the definitions are labelled count.

## 1. Result

MfT can replace the degree term M of the phase-1 bound B5, together with T, T2, T3, the gap term (phase-1 form or
the phase-2 linear form) and the closed groups of four, provided that the group term subtracts MfT(G) instead of
M(G). Theorem 4 proves

β ≥ B5fT(κ, c) = 15κ/8 + c − J/2 + T + T2 + T3 + (1/2)E°[A(o)] + E°[MfT(o)] + WfT

for all 0 < κ < 1, c < 0 and every rank parameter λ ≥ 0, where WfT is the mean of the group terms Δ'(G) − MfT(G)
(Definition 3).

- With the phase-1 group term Δ'(G) − M(G) the joint inequality is false. On the five points of Remark rem:joint(a)
  at (κ, c) = (0.54, −0.08) and λ = 0.3, its right side exceeds the left side by MfT(G) − M(G) = 0.0149558780
  (run, `example_remjoint.log`). Option 1 (modified W, recommended) and Option 2 (M at points of closed groups,
  phase-1 W kept) both repair it and give the same bound (Section 4.2).
- The exact gain over the phase-1 B5 is E°[(MfT − M)(o); o in no closed group] = 0.0013434 ± 0.000005 at
  (0.54, −0.08), λ = 0.3 (run, `sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`: E°[MfT] = 0.0030297,
  E°[M] = 0.0016211, parts on closed groups 0.0000794 and 0.0000142). The group correction costs
  0.0000652 of the 0.0014086 difference E°[MfT] − E°[M] (run, same file).
- The gap term bounds the gaps of tour edges and MfT bounds excesses of pairs outside the tour, two disjoint sums of
  the length identity, so the phase-2 linear form of the gap term adds to MfT without a joint condition (Section 4.4).
- E°[MfT(o)] is an integral over 6 variables, as for M (Proposition 8): the scaled positions ξ1, ξ2 of the first and
  second nearest points of o with |ξ1| < |ξ2| < 1, the distance D = d3(o) and a level η < 2. The probability in the
  integrand is a sum over at most 125 discrete states (ranks of o at its three nearest points and closedness) of
  alternating sums of probabilities of decreasing events. Each such event caps the number of outside points in at
  most two nested discs about each of the three nearest points, so it has at most 26 cells, against 7 for M. All
  areas are areas of unions of at most four discs with centres o, x1, x2, x3, the primitive of the M computation.
- Checks (runs): the tour test of Theorem 2, Lemma 3 and Lemma 1(c) found no violation in 1,532,676 instances, of
  which 975,630 contain a closed group, while the phase-1 group term with MfT failed in 190,074 (Section 6.1); the
  level-set Lemma 5 and the rank facts of Lemma 6 had 0 mismatches in 14,400,000 level checks and 14,400,000 pairs;
  the state table and the integrand identity of Proposition 8 had 0 mismatches in 19,212,828 centre-state checks
  and 120,000 point-level checks (Section 6.2). Proposition 8 has not been evaluated by quadrature.

## 2. Setting

𝒳 is an infinite locally finite set in general position (all distances of pairs differ), as in Definition def:main.
For x ∈ 𝒳 and k ≥ 1, N_k(x) is the set of the k nearest points of x in 𝒳 \ {x} and d_k(x) the distance to the k-th
of them. The rank of v ∈ 𝒳 \ {x} at x is rk_x(v) = 1 + #{v' ∈ 𝒳 \ {x} : |x − v'| < |x − v|}.

- Potentials and excesses: y(x) = κ d3(x) + c/2, w(u,v) = (y(u) + y(v) − |u − v|)_+, gaps
  z(u,v) = (|u − v| − y(u) − y(v))_+. Theorem 2 and Lemma 1(a) to (c) hold for every symmetric w ≥ 0.
- Closed vertex, the family F+ of triples with at least two closed vertices, open, near and far vertex, reserved
  pairs: Definition def:open2 and the paragraph before lem:reserved. γ_S = min of w over the three pairs of S.
- Closed group G (Definition def:group4); Δ(G) = smallest sum of w over the three pairs of a path through G
  (lem:paths4); Δ'(G) = Δ(G) − Σ_{S ∈ F+, S ⊂ G} γ_S.
- For a finite X ⊂ 𝒳: F+_X = triples of F+ inside X, 𝒢_X = closed groups inside X, V_X = {u ∈ X : N3(u) ⊂ X}.
- A near pair of u is a pair {u, p} with p ∈ N3(u). It is mutual when also u ∈ N3(p), and one-sided otherwise.
  Only u can claim a one-sided near pair of u, because it is not a near pair of p.
- Under P° the point set is 𝒫 ∪ {o} for a Poisson process 𝒫 of intensity 1; E^{x1,...,xk} adds points
  (paper Section sec:bound).

## 3. Definition of MfT

**Definition 1 (weights).** Fix λ ≥ 0. Let u ∈ 𝒳, p ∈ N3(u) and k = rk_u(p) ∈ {1, 2, 3}.

- If u ∉ N3(p) (one-sided pair), θ_u(p) = 1.
- If u ∈ N3(p) (mutual pair), let j = rk_p(u) ∈ {1, 2, 3} and θ_u(p) = min{1, max{0, 1/2 + λ(k − j)}}.

The weights satisfy:

- (W1) 0 ≤ θ_u(p) ≤ 1;
- (W2) θ_u(p) + θ_p(u) = 1 for every mutual pair, because with a = λ(k − j) the two weights are the values of
  t ↦ min{1, max{0, 1/2 + t}} at a and at −a, whose sum is 1 for every real a;
- (W3) θ_u(p) depends only on 𝒳, not on a finite subset X or on a tour.

Theorem 2 uses only (W1) to (W3), so it holds for every weight function with these properties. At (0.54, −0.08)
the phase-1 simulation gave the largest term for λ = 0.3 among λ = 0, 0.1, 0.15, 0.2, 0.3 (0.00303 against 0.00254
to 0.00301; run, phase 1, `explore/b2/larger-radii/final_mft_n200000_s9400_24.log`). With
θ(j, r) = min{1, max{0, 1/2 + λ(j − r)}} for the weight of the pair {o, x_j} at o when o has rank r at x_j, the
values for λ = 0.3 are:

| rank j of x_j at o | r = 1 | r = 2 | r = 3 | r ≥ 4 (one-sided) |
|---|---|---|---|---|
| j = 1 | 0.5 | 0.2 | 0 | 1 |
| j = 2 | 0.8 | 0.5 | 0.2 | 1 |
| j = 3 | 1 | 0.8 | 0.5 | 1 |

**Definition 2 (MfT).** Let X ⊂ 𝒳 be finite, w ≥ 0 a symmetric function on the pairs of X and u ∈ V_X. For
p ∈ N3(u) let

- P_u(p) = {p' ∈ N3(u) \ {p} : {u, p, p'} ∈ F+} (the F+ partners of p at u),
- τ_u(p) = max{ min{w(u,p), w(p,p')} : p' ∈ P_u(p) }, and τ_u(p) = 0 when P_u(p) is empty,
- MfT(u) = min over p ∈ N3(u) of θ_u(p) · (w(u,p) − τ_u(p)).

For u ∈ 𝒳 and the excess w computed in 𝒳, MfT(u) is computed from the six excesses of the pairs of
Q(u) = {u} ∪ N3(u), the ranks rk_u(p) and rk_p(u) for p ∈ N3(u), and the F+ status of the three triples
{u, p, p'} ⊂ Q(u).

Since w(u,p) − min{w(u,p), w(p,p')} = (w(u,p) − w(p,p'))_+,

(3.1)  MfT(u) = min_p θ_u(p) · min{ w(u,p), min_{p' ∈ P_u(p)} (w(u,p) − w(p,p'))_+ },

whereas Definition def:deg gives M(u) = (1/2) min_p min_{p' ∈ N3(u) \ {p}} (w(u,p) − w(p,p'))_+, because the
positive part of a minimum is the minimum of the positive parts. MfT differs from M in three places: the weight
θ_u(p) replaces 1/2, only F+ partners p' are subtracted, and a near pair without F+ partner counts with its full
excess w(u,p).

Definition 2 is the function `mft_rank` of `explore/b2/larger-radii/simlib.py`: its index i is the rank k − 1, `th[i]`
is θ_u(p_k), `part[i, j]` is the event {u, p_i, p_j} ∈ F+ (at least two closed vertices, `ncl >= 2`), `tf` is
τ_u(p) and `out[u]` is MfT(u). The functions `mft` of `explore/b2/synthesis/joint_bf.py` and of `mftlib.py` in this
folder compute the same number.

The subtraction min{w(u,p), w(p,p')} is at least γ_S for S = {u, p, p'}. The proof of Theorem 2 also holds with γ_S
in its place, which gives a larger term. Its level sets are not boxes in (d3(p1), d3(p2), d3(p3)), because the event
w(u,p) − γ_S > s contains the alternative w(u,p) − w(u,p') > s, a condition on d3(p) − d3(p'); Lemma 5 needs the
form of Definition 2.

**Lemma 1.** Let X, w and u ∈ V_X be as in Definition 2.

- (a) 0 ≤ MfT(u) ≤ θ_u(p) w(u,p) ≤ w(u,p) for every p ∈ N3(u).
- (b) If S = {u, p, p'} ∈ F+ with p, p' ∈ N3(u), then MfT(u) ≤ θ_u(p) (w(u,p) − γ_S).
- (c) Let G be a closed group, w ≥ 0 a function on its six pairs and MfT(x), x ∈ G, computed from these numbers.
  Then Σ_{S ∈ F+, S ⊂ G} γ_S + MfT(G) ≤ Δ(G), where MfT(G) = Σ_{x ∈ G} MfT(x). Hence Δ'(G) − MfT(G) ≥ 0.
- (d) For the excess of y = κ d3 + c/2 with 0 < κ < 1 and c < 0, computed in 𝒳, MfT(u) ≤ 3κ d3(u).

*Proof.* (a) Since τ_u(p) ≤ w(u,p), each term θ_u(p)(w(u,p) − τ_u(p)) lies between 0 and θ_u(p) w(u,p), and (W1)
gives θ_u(p) w(u,p) ≤ w(u,p).

(b) The point p' belongs to P_u(p), so τ_u(p) ≥ min{w(u,p), w(p,p')} ≥ γ_S, and the term of p in the minimum is at
most θ_u(p)(w(u,p) − γ_S).

(c) This is the proof of lem:localmax with (a), (b) and (W2) in place of eq:Mpair. Choose a path Q* through G with
Σ_{e ∈ Q*} w(e) = Δ(G), and let E be the three pairs of G outside Q*. By lem:paths4(a), E is a path, so it contains
at most two of the three pairs of every triple and three of the six pairs of G. Lemma lem:reserved with X = G gives
every triple S ∈ F+ with S ⊂ G a pair e_S ∈ Q*, different for different triples. A path through G visits every
x ∈ G, so some pair of Q* contains x; it joins x to a point of G \ {x} = N3(x); let e_x be such a pair. For
e = {u, v} ∈ Q* let a(e) be the sum of γ_S over the triples with e_S = e and of MfT(x) over the points with e_x = e.
At most one triple has e_S = e, and only u and v can have e_x = e. In a closed group every pair is mutual, so
θ_u(v) + θ_v(u) = 1 by (W2). Without such a triple, (a) gives a(e) ≤ (θ_u(v) + θ_v(u)) w(e) = w(e). If e_S = e, then
S = {u, v, p'} ⊂ G with p' ∈ N3(u) ∩ N3(v), and (b) gives
a(e) ≤ γ_S + (θ_u(v) + θ_v(u))(w(e) − γ_S) = w(e). The left side of (c) equals Σ_{e ∈ Q*} a(e) ≤ Δ(G).

(d) By (a), MfT(u) ≤ w(u,p), and the proof of lem:Mbound(a) gives w(u,p) ≤ κ(d3(u) + d3(p)) ≤ 3κ d3(u). ∎

## 4. The tour inequality

### 4.1 The inequality for the pairs outside the tour

**Theorem 2.** Let X ⊂ 𝒳 be a finite set with at least five points, H a closed tour through X and w ≥ 0 a
symmetric function on the pairs of X. With MfT of Definition 2 for this w,

(4.1)  Σ_{e ⊂ X, e ∉ H} w(e) ≥ Σ_{S ∈ F+_X} γ_S + Σ_{G ∈ 𝒢_X} (Δ'(G) − MfT(G)) + Σ_{u ∈ V_X} MfT(u).

*Proof.* The proof is that of thm:joint, with the claims of the points changed in Part B.

Let Y_X be the union of the members of 𝒢_X, V°_X = V_X \ Y_X, and 𝒮 the set of the triples of F+_X that lie in
no member of 𝒢_X. Closed groups are disjoint (lem:groupfacts(a)), a triple of F+ inside a member of 𝒢_X belongs to
F+_X, and Y_X ⊂ V_X. Hence Σ_{F+_X} γ_S = Σ_𝒮 γ_S + Σ_G Σ_{S ⊂ G} γ_S and
Σ_{V_X} MfT(u) = Σ_{V°_X} MfT(u) + Σ_G MfT(G), and the right side of (4.1) equals

(4.2)  Σ_{G ∈ 𝒢_X} Δ(G) + Σ_{S ∈ 𝒮} γ_S + Σ_{u ∈ V°_X} MfT(u).

Let E_in be the set of the pairs of X inside a member of 𝒢_X and E_out the set of the other pairs of X. Since H is
one cycle through at least five points, the tour edges inside a set of three or four points contain no cycle, and
every point lies on two tour edges.

*Part A (pairs of E_in), unchanged.* For G ∈ 𝒢_X the tour edges inside G form disjoint paths; joining them end to
end gives a path P through G, and by lem:paths4(a) the three pairs of G outside P form a path of non-edges of H.
Since w ≥ 0, the excess of the pairs of G outside H is at least Δ(G), and the members of 𝒢_X are disjoint.

*Part B (pairs of E_out).*

(i) Triples. The tour edges contain at most two pairs of every triple and at most three of the six pairs of every
set of four points, so lem:reserved gives every S ∈ 𝒮 a pair e_S ⊂ S outside H, with different pairs for different
triples. The pair e_S lies in E_out, since two points of S in a closed group G force S ⊂ G (lem:groupfacts(c)).

(ii) Points. Let u ∈ V°_X. A near pair {u, p} is excluded at u when some S ∈ 𝒮 has e_S = {u, p} and a third point
p' ∉ N3(u). As in thm:joint: u is not closed in such an S (a triple in which u is closed is {u} ∪ N2(u), which does
not contain p'), so p and p' are the closed vertices and p' is the far vertex; the reserved pairs {u, p'} and
{p, p'} are not e_S, so both are tour edges; and different excluded pairs give different points p', because p' is
closed in S and determines S. If n_u tour edges join u to points outside N3(u), at most n_u near pairs are excluded
at u, and exactly 1 + n_u of the three near pairs of u are not tour edges. Choose a near pair e_u of u that is
neither a tour edge nor excluded at u. It lies in E_out because u ∉ Y_X.

(iii) Each pair carries at most its excess. For e = {u, v} ∈ E_out outside H let a(e) be the sum of γ_S over the
S ∈ 𝒮 with e_S = e and of MfT(x) over the x ∈ V°_X with e_x = e. At most one triple has e_S = e, and only u and v
can have e_x = e. Put b(e) = [e_u = e] θ_u(v) + [e_v = e] θ_v(u), where [e_x = e] = 0 for x ∉ V°_X. If both
indicators are 1, then v ∈ N3(u) and u ∈ N3(v), the pair is mutual and b(e) = 1 by (W2); otherwise b(e) ≤ 1 by (W1).

- Without a triple, Lemma 1(a) gives a(e) ≤ b(e) w(e) ≤ w(e).
- If e_S = e with S = {u, v, p'} and e_u = e, then e is not excluded at u, so p' ∈ N3(u), and Lemma 1(b) gives
  MfT(u) ≤ θ_u(v)(w(e) − γ_S); the same holds for v when e_v = e. Hence a(e) ≤ γ_S + b(e)(w(e) − γ_S) ≤ w(e),
  because γ_S ≤ w(e).

(iv) Every triple of 𝒮 and every point of V°_X is counted in exactly one number a(e), so the excess of the pairs of
E_out outside H is at least Σ_𝒮 γ_S + Σ_{V°_X} MfT(u). Parts A and B give (4.2). ∎

The proof uses the tour only through the two tour edges at each point and the absence of cycles of tour edges inside
sets of three and four points, as Remark rem:joint(b) states for thm:joint.

### 4.2 What fails with the phase-1 group term, and two repairs

With Δ'(G) − M(G) in place of Δ'(G) − MfT(G), the right side of (4.1) equals (4.2) plus Σ_G (MfT(G) − M(G)).
Part A bounds the pairs inside G by Δ(G) and nothing more, so the inequality fails whenever this extra sum is
positive in a configuration where (4.1) holds with equality. The five points of Remark rem:joint(a) of the paper,
with the closed group G = {x0, x1, x2, x3}, are such a configuration: thm:joint and (4.1) both hold with equality
there, with both sides equal to 0.0659114165 (run, `example_remjoint.log`). In it M(x1) = 0.0149558780 and
MfT(x1) = 0.0299117559 at λ = 0.3, all other degree terms and MfT values are 0, and the right side with the
phase-1 group term exceeds the left side by 0.0149558780; at λ = 0.15 the excess is
0.0089735268, and at λ = 0 it is 0 because MfT(x1) = M(x1) there (run, `example_remjoint.log`). With Δ'(G) − MfT(G)
the right side equals the left side for every λ, and Δ'(G) − MfT(G) = 0 at λ = 0.3 (run, same file). In the tour
test of Section 6 the phase-1 group term with MfT failed in 190,074 of 1,532,676 instances at λ = 0.3, and Theorem 2
in none (run, `tour_test_seed2_900s.log`).

Two modifications make the joint use valid; both lead to the right side (4.2) and to the same bound.

- Option 1 (recommended): the group term Δ'(G) − MfT(G) of Theorem 2, which is nonnegative by Lemma 1(c). Its mean
  WfT (Definition 3) replaces W.
- Option 2: keep the phase-1 group term Δ'(G) − M(G), and let a point of a closed group claim M instead of MfT,
  that is MfT°(u) = MfT(u) for u in no closed group and MfT°(u) = M(u) otherwise. Theorem 2 holds for MfT° with the
  phase-1 group term by the same proof, because Part B concerns only points outside the groups, and (4.2) is again
  the right side. The tour test found no violation of this form in 503,316 instances (run,
  `tour_test_seed3_300s.log`).

Reasons for Option 1:

1. The integral of E°[MfT(o)] contains no indicator of closed groups. With Option 2 the event "o lies in a closed
   group" adds at every centre x_j a further radius, the distance to the farthest point of the group, to every state
   of Section 5.
2. WfT has a deterministic integrand of five variables like W (Lemma shape4 with M*_x replaced by MfT*_x), so the W
   code changes only in the degree terms.
3. The two options have the same exact value, so Option 2 saves only the rerun of the W cell sum, whose phase-1
   verified value is 0.0002438 (run, phase 1, paper Table tab:ext).

### 4.3 Length inequality and the bound

**Lemma 3.** Let X ⊂ 𝒳 be a finite set with at least five points, H a closed tour through X, y : X → ℝ any
function, w its excess and z its gap. Then

len(H) ≥ 2 Σ_{x∈X} y(x) − Σ_{e ⊂ X} w(e) + Σ_{S ∈ F+_X} γ_S + Σ_{G ∈ 𝒢_X} (Δ'(G) − MfT(G)) + Σ_{u ∈ V_X} MfT(u)
         + (1/2) Σ_{x ∈ X} A_X(x).

*Proof.* Every pair satisfies |u − v| = y(u) + y(v) − w(u,v) + z(u,v), and every point lies on two edges of H, so
eq:four gives len(H) = 2Σ y − Σ_{e⊂X} w + Σ_{e ∉ H} w(e) + Σ_{e ∈ H} z(e) (the identity of
`methods_067/brainstorm_round2.md` with δ = z). Theorem 2 bounds the third sum. A point x lies on two tour edges to
different points, whose gaps sum to at least A_X(x), and each edge has two ends, so the fourth sum is at least
(1/2) Σ_x A_X(x) (proof of lem:gaps). ∎

**Definition 3.** For four points x0, ..., x3 and G = {x0, ..., x3} let

χ4fT(x0, ..., x3) = E^{x0,...,x3}[(Δ'(G) − MfT(G)) 1{G is a closed group}],

with potentials, excesses, ranks, weights and F+ computed in 𝒫 ∪ G, and

WfT = (1/24) ∫∫∫ χ4fT(o, u, v, z) du dv dz.

On the event that G is a closed group, all six pairs of G are mutual, the ranks inside G and the F+ triples inside
G (lem:groupfacts(d), (e)) are functions of the four points, and MfT(x) is a function of the six excesses. So
χ4fT = (Δ'(G) − MfT(G)) e^{−U4}, and Lemma shape4 holds with Δ* replaced by
Δ*fT(ς; v, z) = min_Q Σ_{e∈Q} w_e − (terms of S0, S1 as in eq:reduced4) − Σ_x MfT*_x(ς; v, z), where MfT*_x is
Definition 2 for the excesses w_e = (a_e − ς)_+ of the shape, the weights from the ranks of the shape and the F+
partners from S0 and S1. Lemma 1(c) gives Δ*fT ≥ 0, and the scaling of eq:Wshape holds because the weights do not
change under dilation.

**Theorem 4.** For all 0 < κ < 1, c < 0 and λ ≥ 0, the numbers E°[MfT(o)] and WfT are finite and nonnegative,
E°[MfT(o)] ≤ 45κ/16, WfT ≤ J/4, and

β ≥ B5fT(κ, c) = 15κ/8 + c − J/2 + T + T2 + T3 + (1/2)E°[A(o)] + E°[MfT(o)] + WfT.

*Proof.* The proof of thm:B5 applies with the following changes.

Step 1. For N_t ≥ 5 apply Lemma 3 to X = X_t, a shortest tour and the potentials computed in 𝒫. Closedness, F+,
the closed groups, N3, the ranks and weights θ, the gaps and A(x) refer to 𝒫, so F+_{X_t}, 𝒢_{X_t} and V_{X_t} are
the families F+_t, 𝒢_t and V_t of the paper, and A_{X_t}(x) ≥ A(x). Hence L(X_t) ≥ R_t − R_t 1{N_t ≤ 4}, where R_t
is the right side of Lemma 3 for X_t with A(x) in place of A_{X_t}(x).

Step 4, degree terms (lem:Mbound for MfT). By Lemma 1(a) and (d), 0 ≤ Σ_{x ∈ V_t} MfT(x) ≤ 3κ Σ_{x ∈ X_t} d3(x),
whose expectation is 3κ (15/16) t² = (45/16)κ t². The proof of lem:Mbound(b) uses only MfT ≥ 0 and the fact that a
point of [s, t − s]² with d3 ≤ s lies in V_t, so liminf t^{−2} E Σ_{V_t} MfT ≥ E°[MfT(o)], and E°[MfT(o)] ≤ 45κ/16.

Step 4, groups (lem:groupsum for WfT). Let Δ_t = Σ_{G ∈ 𝒢_t} (Δ'(G) − MfT(G)). Lemma 1(c) and the nonnegativity of
γ_S and MfT give 0 ≤ Δ'(G) − MfT(G) ≤ Δ(G) ≤ (1/2) Σ_{e ⊂ G} w(e) (lem:paths4(a)). Parts (a) to (c) of lem:groupsum
then hold with the same proofs: 0 ≤ E[Δ_t] ≤ t² J/4; the Mecke formula with k = 4 and Fatou's lemma, with
χ4fT ≥ 0, give liminf t^{−2} E[Δ_t] ≥ WfT, hence WfT ≤ J/4; and Δ_t ≤ 2κ Σ_{X_t} d3 when |X_t| ≤ 4.

Step 5. For N_t ≤ 4 the degree terms are at most 3κ Σ d3 by Lemma 1(d), in place of (3/2)κ Σ d3, so
R_t ≤ 11κ Σ_{X_t} d3(x) + Σ_{X_t} (d2(x) − c) (potentials 2κ, triples 4κ, groups 2κ, MfT 3κ). With 11 in place of
19/2, the bound of the paper on E[R_t 1{N_t ≤ 4}] divided by t² tends to 0.

Step 6 is unchanged, with E°[MfT(o)] and WfT in place of M̄ and W. ∎

**Gain over B5.** B5fT − B5 = E°[(MfT − M)(o) 1{o lies in no closed group}].

*Proof.* B5fT − B5 = (E°[MfT(o)] − M̄) + (WfT − W), and WfT − W = (1/24) ∫∫∫ E[(M(G) − MfT(G)) 1{G closed}].
For f = M or MfT, the integrand E^{x0,...,x3}[f(x_i) 1{G closed}] gives the same integral for each i after a
translation and a relabelling, so (1/24) ∫∫∫ E[f(G) 1{G closed}] = (1/6) ∫∫∫ E^{o,u,v,z}[f(o) 1{G closed}], and
the Mecke formula with k = 4 applied to Σ_x f(x) 1{x lies in a closed group} (each group counted by the 6 orders of
its other three points) shows that this equals E°[f(o) 1{o lies in a closed group}]. ∎

Values (run, `sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`, 24 tori of 200,000 points, (0.54, −0.08),
λ = 0.3): E°[MfT] = 0.0030297 ± 0.0000060, E°[MfT; group] = 0.0000794 ± 0.0000008, E°[M] = 0.0016211 ± 0.0000035,
E°[M; group] = 0.0000142 ± 0.0000003, P°(o in a closed group) = 0.05238; gain 0.0013434 with standard error
0.0000048 from the per-torus differences E°[MfT] − E°[M]. With the phase-1 estimate 0.0002637 of W (paper Table
tab:ext), WfT is about 0.0002637 − 0.0000652 = 0.0001985 (estimate, from these two values).

### 4.4 The gap term in phase 2

The gap term enters Theorem 4 only through the mean (1/2)E°[A(o)]. In Lemma 3 it bounds the fourth sum of eq:four,
which runs over tour edges, whereas Theorem 2 bounds the third sum, which runs over pairs outside the tour. Any lower
bound of (1/2)E°[A(o)] can therefore replace the gap term in B5fT, in particular the phase-2 sum of
`gap2/design/DESIGN.md` (Theorem 10: the linear form on the event E2E3 with the Harris bound of the far term and the
FKG bound of the p1 term), which is a lower bound of (1/2)E°[A(o)] by Lemmas 1 and 2 of that file. No joint
condition between MfT and the gap term arises. The phase-1 tour test of present form + MfT + near2/2 found no
violation in 100,000 sets (run in phase 1, `explore/b2/synthesis/joint_bf_100000_s2026.log`).

## 5. E°[MfT(o)] as an integral by the Mecke formula

### 5.1 Variables

Under P° the point set 𝒫 ∪ {o} is almost surely in general position, and exactly one ordered triple (x1, x2, x3) of
points of 𝒫 satisfies N3(o) = {x1, x2, x3} and |x1| < |x2| < |x3|. The Mecke formula eq:mecke with k = 3 gives

(5.1)  E°[MfT(o)] = ∫∫∫_{|x1| < |x2| < |x3|} E^{o,x1,x2,x3}[ MfT(o) 1_{A_D} ] dx1 dx2 dx3,

with D = |x3| and A_D = {𝒫 ∩ B(o, D) = ∅}; on A_D, x_j has rank j at o and d3(o) = D. Rotate so that x3 lies on
the positive first axis and scale: x_j = D ξ_j, ξ3 = (1, 0), ρ_j = |ξ_j| (ρ3 = 1), λ_ij = |ξ_i − ξ_j|. The region of
(ξ1, ξ2) is R = {|ξ1| < |ξ2| < 1}. Given A_D, whose probability is e^{−πD²}, the points of 𝒫 form a Poisson process
of intensity 1 outside B(o, D), the outside process. For r > 0 and j = 1, 2, 3 let

- 𝒩_j(r) = number of outside points in B(x_j, rD) \ B(o, D),
- n_j(r) = number of the known points o, ξ_k, ξ_l (k, l ≠ j) within distance r of ξ_j, and d_j = d3(x_j).

By lem:counts, on A_D the inequality d_j > rD holds exactly when 𝒩_j(r) ≤ 2 − n_j(r).

### 5.2 Level sets for fixed ranks and F+ status

**Lemma 5 (level sets).** On A_D let the ranks rk_j = rk_{x_j}(o) and the F+ status of the triples {o, x_i, x_j} be
fixed. Let θ_j = θ_o(x_j) and P_j = {i ≠ j : {o, x_i, x_j} ∈ F+}, so that i ∈ P_j exactly when j ∈ P_i. For η > 0 put
s = κDη and, when θ1, θ2, θ3 > 0,

σ_j = η/θ_j + ρ_j/κ − 1 − c/(κD),   σ̄_j = 1 + min_{i ∈ P_j} [ (λ_ij − ρ_i)/κ − η/θ_i ]   (σ̄_j = +∞ if P_j = ∅).

- (a) MfT(o) > s holds exactly when θ1, θ2, θ3 > 0 and σ_j D < d_j < σ̄_j D for j = 1, 2, 3.
- (b) If θ1, θ2, θ3 > 0 and σ_j D < d_j ≤ σ̄_j D for j = 1, 2, 3, then MfT(o) ≥ s.

*Proof.* On A_D, w(o, x_i) = (φ_i)_+ and w(x_i, x_j) = (φ_ij)_+ with φ_i = κ(D + d_i) + c − Dρ_i and
φ_ij = κ(d_i + d_j) + c − Dλ_ij. By (3.1), MfT(o) > s with s > 0 says that for every i, θ_i > 0,
(φ_i)_+ > s/θ_i, and (φ_i)_+ − (φ_ij)_+ > s/θ_i for every j ∈ P_i. For s' ≥ 0, (φ)_+ − (φ')_+ > s' holds exactly
when φ > s' and φ − φ' > s' (proof of lem:Mlevels). The inequality φ_i > s/θ_i is d_i > σ_i D. The inequality
φ_i − φ_ij > s/θ_i reads κD − κd_j − Dρ_i + Dλ_ij > κDη/θ_i, that is d_j < D(1 + (λ_ij − ρ_i)/κ − η/θ_i). For fixed
j, the conditions over all i with j ∈ P_i say d_j < σ̄_j D. Part (b) follows in the same way, since φ > s' and
φ − φ' ≥ s' imply (φ)_+ − (φ')_+ ≥ s'. ∎

Compared with lem:Mlevels (2M > 2κDη): there σ_j = 2η + ρ_j/κ − 1 − c/(κD) and σ̄_j = 1 + θ_j/κ − 2η with
θ_j = min over all i ≠ j of (λ_ij − ρ_i). Lemma 5 has the weight 1/θ_j in place of 2 in the lower bound, the minimum
only over F+ partners in the upper bound, and the weight of the partner i, not of j, in each upper bound.

### 5.3 Ranks, closedness and F+ status as counts

**Lemma 6.** On A_D, for j = 1, 2, 3 let K_j = #{i ≠ j : λ_ij < ρ_j} (known points nearer to ξ_j than o), let
k(j) be the index i ≠ j with the smaller λ_ij, and let μ_j = max{ρ_j, λ_{j k(j)}}.

- (a) Almost surely rk_j = 1 + K_j + 𝒩_j(ρ_j). Hence rk_j ≥ 4 ⟺ d_j < ρ_j D, rk_j = 3 ⟺ d_j = ρ_j D, and
  rk_j ≤ 2 ⟺ d_j > ρ_j D; rk_j = 1 ⟺ K_j + 𝒩_j(ρ_j) = 0 and rk_j = 2 ⟺ K_j + 𝒩_j(ρ_j) = 1.
- (b) The point x_j is closed in a triple {o, x_j, x_i} exactly on the event C_j = {K_j ≤ 1 and 𝒩_j(μ_j) = 0}, and
  the triple is then {o, x_j, x_{k(j)}}. On C_j, rk_j = 1 + K_j and d_j > μ_j D. If K_j = 1, then μ_j = ρ_j, so
  rk_j = 2 implies C_j; if K_j = 0, then μ_j = λ_{j k(j)} > ρ_j; if K_j = 2, then x_j is closed in no triple that
  contains o.
- (c) The point o is closed only in {o, x1, x2}, and
  - {o, x1, x2} ∈ F+ ⟺ (C_1 and k(1) = 2) or (C_2 and k(2) = 1);
  - {o, x1, x3} ∈ F+ ⟺ C_1, k(1) = 3, C_3 and k(3) = 1;
  - {o, x2, x3} ∈ F+ ⟺ C_2, k(2) = 3, C_3 and k(3) = 2.

*Proof.* (a) The points other than x_j that are strictly nearer to x_j than o are the K_j known points and the
outside points in the open disc B(x_j, ρ_j D); on A_D no point of 𝒫 lies in B(o, D), and almost surely no outside
point lies on the circle. The rank of o exceeds their number by one. The third nearest point of x_j is nearer than
o, equal to o, or farther than o according as at least three, exactly two, or at most one point is nearer than o.

(b) x_j is closed in {o, x_j, x_i} exactly when N2(x_j) = {o, x_i}, that is when the third known point x_l is
farther from x_j than o and x_i and no outside point is nearer than max{ρ_j, λ_ji} D. The first condition says that
λ_jl is the largest of the three known distances; some i satisfies it exactly when o is not the farthest known point
(K_j ≤ 1), and then i = k(j). The second condition is 𝒩_j(μ_j) = 0. On C_j exactly the two points o and x_{k(j)} lie
within μ_j D of x_j, so rk_j = 1 + K_j and d_j > μ_j D.

(c) On A_D, N2(o) = {x1, x2}. A triple belongs to F+ when at least two of its vertices are closed in it; apply (b). ∎

### 5.4 States and the events of one centre

The state s_j of x_j is one of the following; the conditions refer to A_D, and a_j = max{σ_j, ρ_j}.

| state s_j | possible when | event of the state | weight θ_j | event of the state and the level conditions | inclusion and exclusion terms, radii per term |
|---|---|---|---|---|---|
| c (closed) | K_j ≤ 1 | 𝒩_j(μ_j) = 0 | θ(j, 1 + K_j) | 𝒩_j(μ_j) = 0 and max{σ_j, μ_j} D < d_j < σ̄_j D | 2; {μ_j} or {μ_j, σ_j}, and {μ_j, σ̄_j} |
| 1o | K_j = 0 | 𝒩_j(ρ_j) = 0, 𝒩_j(μ_j) ≥ 1 | θ(j, 1) | the state and a_j D < d_j < σ̄_j D | 4; {ρ_j, a_j}, {ρ_j, σ̄_j}, {μ_j} or {μ_j, a_j}, {μ_j, σ̄_j} |
| 2o | K_j = 0 | 𝒩_j(ρ_j) = 1 | θ(j, 2) | the state and a_j D < d_j < σ̄_j D | 4; {ρ_j, a_j} or {ρ_j} (twice), {ρ_j, σ̄_j} (twice) |
| 3 | K_j ≤ 2 | 𝒩_j(ρ_j) = 2 − K_j (d_j = ρ_j D) | θ(j, 3) | the state, and σ_j < ρ_j < σ̄_j (no random condition) | 2; {ρ_j} with caps 2 − K_j and 1 − K_j |
| 4 | always | 𝒩_j(ρ_j) ≥ 3 − K_j (d_j < ρ_j D) | 1 | σ_j D < d_j < min{σ̄_j, ρ_j} D | 2; {σ_j}, {min{σ̄_j, ρ_j}} |

Each term is a decreasing event: caps 𝒩_j(r) ≤ k at the listed radii, with k = 2 − n_j(r) for a level radius, and the
signs alternate. An upper condition d_j < bD is written as the event d_j > aD minus the event d_j ≥ bD, the latter
being 𝒩_j(b) ≤ 2 − n°_j(b) with n°_j counting known points at distance less than b; an exact count 𝒩 = n is the cap
n minus the cap n − 1, and "𝒩_j(μ_j) ≥ 1" is the event minus the cap 0 at μ_j. Terms in which a cap at μ_j and a
lower level radius a ≤ μ_j meet reduce to the cap at μ_j, because 𝒩_j(μ_j) = 0 implies d_j > μ_j D.

The closedness of x_j matters only through Lemma 6(c). When no F+ status can depend on C_j (for j = 1: k(1) ≠ 2 and
not (k(1) = 3 and k(3) = 1); for j = 2: k(2) ≠ 1 and not (k(2) = 3 and k(3) = 2); for j = 3: neither
(k(3) = 1 and k(1) = 3) nor (k(3) = 2 and k(2) = 3)) and K_j = 0, the states c and 1o are merged into the rank
state "1" with the event 𝒩_j(ρ_j) = 0 and 2 terms. For K_j = 1 the state c is the only state of rank 2.

Counts per centre (count, from the table): with K_j = 0 there are 5 states and at most 14 terms (10 after merging);
with K_j = 1, 3 states (c, 3, 4) and 6 terms; with K_j = 2, 2 states and 4 terms. Joint states: at most 5³ = 125;
signed decreasing events per point (ξ1, ξ2, η, D): at most 14³ = 2744, against 2³ = 8 for M.

### 5.5 Probability of one decreasing event

**Lemma 7 (caps on nested sets).** For j = 1, 2, 3 let A_{j,1} ⊂ ... ⊂ A_{j,n_j} be sets of finite area outside
B(o, D), with integer caps k_{j,b}. For a = (a1, a2, a3) with a_j ∈ {1, ..., n_j + 1} let
C_a = ∩_j (A_{j,a_j} \ A_{j,a_j − 1}), with A_{j,0} = ∅ and A_{j,n_j+1} the whole plane outside B(o, D), omit the
index (n1 + 1, n2 + 1, n3 + 1), and let α_a = |C_a|. Then

P(|𝒫 ∩ A_{j,b}| ≤ k_{j,b} for all j, b) = exp(−|∪_j A_{j,n_j}|) Σ_m Π_a α_a^{m_a} / m_a!,

where the sum runs over the families of integers m_a ≥ 0 with Σ_{a : a_j ≤ b} m_a ≤ k_{j,b} for all j and b; the
probability is 0 when a cap is negative.

*Proof.* The cells C_a are disjoint and their union is ∪_j A_{j,n_j}. Their numbers of points are independent
Poisson variables with means α_a, and |𝒫 ∩ A_{j,b}| is the sum of the numbers of the cells with a_j ≤ b; this is
lem:threedisks for nested sets. ∎

In the terms of Section 5.4 the sets are A_{j,b} = B(x_j, r_{j,b} D) \ B(o, D) with n_j ≤ 2, so there are at most
3³ − 1 = 26 cells (count). With every cell written as an alternating sum of intersections of at most one disc per
centre outside B(o, D), and every such intersection written by inclusion and exclusion over unions, all areas are
integer combinations of the areas of B(o, D) ∪ ⋃_{j ∈ J} B(x_j, r_j D), J ⊂ {1, 2, 3}, one radius per centre: unions
of at most four discs, the areas u(·) bounded by lem:power and lem:union in the M computation. One term needs at most
3³ = 27 such unions (two radii or none at each centre), against 2³ = 8 for M (count). Caps are at most 2 per disc,
so |m| ≤ 6, as for M.

### 5.6 The formula

**Proposition 8.** For 0 < κ < 1, c < 0 and λ ≥ 0,

E°[MfT(o)] = πκ ∫_0^2 dη ∫∫_R dξ1 dξ2 ∫_0^∞ 2 D⁶ p(D, η, ξ1, ξ2) dD,

where ξ3 = (1, 0), x_j = Dξ_j and p is the probability under P^{o,x1,x2,x3} of A_D ∩ {MfT(o) > κDη}. It equals

p = Σ over joint states (s1, s2, s3) with θ1 θ2 θ3 > 0 of e^{−πD²} Σ_ε (−1)^{|ε|} P(∩_j F_j^{ε_j}),

where θ_j = θ(j, rk(s_j)), P_j follows from (s1, s2, s3) by Lemma 6(c), σ_j and σ̄_j are those of Lemma 5, ε runs
over the inclusion and exclusion terms of the table of Section 5.4 for each centre, and each F_j^{ε_j} is a set of at
most two caps at centre x_j. By Lemma 7 for the scaled discs,

P(∩_j F_j^{ε_j}) = e^{−D²(U_{s,ε} − π)} Σ_{m ∈ 𝓜_{s,ε}} Π_a (D² α^{s,ε}_a)^{m_a} / m_a!,

with U_{s,ε} the area of B(o, 1) ∪ ⋃_j B(ξ_j, r^max_j) for the largest radius r^max_j at each centre, α^{s,ε}_a the
scaled cell areas and 𝓜_{s,ε} the families of Lemma 7. The integrand is 0 for η ≥ 2. Reflection in the first axis
maps R to itself and leaves p unchanged, so the integral over R is twice the integral over R ∩ {ξ2 in the upper half
plane}; there is no exchange symmetry of ξ1 and ξ2.

*Proof.* In (5.1) write x3 = D(cos ω, sin ω), so dx3 = D dD dω, and dx1 dx2 = D⁴ dξ1 dξ2. The law of 𝒫 is
invariant under rotations about o, so the integral over ω gives 2π:
E°[MfT(o)] = 2π ∫_0^∞ D⁵ ∫∫_R E[MfT(o) 1_{A_D}] dξ1 dξ2 dD. Then E[MfT(o) 1_{A_D}] = ∫_0^∞ P(MfT(o) > s, A_D) ds,
and s = κDη gives the factor κD, hence πκ ∫ ∫∫_R ∫ 2D⁶ p. By Lemma 5(a), A_D ∩ {MfT(o) > κDη} is the disjoint union
over the joint states of A_D ∩ {state} ∩ {σ_j D < d_j < σ̄_j D for all j}; the states partition A_D up to a null set
by Lemma 6. For each state, the event is the intersection over j of the per-centre events of the table, and the
product of the per-centre inclusion and exclusion sums gives the sum over ε. The outside process is independent of
A_D, which gives the factor e^{−πD²}, and Lemma 7 gives each term. For the range of η: MfT(o) ≤ w(o, x1) by
Lemma 1(a), and d3(x1) ≤ |x1| + d3(o) = (1 + ρ1)D, because o and its three nearest points lie within this distance
of x1 and three of them differ from x1; so w(o, x1) ≤ (2κD − (1 − κ)ρ1 D + c)_+ < 2κD. Reflection preserves the law
of 𝒫, o and ξ3, and all ranks, F+ statuses and areas. ∎

The largest observed value of MfT(o)/(κ d3(o)) is 0.4932 (run,
`sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`), so the observed level range is that of M (η < 1/2), but only
η < 2 is proved. A level grid that stops earlier still gives a lower bound, because the integrand is nonnegative.

### 5.7 Increasing and decreasing events of the outside process

Given A_D and the positions, with the outside process as the random set:

| condition | type |
|---|---|
| A_D | conditioning event; the outside process is independent of it |
| d_j > rD (lower level radius σ_j, a_j, μ_j) | decreasing |
| d_j < rD (upper level radius σ̄_j, min{σ̄_j, ρ_j}) | increasing |
| rk_j ≥ 4 (one-sided pair, θ_j = 1) | increasing |
| rk_j ≤ 2, and rk_j = 1 | decreasing |
| rk_j = 2 or rk_j = 3 exactly | neither (an increasing and a decreasing event) |
| C_j (x_j closed), and each F+ status of Lemma 6(c) | decreasing |
| x_j not closed (states 1o, 2o) | increasing part {𝒩_j(μ_j) ≥ 1} |
| θ_j as a function of the outside process | not monotone (for j = 3 and λ = 0.3: 1, 0.8, 0.5, 1 for rk_3 = 1, 2, 3, ≥ 4) |
| {MfT(o) > s} | not monotone |

Adding an outside point can lower a d_j (smaller excesses, smaller MfT), destroy a closedness (fewer F+ partners,
larger MfT), or move θ_j up or down. For M the event {2M(o) > s} is a decreasing event (lower bounds) intersected
with an increasing event (upper bounds), with no states. Each signed term of Proposition 8 is a decreasing event,
and the terms of one state sum to a probability, which is nonnegative.

### 5.8 Comparison with Proposition prop:Mformula

| | M (prop:Mformula) | MfT (Proposition 8) |
|---|---|---|
| variables after rotation and scaling | ξ1, ξ2 ∈ B(o,1), D, η: 6 (5 for c = 0) | ξ1, ξ2 with \|ξ1\| < \|ξ2\| < 1, D, η: 6 (5 for c = 0) |
| prefactor and region | (πκ/2) over B(o,1)², equal to πκ over the ordered region | πκ over the ordered region R |
| symmetries | exchange of ξ1, ξ2; reflection | reflection only |
| level | s = 2κDη, η < 1/2 (proved) | s = κDη, η < 2 proved, η < 0.4932 observed (run) |
| discrete states | none | rank of o at x_j (4 values) and closedness of x_j: at most 125 joint states (count) |
| lower radius at x_j | σ_j = 2η + ρ_j/κ − 1 − c/(κD) | σ_j = η/θ_j + ρ_j/κ − 1 − c/(κD) |
| upper radius at x_j | 1 + min over all i ≠ j of (λ_ij − ρ_i)/κ − 2η | 1 + min over F+ partners i of [(λ_ij − ρ_i)/κ − η/θ_i]; +∞ without partner |
| radii at x_j over all terms | σ_j, σ̄_j | ρ_j (rank), μ_j (closedness), σ_j, σ̄_j |
| radii at x_j in one signed term | 1 | at most 2 |
| signed terms per point | 8 | at most 2744 (count) |
| cells per term (Lemma 7) | 7 | at most 26 |
| union areas per term | 8 unions of at most 4 discs | at most 27 unions of at most 4 discs |
| centres of the discs | o, x1, x2, x3 | o, x1, x2, x3 |
| caps | at most 2 per disc, \|m\| ≤ 6 | the same |
| integral over D | closed form on bins, I_{2\|m\|+7} | the same, with −c/(κD) bounded on bins as in prop:Mcells |

### 5.9 Consequences for a cell bound (not designed here)

- The probability p is a sum of nonnegative state probabilities, so dropping states, or replacing a negative bound
  of one state on a cell by 0, keeps a lower bound, as the selection of `gap2/design/DESIGN.md` Lemma 2.
- On a cell the radii ρ_j and μ_j vary. The exact count 𝒩_j(ρ_j) = n at every point of the cell follows from the
  two caps 𝒩_j(ρ_j⁻) ≥ n and 𝒩_j(ρ_j⁺) ≤ n, with ρ_j⁻ ≤ ρ_j ≤ ρ_j⁺ on the cell, so the cell version needs a third
  radius per centre, in the way the lower and upper disks of prop:Mcells keep the event of the cell inside the event
  of every point.
- K_j, k(j) and the order |ξ1| < |ξ2| must be constant on a cell, or the cell is split or gets the value 0.
- Shares among points with MfT > 0 (run, `sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`, 576,657 points):
  no F+ triple in Q(o) 56.6 percent, one 43.0 percent, two 0.36 percent, three none; rank of o at x1 equal to 1, 2,
  3, ≥ 4 in 80.9, 16.6, 0, 2.5 percent (rank 3 gives θ1 = 0 at λ = 0.3); at x2 45.3, 29.9, 18.8, 6.0 percent; at x3
  23.8, 39.4, 32.0, 4.9 percent.

## 6. Checks run

All runs on the Mac with `nice -n 15 env NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2`, under 20 minutes each.

- `example_remjoint.py` → `example_remjoint.log`: the five points of Remark rem:joint(a) with MfT (Section 4.2).
- `tour_test.py 2 900` → `tour_test_seed2_900s.log`: universes of 6 to 30 planar or abstract points (uniform,
  planted groups, isolated groups, random distance matrices), windows of 5 to 9 points, six weight choices (three
  excess functions, three random), λ ∈ {0.3, 0.15, 0.5}, all closed tours enumerated. Claims tested: (4.1), Lemma 3
  with the gap term (1/2)Σ A_X(x) for excess weights, and Lemma 1(c). Controls: the phase-1 group term with MfT,
  θ = 1 on mutual pairs, and MfT without the triangle subtraction. Results in Section 6.1. The run started before
  Option 2 was added to `mftlib.py` and `tour_test.py`; its log therefore has no Option 2 entries.
- `tour_test.py 3 300` → `tour_test_seed3_300s.log`: the same test with Option 2 of Section 4.2 added.
- `sim_check.py 200000 24 9400 0.54 -0.08 0.3` → `sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`: means of
  Section 4.3; Lemma 5 at three random levels per point (14,400,000 checks, 0 mismatches); Lemma 6(a) at every near
  pair (14,400,000 pairs, 0 mismatches); state shares of Section 5.9.
- `table_check.py 200000 40000 21 0.54 -0.08 0.3` and `table_check.py 200000 20000 22 0.5 -0.02 0.15` → the two
  `table_check_*.log` files: Section 6.2.

### 6.1 Tour test results

Run `tour_test_seed2_900s.log` (seed 2, 900 s): 74,235 universes, 1,532,676 instances (window and weights), of
which 975,630 have a closed group inside the window and 766,338 have excess weights (length checks).

| claim or control | λ = 0.3 | λ = 0.15 | λ = 0.5 |
|---|---|---|---|
| (4.1), Theorem 2: violations | 0 | 0 | 0 |
| (4.1) with equality and a positive right side | 178,807 | 176,958 | 181,966 |
| Lemma 3 with the gap term: violations | 0 | 0 | 0 |
| Lemma 1(c), Δ'(G) − MfT(G) < 0 | 0 | 0 | 0 |
| phase-1 thm:joint (M with Δ'(G) − M(G)): violations | 0 | 0 | 0 |
| control: MfT with Δ'(G) − M(G) (phase-1 W) | 190,074 | 219,747 | 149,451 |
| control: θ = 1 on mutual pairs | 18,938 | 18,938 | 18,938 |
| control: MfT without the triangle subtraction | 26,196 | 29,146 | 17,691 |

The largest excess of a valid right side over the left side is below 1.5e-14 in both runs, which is rounding
error. MfT(G) > M(G) held in 650,912 instances at λ = 0.3, so the modified group term was tested where it differs
from the phase-1 term.

Run `tour_test_seed3_300s.log` (seed 3, 300 s, the same generators, with Option 2 added): 24,399 universes,
503,316 instances, 323,850 with a closed group. Theorem 2 (Option 1), Option 2 of Section 4.2, Lemma 3 and
Lemma 1(c) had 0 violations at each λ; the phase-1 group term with MfT failed in 62,925 instances at λ = 0.3, θ = 1
on mutual pairs in 6,267 and MfT without the triangle subtraction in 8,475.

### 6.2 Pointwise check of the state table and of Proposition 8 before expectations

`table_check.py` takes points u of a torus of 200,000 points, two random levels s = κDη per point, and the outside
counts 𝒩_j(r) from the 40 nearest points of each x_j. It checks (1) for each centre, each possible state and the
thresholds of each joint state, that the signed sum of the indicators of the decreasing events of the table in
Section 5.4 equals 1{x_j is in that state} 1{σ_j D < d_j < σ̄_j D}, and (2) that the sum over the joint states of the
product of these signed sums equals 1{MfT(u) > s}, which is the integrand identity of Proposition 8 before Lemma 7
is applied.

| run | κ, c, λ | (1) centre-state checks, mismatches | (2) point-level checks (with MfT > s), mismatches |
|---|---|---|---|
| `table_check_n200000_p40000_s21_k0.54_c-0.08_lam0.3.log` | 0.54, −0.08, 0.3 | 11,722,110, 0 | 80,000 (4,268), 0 |
| `table_check_n200000_p20000_s22_k0.5_c-0.02_lam0.15.log` | 0.5, −0.02, 0.15 | 7,490,718, 0 | 40,000 (1,485), 0 |

No check needed a radius beyond the 40th neighbour. All ten pairs (K_j, state) of the table occurred (run, same
files).

## 7. Not done, and open questions

- No cell bound for E°[MfT(o)] or WfT was designed or run, and Proposition 8 was not evaluated by quadrature. Its
  integrand identity was checked pointwise (Section 6.2), so the parts not checked numerically are the Mecke and
  scaling steps, which are those of prop:Mformula, and Lemma 7 with the cell areas. A quadrature of Proposition 8 at
  (0.54, −0.08) against the simulation value 0.0030297 is the next check.
- The integrand Δ*fT of WfT (shape form) is not coded; it needs upper bounds of MfT*_x on cells of shapes, with the
  ranks inside the group constant on the cell or bounded by the largest weight over the possible rank orders.
- A proof of η < 1/2 for MfT would give the level range of M; the observed largest value is 0.4932 (run).
- The state sum has up to 2744 signed terms per point (count). A verified code should merge states with equal
  thresholds and may drop states with two F+ triples in Q(o) (0.36 percent of the points with MfT > 0, run), which
  keeps a lower bound.

## 8. Files

- `STATEMENT.md` (this file), `README.md`
- `mftlib.py`: Definitions 1 and 2, M, F+, closed groups, right sides of (4.1) and controls, tour enumeration
- `example_remjoint.py`, `example_remjoint.log`
- `tour_test.py`, `tour_test_seed2_900s.log`, `tour_test_seed3_300s.log`
- `sim_check.py`, `sim_check_n200000_s9400_24_k0.54_c-0.08_lam0.3.log`
- `table_check.py`, `table_check_n200000_p40000_s21_k0.54_c-0.08_lam0.3.log`,
  `table_check_n200000_p20000_s22_k0.5_c-0.02_lam0.15.log`
- `numba_cache/` (compiled numba functions of `sim_check.py`)
