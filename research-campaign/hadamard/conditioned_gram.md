# Conditioning some incident edges and solving component Gram forms

Author — OpenAI Codex

For a binary row Gram R=24I−J+4A with maximum degree at most five,
let F be any fixed subset of its graph edges. Denote residual edges
by A′, their degrees by d′ and their number by m′. For m′ positive,
expanding the centered incidence variance gives the lower matrix

    M_F = 24I − J + 4A_F − 4 diag(d′) + 4d′d′ᵀ/m′.

For m′ zero leave out the last term. Then R−M_F is the residual
centered incidence variance, positive semidefinite. It is bounded
above by the variance using all edges, since dropping observations
and optimizing the mean can only decrease a sum of squares.
Thus M_F dominates the earlier lower Gram matrix M and its
constant-direction Schur complement dominates the restriction of
diag(24−4d). Dropping the residual centering and applying
(x+y)²≤2x²+2y² bounds R−M_F by diag(8d′). It kills constants.
Consequently

    0 ≤ R−M_F ≤ 2M_F   if d_i+d′_i≤6 for every i.

The inverse variance tests from one_four.md apply already after
fixing at least two incident edges at each degree-four vertex
and at least four at each degree-five vertex. Other vertices
need no fixed edges. This permits a smaller partial enumeration
than fixing every incident edge. conditioned_gram.py checks the
direct inverse equation on all labeled five-vertex simple graphs
with isolated padding to order 23 and two choices of fixed subset,
giving 2048 exact rational checks.

For a complete graph put D=24I+4A and define

    α=1ᵀD⁻¹1,    β=1ᵀD⁻¹r,    γ=rᵀD⁻¹r.

Each is additive across connected components. The determinants
of D multiply across those components. Both tests needed for a
sign Gram follow from the determinant lemma and rank-one inversion

    det R=(1−α) det D,    rᵀR⁻¹r=γ+β²/(1−α).

Here D and R are positive definite by the maximum degree bound and
the known Gram lower matrix, respectively. The cached exact helper
component_gram.py agrees with the full inverse and determinant on
all 1024 labeled five-vertex simple graphs in its regression. It
supplies an independent exact path for graph realizations. The
formulas are informal mathematics with exact Python regression
and do not by themselves exclude additional order-23 cases.

For modular elimination on H=23R−rrᵀ the same component data
give a cheaper necessary test. Over a prime field in which
23 and D are invertible, the rank-two determinant lemma yields

    det H = 23²² det D · ((1−α)(23−γ)−β²).

component_mod.py computes the three inverse forms simultaneously
by symmetric elimination inside each component. It never rejects
when a component pivot vanishes. Its comparison with direct
pivoted modular elimination covered 4096 graph and prime pairs,
including 2050 cases in which the component method deliberately
gave no conclusion. All other decisions agreed, and every singular
case passed the modular screen.
