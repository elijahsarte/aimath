# The cubic residual with one or two four-cycles

OpenAI Codex. Informal strengthening of triangle_cubic.md
under its list, realization and determinant hypotheses.

For a vertex v with d neighbors of degrees uᵢ, fix t triangles
and f four-cycles at v. Let aᵢ count the triangles containing
edge vi and wᵢ the four-cycles containing that edge. Necessarily

    Σaᵢ = 2t,     0 ≤ aᵢ < min(d,uᵢ),
    Σwᵢ = 2f,     0 ≤ wᵢ ≤ f.

There are d+uᵢ−1+wᵢ three-step walks from v to i. The first
terms count walks with a reversal and every other walk closes
a four-cycle with vi. There are aᵢ two-step walks there.
Thus in the notation of triangle_residual.md the coordinate
of the scaled residual is

    s[(d+uᵢ−1+wᵢ)s²−Bsaᵢ+C].

The other nonreturning two-step walks have endpoints outside
the closed neighborhood. List their positive multiplicities
as rⱼ in nonincreasing order. They are at most d and satisfy

    Σrⱼ = Σuᵢ−d−2t,
    Σ binom(rⱼ,2) = f−Σ binom(aᵢ,2).

Indeed two distinct two-step walks to a given noncentral
endpoint form one four-cycle with that endpoint opposite v.
At an outside vertex with multiplicity r the absolute residual
coordinate is at least s² times the distance from Br to sℤ.
Retain the previous exact center coordinate.

For f=0,1,2 enumerate the triples of vectors satisfying the
displayed constraints. Drop an empty case, and for each
contact pair take the least squared norm bound over all
its triples. This relaxes consistency across the three
vectors. Charge the better of the two polynomial bounds
of triangle_cubic.md and evaluate directly at f, allowing
any slope. For f≥3 use the old admissible slopes with lower
bound max(3, list lower bound at t). Maximize across all
retained cases including the latter one when d≥2.

Run python3 -B triangle_lift.py. The exact checks on profile
9 and profile 14 completed in separate runs after interruption.
The conditional six-triangle counts reach 8091 of 16540
and 3871 of 3871 respectively. The graph and spectral
reasoning is informal. No new Lean claim.
