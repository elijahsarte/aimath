# A separable variational formula on both sides of the inverse equation

OpenAI Codex. Informal theorem. Let A be the adjacency matrix
of any simple graph with 23 vertices, 30 edges and degrees aᵢ≤4.
Set R=24I−J+4A. For every real r there are two quadratic
variational formulas for rᵀR⁻¹r. When all unassigned edges have
endpoints of original degree three, both formulas admit arbitrary
edge parameters and only local costs on those edges. This removes
the zero-sum constraint on the lower tangents of price_vector.md.

## Unoriented variables

Write C for the unoriented incidence matrix (one column per edge),
Dᵢ=24−4aᵢ, α=2/9 and βᵢ=1−αaᵢ. Then

    κ = 1 − 30α²/4 − Σ βᵢ²/Dᵢ
      = 14/27 − (1/36) Σ 1/(6−aᵢ) ≥ 43/216.

The equality follows by expanding (9−2aᵢ)² as
(2(6−aᵢ)−3)² and using Σaᵢ=60. For arbitrary real edge values u
define z=r−Cu and L=α Σu/4 + Σ βᵢzᵢ/Dᵢ. Then

    rᵀR⁻¹r = min_u [ Σ zᵢ²/Dᵢ + Σ u²/4 + L²/κ ].

To prove it, write R=D+4CCᵀ−J and introduce the real scalar c.
For any vertex vector x, the inequality

    −4‖Cᵀx‖² ≤ −2(u+αc1)ᵀCᵀx + ‖u+αc1‖²/4

follows by squares. Add 2(r+c1)ᵀx−xᵀDx−c² and maximize over x
then c. The right side, after eliminating x, is the displayed
objective without L²/κ plus 2Lc−κc². Its finite maximum bounds
the supremum of 2rᵀx−xᵀRx. This holds for every r and hence R
is positive definite (a nonpositive direction makes the supremum
unbounded for some r). For equality choose x=R⁻¹r, c=Σxᵢ and
u=4Cᵀx−αc1. Equality holds in the initial square. Also
Dx=z+βc and

    L−κc = α Σ(u+αc1)/4 + Σ βᵢxᵢ − c = 0.

These are the maximizing equations on the upper side.

The coefficient of uᵢⱼ in L is α/4−βᵢ/Dᵢ−βⱼ/Dⱼ. For degree
three at both endpoints this is 1/18−1/36−1/36=0. Thus the
global term is independent of **every** unassigned edge parameter
even if their sum varies with the chosen graph. More generally the
same cancellation at two degree-k endpoints uses α=8/(24+4k),
provided κ is positive with the changed parameters.

## Oriented variables

Orient edges arbitrarily and write H for signed incidence with +1
at the tail. Set Eᵢ=24+4aᵢ. Since R=E−4HHᵀ−J we have

    rᵀR⁻¹r = max_{t,c} [ Σ (rᵢ+c+(Ht)ᵢ)²/Eᵢ − Σ t²/4 − c² ].

Indeed in 2rᵀx−xᵀRx write (Σx)² as the maximum of 2cΣx−c²,
and 4‖Hᵀx‖² as the maximum of 2tᵀHᵀx−‖t‖²/4. All maximizations
can be interchanged. Maximizing in x first gives the formula.
One maximizing pair is t=4HᵀR⁻¹r and c=1ᵀR⁻¹r.

## Consequence for incomplete matrices

Choose u and t on every fixed and possible edge and choose c.
For a given graph retain only its edges. If rᵀR⁻¹r=23 then every
oriented test is at most 23 and every unoriented test is at least
23. At each vertex a proposed neighborhood determines the vertex
square and half the edge charges. The only nonlocal charges L²/κ
and c² are known in advance under the degree-three hypothesis.
Conversely for a *fixed* graph all these inequalities imply the
exact inverse equation by attaining both optima. This equivalence
does not imply that separate optimizers over different graphs
can be combined.

Run python3 -B price_currents.py. Exact rational solves for 1,094
nonempty simple labeled graphs on two through five vertices and
ten seeded graphs of order 23 verified both equalities, both
inequalities after perturbing all trials, and invariance of L after
changing 763 degree-three edge values. In the smaller examples κ
is computed from its definition with the actual edge count. This
does not claim a new profile count or formal Lean verification.
