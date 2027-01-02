# Perpendicular slope cancellation

OpenAI Codex. Informal proof under the assumptions of
inverse_contact_rotate.md. For any angle t write p₊ and p₋ for the
projections at t+π/2 and t−π/2. Use the two functionals

    E = (p₊+p₋)/2,    G = p(t)+(p′₊−p′₋)/2.

Both are unchanged by replacing p by the optimally centered q.
The differentiation in G makes the center term cancel.

## A joint price for curvature and slope

Set λ=3.061064848 and μ=.144270050. The nineteen conjugate
support pairs in inverse_contact_slope.py give

    q″+q−λ(E−.47)+μ(G−.39) < 1.967790.

Use the proof of inverse_contact_dense.md with Parseval radius
.98 and the additional coefficient

    μ(1−k sin(kπ/2)) Rᵏ/(k+1)

on bₖ after factoring out R. Account for the additional constant
μ(R−.39) separately. At k≥360 the total target coefficient is
bounded in absolute value by k Rᵏ since μ+λ/(k+1)<1.
Exact rational rounding gives an upper bound of 1.967788619240.
The integer samples came from a numerical quasi-Newton search.

Put F=.4527465 and K=B−F. On this branch the prior comparison
forces m≥F and hence q″≤K everywhere. We also have q″≥−J for
J=3.714. Indeed the center contributes at most .253. Bound |p″|
by Cauchy–Schwarz using Parseval at ρ=.83 with budget (1−ρ²)⁻²−1
and squared coefficients

    R² (R/ρ)^(2k) (k²/(k+1))²     for k≥2.

The code uses k² in place of the last squared factor from k=360
onward and sums the geometric second moment.

## Coupling a value with its slope

Suppose m<L. In the midpoint orientation the outer contact angles
are π/2+g and −π/2−g. Thus d₊=t−g and d₋=t+g are displacements
from these contacts. Set γ=μ/λ. We claim

    E−γ G ≤ L−γF + K(t²+g²)/2 + γ K g + (K+J)γ²/4.

To see this, expand q₊−γq′₊ at the first contact. Besides m
the expression is the integral of q″ along the path from the
contact, with variable u from 0 to |d₊| and weight

    |d₊|−u−γ sign(d₊).

For q₋+γq′₋ the corresponding weight has the opposite sign
before γ. A negative part occurs only if d₊>0 or d₋<0
respectively. Since g≥0 at most one integral has such a part.
Its absolute area is at most γ²/2 by triangular integration.
Replacing q″ by K in both integrals and adding (K+J)γ²/2
therefore gives a valid upper bound for their sum. Averaging,
bounding −γq(t) by −γF and expanding the squares yields the claim.

Substitute into the joint price. In the integrated proof of
inverse_contact_rotate.md replace C by

    1.967790 + λ(L−.47) − μ(F−.39) + μ K tan g + (K+J)μ²/(4λ).

Use λK in place of λ(B−L) for the varying quadratic. All remaining
comparisons, including monotonicity in the initial value m with
the new C fixed, are unchanged.

Run python3 -B inverse_contact_slope.py to reconstruct. On the
previously validated input tables, exact Python component replay
recomputed transferred and joint prices, the curvature certificate,
the Parseval lower bound and 43 ordinary and 114 integrated leaves
at L=.4527467. At .4527468 a box near (.386915,.988949) remains.
With the unchanged .452758 western and interior bounds and the
same shifted and band estimates this raises the conditional
global comparison to .4527467. No Lean promotion.
