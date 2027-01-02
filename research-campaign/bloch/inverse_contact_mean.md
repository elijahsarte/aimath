# A joint price for an arc integral and the two outer curvatures

OpenAI Codex. Informal analysis under the assumptions of
inverse_contact_signed.md. Keep the notation E,A,C,D of
inverse_contact_perp.md at the perpendicular pair, use g for
the gap and α for the angle of the middle contact. Write F for
the earlier floor .4527465. The new price directly controls the
weighted mean curvature needed in the displacement from α to zero.

## Center invariant support

Set ξ=.0025, ν=1.5 and

    M(t)=∫₀¹ 2v (q″+q)(vt) dv.

At each t=.09,.10,.11 we prove a separate inequality

    A+E+ξ(C+D)+ν M(t)−λ(E−S)−μ(q(0)+D−.455) < P.

The bounds P are 4.8674, 4.8622, 4.8508 respectively.
The three rows of inverse_contact_mean.py give λ,μ,ν as integers
scaled by 10⁹ followed by 38 complex supports each in the
form x,y,a,b with the same scale. A numerical search proposed
the rows. All inequalities are checked using rational arithmetic.

Each term cancels the center. Using the derivative coefficients
of inverse_contact_perp.md and removing R times Rᵏ, the target
coefficient is

    (1−k)(cₖ−ξ k sₖ+ν mₖ) − (λ cₖ+μ(1−k sₖ))/(k+1)
    mₖ = ∫₀¹ 2v exp(i k t v) dv,

where cₖ and sₖ are the cosine and sine at kπ/2. The constant
is R(1+ν)+λ(S−R)+μ(.455−R). Use the complex support method
of inverse_contact_cap.md. We bound the residual coefficient
at k=2 separately by |b₂|≤1, with Parseval budget
H=(1−ρ²)⁻²−1 at ρ=.967 for the others.

Through k=72 replace the exponential by its degree 79 Taylor
polynomial and integrate exactly. The absolute error in mₖ
is below 10⁻⁴⁰ by the integral remainder. Above k=72 use zero
with error at most one. The resulting total error is charged
separately using |bₖ|≤√H/ρᵏ for each k, summing a geometric
first moment. For the approximated functional round residual
coordinates outward at scale 10³². From k=360 the approximated
target coefficient in the display is at most 2k² in absolute
value. Bound the square of a sum of 39 terms by 39 times the
sum of squares, as in the earlier support calculations.

## Using the support without choosing the true contact angle

Suppose F≤m<L<S. On a box with g₀≤g≤G, α∈[.09,h] and h≤.11,
the contact equations and |q‴|≤V, |q⁽⁴⁾|≤W give

    A+ξC ≥ 2(S−L)/G² − WG²/4 − V max |2g/3−ξ| = J,
    E ≤ L+KG²/2 = U,
    D ≤ VG²/6−2(S−L)/G = T.

The first follows by expanding E−m as in inverse_contact_perp.md.
For the last let f be the outer average there. Then

    D+2(E−m)/g = ∫₀ᵍ (2u/g−1) f″(u) du.

Integrating by parts gives the kernel u(1−u/g) against f‴.
Its area is g²/6. We have g>0 since m<S.

By the lower curvature bound in inverse_contact_slope.md and
the fourth derivative bound, |M″|≤(131+3.714)/2<68. Linear
interpolation therefore shows that some node has M(t)≥M(α)−δ
with δ=68(.01)²/8. Put Y=M(α)−F. At the minimum q′(α)=0,
so q(0)−m≤α²Y/2 by the integral Taylor formula and q≥F.
In particular Y≥0. Substitute this bound for q(0) in the
support at that node, using λ≥1 and μ>ξ. We obtain

    (ν−μh²/2) Y ≤ P−J−S+(λ−1)(U−S)+(μ−ξ)T
                     + μ(L−.455)+ν(δ−F).

All denominators are positive. Take the largest quotient over
the three nodes. Its positive part times h²/2 bounds q(0)−m.
Use this only for samples with zero middle angle, leaving the
two outer displacements to the global K curvature bound.

## Comparison

Run python3 -B inverse_contact_mean.py for reconstruction.
The exact Python component check on the prior validated input
rechecked all three prices, the derivative bounds used for
interpolation, the transferred and joint prices and the eastern
partition. At L=.4527472 it used 40 ordinary, five midpoint,
39 prior integrated and five new leaves. At .4527473 a box
remains near (.38707,.98874). With the preceding western,
interior, shifted and Hermite comparisons, the global comparison
is conditional. No Lean promotion.
