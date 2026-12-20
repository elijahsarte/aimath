# Joint curvature and slope at two outer rays

OpenAI Codex. Informal improvement under the analytic assumptions
of inverse_contact_cancel.md. Use the outer contacts at
π/2+g and −π/2−g and middle contact at α. Subscripts +,−
mean evaluation at π/2 and −π/2 respectively. Write

    E=(q₊+q₋)/2,    D=(q′₊−q′₋)/2,    G=q(0)+D,
    A=(q″₊+q″₋)/2,    C=(q‴₊−q‴₋)/2.

We retain S=.45275855, K from inverse_contact_cancel.md and
the bound V=19 on |q‴|. The same Cauchy argument at ρ=.9
gives W=131 as an upper bound on |q⁽⁴⁾|. Use k⁴/(k+1) in
the finite sum and k³ for the tail starting at k=360.

## Two support prices

Use two inequalities

    A+E+ξ(C+D)−λ(E−S)−μ(G−.455) < P

with the following exact data.

| ξ | λ | μ | P |
|---:|---:|---:|---:|
| 0 | .749110503 | 1.206560838 | 2.041 |
| .003 | .809997082 | 1.283487808 | 2.047 |

The center cancels since A+E and C+D are formed from
q″+q and its derivative. E and G already have this property.
Write cₖ=cos(kπ/2) and sₖ=sin(kπ/2). The nonconstant target
coefficient after removing R and Rᵏ is

    (1−k)(cₖ−ξ k sₖ) − λ cₖ/(k+1) − μ(1−k sₖ)/(k+1).

Thus the conjugate pricing method of inverse_contact_cancel.md
works at ρ=.967, with the same separate estimate for k=2.
Use the absolute bound 2k² on this coefficient from k=360
onwards, summing its squared tail by geometric comparison.
Exact rational upper estimates are 2.040957995462 and
2.046812531209. Numerical minimization only proposed the
integer support data.

## Pricing the actual gap by interpolation

Set ξ₀=2g/3 and Q=A+ξ₀ C.
For f(u)=(q(π/2+u)+q(−π/2−u))/2 we have
f(g)=m, f′(g)=0, f″(0)=A and f‴(0)=C. Consequently

    E−m = ∫₀ᵍ u f″(u) du ≤ g² Q/2 + Wg⁴/8,
    D = −∫₀ᵍ f″(u) du ≤ −g Q + Vg²/6 + Wg³/6.

Both follow by expanding f″ through its linear term and
bounding the absolute remainder by Wu²/2. The derivative
term in Q captures the main asymmetry between the two arcs.

Assume m<L and let h≥g, a≥|α| be the tangent and arctangent
bounds from the preceding comparisons. Use this test when
2h/3≤.003. At each ξ in the table, E≥S and λ<1 give

    A+ξ C + (μ−ξ)g Q ≤ M,
    M=P−S+μ(L+Ka²/2−.455)+(μ−ξ)(Vh²/6+Wh³/6).

Here q(0)≤L+Ka²/2 by the middle contact. Take the convex
combination for which the ξ coordinates average to ξ₀.
The resulting bound on Q is at most the larger of the two
ratios M/(1+(μ−ξ)g), since the denominators are positive.
For both rows check M>0 and

    Mh²/(2(1+(μ−ξ)h)) + Wh⁴/8 ≤ S−L.

The left side increases with h since μ>ξ. Hence E−m≤S−L,
contradicting E≥S. This extra test eliminates a box only for
minimizing contacts.

## Exact comparison

Run python3 -B inverse_contact_perp.py for reconstruction.
Using the prior validated table, the exact Python component
test rechecked the transferred and joint prices, the new
fourth derivative bound, both support prices and the eastern
partition. At L=.452747 it passed 43 ordinary, five midpoint
and 43 integrated leaves. At .4527471 a box remains near
(.387116,.988759). With the earlier .452758 western and
interior results and the shifted and Hermite comparisons,
the conditional global level reaches .452747. No Lean
promotion.
