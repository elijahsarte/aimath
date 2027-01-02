# Joint curvature from the contact to a second sample

OpenAI Codex. Informal analysis under the assumptions and notation
of inverse_contact_mean.md. Two changes to the sample tests increase
the conditional comparison to .4527485.

## Integrating along another segment

Use

    M(t,u)=∫₀¹ 2v (q″+q)(vt+(1−v)u) dv.

Take u=.232, ν=4 and ξ=.0025. At t=.09,.10,.11 respectively
the new 38-support rows give the inequality of inverse_contact_mean.md
with M(t,u) replacing M(t), now with upper prices 9.4665, 9.3628
and 9.2376. These rows came from numerical optimization.

The exact arithmetic in inverse_contact_tail.py uses the same
complex residual estimate with one changed moment. For j≥0,

    ∫₀¹ 2v (vt+(1−v)u)ʲ dv / j!
      = 2[(j+1)tʲ⁺²−(j+2)utʲ⁺¹+uʲ⁺²] / [(t−u)²(j+2)!].

This follows by substituting the affine argument of the power.
Multiply by (ik)ʲ and sum through degree 109. The error through
k=72 is at most (72u)¹¹⁰/110! < 10⁻⁴⁰. Otherwise use zero
with error at most one. The same 2k² tail majorant for the
approximated target still works from k=360 since λ<230 and μ<20.

Let Z bound q(0)−m from the previous integral test. Using its J,
U and T, each row bounds M(t,u)−F above by

    [P−J−S+(λ−1)(U−S)+(μ−ξ)T+μ(L+Z−.455)]/ν − F.

Interpolate these three bounds linearly to α. On each segment
intersected by the interval for α, take the larger of the two
interpolated endpoint values of that intersection. Add
68(.01)²/8 for the interpolation error, exactly as before.

The actual middle sample angle β at (.35,.975) lies between .11
and .24. Along the whole arc |q′|<1 by q′(α)=0 and |q″|≤3.714.
Thus |∂M/∂u|≤20∫₀¹ 2v(1−v)dv=20/3. Add (20/3)|β−u|, using
the interval bounds for β. The resulting upper bound Y for
M(α,β)−F implies

    q(β)−m ≤ (β−α)² max(0,Y)/2.

Use the global K curvature estimate on both outer arcs.

## Rotating a zero-angle sample

For the samples having β=0 rotate through lα with l=7w/8,
where w is the middle weight. Integral Taylor estimation gives

    q(lα)−m ≤ (1−l)²[Z+V l α³/6].

Indeed after factoring out (1−l)² the integrand v q″(vα)
in the formula for q(0)−m changes its argument by l(1−v)α.
Integrate v(1−v) to get 1/6.

Write r=g′−g and a,c for the outer weights. The outer sum
of weighted squares is a(r+lα)²+c(r−lα)², a convex function.
Use its maximum over the four interval corners. For separate
lower bounds p and q on the absolute outer lengths, take each
interval's distance from zero. With h bounding both lengths,
the deduction of inverse_contact_signed.md becomes

    min(a p²,c q²) max(0,K−H−Vh/3),

where H bounds the average contact curvature. In computing H,
replace the former upper bounds on q(0) and D by L+Z and T.
This is valid because μ>ξ≥0 for both perpendicular prices.

## Evidence

Run python3 -B inverse_contact_tail.py for reconstruction.
Exact Python component replay on the previously validated eastern
input passed all six complex mean prices, the preceding comparison
and the new cover of 40 ordinary, one midpoint, 107 earlier
integrated, four rotated and 94 new arc leaves. At .452749 a box
remains near (.38789,.98965). Retain the prior western, interior,
shifted and Hermite checks for the conditional global comparison.
No Lean promotion.
