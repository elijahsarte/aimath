# A center-independent comparison of three contact angles

OpenAI Codex. Use the assumptions of inverse_contact_gaps.md. Keep
the shifted threshold S=.452085 and the minimizing projection q
with value m. Let x≤y≤z be the three positive gap deficits summing
to π. If m<.452 then xy>.008975. The previous direct Hermite
estimate gave .00558. This is an informal necessary condition for
failure of the angular step.

## Eliminating the center

The operator D⁴+D² annihilates constants, cos and sin. Thus for
u=q−m its value equals p⁽⁴⁾+p″. The same derivation as in
inverse_schur_sample.md bounds this from above. Retain the positive
fourth-derivative row, charges and denominator there, substituting
the real target coefficients

    (k⁴−k²) Xᵏ/(k+1) = k²(k−1) Xᵏ,     X=R/ρ.

The tail estimate still holds since k²(k−1)≤k³ for k≥2. In
particular the fixed coefficient has its actual sign in the
one-sided bound. The resulting cap K is below 50.438.

## The comparison polynomial

Arrange two contacts at 0 and l=x+y, the third at π+x. The
antipodal premise gives u(x)≥2(S−m). Suppose l<L=.48. Set

    P(t)=t(l−t),     H(t)=P(t)²+P(t)³/30.

The correction cancels the terms linear in P without powers of l.
Direct differentiation gives

    H⁽⁴⁾+H″ = 24−2l²/5+l²P/5−P² ≥ 24−2L²/5−L⁴/80 = A.

Indeed the quadratic term is concave in P, with the minimum over
[0,l²/4] at the right endpoint. Put v=u−u(x) H/H(x). It has
double zeros at both ends and vanishes at x. Its derivative has
four distinct zeros, two of them endpoints. Divide that derivative
by cos t, differentiate, multiply by cos² t and differentiate
again. The result is cos t times (v‴+v′) and has at least two
zeros by Rolle's theorem, since cos t stays positive. One more
application gives v⁽⁴⁾+v″=0 at an interior point. Hence

    2(S−m) A ≤ K (xy)² (1+xy/30).

## Removing the length restriction

By inverse_contact.md applied to the gap π−x, we have
S−m≤1.769 x²/8+.253 x³/24. At m<.452 this implies x>.0195.
For l≥L and x<L/2 use xy≥x(L−x)>.0195(L−.0195)>.008975.
For x≥L/2 the conclusion follows from y≥x. For smaller l the
polynomial comparison proves the claimed bound directly.

Exact python3 -B inverse_contact_operator.py checks the support
calculation and rational inequalities. Repeating the test for
m<.45201 gives xy>.00843. At m<.45205 it gives xy>.005759.
These apply only at balancing contacts and do not replace
uniform prices or certify higher joint endpoints.
