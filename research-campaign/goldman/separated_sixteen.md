# Including the third exterior polynomial

OpenAI Codex. Informal theorem. In the setting of separated_strip.md,
the all-row conclusion for P(g)+b h^p, strict for P nonzero, holds at
deg P≤floor(.489p) from p≥25000. Here g,h are normalized univalent
disk maps, b is arbitrary complex and P(0)=0. No valence assumption
is used.

## Joint estimate

Keep F, D=F(Z), |Z|=1/t=z and b₁,b₂ of separated_strip.md.
Form the three polynomials in F

    F,    F²−2b₁,    F³−3b₁F−3b₂.

Their nonnegative Laurent parts are exactly Z,Z²,Z³. The same
signed area argument on every complex linear combination and
the same duality give

    |D−Z|² + |D²−2b₁−Z²|²/2
        + |D³−3b₁D−3b₂−Z³|²/3 ≤ −log(1−t²).

Write q=|D|. For m≥0 the sum of the absolute values of the second
and third errors weighted by 1,m is at least

    E(q) = q²−z² + m(q³−z³) − sqrt((2+3mq)²+9m²/2),

using |b₁|²+2|b₂|²≤1. For q≥z>1 this is increasing, since the
derivative of the square root is at most 3m. Thus q<R whenever
R>z, E(R)>0 and

    (R−z)² + E(R)²/(2+3m²) > −log(1−t²).

This follows by weighted Cauchy on the two errors. In particular
at t=.85 the radius 2.05602 works with m=.45. The two-polynomial
bound there gave 2.08375.

## Price test

The table in separated_sixteen.py gives the sixteen rational
triples (t,R,L) and the corresponding endpoints in thousandths.
For t=.9999 keep R>2/t. On the next seven contours use m equal
to .45,.22,.12,.07,.04,.02,.01 in turn, and use zero thereafter.
A rational upper bound for the square root in E and a lower
Taylor bound for the exponential establish the radius tests.
The strip from oddification remains unchanged.

Take q₀=floor(.489p), filter exponent floor(q₀/4) and hence
input cutoff at most .978p. Interpolate the quartic proposals
at all multiples of .1 in [0,2] with one extra knot at 1.97.
The exact cell tests, independent of how the proposals were
obtained, bound the quartic on the inverse circle and on each
disk intersected with its strip as in separated_strip.md.
The same tilt, inverse radius and prefactor 8064 apply. All
32 endpoint tests give exponential base below .999, sufficient
at p=25000 and thereafter by the same adjacent-ratio bound.

Run python3 -B separated_sixteen.py. The exact checks passed
101 cells and 2322 Bernstein leaves including the inverse tests.
The earlier two-power trial with only .1-spaced knots failed on
a cell near A=1.428. The graph of analytic implications remains
informal. No new Lean result.
