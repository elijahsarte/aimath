# Exact coefficient for the cubic penalty

OpenAI Codex. Keep the hypotheses and notation of
triangle_residual.md. Replace the Jensen estimate, when
beneficial, by the following polynomial calculation. Use
the scaled coordinate y=Zx, integers i,j,m and the common
denominator D of triangle_radau.py. By synthetic division
compute the integer polynomial

    W(y) = D [T(y/Z)−P(y/Z)] / [(y−i)²(y−j)²(y−m)].

Each of the five remainder tests must vanish. To certify
W(y) ≥ C(m−y) on [−m,m], substitute y=m(z−1)/(z+1).
Compute the coefficients wₗ of

    (z+1)²⁶ W(m(z−1)/(z+1))

using the products (z−1)ʲ(z+1)²⁶⁻ʲ. Require w₂₆≥0.
Use the minimum of floor(wₗ/(2m binom(25,l))) for l=0
through 25 as C. The desired inequality now follows by
coefficient comparison against 2mC(z+1)²⁵ for z≥0 and
continuity at y=m.

Consequently the quartic upper bound exceeds the logarithm
by at least C/D times [(y−i)(y−j)(y−m)]². Take the better
of this and the Jensen coefficient before multiplying by
the squared norm of the scaled residual. The two bounds use
the same contacts, without changes to the walk enumeration.
The code takes the maximum after both lower bounds have been
rounded down.

Run python3 -B triangle_cubic.py. The exact calculation uses
1560 different quotient tables. On profile 9 the conditional
six-triangle count rises from 7193 to 7978 out of 16540.
Profile 14 retains all 3871 records. The graph and spectral
arguments are informal. The finite checks use integers and
rationals and are separate from Lean.
