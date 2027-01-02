# One-sided endpoint tilt

OpenAI Codex. Informal interpolation lemma for the shifted branch.

Let y be the same shifted radial projection as in inverse_stationary.md.
Assume y″+y≤C on an arc of length at most h<1, with C>L. Suppose
an estimate B at its right endpoint bounds y+γy′ from below, where
γ≥0. For 0≤d≤h with 1−d²/2−γd>0, the sufficient test

    B ≥ L+(C−L)(d²/2+γd)

excludes a global minimum below L anywhere up to distance d from
that endpoint, inside the arc. The left endpoint uses y−γy′.

Indeed measure the angle t≥0 from a minimum m<L to the right
endpoint. Variation of constants and y′=0 at the minimum give

    y+γy′ ≤ m(cos t−γ sin t) + C(1−cos t+γ sin t)

because the integral kernel sin(t−s)+γ cos(t−s) is nonnegative.
For t≤d the difference 1−cos t+γ sin t is at most d²/2+γd<1.
Therefore substituting L for m makes the right side strictly larger.
Reverse the angle to handle the left endpoint. Two reachable distances
whose sum is at least h thus exclude any bad minimum on the arc.

For u on the unit circle, z=α+Su and y=Re((f(z)−c)conj(u)),
the appropriate new sample is

    Re((1−iγ)(f(z)−c)conj(u) + iγS f′(z)).

The same expression with γ negative works at the other end. With
|z|≤Q₀, the primitive and derivative tails contribute at most
(1+|γ|) primitiveTail(Q₀)+|γ|S derivativeTail(Q₀). The center
adjustment for c=i(.151−δ) adds δ(Im u + γ Re u). The derivative
term changes the sign of γ under reflection. This lemma has no
numerical or endpoint consequence until the new inequalities pass.

## Opposite signs and the bounded curvature envelope

For a test to the right of a minimum and a negative tilt −g with
g≥0, suppose also y″+y≥−C. This holds with the same Schwarz–Pick
cap since it bounds the absolute value of the curvature expression.
Writing t for the angle as above gives the kernel
sin(t−s)−g cos(t−s), whose negative part occurs for
0≤t−s<atan(g). The integral of that part in absolute value is at
most √(1+g²)−1. Thus the same substitution m<L gives

    y−g y′ < L + (C−L)(1−cos t−g sin t) + C g².

The function 1−cos t−g sin t is convex on [0,1] by positivity
of cos t+g sin t. At t=0 it is zero. At t=d it is at most
d²/2−g(d−d³/6). Hence for this sign of the tilt it suffices to use

    B ≥ L + (C−L) max(0, d²/2−g(d−d³/6)) + C g².

Optimizing the signs separately allows different dual witnesses
at one endpoint for its two adjacent arcs.

## Coefficient reconstruction

inverse_tilt.py computes the objective coefficients exactly before
rounding down each component in units of 1/D. The derivative series
coefficient at index k contributes

    zᵏ ((1−iγ)z conjugate(u)/(k+1) + iγS).

The residual at every index therefore has at most one rounding
unit per component from this objective. The fixed-point feature
evaluation and Parseval penalty are the ones of inverse_stationary.py.
No factor proportional to γ multiplies a truncated feature error
in the objective, since the tilt precedes that single rounding.
The primitive and derivative tails are charged separately as above.
