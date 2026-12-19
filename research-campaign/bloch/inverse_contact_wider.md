# A longer middle arc with a polynomial arctangent bound

OpenAI Codex. Continue inverse_contact_integral.md. Its integrated
inequality for q″ uses the variable affine bound at every point
of the arc. It therefore extends beyond the region where the
perpendicular average is below .48, as follows.

Take contact and sample parameters in the larger rectangle
.335≤t≤.425 and .935≤v≤1. The maximum absolute cotangent of
u=3 atan(t)+atan(tv) plus the maximum tangent of g is below
.331 by the diagonal and lower right corner tests respectively.
In particular the perpendicular displacements are below .331
and the middle displacement z is below .662. The upper bound
m+(B−m)δ²/2 therefore increases with m at every perpendicular
displacement δ. The integrated cap with the same W remains
valid, even if at some points the global cap is cheaper.

If s bounds the absolute tangent of the middle displacement,
then z≤atan(s) since z<π/2, and

    atan(s) ≤ s−s³/3+s⁵/5.

Indeed the derivative of the polynomial minus atan(s) is
s⁶/(1+s²) and the difference vanishes at zero. The code
checks s<1 and the outer tangent bound below one, preserving
monotonicity when substituting L for m. The same estimates
apply to all samples actually used.

With the 28 prices of inverse_contact_transfer.md, the east
passes at .452743 with 41 ordinary and 14 integrated leaves.
The .452744 trial leaves a box near (.38648,.98778). Retain
the prior .452758 comparisons on the west and interior, plus
the shifted and band arguments. This raises the conditional
global comparison to .452743.

Run python3 -B inverse_contact_wider.py. Exact component replay
used the validated tables and recomputed the three transferred
prices and curvature bound. The analytic proof is informal.
