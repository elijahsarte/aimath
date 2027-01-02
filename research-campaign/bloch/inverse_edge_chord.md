# A secant bound for the critical shifted arcs

OpenAI Codex. Keep the renewal rows of inverse_edge_hot.md
and the integral comparison in inverse_edge_integral.md.
The coupled support function B(y,b) from inverse_edge_monotone.md
is convex in the ordinate y on the two relevant intervals,
at the corresponding two fixed auxiliary radii. This follows
by computing a strictly positive lower bound for its second
derivative with exact interval arithmetic.

For a≤y≤z the graph of B lies below the chord between a and z.
Therefore

    B(y,b) ≤ B(z,b) − m (z−y)

whenever m≤(B(z,b)−B(a,b))/(z−a). On arcs 6 and 7 take
[a,z]=[.9966,1] and b=.881831, yielding m=3.502. On arcs
14 and 23 take [−.17,0] and b=.834126, yielding m=1.144.
This improves both integrated coefficients since the earlier
derivative lower bounds were 3.48 and .86. The secant slopes
are only used relative to the upper endpoint. They need not
bound the derivative pointwise.

With offset .0178169980292 and split .4518063271 the four arcs
pass the same integrated test with the improved coefficients.
Every endpoint margin exceeds 2.17×10⁻¹⁰. The other 20 arcs pass
the earlier unequal-endpoint check. Run python3 -B inverse_edge_chord.py
for the exact rational replay. This result concerns only the
small-antipodal case and relies on the informal analytic assumptions.
