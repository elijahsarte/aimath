# Integrating the nonconstant disk support

OpenAI Codex. In the small-antipodal branch set target and
threshold to L=.4516837196 with offset .017827712459. Retain
the 24 arcs from inverse_edge_offset.md. On the four critical
arcs use the derivative lower bounds of inverse_edge_monotone.md
inside the differential inequality for the shifted projection.

## Distance bounds

Let g be the adjusted projection as a function of angle. The
affine center term contributes zero to g″+g. Measure distance r
from the higher ordinate endpoint of the arc of length A. Use the
bounds a<A<w<1 from the alternating arctangent series, truncating
after powers 7 and 5 respectively. On arcs 6 and 7 the ordinate
is cos r. On arcs 14 and 23 it is −sin r. Hence

    g″+g ≤ c−B rᵏ,

where c is the endpoint cap and

* k=2 and B=3.48(1−w²/12)/2 on arcs 6 and 7,
* k=1 and B=.86(1−w²/6) on arcs 14 and 23.

Indeed the ordinate loss from the peak is at least (1−w²/12)r²/2
or (1−w²/6)r, respectively. Multiply by the proved lower bound
on the derivative of the support function in the ordinate.

Suppose g drops below L. The two endpoint lower bounds exceed L,
so the minimum is internal with zero derivative. Let d denote its
distance to either endpoint. Parameterize from this endpoint by
s. Variation of constants from the minimum gives

    g(0)−L ≤ (c−L)(1−cos d) − B ∫₀ᵈ sin(s) r(s)ᵏ ds.

Here cos d>0 and r(s)=s at the higher endpoint or A−s at the
lower one. For d≤a use the increasing upper comparison

    F(d)=(c−L)(d²/2−d⁴/24+d⁶/720)
         − B(1−w²/6) ∫₀ᵈ s R(s)ᵏ ds,

where R(s)=s or a−s respectively. The trigonometric bounds
follow by alternating series. For d>0 the derivative divided
by d is bounded below by (c−L)(1−w²/6)−B(1−w²/6)wᵏ>0.

For each endpoint the exact check gives a rational D<a with
F(D) strictly below its certified margin. Thus d>D. The two D
sum to more than w, impossible. This replaces the constant-cap
test, which fails on all four arcs at these settings.

Run python3 -B inverse_edge_integral.py. The other 20 arcs use
the earlier unequal-endpoint test. This is an informal analytic
argument with exact finite verification for one branch only.
