# Bounding the rational angular projection

This is a conditional refinement of the ten-crossing calculation in
mirror.md. It uses the same analytic, reflection and first-variation
assumptions and reuses the exact outward enclosures in ordered.support.

For a bin of the angular half-tangent chart write
$w=(1-s)a+sb$, $0\le s\le1$, $0\le a<b<M$. A side center $(x,y)$
has projection
$$
P(w)=\frac{x(M^2-w^2)+2yMw}{M^2+w^2}.
$$
Write numerator and denominator as degree-two Bernstein polynomials.
Their coefficient pairs for $(i,j)=(a,a),(a,b),(b,b)$ are
$$
(x(M^2-ij)+yM(i+j),\ M^2+ij).
$$
Hence $P$ is a convex combination of their three ratios, with
nonnegative Bernstein weights multiplied by the positive denominator
coefficients and normalized. Both numerator multipliers are nonnegative.
The upper center corner thus controls all three upper ratios, and the
lower corner controls all lower ratios. Take integer ceilings and floors
at scale $10^7$. These enclose the projection itself, so comparisons
between sides and caps by the previous crossing remain valid throughout
each bin, including ties.

The bin weight improves independently. The angle increment divided by
two is $\arctan((b-a)M/(M^2+ab))$, bounded above by its argument.
Relative to the half-tangent bin width $(b-a)/M$ this costs at most
$M^2/(M^2+ab)$. The factor six and the lower enclosure of pi are the
same as in ordered.py. The recursion extends through twelve crossings
before activating all outstanding shear axes. No infinite tail is dropped.

Run `python3 -B research-campaign/bloch/bezier.py`. With 8,192 bins the
total cost is below 1.053274. At t=.000464 the 27 face cases and the
one- and two-axis tests give gain above .000000469234 and a conditional
upper candidate below **.471861432040**. The comparison uses exact
rationals, including the transcendental upper tests inherited from
angular_layers.py. This is Python evidence for the finite calculation.
No Lean promotion or unconditional upper endpoint follows.
