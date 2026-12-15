# Localizing the Green remainder on the first two adjacent layers

This argument is conditional on the R15 continuous piecewise affine
deformation on the reflected triangular tessellation and on the R29
first variation, comparison and radius hypotheses at the stated t.
In addition to the central geometry in triangle.py, assume the lifted
triangles across each side are its hyperbolic reflections. Work in
the common flat coordinate F.

## Changes of signs across edges

Write M(s)=Σ sᵢ Sᵢ using the three shear matrices of R15, with entries
sᵢ in {−1,0,1}. The central value is s=0. Across an edge, the affine
maps agree at two distinct flat points by continuity, so the difference
M(s)−M(z) has determinant zero. For the first step this forces z to
have at most one nonzero entry. From any such z, a second step can
change only one coordinate as well. This follows by checking the 27
possibilities initially and all 7×27 ordered pairs in the second step.
It does not hold for arbitrary sign differences. For example (−2,1,−2)
has determinant zero yet changes all three coordinates. The exact
comparison is det M(s)=(3/4)Σ_{i<j}sᵢsⱼ.

The original positive-semidefinite remainder test in Q(√3) at
t=.000292 allows constants 1, 1.5005 and 3.000001 on matrices with
respectively at most one, two and three nonzero entries.

## Radial lower bounds on first, second and third crossings

Let nᵢ be unit axes separated by 120°, k=C²=(5+3√3)/2. Encode a
geodesic by the vanishing of

    p(1+|z|²) − 2C(Σ hᵢ nᵢ)·z.

A central edge i has p=1 and h the ith basis vector. Pulling this
equation back by the inversion in the ith circle, multiplying by
|z−C nᵢ|² and writing x=(3hᵢ−Σ hⱼ)/2 yields

    p′=(k+1)p−2kx,
    h′=(k−1)h+(2p−2kx)eᵢ.

A radial geodesic outside the exceptional vertex directions cannot cross
the same geodesic twice. Thus its jth crossing is among the images of
central edges by j−1 successive reflections with no consecutive repeated
labels. Composing the equations in reverse label order enumerates these.
For every word of length two or three, p>0 and the squared norm of
the center is k(3Σhᵢ²−(Σhᵢ)²)/(2p²). Comparing that norm to
(1+r²)/(2r) proves all second crossings have radius ≥1/2 and all
third crossings radius ≥.59. Infinite geodesic extensions only weaken
these estimates. The first crossing is handled by triangle.py.

## Integral

The normalized comparison remainder divided by t² is therefore at most

    B + .5005 log 2 + 1.499501 log(100/59) < 2.338913,

where B≤1.200805925 is the first-crossing angular estimate.
With the same shape coefficient 1.125001 and q≤−.002022, this yields
gain >.00000029507 and the conditional upper candidate .471861514218.
Run python3 -B research-campaign/bloch/shells.py for the exact matrix,
reflection, log and scalar checks. The analytic and geometric deductions
are informal. No unconditional upper bound or Lean promotion.

## Directional integration of later crossings

There is no need to replace the second and third crossing radii by
their global minima. For each level j=2,3 form the set of centers of
all supporting geodesics from the reflection words above. These are

    c = C/p · ((3h₀−Σhᵢ)/2, √3 (h₁−h₂)/2).

For a unit direction e the logarithmic radial mass beyond its jth
crossing, if present, is acosh(c·e) for the actual crossing center.
This follows from 1+r²=2r c·e at that crossing. Therefore

    Lⱼ(e) = acosh(max(1, max_c c·e))

bounds its mass even if the maximum comes from an inapplicable
extension of a side. The angular average is invariant under the
dihedral symmetry of the central triangle. Integrate over [0,π/3]
using x=tan(θ/2). With e=((1−x²),2x)/(1+x²) this gives the average
as (6/π)∫ Lⱼ(e(x))/(1+x²) dx on [0,1/√3].

The exact check angular_layers.py rounds the right endpoint up to
.577351, which is safe for the nonnegative majorant. For each of
16,384 equal bins of the expanded interval, bound each component
of the center upward by a rational using exact sign and square tests
in Q(√3). Both coordinates of e are nonnegative here. Bound the
dot-product numerator by separate endpoint maxima for each signed
term. Its upper maximum over all centers is positive. Use the left
endpoint denominator twice, once for the projection and once for the
measure factor. The outward acosh test and π lower estimate are those
of triangle.py, and the final sum rounds each term upward.

This proves average caps .586047 and .349330, respectively. Using
the exact tighter values in the script gives the coefficient below
2.017943. All sign-dependent matrix inequalities are checked again
at t=.000322. Under the preceding hypotheses the logarithmic gain
exceeds .00000032521 and the rational comparison with the existing
AG enclosure yields **.4718615**. The candidate remains conditional.
