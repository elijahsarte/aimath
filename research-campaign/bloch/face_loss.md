# Directional loss on six second-layer faces

This informal upper refinement uses mirror.md's hypotheses, including
the reflected developing map. More explicitly assume the central disk
triangle maps conformally onto an equilateral triangle centered at F(0)
and the reflected faces develop by Euclidean reflection across the
corresponding edge. Use the regular tessellation with six distinct
faces at distance two, the shear axes parallel to the flat edges, and
the same angular comparison as adaptive.py. The following saving
applies to its energy coefficient before multiplication by t².

Rotate source and flat frames so the first outward normal is 1 and
F'(0) is positive real. In the regular centered geometry the central
side normals then agree up to sign in the two frames by mirror and
rotation symmetry. For either other normal n with real part −1/2 put
k=(5+3√3)/2 and C=√k. The geodesic reflections have formula

    R_n(w) = (C n conjugate(w) − 1)/(conjugate(w) − C conjugate(n)).

Let g=R_1∘R_n. Its inverse carries zero to

    ζ = C (n−1)/(1−k conjugate(n)),    |ζ|² = 3k/(1+k+k²).

Write A=g'/g. The disk automorphism formula gives
A(w)=1/(w−ζ)+conjugate(ζ)/(1−conjugate(ζ)w). Thus

    |Re(n A(0))| = (k+1)(k−1)²/(2C(1+k+k²)),
    |[w^j]A| ≤ |ζ|^(−j−1).

On this second face at most the shear across the last edge is active.
Indeed all signs vanish on the adjacent face by mirror.md and each
individual primitive is continuous across the last edge. Each other
shear's transverse flat coordinate varies along the edge, forcing its
coefficient to stay zero. The exact quadratic tensor correction for
one unit shear is the projection onto its edge direction. For zero
shear the correction vanishes. The unit isotropic first-tier charge
therefore overestimates the correction by at least the squared normal
component of the radial gradient in the flat frame. The angular
comparison charges at least one on every such face since every ray
to it crosses at least two edges apart from exceptional directions.

Pull the integral back by g. Two flat reflections carry the original
normal n onto the final edge normal up to sign, while g is conformal,
so its scale cancels in the Dirichlet integral. With H=F'/F'(0)
the loss integrand in w coordinates is at least

    [Re(n A conjugate(H))]² / |H|².

Indeed the derivative of log|g| in a unit direction e is Re(e A),
and the direction corresponding to n before flat reflections is
n conjugate(H)/|H|. The Green sign is immaterial after squaring.

Take R=.23 and r=.14. The open R-disk lies in the central face by
1+R²>2CR. In area averages on this disk the squared norm of H is
below 32. In fact the area of the entire flat triangle with inradius
d is 3√3 d² and |F'(0)|≥d by Schwarz on the inverse restricted to
the incircle. Hence the average is at most 3√3/(π R²). Threefold
symmetry gives H=1+O(w³). Orthogonality of monomials in disk area
shows that on the smaller r-disk the mean square of H−1 is at most
f²=31(r/R)^6. The mean square of the degree ≥3 tail of A there is
at most a²=r^6/(4 h^8(1−(r/h)²)), with h=.68<|ζ|, since monomial
degree j contributes r^(2j)/(j+1).

Consequently the absolute mean of Re(n A conjugate(H)), meaning
the absolute value of its signed average, is at least
|Re(n A(0))|−af≥.104 by orthogonality and Cauchy. Another Cauchy
inequality gives a mean loss at least .104²/(1+f²). Each of the
six disjoint images supplies area factor πr² in the pulled-back
integral. With Green normalization 1/(2π), the saving exceeds
.00024. It subtracts from the angular bound because all angular
rounding, pruning and Jensen estimates upper bound the integral of
the isotropic charges prior to this subtraction.

Run python3 -B research-campaign/bloch/face_loss.py after adaptive.py.
The exact scalar calculation gives conditional upper .471861431994.
The geometric and analytic assumptions are essential. Neither the
analytic proof nor the final Bloch inequality is Lean certified here.

### Reflection correction

The geodesic inversion about C n has radius squared k−1. Hence it
is C n + (k−1)/(conjugate(w)−C conjugate(n)). Its constant numerator
term after combining fractions is −1. Earlier notes incorrectly
used −n². In particular the corrected Re(n/ζ) is (k+1)/(2C), as
seen directly from (n−k)/(C(n−1)). The corrected absolute constant
moment is larger than the old lower estimate by the factor k+1.
Thus the unsigned tests of face_loss.py and harmonic.py continue
to give valid weaker estimates, since |ζ| is unchanged. The signed
cubic and translated packing estimates that used the old pole no
longer provide certificates. The new orbit.py uses the corrected
pole coordinates and improves even on those historical endpoints.
