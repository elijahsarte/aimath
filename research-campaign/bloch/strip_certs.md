# Selected lifted strips via a Schwarzian recurrence

This informal argument replaces the first-variation input in mirror.md.
It uses the same normalized equilateral developing map, conformal
reflections, double branching at vertices, Stoilow comparison, AG cap
and radius-transfer assumptions. It does not require a numerical input
for the variation on the compact cylinder. The earlier exploratory
single_strip_results13.json suggested which two lifts to examine.

## Inverse chart

Rescale the flat triangle to circumradius one. Write W=i(X+iY) with
X horizontal in the shear direction, the initial face centered at
zero and its bottom side at Re W=1/2. The three normals are 1,n,n²
with n=exp(2πi/3). Orient the source so the central inverse chart f
has f(0)=0 and f'(0)=α positive. Continue the chart on |W|<1 by
reflection. No vertices lie inside this disk.

Use the projective connection Y₀=(8/3) Schwarzian(f). In the full
flat plane continuation along paths avoiding vertices is possible by
following triangles, with an inverse branch through every open edge.
Different charts on a given flat triangle differ by disk automorphisms:
each results by transporting the initial chart through a word of
reflections and the central dihedral symmetries. Thus Y₀ is single
valued by the Schwarzian chain rule. The development must have these
global reflection properties for the argument here.

At a vertex the inverse has a regular conformal coordinate in the
square root of flat displacement. Its Schwarzian has double pole
coefficient 3/8 and at most a simple residual pole. Reflection and
the triangular lattice symmetries make Y₀ periodic and equivariant
as a quadratic differential. Indeed the central dihedral symmetries
and triangle reflections generate all symmetries of the triangular
tiling by first matching a face and then its labels. Rotation through
60 degrees about a vertex therefore leaves only powers congruent to
−2 modulo 6 in the Laurent expansion. In particular Y₀ has principal
part 1/(W−vertex)² and zero coefficients through degree three.
Hence Y₀''−6Y₀² is entire, periodic and zero at a vertex. It vanishes.

At the center Y₀(0)=0 by threefold symmetry. It is real on the real
axis. Write Y₀'(0)=−B. The pole at −1 has positive blowup from
the right. On the negative real ray Y₀(−x) solves y''=6y²,
y(0)=0. The possibility B=0 forces the zero solution. To see B>0
one must also exclude B<0, since negative initial data can turn.
Under B<0, on the positive real ray the solution would increase
to infinity at a strictly shorter distance than the pole at −1:
starting with negative slope on the opposite ray it must first
return to zero with positive slope of the same magnitude by the
first integral. This contradicts regularity inside the unit disk.

Consequently y'²=4y³+B² on the increasing branch and

    1 = ∫₀^∞ dy / √(4y³+B²),
    B = (∫₀^∞ dt / √(1+t³))³ / 4.

Split the latter integral at one and substitute t=x⁻² on its tail.
It is 1/√2 times the integral from zero to one of
(1−(1−x³)/2)^(−1/2)+2(1−(1−x⁶)/2)^(−1/2).
After removing the prefactor the error after L binomial terms is
at most 6/2^L. strip_certs.py uses L=100 and exact rational integration.

## Recover f and enclose its normalization

Solve U''=−(3/16)Y₀ U, using initial data (0,1) and (1,0) for
X₀,D respectively. Then f=P/D, P=αX₀ by the Schwarzian formula,
the value and first derivative at zero and f''(0)=0. The Wronskian
P'D−PD' equals α. The code determines α from the midpoint
f(1/2)=C−√(k−1) where k=C²=(5+3√3)/2. This is the near intersection
of the side geodesic with its symmetry radius.

The Taylor series of y=Y₀(−x) has nonnegative coefficients by the
ODE. Integrating from y(x) to infinity gives 1−x≤1/√y(x), hence
|Y₀|≤25 on radius .8. Iterating the twice-integrated equation along
radii bounds |X₀| and |D| by cosh(√(75/16)·.8)<4 there (dominate
both initial affine terms separately by one). Thus at 1/2 their
degree ≥N tails have size at most 4(5/8)^N/(1−5/8). The exact test
at N=102 gives .47186165345<α<.47186165346. The final cap comparison
still uses the tighter inherited AG upper enclosure.

## Tile line integrals

Choose a horizontal strip by its base face. A word appending label i
crosses the next edge with normal n^i in the original chart. Adjacent
horizontal strip faces form a doubly infinite chain across the two
nonhorizontal sides. In the development each strip maps one-to-one
onto a horizontal band of height 3/2 by adjoining successive triangles.
In particular continuing in either horizontal direction never revisits
a tile since its flat centroid moves strictly that way.

For a tile let z be the preimage of source zero under the composition
of source reflections, s the rotation index, and o the parity. Initially
(z,s,o)=(0,0,0). The flat chart is a translation plus
(−1)^o n^s W for even o, or (−1)^o n^s conjugate(W) for odd o.
Upon crossing label i update

    z ← (C n^i conjugate(z)−1)/(conjugate(z)−C n^(−i)),
    s ← s+2i(−1)^o modulo 3,     o ← 1−o.

These are exactly inversion in the corresponding source geodesic
and flat edge reflection. The right and left labels are respectively
1−s(−1)^o and −1−s(−1)^o modulo three by the signs of the imaginary
parts of the flat normals.

On the strip let Z be the inverse into the source using X+iY as
argument. The first variation of its horizontal shear indicator is
Im ∫ (Z'/Z)² dX dY /(2π), by change of variables in RESEARCH13.md.
Each horizontal integral is independent of the interior height,
as justified below. On the midline each tile segment starts and
ends at local edge midpoints a=n^i/2, b=n^j/2, with i the left
label. Its length is √3/2. In local W coordinates the logarithmic
derivative for a holomorphic source isometry applied to f is

    A = α(1−|z|²)/((P−zD)(D−conjugate(z)P)).

The antiholomorphic case conjugates the horizontal derivative, so
the imaginary part changes sign. Including the height, the contribution
before dividing by 2π is

    (−1)^o √3 Im ((b−a) ∫_a^b A² dW).

This follows by taking one factor dW/dX=(b−a)/(√3/2) outside the
integral after changing variables. The code computes A² by formal
polynomial arithmetic through degree N−1. To double the order of
an inverse g of a series D₁, subtract g times the high-order part
of D₁g from g, keeping only the desired coefficients. The error
squares in the formal-series sense. This avoids long chains of
interval dependencies.

For |W|≤R=.69, f(W)/W is a disk map of W³ by Schwarz and symmetry.
Thus |f|≤R(α+R³)/(1+αR³)<.5, and |f'|≤1/(1−R²)<1.91.
Every tested |z| exceeds .65. In the logarithmic derivative formula
before clearing D the denominator factors have magnitudes at least
.15 and .5. Hence |A|²≤660(1−|z|²)². The Cauchy truncation on the
segment costs at most 660(50/69)^N/(1−50/69) per retained tile
after normalization, since height times length divided by 2π is
below one. The signed line contribution is enclosed without any
floating-point integration.

## Both infinite ends

Relative to the next crossing label i set w=n^(−i) z, conjugating
also for leftward travel. The label decreases by one on rightward
steps and increases by one on leftward steps, directly from the
update for s. Thus the common update is

    w ↦ n (C conjugate(w)−1)/(conjugate(w)−C).

After 14 steps the code puts w in the disk of radius .05 around
−.73+.39i√3. This disk is invariant. Its center moves less than
.025 and the derivative modulus is at most
(k−1)/(C+.68)²<1/2. The same factor bounds the ratio of new to
old 1−|w|² by the disk inversion identity. In particular all
omitted |z| exceed .65. The bound on |A|² above gives a tail per
end below 200(1−|w|²)² after including height, length, 1/(2π) and
the geometric sum at ratio 1/4.

This contraction also justifies the horizontal contour argument.
On any closed interior range of heights the flat points of each
tile stay a fixed distance from all three vertices. The central
chart and derivative are bounded there and |f| stays bounded
strictly below one. Since |z| tends to one on the ends, the
logarithmic derivative is O(1−|z|²) uniformly there. Hence vertical
side integrals between two interior heights tend to zero, and
Cauchy's theorem gives the asserted independence. Absolute area
integrability on the whole strip follows in source coordinates
from being away from zero (the local chart is univalent and the
strip misses the central triangle). This permits Fubini.

## Certificate and combined bound

The two chosen words are (1,2) and (2,0,2). Their flat centroid real
coordinates in the W frame are −3/2 and 1 by the reflection update.
The strips respectively have real intervals (−2,−1/2) and (1/2,2),
so both miss the central triangle and are distinct. The script gives
negative variations with magnitudes above .00031807 and .00013914.
Their mirrors under X↦−X have the opposite variations and so are
distinct from the originals even at equal height.

Take sign +1 on the selected two strips, −1 on their mirrors and
zero elsewhere. The piecewise differential s dY has a continuous
locally Lipschitz primitive: it is constant-gradient in each face,
has equal tangential traces across every edge, and local potentials
around any vertex can all be assigned value zero there. The disk is
simply connected, so these patch to a primitive normalized to zero
on the central triangle. It vanishes on the adjacent triangles too,
since the two transverse neighbors are on the central strip and
the horizontal neighbor is fixed by the mirror, hence cannot lie
in a selected strip. Thus all earlier activation caps and the
corrected orbit loss apply. The sum over three rotations has first
variation below −6(.00031807+.00013914).

For t=.000644 the exact geometry tests give shape 1.125002, two-
and three-active charges 1.5009 and 3.00001. Start with adaptive.py's
1.05306196 and subtract orbit.py's .05128970. Increase the coefficient
by at most the sum of both increases in charges, since both tier
masses are bounded by log 2<1 from the second crossing radius and
the tier majorants can be clipped there. This gives a conditional
upper **.471861236100**. The assumptions on the analytic deformation,
radius cap, reflected geometry and Green comparison are essential.

Run python3 -B research-campaign/bloch/strip_certs.py after adaptive.py
and orbit.py. For complex balls the center is (x+i√3 y)/10^65 and e
is the radius in the same units. Each two-coordinate flooring adds
at most two units. Multiplication uses the sum of the two absolute
upper bounds times the opposite radii. Reciprocals use the inverse
distance estimate from orbit.md. The method verifies arithmetic
only. The analytic proof remains informal.
