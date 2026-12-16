# Independent amplitudes on the selected strips

Use the reflected geometry, variation and global comparison assumptions
of strip_certs.md. This revision uses neither the old directional
bounds nor the sector integration of adaptive.py. It measures the
actual Green mass of a strip and determines which shears may overlap.
The analytic arguments are informal. The arithmetic is exact Python.

## Green mass from the boundary

For a strip let m₀ be ∫ |z|⁻² dArea(z)/(2π) on its source region.
For the finite part consisting of the base and fourteen faces on
each side we compute the boundary formula

    2π m₀(finite) = ∮ log|z| d arg z.

This is Stokes' theorem off zero. Shared edges cancel. The exposed
edges comprise the horizontal side of each face and two end edges.
Parametrize each exposed edge in its own central chart, with the
positive boundary orientation of the chart. For an antiholomorphic
tile, conjugating the coordinates in the target reverses both
the traversal and d arg, so the formula still uses a holomorphic
disk automorphism with the inverse image of zero specified by
strip_certs.md.

Before applying that automorphism rotate the edge to normal 1. Its
central parameter is (m+it)/(1+imt), −T≤t≤T. Here m=C−√(k−1)
is the midpoint, and the two vertices have modulus ρ=(C−√(k−4))/2
and angles ±π/3. Thus

    T² = (ρ²−mρ+m²)/(1−mρ+m²ρ²).

For a local normal n^j, put L=n^(−j) z₀, where z₀ is the preimage
of zero for the tile. Then Z=(L−m)/(1−mL)=x+iy. Along this side
the source point up to a constant rotation is

    (it−Z)/(1−it conjugate(Z)).

Write u=|Z|², d=x²+(t−y)², e=1−2ty+t²u. The derivative of the
argument is −x(1−u)(1−t²)/(de), and log of the modulus is
−atanh((e−d)/(e+d)). Since e−d=(1−u)(1−t²), the resulting integrand
has the sign of x.

The executable edge_mass.py encloses each edge in 1024 parameter
intervals. At scale M=10⁹ all the numerical inputs have integer
enclosures of width at most four. The integer midpoint j is formed
with the lower T and rounding down, so h=ceil(M T_upper/1024)+4
covers each interval including the endpoint uncertainty (T has a
two-unit enclosure, as can also be checked by the script). The
d and e estimates at the midpoint use the upper x,y,u endpoints.
Input errors at this midpoint contribute less than 35M at scale
M², since |x|,|y|,u≤1, |t|<.565 and coordinate errors are at most
4/M. The additional quadratic errors over a cell are bounded by
the linear derivative term times h plus h² in the same units. For e
the derivative itself uses a division rounded down, so allow another
2h in the 35M reserve. For positive x take upper bounds on every
factor and for negative x take lower bounds on the magnitude.

For 0≤v<.9 the code bounds atanh v by twenty terms. If z=floor(Mv)
and q=floor(z²/M) then Mv²−q<3. The recursively rounded powers
have error at most 1+4j at term j. The total rounding error of the
first twenty terms is less than 2000 integer units, and the omitted
tail is at most v^41/(41(1−v²)). All signed sums use an upper
rounding.

To charge the omitted strip ends use the contraction of strip_certs.md.
All omitted tiles have pole modulus ≥.9. On the central chart of
radius <.606 the logarithmic derivative of their disk automorphism
has magnitude at most (1−|z₀|²)/((.9−.606)(1−.606)). The chart
area is at most π(.606)². Thus using 200 times the squared deficit
at the last retained tile per end is ample, by the geometric sum
with ratio 1/4.

## Which strips can coexist?

In the common flat development each selected strip has real coordinate
of magnitude at most four. Indeed the starting centroid has magnitude
of real part at most three, and the vertical extent from a centroid
to a vertex is at most one. If a second rotated strip is also active,
the two projections onto axes at angle 120 degrees have magnitudes
at most four. The two projection bounds imply
flat centroid modulus at most eight because the squared norm is 4/3 times the sum of the squares and product of
the two projections. On each chain, steps from one centroid to the
next add or subtract √3/2 in the horizontal direction, monotonically.
The initial horizontal component has magnitude ≤2√3. Therefore
all chain positions beyond fourteen are excluded from overlaps.

strip_cover.py computes both flat centroid and source image of the
central chart center, for all fourteen chains on each of three axes.
The latter uses the reversed word of source reflections in the
inverse-position recurrence. Rotations in the definition of a shear
copy act on both coordinates. Keep all sites of squared flat modulus
at most 65 allowing the harmless rounding margin in the code. A
genuine overlap of open faces requires the same tile, so in particular
both positions must agree. Round the flat coordinates in basis
(1,i√3) to half-integers and source coordinates to multiples of
10⁻⁷, checking all balls are strictly within the corresponding cells.
The resulting matches give a superset of all possible simultaneous
signs. The enumeration allows every subset of a match and separately
checks that every single shear occurs among the patterns.

## Comparison

Use the same seven pairs as strip_family.md with magnitudes, in
millionths, (1175,856,360,735,567,1304,1170). Each selected strip
has its assigned magnitude and each reflected partner its negative.
The primitives are sums of the corresponding horizontal primitives,
so compatibility is unchanged. For each of the 106 possible patterns
let s be its actual signed amplitudes and M the shear sum. Check the
positive determinant, the triangle squared circumradius ratio at
most 1+2(.000000841153), and

    det(I+M)(I+M)⁻¹(I+M)⁻ᵀ − I + M + Mᵀ ≤ 1.001 Σ sᵢ² I.

These are finite Q(√3) comparisons using the original matrix routines.
As before positive determinant persists on the straight homotopy
since M has trace zero. The energy inequality may be integrated by
summing individual strip masses since the right hand side is additive
even at overlaps. For absolute variation floors lᵢ, amplitudes aᵢ and
mass bounds mᵢ, the logarithmic gain is therefore at least

    6 Σ (lᵢ aᵢ − 1.001 mᵢ aᵢ²) − .000000841153.

Run python3 -B research-campaign/bloch/strip_family.py for the floors
and python3 -B research-campaign/bloch/strip_weights.py for the new
checks. The gain exceeds .000001718414 and the conditional upper is
**.471860842601**. No global Lean certification is claimed.
