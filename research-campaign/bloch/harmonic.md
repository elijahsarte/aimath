# Recovering two orthogonal modes of the missing normal component

Keep the definitions and reflected-development assumptions of
face_loss.md. This replaces the earlier six-disk estimate. The
savings cannot be added since the disks overlap.

## Larger disk norm

The central triangle lies in |w|<s=.61. Indeed one of the three
normal directions has projection at least |w|/2, and
1+s²<Cs. The quantity x+1/x decreases on (0,1), excluding every
radius at least s from the triangle. Schwarz on the inverse map on
the flat incircle now gives |F'(0)|≥d/s.

The disk of radius R=.5 is contained up to null edges in the central
and three adjacent triangles. A second crossing has a supporting
geodesic with squared center distance
k(A²+B²−AB)/(1+2k)², where A=2+k and B=k−1, from the reflection
formula of shells.md. This is below 25/16, so its entire geodesic
lies outside the R-disk. Counting area separately on four faces
gives mean square of H on the R-disk at most
12√3 s²/(π R²)<10. Thus on r=.233, still inside the central
triangle, the normalized area mean of |H−1|² is at most
f²=9(r/R)^6 by orthogonality.

## First harmonics

Let E denote area average on the r-disk. Write P=Re(n A conjugate(H))
using the logarithmic derivative A of face_loss.md and set
b=n A₁/|A₁| for its first coefficient A₁. The real test
T=(b w+conjugate(b w))/r has E T²=1. The functions |H| and
T|H| are orthogonal since |H|² has threefold symmetry. Their
squared norms are bounded by 1+f² and 1+2f² respectively. Indeed
threefold averaging of T² gives 2|w|²/r², and integration against
H−1 vanishes in this radial weight.

For any j the degree ≥j tail of A has mean square at most

    B_j² = (r/h)^(2j)/(h² (j+1)(1−(r/h)²)),    h=.69<|ζ|.

As before |E P|≥|Re(n A₀)|−f B₃. Furthermore

    E(TP) ≥ |A₁|r/2 − f(B₂+B₄).

In fact the H=1 term is |A₁|r/2 from E|w|²=r²/2. In the remaining
term with factor w/r the only powers in A that pair with H−1 have
degree at least two. With factor conjugate(w)/r they have degree at
least four. Each factor has modulus ≤1 so Cauchy gives the two
stated errors. Here |A₁|=1/|ζ|²−|ζ|².

Bessel's inequality applied to P/|H| with these two orthogonal tests
bounds the mean loss below by the sum of the squared lower moment
bounds divided by the corresponding upper squared norms. Multiplying
by 3r² as in face_loss.md gives saving >.005019. This is a loss
from the coefficient multiplying t². The same angular and matrix
certificates of adaptive.py then give conditional upper .471861431508.
The scalar comparisons in harmonic.py are exact. The proof above
remains informal.
