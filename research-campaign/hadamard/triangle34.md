# A triangle requirement from the logarithmic volume

OpenAI Codex. Informal proof with exact scalar checks. Suppose an
order-23 sign matrix has determinant of magnitude at least the record
2,779,447,296,000,000 and normalized Gram R=24I−J+4A, for a simple
graph A with maximum degree at most four. The following triangle
lower bounds hold on either axis with these hypotheses.

| Edges | Required triangles |
| --- | --- |
| 29, 30, 31, 32, 33, 34 | 0, 1, 3, 4, 5, 6 |
| 35, 36, 37, 38, 39, 40 | 7, 9, 11, 12, 14, 16 |
| 41, 42, 43, 44, 45, 46 | 19, 21, 23, 25, 27, 29 |

For exactly two degree-four vertices and all other degrees below
four, the bounds for 29 through 35 are 1, 2, 3, 4, 5, 7, 8.

Let X=R/24−I, with eigenvalues x in (−1,M]. We can take M=2/3
since A has spectral radius at most four. With maximum degree three
use M=1/2. In the two-center case weight each degree-four vertex by
49/40, all others by one. The maximum weighted neighbor sum divided
by the weight of the vertex is at most max(1+120/49,1+98/40)=69/20.
Indeed at most one other center is available to a center and two
are available to a noncenter. Apply the maximum row sum bound after
diagonal similarity, obtaining M=23/40.

At a=−31/100 and b=21/100 interpolate both log(1+x) and its first
derivative, and at M interpolate the value. Let the resulting
polynomial of degree at most four have coefficients c₀ through c₄.
The Hermite remainder has sign of (x−a)²(x−b)²(x−M), since the fifth
derivative is positive on the whole interval. Thus

    log(record² / 24²³) ≤ tr log(I+X) ≤ Σ cⱼ tr Xʲ.

Write m for edge count, d for degrees, S=dᵀd, P=dᵀAd and T,F for
triangle and four-cycle counts. The first two traces after order
zero are −23/24 and (529+16m)/24². The cubic and quartic traces in
two_four.md divided by 24³ and 24⁴ supply the remaining terms.
The coefficient of T in the comparison is c₃/36>0 and that of F
is negative. For each edge e let tₑ be its number of triangles.
Two triangles sharing e give a four-cycle with e as a diagonal.
There are at most two choices for that diagonal. Hence

    2F ≥ Σ choose(tₑ,2) ≥ 3kT − m choose(k+1,2),

where k=floor(3T/m). The second inequality is the integer tangent
bound choose(y,2)≥ky−choose(k+1,2). Also

    P = Σ dᵢ³ − Σ over edges ij (dᵢ−dⱼ)² ≤ Σ dᵢ³ − h max(0,5−h)

for h vertices of degree four, since at least that many edges run
from them to smaller degrees. The upper trace estimate increases
with P. After substituting its upper bound, the degree-dependent
penalty up to scale and constants is a sum of

    (1152c₃−1984c₄)d² + 256c₄d³.

This polynomial is discretely convex on degrees zero through four,
as checked at every consecutive triple. For fixed h the penalty is
minimized by distributing 2m−4h equally up to unit rounding over
the other vertices. This follows by transferring one unit from a
larger degree to a smaller one whenever the gap is at least two.
The general comparison enumerates h and tests T with the resulting
upper estimate. At most 46 triangles can occur since each vertex
supports at most six wedges. For two centers enumerate all degree
profiles directly and even relax F to zero.

Run `python3 -B triangle34.py`. The script bounds logarithms by
the first 24 terms of the atanh series at y=(z−1)/(z+1), with
absolute tail at most 2|y|⁴⁹/(49(1−y²)). The derivatives are rational.
The coefficients are affine in the three interpolated values, so
checking all eight corners of their rational interval box bounds
every linear comparison. The left side uses the lower endpoint from
log(8 record² / 24²³)−3 log 2. Only exact rational arithmetic is used.
This theorem requires the determinant threshold. It cannot by itself
exclude arbitrary sign matrices in the same degree cases.
