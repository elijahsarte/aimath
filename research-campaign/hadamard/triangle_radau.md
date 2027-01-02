# Choosing a quartic separately for each local moment sequence

OpenAI Codex. Informal argument with exact Python checks. Keep
the hypotheses on retained lists, graph realizations and the
determinant threshold in triangle_rank.md. First combine the
list endpoint of triangle_endpoint.md with the 13 contact pairs
of triangle_vertex.md. The nine price pairs in triangle_vertex_pair.py
include the previous five. Then adapt the double contacts to
the moments at each proposed triangle count.

## Integer majorant

Let X=A/6, Z=1200 and write M=k/200 for the upper spectral
endpoint. The spectrum is inside (−1,1), by the degree bound.
On that interval the Taylor polynomial T of log(1+x) through
degree 31 is an upper bound by the negative order-32 derivative.
Its fifth derivative is the degree-26 Taylor polynomial for
24/(1+x)⁵. This is positive for negative x by signs of the terms
and for positive x by the negative order-27 remainder.

Choose integers −Z<i<j<6k. In the variable y=Zx divide
T(y/Z) by

    (y−i)²(y−j)²(y−6k).

The remainder is its quartic Hermite interpolant. For y≤6k
in the scaled spectral interval the interpolation error is
nonpositive by the fifth derivative test and the displayed
product. Thus the quartic majorizes log(1+x). The code clears
all denominators at once with lcm(1,...,31) Z³¹, checking
values and derivatives by integer evaluation.

At a vertex with data d,h,t,f as in triangle_vertex.md, the
diagonal moments of ZX through order four are

    1, 0, 200²d, 200³·2t, 200⁴(d²−d+h+2f).

For each proposed f from 0 to 4, weight the moments by 6k−y
and solve for a monic quadratic orthogonal to 1 and y.
Rounded roots propose contacts. We discard invalid proposals
and include five fixed pairs. Neither exact quadrature nor
an assumption f≤4 is needed. Every accepted polynomial
bounds the whole interval. The code rounds its diagonal
intercept and coefficient of f upwards to trillionths.

## Summing the prices

Follow triangle_vertex.md with nonnegative prices λ,μ.
For each t use the least intercept among polynomials with
slope at most −μ, with no slope restriction if d≤1 since
then f=0. Subtract λt and take the maximum over t. Add the
result over vertices and add 15λ−4Fμ for the list lower
bound F on the number of four-cycles under T_triangles≤5.
For fixed μ the bound is convex in λ as a sum of maxima
of affine functions. The search takes a feasible price
from the integer grid 3100 to 3800 in millionths. The
comparison is valid at any chosen price. The rank correction,
wedge bound and lower exponential rounding are unchanged.

Run python3 -B triangle_radau.py to replay both methods. The
counts requiring at least six triangles are conditional on the
realization and record hypotheses.

| Profile | Records | Union of earlier tests | Joint endpoint and vertex | Adaptive |
|---|---:|---:|---:|---:|
| 9 | 16540 | 3810 | 4588 | 4970 |
| 14 | 3871 | 3862 | 3864 | 3866 |

The joint column retains the earlier tests. The adaptive
test alone covered the entire joint column in both runs.
The previous full search on profile 14 still gives a stronger
conclusion there. No Lean promotion.
