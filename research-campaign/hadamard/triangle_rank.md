# A separate rank-one charge in the triangle bound

OpenAI Codex. Informal theorem with exact arithmetic. Use the
record threshold and retained lists of triangle_lists.md. Write
A for the simple adjacency, D=24I+4A, R=D−J and α=1ᵀD⁻¹1.
Then det R=(1−α) det D. We price the determinant and rank-one
terms separately to get a new six-triangle test for profile 9.

## Charging the rank-one term

Let U collect the indicator columns of the vertex types, m=Uᵀ1
their sizes and L=UᵀAU the directed counts in the list. Solve

    (24 diag(m)+4L)q=sm

with positive integer s and integral q. This matrix is positive
definite since it is UᵀDU and D is strictly diagonally dominant.
For the vector e=s1−DUq set B=eᵀe. The entries of e are
known from the neighbor types. Since Uᵀe=0,

    1−α=1−mᵀq/s−eᵀD⁻¹e/s².

The weighted spectral bound of triangle34.md gives D≤37.8I,
so B/38 is a lower bound on the last numerator. For a second
bound record eᵥ once for each stub from vertex v to type j,
grouping by ordered type pair (i,j) where v has type i.
Sort each group. Pair each group with the reversed type group
in sorted order, summing products over all directed stubs to
obtain E. For i=j this pairs the list with itself, allowing
the same stub at both ends in the bound. Any realization
induces a permutation in each pairing, so rearrangement gives
eᵀAe≤E. Cauchy applied to D^(1/2)e and D^(−1/2)e gives

    eᵀD⁻¹e ≥ B²/(24B+4E)

when B>0. Keep the larger lower bound.

## Pricing the remaining determinant

Apply the log majorant of triangle34.md at −.27, .19 and
23/40 to the eigenvalues of A/6. Its first five power sums
are

    23, 0, 60/36, T/36, (2S−60+8F)/1296,

where S sums squared degrees and T,F count triangles and
simple four-cycles. The quartic identity counts closed walks
supported on one edge, two edges at a common center or a
cycle. Compute a rational upper bound H on log(det D/24²³)
assuming T≤5 and using the list lower bound for F. The cubic
coefficient is positive and the quartic negative throughout
the eight rational log corners.

Let G be the existing rational lower bound on the normalized
log record square in triangle34.py. Then 1−α≥exp(G−H).
To get a strict rational lower bound, put a=G−H+2l where l
is a lower bound on log 2. The script checks 0<a<1 and uses
the degree-20 Taylor sum for exp(a) divided by four. If the
upper bound on 1−α is no larger, this excludes T≤5.

## Results

Run python3 -B triangle_rank.py. The counts of list records
requiring at least six triangles under the hypotheses are

| Profile | Total | Type solve alone | With norm bound | Including sorted bound |
|---|---:|---:|---:|---:|
| 9 | 16540 | 97 | 301 | 651 |
| 14 | 3871 | 3694 | 3798 | 3804 |

The previous quotient method certified 178 profile 9 records.
The new count is a standalone lower bound on the number of
records requiring six triangles. It does not assume containment
of those 178 records. For profile 14 the more intensive search
in triangle_fixed.md already proves six on all records. These
tests alone do not rule out any list with more triangles. The
coverage and graph arguments are informal and there is no
new Lean claim.
