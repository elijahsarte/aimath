# Further compression at 28 edges

OpenAI Codex. Informal deductions with exact Python checks, under the
two-center hypotheses of degree_label28.md. Use A,B for the row
and column graphs, d,b for their degrees, u,v for the labels. Write
U for the common sum of labels. Continue using N,x there, but take
f = RPx − Nr and δ = N(23N − xᵀPᵀr), so fᵀR⁻¹f = δ.

## Opposite profiles

Run `python3 -B label_pair28.py --regenerate` to reproduce and
compare the entire JSON input and run the first dual sweep.
Use the dual profiles of joint_four.md and its two sign-moment tests.
As in shape_five.py test partition capacities for two-valued dual
labels supported on zero and a single nonzero sign. Exclude already
resolved cases of maximum dual degree ≤3 and maximum degree four with
just one center. This gives 2,541 pairs across 304 matrices.

The independent check in `python3 -B projected_pair28.py` uses

    ‖ZᵀPx − N1‖² = δ.

Enumerate z=PᵀZ[:,j] by block sizes and parity. For a column of degree
b and label v, its sums against the constant, label and degree vectors
on the blocks must equal

    4v−1,   b+v,   23v−U+4h−b,

where h is the sum of labels of its neighbors by joint_four.md. Enumerate
the possible h by subset sums over other vertices of positive degree.
Charge each column at least its minimum (xᵀz−N)² and check the budget δ.
This leaves 2,529 pairs, still spread over 304 matrices.

## Walks

Run `python3 -B walk_label28.py`. Keep the actual neighbor lists
from degree_label28.md, including multiplicities. Test the inverse
diagonal bounds on each joint choice. As f has sum zero on every
type, it is orthogonal to both constants and degrees. Consequently
for the Schur complement S of R at the constant direction we have

    fᵀSf = 24‖f‖² + 4fᵀAf,     fᵀS⁻¹f = δ.

As in degree_three.md the spectral interval is now [8,40]. Thus by
Cauchy and by the chord of the reciprocal on this interval,

    ‖f‖⁴ ≤ δ(24‖f‖²+4fᵀAf),     320δ ≤ 24‖f‖²−4fᵀAf.

Bound fᵀAf by sorting the lists of f at the two ends of each type
pair's stubs in like and opposite order. Count both orientations,
allowing arbitrary matching even for an internal type pair. Require
also the necessary graphical inequalities from walk_four.py within
each pair. A surviving list need not have a graph with the desired Gram.

| Profile | Matrices in | Joint lists | Diagonal | Chord and Cauchy | Graphical test | Matrices left |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 7 | 1224 | 13 | 0 | 0 | 0 |
| 11 | 35 | 41377 | 217 | 0 | 0 | 0 |
| 12 | 6 | 1934 | 9 | 0 | 0 | 0 |
| 13 | 220 | 531576 | 9794 | 5118 | 3967 | 146 |
| 15 | 38 | 18340 | 1176 | 467 | 353 | 33 |

## Project edge squares

For a type pair with h edges, let a be the vector of total incident
stub counts at its vertices. For distinct types, write c for this same
vector with the second type negated. Both a and c are known from the
neighbor lists alone. With D the diagonal matrix of degrees, define

    T = 24I − 4D − J + 4 Σ aaᵀ/h,
    W = 24I + 4D − J − 4 Σ ccᵀ/h.

Skip absent pairs in both sums and internal pairs in the second sum.
For any real vector y, sum (yᵢ+yⱼ)² over edges and apply Cauchy within
each pair. For the opposite inequality use (yᵢ−yⱼ)² instead. This gives
T ≤ R ≤ W. Pooling all edges together gives the earlier M ≤ T, so
both bounds are positive definite on any realization. It follows that

    fᵀW⁻¹f ≤ δ ≤ fᵀT⁻¹f.

Each matrix and f are invariant under permutations preserving type
and neighbor list. Therefore the unique solutions to Ty=f and Wy=f
are constant on these refined classes. Solve the compressed systems
on indicators by exact Bareiss elimination after clearing denominators.

This alone retains 230 lists in profile 13 and four in profile 15
over 31 and two matrices respectively. In particular the internal
pairs containing many vertices of degree three are not yet resolved.

### Quantifying the slack

Set y=T⁻¹f and z=W⁻¹f. Sharpen to

    δ ≤ fᵀy − yᵀ(R−T)y/5,    δ ≥ fᵀz + zᵀ(W−R)z.

For the first inequality use R≤5M≤5T as in one_four.md. The scalar
bound 1/t ≤ 1 − (t−1)/5 holds on [1,5]. Apply it to T⁻¹ᐟ²RT⁻¹ᐟ².
For the second use the variational formula for δ at z. Each correction
is four times a sum of within-pair variances (sums of squared deviations
without dividing by the number of edges). The mean within each pair
is fixed. To minimize the square sum match the two stub lists in
opposite order for y and the same order for z. For an internal pair
use all stubs twice, once on each side, then halve the resulting
bound. Relaxing the matching to arbitrary permutations only lowers
these corrections.

The corrected bound in `python3 -B edge_projection28.py` reduces the
surviving lists from 230 to 171 in profile 13 and from four to two in
profile 15, over 28 and two matrices respectively. For each retained list
also require one opposite profile passing the sign-column budget and
admitting every individual row's neighbor label sum in its sign spectrum.
This last requirement removes none. The script checks the cache of lists
by exact regeneration, using zero-based matrix indices within each profile.

### Free leaf refinement and center choices

All remaining leaves have type 3. When a leaf has a non-leaf parent,
its f value is fixed by the type of its parent. Assign it a refined
type recording both the parent's type and the parent's neighbor list.
This needs no branching because leaves with a common parent type
are interchangeable before choosing their edges. Leave isolated
leaf pairs unchanged. The same inequalities apply since neither the
vertex values nor δ change. The replay `python3 -B leaf_projection28.py`
retains 158 of the profile-13 lists and both profile-15 lists.

The other source of uncertain edges outside the largest type is the
pair of degree-four centers. Split these into two singleton types.
A noncenter with two center stubs must meet both centers. For each
original type, choose the correct number of single-stub vertices to
meet the first center and assign the rest to the second. Within each
consecutive group of identical records it suffices to use an initial
segment for the first center, by relabeling. Check all stub balances.
Apply the free leaf refinement after this split. The exact replay
`python3 -B center_projection28.py` tests 174 choices, of which 167
pass the uncorrected sandwich and 136 pass with slack bounds, from
130 original lists. Only the edges within type 4 (degree three)
remain unspecified up to permutations of interchangeable leaves.

## Completing the degree-three class

The remaining large type has index 4, as distinct from the degree-four
centers. Use the 136 cases from center_projection28.py. Outside the
internal edges of type 4 every nonempty pair either has a single
endpoint on one side or consists on one side entirely of leaves.
The code asserts this for every pair of distinct types. Fix a matching
of the corresponding stubs arbitrarily. This costs no generality since
the leaf types are interchangeable within each group. For internal
edges of types other than 4 the only possibility is a matching on
leaves of type 3.

Initially put the type-4 vertices into cells according to their full
neighbor lists of types, ignoring vertices with no remaining edges.
Within each cell permutations are free if we permute attached leaves
along with their parents. In the recursion, cells never merge. They
split according to adjacency to each processed vertex. Thus free
permutation is preserved, and every cell has constant residual degree.
Take a root in a smallest cell, breaking ties by smaller degree and
then in vertex order. Remove it and distribute its degree among all
remaining cells (including the rest of its own) respecting cell sizes.
For each destination cell it suffices to choose its initial segment
of the required size. Split it into that segment with degree one less
and the remainder of unchanged degree. Omit empty cells and exhausted
vertices. This lists at least one representative of every possible
completion. It need not be free of duplicates. An additional recurrence
on sorted (size, degree) lists counts the expected outputs and the
generator checks its count separately for each input.

The integer matrix

    H = 23R − rrᵀ = Z(23I−J)Zᵀ

must be singular. Permute type 4 first and do symmetric elimination
from the last index down modulo 1,000,000,007. Before choosing the
remaining edges, eliminate all vertices outside type 4 once. The only
missing entries are additions of 92 in the type-4 principal block.
They commute with this initial Schur subtraction. For each completion
add the missing terms, then continue elimination down to index zero.
Only the lower triangle is stored after the initial elimination.
A complete run with invertible pivots proves nonsingularity over the
rationals, since the determinant is then a unit modulo the modulus.
Any failed pivot stops the replay without making an exclusion.

The replay `python3 -B completion28.py` checked 375,809 completions over
all 136 cases. The largest case contained 31,949 outputs. Every pivot
was invertible. Thus the two-center 28-edge case is excluded under the
earlier binary Gram and degree reductions. This finite computation uses
Python integers, with an informal coverage argument. It does not settle
the full maximum determinant problem or supply a Lean proof.
