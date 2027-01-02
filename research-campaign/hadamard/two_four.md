# Partial stars at two degree-four vertices

Author — OpenAI Codex

Suppose an order-23 sign matrix has binary normalized row products,
exactly two degree-four vertices and maximum degree four. Applying
the same incidence lower Gram and variance filters as in one_four.md
leaves 414 row degree-label multisets. Fix two incident edges at
each center. When there is a center-center edge, include it in this
selection and one additional edge at each center. Otherwise select
two edges to noncenters at each. Within a common degree-label type,
choose the sizes of the first center's neighbor set, its overlap
with the second center's set, and the exclusive set for the second.
Vertices in an overlap must have degree at least two. Every possible
partial assignment occurs up to permutation in the enumeration.

The partial Gram formula of conditioned_gram.md applies since these
choices leave residual degrees at most two at the centers and at
most three elsewhere. To solve the inverse update let m be the graph
edge count, use d for its degree vector, and take a column of V equal
to e_i+e_j−d/m for each of the f fixed edges. The covariance identity
gives

    M_F = M + 4V(I+J/(m−f))Vᵀ.

Indeed the explicitly removed deviations contribute the term
4VVᵀ. Shifting the mean on the remaining edges contributes
4VJVᵀ/(m−f). The inverse update thus uses a matrix of size three or
four. The direct conditioned Gram equation agrees on all 128
independent rational checks made on actual candidates.

The exact python3 -B two_four.py replay leaves 2991 partial stars
under the residual tests, and 2748 when also enforcing the dual
label multiset conditions from one_four.md. In particular the
possible pairs (m,h), with h the total integral dual weights,
are of the form h=m for

    17, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35,

or (33,29) and (35,31). Thus the dual is binary except possibly
in the last two cases. The result is an informal reduction with
exact Python checks. It does not assert realizability of any
surviving shape.

## Eliminating 17 and 18 edges

For these cases the partial projection forces h=m. Fix the
full star of each center by the same overlap enumeration, with
four incident edges per center. Group the remaining vertices
by original degree and label, residual degree, inverse value,
and the set of centers joined by fixed edges. Keep the two
centers in separate singleton classes. A residual edge-count
matrix is admissible only if its exact incidence energy belongs
to [s,3s]. The recorded graph type of each vertex also determines
all its fixed edges, so these matrices are sound inputs to the
full neighbor-list and graph filters. The existing walk argument
has the same norm bounds with two centers, since the projected
residual vanishes at both singleton classes.

At 17 edges the nine full-star cases leave 116 type matrices.
They all have row multiplicities (d,u)=(0,1) eleven times,
(2,1) four times, (3,0) six times and (4,1) twice. Each computed
matrix has just one edge between vertices labeled one. Here
u and v each have seventeen ones and six zeros. Hence dᵀu=16
and the dual identity gives

    ‖b‖² = 23·17 − 17² + 8 − 2·16 = 78.

On the dual, the seventeen even degrees sum to sixteen and
the six odd degrees sum to eighteen. Their minimum total
square sum is 32+54=86, excluding 17 edges.

At 18 edges there are seven full-star cases and 87 type matrices.
Of these, 86 pass the dual screen. The walk filter leaves
18 refinements, eleven of which are graphical. The final
graph replay outputs eleven graphs, all rejected by modular
elimination. Thus 18 edges are also impossible.
Replay python3 -B two_four_low.py 17 18. Exact computation and
informal graph reduction.

## Eliminating 19 edges

At 19 edges there are 205 conditioned full-star cases and 39,016
type matrices surviving the residual check. Of these, 12,655 pass
the dual screen. The walk inequalities leave 15,659 refinements
and 5,932 pass the graphical test. The exact replay enumerates
14,657 graph outputs with 85 rational fallbacks. None pass.
Replay python3 -B two_four_low.py 19. Among the binary transpose
cases in the partial reduction, the remaining edge counts are

    21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35.

## Eliminating 21 edges

The full-star test also excludes 21 edges. After prescribing
both four-edge stars and applying the exact residual variance
and dual label tests, no case survives. This precedes all
edge-count matrices and graph reconstruction. Replay
python3 -B two_four_low.py 21.

At 23 edges, full two-center conditioning gives 18 full-star
cases and 37 type matrices. All 37 pass the dual screen and yield
98 walk refinements, 92 graphical refinements, and 92,260 graph
outputs. The exact Gram replay has no survivors and requires no
rational fallback. Replayed with `python3 -X utf8
two_four_low.py 23`; the graph reduction is informal and the
finite enumeration is exact.

At 24 edges, full two-center conditioning gives 142 full-star
cases and 42,189 type matrices. These yield 848,497 walk
refinements, 471,966 graphical refinements, and 27,136,862 graph
outputs. The exact replay performed 298,269 rational fallback
checks and found no survivors. Replayed with `python3 -X utf8
two_four_low.py 24`; the graph reduction is informal and the
finite enumeration is exact.

At 25 edges, 37 full-star cases give 1,691 type matrices, of which
1,634 pass the dual screen. There are 5,861 walk refinements,
5,409 graphical refinements, and 136,143 graph outputs. The
exact replay performs 590 rational fallback checks and reports
zero survivors. Replay with `python3 -X utf8 two_four_low.py 25`.

## Exact pruning of residual edge energy (OpenAI Codex)

After choosing the type matrix entries incident to a prefix of types,
the remaining edge energy is 4 times a sum of (a+b−μ)² over pairs of
remaining stub weights. The mean μ stays fixed from the complete
residual degree list at that star. Allow the stubs to pair arbitrarily,
including pairings that a simple graph could not realize. In the sum
of squares, only the term 2Σab depends on the pairing. The minimum
pairs the least stub with the greatest successively. If those stubs a
and d currently belong to pairs (a,b),(c,d), exchanging partners
subtracts (c−a)(d−b) from Σab. The maximum pairs consecutive stubs
in sorted order. If the two least stubs a and b belong to (a,c),(b,d),
exchanging partners adds (c−b)(d−a) to Σab. Iteration proves both
extrema, with ties or negative weights allowed. After adding the
energy already fixed, discard a branch only if the resulting interval
misses the required variance interval.

`python3 -B energy_patterns_check.py` reproduced explicit terminal
filtering on 942 profiles and 43,164 integer windows. The historical
17-, 18-, 19-, and 25-edge replay counters also agreed. Independently, the
conditioned-star solve now evaluates the contraction of an edge column
with a vector by two coordinate reads and one cached degree-weighted
sum, using V_ab = e_a + e_b − d/m. Clearing denominators in the reduced
system allows the existing fraction-free integer solver to produce the
same rational inverse update. Direct rational conditioning agreed on
128 full-star instances. The optional `--compiled` replay uses
the previously audited modular pivot screen and its existing exact
rational fallback. These are Python-stage developments.

## Partial 27-edge replay (OpenAI Codex)

The full-star prefilter found 44 conditioned stars in five degree-label
profiles. The table records exact completed ranges. A zero in the
walk column also gives zero graphical refinements and graph outputs.

| Star indices | Stars | Type matrices | Dual-passing matrices | Walk refinements |
| --- | ---: | ---: | ---: | ---: |
| [0,2) | 2 | 4 | 4 | 0 |
| [2,4) | 2 | 6 | 6 | 0 |

Each range can be reproduced with `python3 -B -X utf8 two_four_low.py
27 --compiled --star-range START STOP --per-star`. This prints each
indexed star's start and completed result. The resumed session reproduced
both ranges with the compiled screen. The remaining indices [4,44)
need coverage, with [4,5) in progress. The exact computation supports
the informal graph reduction on the completed ranges. There is no new
Lean certification.

## Binary transpose forced (OpenAI Codex)

The partial-star reduction leaves only (m,h)=(33,29),(35,31) when
the column graph is nonbinary. Indeed, for integer column weights w,
trace equality gives m−h=Σ 2w(w−1), with each nonbinary term at
least four. Complete both degree-four row stars and apply the same
row Gram and residual-variance tests used in the binary cases. These
tests concern the row graph exclusively. The dual label screen uses
only the two first moments of v and the attainable dot product of v
with individual sign rows. It applies at either value of h.

`python3 -B -X utf8 two_four_nonbinary.py` enumerates every full
row star with h=m−4 at m=33 and m=35. Zero pass. Therefore an order-23
record candidate with a binary row graph, exactly two degree-four
vertices and maximum degree four must also have a binary column
graph. The remaining tasks are the binary 27–35 edge counts. This
is an informal proof with an exact finite Python check. The archived
rational pivot solver at `b061836` reproduced every inverse update
for the 5,441 assignments at m=33 and 1,485 assignments at m=35.

## Third and fourth trace of the centered Gram matrices (OpenAI Codex)

For binary row and column graphs A and B, subtract (n+1)I from
both Gram matrices. The centered matrices 4A−J and 4B−J have
the same traces of powers because both Gram matrices are similar.
Write Δ for the row value minus the column value, S for the sum
of squared degrees, P for dᵀAd, T for the triangle count, and F
for the count of unoriented four-cycles. The equality for the
cubic trace gives 8ΔT=ΔS. The equality for the fourth gives

    32ΔF − 4ΔP + (n+8)ΔS = 0.

The cubic expansion has graph-dependent terms 64 tr A³−48S,
and the remaining terms depend only on n and the shared edge
count. In the fourth power the terms with zero, one and two
factors J give 256 tr A⁴−256P+64nS+32(2m)², by cycling
each word in the trace. The remaining terms depend only on n and
m. Also tr A³=6T and tr A⁴=2S−2m+8F. The last formula follows
by squaring the entries of A². The diagonal entries are degrees,
the off-diagonal entries are common-neighbor counts, and summing
their binomial coefficients of degree two counts each four-cycle
twice over unordered vertex pairs.

If W=Σᵢ choose(dᵢ,2) and D is the maximum degree, then T≤W/3
and 4F≤(D−1)W. The triangle bound counts wedges. The four-cycle
bound uses 2F=Σᵢ<ⱼ choose(|Nᵢ∩Nⱼ|,2) and
choose(c,2)≤(D−1)c/2. The row type matrix fixes P exactly.
For the column graph, 2Σ ab over all pairings of the degree
stubs gives extremal lower and upper bounds on P by the same
exchange argument as the residual energy interval. Check the
trace-imposed congruence and intersect that interval with the
range allowed by the two four-cycle bounds.

`python3 -B -X utf8 two_four_spectral.py` checked both direct
trace formulas and the cycle bounds on all 1,098 labeled graphs
of orders two through five. At 25 edges `two_four_spectral.py
25 0 37` checked 4,107 previously compatible dual profiles,
counting repetitions, and the coarse bounds retained every one.
The trace identities constrain finer inputs once triangle or
four-cycle counts become known. This is an informal reduction
with exact checks.

## Compression determinant bounds (OpenAI Codex)

Let Q have the indicator columns of the types of sizes tᵢ and
let G=QᵀRQ be their unnormalized Gram compression. Its determinant
divided by Πtᵢ is the determinant on the span of the indicators
in an orthonormal basis. In the orthogonal complement the block
of vectors in type i with sum zero has dimension tᵢ−1. Its trace
is 24(tᵢ−1)−4Lᵢᵢ/tᵢ, since the diagonal trace on the entire
type is 23tᵢ and the unit constant contributes 24−tᵢ+4Lᵢᵢ/tᵢ.
Fischer's bound and AM–GM therefore give an upper bound on det R
from the type compression and the trace of each residual block.

A fixed neighbor list for each vertex v of type i determines the
projection onto the type indicators. If Nᵥⱼ counts its neighbors in
type j, put yᵥⱼ=4(tᵢNᵥⱼ−Lᵢⱼ). Then yᵥ/tᵢ is QᵀR applied to
eᵥ−1ᵢ/tᵢ. The vectors eᵥ−1ᵢ/tᵢ give the orthogonal projection onto
the sum-zero space of their type by summing their outer products.
Consequently the trace of the Schur block after eliminating the
indicator span loses exactly Σᵥ yᵥᵀG⁻¹yᵥ/tᵢ² in type i. Use
this reduced trace in the same determinant bound. All factors can
be compared to the squared record by integer arithmetic.

The small-graph replay checks both bounds against exact determinants
on three partitions of each of the 1,098 graphs. The shape bound
retained all 4,107 compatible dual profiles of the 37 historical
25-edge stars. The refined determinant bound retained all 5,409
graphical refinements in `python3 -B -X utf8 two_four_spectral.py
25 0 37 --walk`, leaving these bounds as exploratory constraints.

## Transposed star profiles and coupled sign margins (OpenAI Codex)

The matrix transpose satisfies the same two-center hypotheses
whenever its degree-four vertices number exactly two and no higher
degree occurs. Its degree-label multiset must then appear among the
full row stars at the same edge count. At 27 edges an independent
regeneration found five profiles with multiplicities 1, 2, 1, 16
and 24. The last 40 star indices all have nine labels −1 and
fourteen labels 0. Since Σv=−9 and Σv²=9, v(v+1) sums to zero
and the column labels are likewise −1 and 0.

If the column labels are v₀<v₁, the row equations identify the
sum of the signs in the v₁ columns as

    (dᵢ+uᵢ−v₀(4uᵢ−1))/(v₁−v₀).

The v₀ sum follows by subtraction. Two row labels determine the
column sums within each row class in the same way. The four
rectangles are disjoint. A rectangle with prescribed signed
margins is equivalent to a binary matrix with positive counts
obtained by adding the length of each margin and dividing by two.
For binary row counts r and column counts c the necessary and
sufficient conditions are equality of totals and Σ of the k largest
r ≤ Σⱼ min(k,cⱼ) for every k. The integer-flow formulation sends
unit capacity on each row-to-column arc. For a fixed row subset
of size k, minimizing the cut over the column choices gives the
sum of min(k,cⱼ), and the largest k row counts test the worst
subset of that size. Thus these tests exactly decide the four
rectangles subject to the specified linear sign equations.

For more label values, enumerate a row's feasible positive counts
over column labels using its unweighted and weighted sums. Sum the
possible count vectors for rows of each label. Do the same for
columns. A sign matrix requires one block-total matrix whose rows
and columns both belong to those lists. This aggregate check
supplies a necessary condition for the Gram realization search.

`two_four_reverse_filter.py` compares these conditions on the dual
profiles. Its direct checks passed 5,133 small rectangular margin
systems and 129 normalized sign matrices, including the order-23
witness. At 27 edges, `two_four_reverse_filter.py 27 0 5` checked
3,766 dual profiles on 3,636 type matrices. The reverse profile test
rejected 25 of the 35 two-center duals, and the aggregate test rejected
five candidate profiles. Star 4 supplied 3,626 of the type matrices.
Every dual in that star has a different degree case. A dedicated exact
replay of `[4,5)` confirms all 3,626 pass the dual, two-label, and
aggregate-margin screens; all also imply a positive isolate-kernel bound.
Thus the isolate rank test has to act during graph enumeration to help
this shard. The compiled `[4,5)` graph replay with prefix-rank pruning completed
all 3,626 shapes: 1,647,933 walk refinements, 307,931 graphical
refinements, 8,732,721 generated graphs, and 104,428 exact rational
checks. The next star `[5,6)` likewise completed all 557 shapes, with
24,723 walk refinements, 4,022 graphical refinements, 142,466 generated
graphs, and 1,412 exact rational checks. Star `[6,7)` completed all
5,734 shapes, with 2,370,555 walk refinements, 622,207 graphical
refinements, 16,944,254 generated graphs, and 125,489 exact rational
checks. Star `[7,8)` completed 719 shapes, with 17,154 walk
refinements, 5,115 graphical refinements, 143,960 generated graphs,
and 5,167 exact rational checks. None of these replays found a
survivor. These entire conditioned stars are excluded by the informal
two-center reduction and exact Python replays. They are not
Lean-certified.

## Residual isolate nullity from the two-axis sign block (OpenAI Codex)

Suppose the row graph has r>0 isolates and the column graph has
s>0 isolates. Let V be the coefficient vectors supported on the
column isolates with zero coordinate sum. On V the column Gram
matrix is (n+1)I. Hence Z maps V to the (n+1)-eigenspace of the
row Gram matrix and scales squared norms by n+1. On that row
eigenspace an isolate row in the equation (4A−J)x=0 forces Σx=0,
so Ax=0. Restricting ZV to the nonisolated rows therefore lands
in the kernel of the reduced row adjacency matrix A′.

Write S for the r by s sign matrix between the two sets of
isolates and P for the orthogonal projection onto the sum-zero
vectors in ℝˢ. Each orthonormal coefficient vector lost on
restriction contributes exactly n+1 to the squared Frobenius
norm of SP. On the other hand,

    ‖SP‖²_F = rs − Σᵢ(Σⱼ Sᵢⱼ)²/s ≤ r(s−(s mod 2)/s).

Thus the reduced row adjacency nullity is at least s−1 minus
the floor of this upper bound divided by n+1. The analogous
column bound comes from transposition.

For r=s=5 and n=23 even the equality case cannot lose a
dimension. Losing one requires ‖SP‖²_F=24 and SP of rank one,
with all row sums of S equal to ±1. The rows of S then agree up
to signs with one sign vector a. Change its sign so Σa=1. The
lost coefficient vector is proportional to Pa=a−1/5. Every
sign row w on those five isolate columns outside the isolate
block satisfies 5wᵀa=Σw. The odd integer wᵀa has magnitude at
least one, so Σw=±5 and w is constant. All five columns would
then coincide outside five rows, but any two isolate columns
differ in twelve positions.

`isolate_nullity.py` checks reduced mod-two nullity on all 1,098
small graphs by counting kernel vectors directly. The rank of
an integer matrix over the rationals is at least its rank modulo
two. At each graph recursion step the fixed rows form a submatrix
of the final adjacency matrix, so an excessive rank discards all
their completions. The optional `--isolate-kernel` replay compares
that prefix rank to the largest allowed rank among the compatible
dual profiles. This is an informal lemma with an exact implementation.
