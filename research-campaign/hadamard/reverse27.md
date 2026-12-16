# Simultaneous isolate equations on the transpose

Author — OpenAI Codex

Informal proof with exact Python computation. In the order-23
one-degree-four row case at m=27, the dual cannot also have a
unique degree-four vertex with all remaining degrees smaller.

By dual27.md only four profiles remain before the extra real27.py
test. Each has a unique exceptional vertex of degree four or five,
all other degrees at most three. Use the degree classes directly
on the transpose. Take all compressed matrices of dual27.md and
all their neighbor-type lists. For residual f and deficit δ as
in joint_four.md applied to C, f vanishes at the singleton
exceptional vertex because it sums to zero on each degree class.
Consequently the diagonal inverse comparison gives

    12δ ≤ ‖f‖² ≤ 36δ.

The denominators at degree five cause no difficulty since its
residual entry vanishes. With c=x/N the solution of Gc=rhs,
let s be the least common multiple of the nonempty class sizes.
For a degree class of size t let vⱼ be the sum of x over the
neighbor list of its j-th member, σ the sum of the vⱼ. Its
contribution to s²N²‖f‖² is precisely

    16 ( t Σ vⱼ² − σ² ) s²/t.

An earlier exploratory scaling trial divided by t twice. It was
discarded before using any counts. The separate audit27.py computes
the full residual Nf from the defining matrix equation in the
form Nf = C P x − N(4v−1) and checks the norm filter count
matrix by matrix. This gives 89, 334, 3142, 6611 refinements in
the order of the reversed profile list, skipping the two profiles
with multiple exceptional vertices.

For each surviving dual refinement apply the graphical inequalities
of pair25.md, the isolate positive counts and matching tests of
isolate27.md, and the profile clique test. The number of required
isolate masks is the number of *row* isolates, (20+bᵀv)/2.
Use all_masks27.py to require a single simple graph realizing every
one of those masks, as justified in pair_masks27.md.

For the two profiles with exceptional degree four, the counts are

| Dual isolates | Norm | Graphical | One mask | Clique | Common graph |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 89 | 59 | 34 | 24 | 0 |
| 3 | 334 | 334 | 119 | 47 | 0 |

Replay python3 -B audit27.py and python3 -B reverse27.py --degree-four.
No determinant computation is needed for these two profiles.

## Graph enumeration when a mask assignment survives

marked_graphs27.py retains vertex identities and prior edges during
the same elimination. At each vertex choose distinct eligible
neighbors in increasing position order for each repeated type.
Two candidates with equal residual descriptor and identical
previous neighbors can be exchanged, fixing all previous edges.
Use only the first such candidate among the available positions.
Choosing further equivalent neighbors remains possible through
later copies. After each step the exact residual feasibility test
can prune impossible completions. This enumeration can produce
duplicates, which do not affect an exclusion. On any complete graph
use the modular and exact determinant filters of pair25.md.

The small check in marked_graphs27.py verifies all 27 graph outputs
on the ten-vertex witness from pair_masks27.md. check_marked27.py
independently enumerates disjoint cycle partitions of the eight
nonisolated vertices. On each cycle both neighbors must have
complementary masks. Quotienting by permutations inside equal masks
gives precisely the same 24 graph orbits over nine mask assignments,
with 31,563 cycle partitions checked across those assignments.

## Excluding the three-isolate degree-five profile

The same reverse calculation excludes the degree-five transpose
profile (3,1,6,12,0,1). The successive counts are 3142 norm
refinements, 1994 graphical refinements, 1513 with one permissible
isolate profile, and 838 with a compatible clique. No refinement
admits a graph satisfying all the isolate masks simultaneously.
The marked enumeration and determinant computation are unnecessary
for this profile.

The narrowed replay is python3 -B reverse27.py
--degree-five-three-isolates. The only remaining column profile
in this order-23 row case is (2,2,7,11,0,1).

## Excluding the last profile and the one-degree-four case

The same complete replay excludes (2,2,7,11,0,1). Here are all four
transpose profiles left by dual27.md, in the order of reverse27.py.

| Degree profile | Norm | Graphical | One mask | Clique | Common graph |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4,0,4,14,1,0 | 89 | 59 | 34 | 24 | 0 |
| 3,1,5,13,1,0 | 334 | 334 | 119 | 47 | 0 |
| 3,1,6,12,0,1 | 3142 | 1994 | 1513 | 838 | 0 |
| 2,2,7,11,0,1 | 6611 | 6611 | 3442 | 1651 | 0 |

Thus **no order-23 sign matrix has binary row products −1 or 3
with exactly one degree-four vertex in the graph of 3s and all
other degrees at most three**. The row reductions through
pair25.md leave only 27 edges. At 27 edges the transpose degree
profiles reduce to the four shown here, each impossible.
Transposing gives the same statement with column products.
No assumption on the other axis is needed at the start.

The complete exact Python replay ran to exit code zero before
the final counts were recorded as assertions. The argument is an
informal mathematical reduction with exact computation. This
case exclusion leaves row graphs of maximum degree five or
above and graphs with two or more degree-four vertices open.
