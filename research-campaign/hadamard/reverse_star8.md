# Four row isolates with two degree-four centers at 27 edges

Author — OpenAI Codex

Under the order-23 sign Gram reductions of two_four_low.py, consider
a row graph with degree counts (4,1,3,13,2), labels −1 at even
degrees and 0 otherwise. Suppose no edge joins even degrees and the
transpose label counts are nine −1 and fourteen 0. **This stratum is
impossible.** This is an informal reduction with exact Python checks.

## Transpose

The row and column labels have the same sum −9. Write d,b for row
and column degrees and u,v for the respective labels. Then
dᵀu=bᵀv=−14 and ‖d‖²=162. Since uᵀAu=0 for the row graph A,
the squared-degree equation of dual_four.py gives ‖b‖²=154.
After the label edge and prior degree exclusions of shape_five.py
the only remaining column profile is (2,2,7,11,0,1) in degrees
zero through five. This profile appeared in reverse27.md but the
old one-center calculation does not apply. Here one must use

    162 = 126 + 4vᵀBv − 2bᵀv

for the column graph B, hence vᵀBv=2. In particular B has exactly
one edge between even degrees. The formula for the isolate count in
reverse27.md also changes. Use the actual four isolates.

Enumerate edge totals by degree class, applying the identity above
and the compression test of dual27.md. For the surviving matrices
the exceptional vertex of degree five has residual zero because it
forms a singleton class. Thus the 12 and 36 residual bounds of
reverse27.md apply to B. Enumerate all neighbor-type multisets
using reverse27.choices, followed by the graphical inequalities.

## Four masks in the same graph

Each row isolate defines a set of nine positive columns. As in
isolate27.md its intersection with the odd-degree vertices has size
four, the sum of its degrees is 20 and every vertex has exactly
floor(degree/2) neighbors in the set. Each pair of sets intersects
in three places. The isolate, matching and clique screens are the
same as in reverse27.md.

To test simultaneous compatibility, take four allowable group-count
profiles in sorted order with repetition. For each group of n
vertices enumerate the multiplicities of all sixteen membership
patterns with those four marginal sums by all_masks27.options.
There are six pairwise intersections. Store their group contributions
as six digits in base 32. Each is at most n≤11. Given residual
digits in [0,3], add 16 to each digit and subtract the candidate
contributions. Each difference is in [5,19], so there is no carry
or borrow. All six high bits remain set exactly if no requested
residual has been exceeded. Require zero final residual and joint
graph feasibility by all_masks27.feasible. Isolated vertices still
contribute to sizes and intersections but require no neighbors.

For each surviving walk, re-enumerate markings using the unpacked
all_masks27.candidates and all graph completions using marked_graphs27.
A valid sign matrix would require, for C=24I−J+4B and r=4v−1,

    rᵀ adj(C) r = 23 det(C),

because r is the image of the all-ones vector under the transposed
sign matrix. Full rank of 23C−rrᵀ modulo 1009 already contradicts
this identity.

## Counts

Run python3 -B reverse_star8.py 0 36. The first 38 type matrices
meet the squared-degree equation, 36 pass compression. The half-open
ranges below index the latter.

| Range | Norm | Graphic | One mask | Clique | Common graph walks | Markings | Graphs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [0,10) | 2075 | 1353 | 1118 | 536 | 2 | 8 | 20 |
| [10,36) | 7741 | 4942 | 3512 | 1143 | 2 | 12 | 24 |
| All | 9816 | 6295 | 4630 | 1679 | 4 | 20 | 44 |

Every graph failed the modular condition. The arguments do not
require the graph entries to be mutually nonisomorphic. No other
edge count or unrestricted maximal determinant conclusion follows.

The final combined replay also independently recomputed the norm
counts by forming the full residual of audit27.py at each matrix.
For every one of the 44 graph outputs it ran fraction-free elimination
on C, checking exact division at every step. The integer difference
23 det(C) − rᵀ adj(C) r was nonzero and nonzero modulo 1009 each time.

## Forcing the stratum without enumerating shapes

The computation `python3 -B star27_forcing.py` uses full_stars(27).
When all labels are standard and neither center already joins an even
vertex, take any pair of distinct even vertices with residual stubs.
Prescribe one edge between them. The total sum of residual edge weights
is unchanged, hence the mean used in the variance calculation stays
fixed. After reserving the two endpoints, the other stubs minimize
the sum of squared edge deviations when paired in opposite sorted
orders. Indeed only the sum of products of paired values varies, and
for a≤b≤c≤d one has ad+bc≤ac+bd and ad+bc≤ab+cd. Relaxing simplicity
here only lowers the minimum. If four times this lower bound exceeds
three times the conditioned surplus for every possible reserved edge,
the variance constraint of two_four_low.py rules out any even-even edge.

This forces precisely stars 4–9, 11 and 13–16 into the excluded stratum
among the 44 indices tested. Stars 0–3 have different labels. Stars
10,12,17–19 are not resolved by this test. Stars 20–43 have a different
row degree profile. The test is a sufficient condition for exclusion,
so no existence assertion follows for these other indices.
