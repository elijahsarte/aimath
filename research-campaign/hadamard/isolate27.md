# Projecting several isolate columns at 27 edges

Author — OpenAI Codex

Informal proof with exact Python checks. Keep the one-degree-four
hypothesis and the m=27 case left by pair25.md. For every pair of
profiles surviving joint_four.py the degree labels satisfy

    U = −9,     uᵢ = (dᵢ mod 2)−1,     vⱼ = (bⱼ mod 2)−1.

The dual has between two and four isolates. Isolate columns have sum
−5, so their positive sets have size nine. As in pair25.md, each such
column z has uᵀz=−1 and dᵀz=−14, hence on its positive set there are
four odd-degree vertices and the sum of all degrees is 20. The positive
indicator p satisfies

    Ap = (d−1−u)/2 = floor(d/2),

using Az=−1−u. For example a leaf has no positive neighbor.

## Simultaneous counts

Use the walk and graphic refinements of walk_four.py. For each group
of rows of identical type and identical neighbor-type multiset choose
how many are positive. Require the three sums above and the displayed
equation summed within each type. isolate27.py splits the groups in
two lists and joins partial count vectors whose sums reach the target.
All these coordinates are nonnegative, bounded by 54 (the total number
of stubs), so packing with radix 128 is exact. The grouping order
merely fixes coordinates for subsequent tests.

Each pair of isolate columns has inner product −1, so the two positive
sets intersect in three positions. As in pair25.md require a clique
of profiles with pairwise feasible intersection counts, allowing
repeated profiles. For python3 -B isolate27.py basic the successive counts are

    23,722 walk refinements
    14,757 passing the simple graph inequalities
    12,158 admitting a positive set profile
     6,026 admitting such a clique for some dual.

Grouping surviving combinations by (number of dual isolates, maximum
dual degree) gives (2,5) 5371, (3,4) 1258, (3,5) 655, (4,4) 82.
In particular the profile with four isolates and degree five is gone.

## Local capacities

For any type i and any subset J of possible neighboring types count
all stubs sent to i by positive rows in J. At a row of type i the
available slots for these stubs are bounded by the minimum of its
positive demand and its number of neighbors in J. Sum these bounds
over the rows of type i. The empty and full sets give nothing extra.
The keep function applies these inequalities before testing cliques.

The exact replay python3 -B isolate27.py local leaves 4,012 walk
refinements with any profile and 785 with a clique for some dual.
The combination counts for (2,5), (3,4), (3,5), (4,4) become
385, 400, 249, 35, respectively. This removes over 86 percent
of the 6,026 refinements from the first simultaneous test.

## Further kernel obstruction

If the dual has s isolates, deleting the isolated vertices of A must
leave an adjacency matrix of nullity at least s−1. Indeed the positive
indicators of those columns, restricted to nonisolated rows, still
solve the same linear system there. The full indicators have pairwise
Hamming distance 12, which becomes between 8 and 12 after dropping
at most four row isolates. Indeed the 14 odd degrees and 9 even degrees
with one four sum to 62 minus twice the number of isolates and leaves,
so isolates and leaves total four. Up to four binary points with all distances
in that interval are affinely independent. To see this, split an affine
dependence into two convex combinations on disjoint supports. A single
binary point cannot be a convex combination of other binary points.
This leaves two pairs. Where either pair differs, the other must also
differ and give a strictly intermediate coordinate. Thus both pairs
are opposite corners on exactly the same varying coordinates. The
distances from one endpoint of the first pair to both endpoints of
the other sum to the distance within the second pair, contradicting
8+8>12. Subtracting one restricted indicator from each of the others
now gives s−1 independent kernel vectors. This additional condition
is theoretical and is not used in the counts.

There is a shared excess when both graphs have isolates. Write r
for the number of row isolates, A′ and B′ for the reduced adjacency
matrices and k for the multiplicity of 24 in either Gram matrix.
Since A has an isolate, (4A−J)x=0 forces the coordinate sum to
vanish, hence Ax=0. The sum functional is nonzero on the kernel of A
since it contains a coordinate vector. The analogous argument for
B gives

    k = r−1 + nullity(A′) = s−1 + nullity(B′) ≥ r+s−2.

If k>r+s, there is a nonzero vector y with By=0 and AZy=0,
having both y and Zy of sum zero and vanishing on the column and
row isolates respectively. Indeed impose these r+s vanishing
conditions in the 24-eigenspace of C and use RZ=ZC. This stronger
hypothesis is not needed for the shared excess formula.

## Symmetric positive incidence test

For a fixed positive count profile retain the actual neighbor-type
lists of both signs. Let Dᵢⱼ count stubs from positive rows of type i
to rows of type j. Let Lᵢⱼ count all such stubs regardless of sign.
On each row choose exactly floor(d/2) entries of its list for positive
neighbors. The totals of chosen entries by target type, over the
positive rows of type i, form row i of a matrix T. This matrix must
be symmetric with even diagonal. The analogous totals over negative
rows must be Dᵀ−T. The other two blocks are D−T and L−D−Dᵀ+T.
All four blocks obey simple graph capacities, excluding loops within
the same type and sign. In particular the entire positive induced
graph has just four edges since the sum of its degrees is (20−4)/2.

matching27.py implements this test by enumerating the possible rows
of T for each type, filtering by the other block counts, and choosing
mutually consistent rows. Run python3 -B matching27.py for an
independent finite sanity check over every labeled simple graph on
five vertices, using degree as type. It accepts all 1,582 actual
graph and positive-set pairs satisfying Ap=floor(d/2). This check
does not claim exclusion of any order-23 profile.

The command python3 -B isolate27.py match adds the symmetry screen
after local capacities. It is an optional longer experiment.

The full matching experiment completed. Exactly 3,009 refinements
admit a single profile and 753 admit a clique for some dual. The
(2,5), (3,5), (3,4), (4,4) combination counts are now 380, 373,
249, 15. Thus among cases with a four-isolate degree-four dual the
count dropped from 35 to 15. A symmetric type matrix alone does
not identify the actual vertex pairs, so this test is necessary only.
