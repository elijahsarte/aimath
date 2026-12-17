# A bipartite completion at 34 edges

OpenAI Codex. Under the previous hypotheses of binary row Gram,
exactly two degree-four vertices and no greater degree, 34 edges
are impossible. The first proof below uses the record determinant
threshold. The second removes that hypothesis. Both use informal
reductions and exact finite computation.

## Compression

Use the 18 input profiles in degree_label28.py at 34 edges and the
energy and projection comparisons in degree_label28.md. For each
type generate the neighbor-list multisets of that note. Memoize
the recursion by remaining vertices, first allowed list index and
remaining stubs. If j is the least type with a remaining stub in
the fixed order, the next list has to start with j. Every subsequent
list can use at most as many copies of j, because the sequence is
lexicographically nondecreasing in that order and all earlier types
have been exhausted. Check this cap against the remaining stub count.
The command `python3 -B split34.py --lists` compares with the older
enumerator for every encountered type size at most six.

Use these faster local lists inside the existing walk enumeration and
the edge-pair projections with slack from label_pair28.md. The only
profile with survivors has the following types in this order.

| Type | Size | Degree | Label |
| --- | ---: | ---: | ---: |
| 0 | 2 | 4 | 0 |
| 1 | 3 | 2 | 0 |
| 2 | 8 | 3 | −1 |
| 3 | 10 | 3 | 1 |

On this profile 310 projected matrices give 1,294,491 joint lists.
The diagonal bounds retain 404,974. The chord and Cauchy test leaves
43,668 and the graphical test 5,625. The unsigned and signed pair
projections leave 265 and the slack test 187, spread over 23 matrices.
Run `python3 -B split34.py` to replay all profiles and compare the cache.

## Wedges and volume

For a multiset of three types, count at each distinct type i the
wedges centered there with remaining two types as the ends. Divide
by the multiplicity of i in the triple and round down. Each triangle
of that triple uses precisely that many distinct wedges at type i
before division. Since a wedge belongs to at most one triangle, the
least of these bounds applies. Sum over all triples. In the exact
replay `python3 -B wedge34.py`, the resulting bounds 0,1,2,3,4 have
frequencies 44,26,74,29,14 respectively. All are below the seven
required for a record determinant by triangle34.md.

## Full exclusion

Assign all edges except those between types 2 and 3. Process the
vertices in order, exhausting each remaining neighbor type in turn.
Choose among later vertices of that type with an available matching
stub. Within a group with the same original type, neighbor list and
fixed adjacency it suffices to choose an initial segment, since
permutations of those vertices leave all processed edges and all
earlier demands unchanged. The code checks the fixed edges and
remaining demands against the original lists. There are 373 outputs.

The residual graph is bipartite. Group vertices into cells by side,
residual degree and fixed neighbor set. Apply the cell recursion of
bulk35.md, retaining the side in each cell, and only allowing the
root to use vertices on the opposite side. The splitting, reordering
and zero-degree removal preserve free permutations in every cell.
The exact replay `python3 -B color_mod.py` uses all 373 outputs,
2,091 recursion states and the same C++ division-free elimination as
bulk35.md. Python supplied the recursion states, transitions, counts
and initial Schur complements. All 20,437,876 graph outputs have
nonsingular (23R−rrᵀ)/4 modulo 2³¹−1. This contradicts the necessary
singularity for a sign realization, without a determinant threshold.

An optional independent pruning test in `python3 -B color34.py`
retains 136 assignments from 83 lists with 7,069,889 graph outputs.
It uses the two pair projections and slack of label_pair28.md with
all fixed edges retained exactly and the remaining edges in one
bipartite pair. The lower comparison uses factor three because all
degree-four vertices have residual degree zero, as in
conditioned_gram.md. This optional pruning is omitted by color_mod.py.
