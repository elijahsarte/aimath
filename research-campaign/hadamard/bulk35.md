# Exceptional vertices in a nearly cubic graph at order 23

OpenAI Codex. Continue the two-center problem under the binary Gram
reductions in two_four.md. Informal reasoning with exact Python
certificates, without Lean verification.

At 35 edges, two vertices of degree four leave a total of 62 degrees
on 21 vertices, each of degree at most three. Thus exactly one has
degree two and the rest degree three. Call a degree-three vertex with
zero label ordinary and every other vertex exceptional.

Use the unchanged degree, label, incidence and profile tests of
degree_label28.md and the walk, pair projection and slack arguments
in label_pair28.md. The bounds apply since all vertices have degree
at most four. No full opposite degree census is needed here. An
exploratory opposite census was expensive even on the first profile.
For reproducibility, run `python3 -B bulk35.py` to regenerate and
compare the cache. Counts at each step follow.

| Test | Surviving |
| --- | ---: |
| Input profiles | 14 |
| Matrices in energy range | 1,730 |
| Projection | 835 |
| Discrete interval | 232 |
| Joint neighbor lists considered | 418,934 |
| Diagonal bounds | 7,119 |
| Chord | 1,085 |
| Graphical | 748 |
| Sandwich | 65 |
| With slack | 55 |

The surviving lists come from 13 matrices on profiles 0, 3 and 8.
Split the exceptional vertices into singleton types. There are at
most eight. In vertex order choose the remaining neighbors of each
exceptional vertex by their prescribed types. A neighbor must have
a corresponding unused stub. Among vertices with the same original
record (type, neighbor list and residual) and exactly the same earlier
adjacencies it suffices to choose an initial segment. Permuting such
vertices preserves all prior decisions and all attached conditions.
Decrement all chosen stubs and recurse until all exceptional vertices
have been processed. This covers every realization up to relabeling.
The code checks the reconstructed incidences against the lists.
The old residual vector and its required inverse quadratic form
remain valid because the underlying matrix has not changed. Reapply
the sandwich to this vector on the refined types, taking their actual
multiplicities from the list of vertices.

There are 130 exceptional assignments. Of these 102 pass the refined
sandwich and 86 pass the slack-adjusted test. For each of those 86 the
cache records the profile index, number of exceptional vertices,
sign row sums, all fixed edges and the number of outputs expected
under the unpruned recursion of completion28.py with the ordinary
vertices in place of type 4. The latter numbers sum to 873,402,219
including repetitions. They are counts from the cell recurrence,
not an exhaustive modular verification. The remaining adjacencies are
all among the ordinary vertices.

## Modular completion

Use exactly the cell recursion justified in label_pair28.md, on
ordinary vertices grouped by their sets of exceptional neighbors.
Initially remove exhausted vertices. At every stage the first vertex
of the first cell is the root. Split all cells by adjacency to the
root, remove exhausted vertices and sort cells by size and remaining
degree. Vertex order breaks ties. The branch list for a fixed tuple
of cell sizes and degrees need only be computed once. The selected
vertices, the new order and the reference to the next tuple suffice.
Omit branches with zero completions by the original size recurrence.

Before the recursion, canonicalize the exceptional assignments.
Permute exceptional vertices within row-sum classes, write the fixed
exceptional edges in that order and sort the list of the ordinary
vertices' sets of exceptional neighbors. Use the lexicographically
least code. Equality of these codes gives a permutation preserving
the fixed edges, the row sums and all residual degrees. All ordinary
vertices have row sum −1 and original degree three. It suffices to
treat one assignment per code, leaving 37 assignments. The size
recurrence now predicts 385,454,135 outputs with repetitions.

Work modulo 2³¹−1 with the integral matrix H=(23R−rrᵀ)/4. Its
entries are integral since each row sum is −1 modulo four. The Python
driver first eliminates the exceptional and exhausted vertices using
modular inverses. Unknown edges lie entirely in the surviving block.
In bulk_mod.cpp the current array stores a unit multiple c of the
Schur complement. Initially c=1. When choosing neighbors add 23c for
each new adjacency. With current pivot x and off-diagonal column b,
replace the remaining array Y by xY−bbᵀ. This is exactly xc times
the next Schur complement. Advance the multiplier to xc, permute
according to the chosen split, and eliminate any exhausted vertices
at the end of the order by the same formula. The arithmetic is exact.
Each difference uses xY+P²−bbᵀ for modulus P, with intermediate
products and sums bounded by 2P², well within unsigned 64 bits.
No zero pivot is tolerated. If every pivot is invertible then H is
nonsingular over the rationals and that graph is excluded.

The complete replay `python3 -B bulk_mod.py` passed. The driver built
494 recursion states, and C++ checked every one of the 385,454,135
outputs predicted by Python. No pivot vanished. This excludes the
35-edge case under the stated hypotheses. The separate Python
rank-one check in pivot35.md covers only the first 39 of the original
86 assignments.
