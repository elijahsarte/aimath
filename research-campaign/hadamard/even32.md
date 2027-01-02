# Typed cells and the two-center 32-edge exclusion

OpenAI Codex. Informal proof using exact Python enumeration, under
the binary row Gram and degree reductions of two_four.md. With two
vertices of degree four and the others of degree at most three, the
row graph cannot have 32 edges. No determinant threshold is used.

Apply the energy bounds and projected inverse comparisons of
degree_label28.md and the walk, edge-pair and slack comparisons of
label_pair28.md. Run `python3 -B walk_even.py 32` for an exact
regeneration and comparison with walk_even32.txt. The text cache is
the base85 encoding of zlib-compressed JSON. Each record is a profile
index, a projected incidence matrix and every surviving neighbor-list
multiset on that matrix.

The algorithm uses the multiset enumerator of split34.md. Visit the
types in increasing order of the number of local list choices. The
remaining inverse-diagonal contribution is bounded by the sum of the
separate minima and maxima. For each newly assigned type, check its
internal list degrees by the Erdős–Gallai inequalities and its
external list degrees against already assigned types by the bipartite
degree inequalities. Zero degrees may be omitted. For the internal
test, a k-vertex subset takes at most k(k−1) incidences internally and
at most min(k,d) from each outside vertex of internal degree d.
For a cross pair only the latter sum on the opposite side applies.
Accumulate lower and upper rearrangement bounds on the residual
quadratic form for each newly settled pair as in label_pair28.md.
This order does not identify lists beyond the earlier type symmetries.

The 18 profiles give 2,399 energy-compatible matrices. Of these,
1,194 pass the preliminary projection. Joint list enumeration leaves
26,212 choices after the diagonal and graphical tests, 2,149 after
the chord and Cauchy comparison and 13 after the sandwich. Eight
lists pass the slack bounds on three matrices.

## Completion

Use `python3 -B typed_cell.py` for a check of the new recurrence
against all 373 previous bipartite assignments from split34.md.
A cell consists of still interchangeable vertices, their type and
the multiset of their required neighbor types. Initially group by
type and list. Process the first vertex and distribute its stubs over
the other cells and the remaining part of its own cell. Each chosen
vertex must have a reciprocal stub. For any allowed number chosen
in a cell, only an initial segment need be used. Cell permutations
preserve all previously fixed entries. Split each cell into chosen
and unchosen vertices and decrement the reciprocal demand of the
chosen side. Drop exhausted vertices. Equal cells reached by different
histories remain separate. The ordering of cells may use the old
index to break ties. This gives a cover up to graph relabeling, with
repetitions allowed. The count recurrence sums the child counts,
taking one for the terminal empty state.

Run `python3 -B exclude32.py`. The three lists on profile 0 yield
90, 141 and 112 graph outputs. The five on profile 6 yield
2,614, 5,199, 31,341, 2,614 and 2,614. All 44,725 outputs passed
the edge count, simplicity and typed neighbor checks. With R=24I−J+4A
and r the sign row sums, every 23R−rrᵀ reduced with invertible pivots
modulo 1,000,000,007. A sign realization Z would yield
Z(23I−J)Zᵀ, necessarily singular. The exclusion follows.
