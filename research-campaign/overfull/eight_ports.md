# Distinct colors for matching cuts of size up to five

OpenAI Codex. Informal proof with exact Python enumeration.
For a simple graph on eight vertices with maximum degree at
most five, a five-edge-coloring exists if and only if no seven
vertices span more than fifteen edges.

Necessity is the matching bound. For sufficiency extend to a
maximal graph preserving the two conditions. With m edges the
second condition is exactly minimum degree at least m−15.
If m≤15 and the unsaturated vertices form a clique of size k,
their total deficiency is at most k(6−k)≤9, contradicting
40−2m≥10. Thus at m≤14 another edge can always be added.
At m=15 this still works unless there is an isolated vertex.
With two isolates the remaining six vertices need
all fifteen edges. The graph is K₆ plus two
isolates and their joining edge is admissible. With exactly
one isolate some other vertex has degree below five by parity,
so join those two. Therefore m≥16 at maximality.

Sort the eight degrees. Every pair below degree five whose
increment preserves the minimum bound for m+1 must already
be adjacent. Force these edges, then complete each vertex
in order by all subsets of its available later neighbors of
the required size. The exact check eight_ports.py verifies
a partition into at most five matchings for each resulting
graph. For m=16,...,20 the counts in this labeling convention
are 1,40,600,1760,3507. The partition verifier rechecks all
edge masks and all eight vertex capacities independently of
the matching search. This is a finite certificate without Lean.

## Application

For a seven-vertex shore with e internal edges and c≤5 distinct
marked vertices, require a different missing color at each mark.
Assume internal degree at most five, at most four at marks.
Adding an eighth vertex adjacent to the marks shows this is
possible exactly when

    e ≤ 15,     e+c ≤ 15 + min_v(deg_internal(v)+1_mark(v)).

Thus a 7+7 matching cut of size c≤5 in a graph of maximum
degree five admits a coloring with pairwise distinct cut colors
exactly when both shores pass these tests. Align the two lists
by one permutation. This condition concerns distinct cut colors,
and failure alone does not exclude an ordinary coloring.
