# Two auxiliary vertices for even shores at capacity

OpenAI Codex. Informal theorem. Take n=2m≥22 tips and one
apex x, with no loops and no parallel edges among tips. Suppose
maximum degree is at most n and the edge count is exactly n²/2.
Then there is an n-edge-coloring. The same conclusion holds
below capacity whenever the tips miss at most m pairs.

Indeed let F count missing pairs among tips and tᵢ their degrees
in this missing graph. Write c for the number of edges at x.
At capacity c=m+F, so F≤m. Below capacity with F≤m, increase
c to m+F by adding ports. Each tip accommodates 1+tᵢ ports
and the capacities sum to n+2F, so this always works. No odd-set
constraint is needed separately.

## Regular completion

Add a second vertex y and join it to each original vertex with
multiplicity its degree deficiency from n. The deficiencies sum
to n by the edge count. The resulting graph is n-regular on
n+2 vertices. Exactly m−F edges join x and y, and together
these vertices send 1+tᵢ edges to tip i.

Choose a clique B of r tips by one of two rules below. Write A
for the other h=n−r tips. Let Dᵢ count the missing pairs from
i in A to B. The choices will guarantee Dᵢ≤r−1 and, for every
present pair uv in A,

    min(tᵥ+Dᵤ, tᵤ+Dᵥ) < r.                         (1)

Color the core on A,x,y as follows. Reserve m−F colors for xy.
Use the other c colors for the bipartite edges from the two
special vertices to A. This is possible by bipartite edge
coloring, since each special vertex has at most c such edges
and 1+tᵢ≤1+F≤c. Equivalently regularize the bipartite graph
on equal parts by filling deficiencies arbitrarily and peel
perfect matchings by Hall's theorem.

Add the simple tip edges one at a time. For a failed insertion
vu orient so that tᵥ+Dᵤ<r. Apply fan.md at v with first leaf u.
The l tip leaves miss at least r−Dᵤ+1+(l−1) colors in total
since each must reserve room for its edges to B. The missing
colors are disjoint and occur on colored edges to fan leaves.
There are at most l−1 simple edges and 1+tᵥ special edges
available. This contradicts (1). The fan proof allows parallel
edges with a specified joining edge for each new leaf, exactly
as in zero_fan.md. Later insertions may recolor special edges.

## Balanced splitting with two special groups

The core edge count e satisfies

    2e = n(n+2)−2nr+r(r−1).

Indeed B has total degree nr and binom(r,2) internal edges.
Balance the core color sizes by alternating paths. Every color
has at least (h+2−r)/2 edges, an integer threshold. At each
core vertex use every free color once as a stub into B.
For a color with b core edges its load h+2−2b is at most r
and has the parity of r. Fill the remainder exactly with loops
at the merged B. There are binom(r,2) loops in total.

* If g≥3 tips are isolated in the missing graph, use all
  g as B. Each has exactly one special edge. With s tips
  still merged, require exactly one stub per ordinary group,
  one from the two special groups combined, s−1 loops and
  one per color. Merge the two special groups in the flow
  while retaining the owner on each stub. All ordinary groups
  have size s and the combined group has size s. At the end
  permute B to place the x and y edges.
* Otherwise use r distinct isolated edges of the missing
  graph, picking one endpoint from each with the same number
  p of ports to x. Thus every B vertex requires p edges to x
  and 2−p to y. Require these exact counts at each step.
  The h original tip groups have total size (h−1)s, with
  individual sizes at most s. Require h−1 of these stubs,
  at most one per group, mandatory for groups of size s.
  Each previously detached group supplies one, and again
  require s−1 loops and one per color. There is exactly
  one omission per new tip, with the counts prescribed at
  the owners. Permute B to realize these omissions.

In both cases use the integral network of private_marks.md with
the indicated aggregate bounds. Sending 1/s per stub and 2/s
per loop is feasible, since every merged color degree equals s.
Selected loops become stubs of a new full group. Every color
loses one merged degree and the bounds persist at s−1. The
split gives a proper coloring even on parallel special edges.
Delete y and any added ports.

## Why the choices suffice

The sum E of tᵢ−1 over nonisolated vertices is 2F−n+g≤g.
If g≥3, then tᵤ+tᵥ≤g+2<2g and every Dᵢ=0. This proves (1).

If g≤2, at most E vertices have degree at least two in the
missing graph, with total degree at most 2E. Thus at most 3E
nonisolated vertices lie outside isolated edges. At least
n−g−3E≥14 vertices lie on isolated edges. Pick an arbitrary
endpoint from each such edge. Among at least seven choices at
least three have the same port count in {0,1,2}. Use these
as B. Now Dᵢ≤1 with equality only at vertices of degree one
in the missing graph. If Dᵥ=1 then tᵥ+Dᵤ≤2. If neither
endpoint has an omission, min(tᵥ,tᵤ)≤2 by E≤2. This proves
(1) in both cases.

The argument leaves exteriors with more than m missing pairs
when they cannot be enlarged to this regime. It is independent
of the odd-shore coloring theorem.

Run python3 -B even_tight.py for the exact scalar checks
through n=60 and the seven-endpoint pigeonhole test. The
51020 splitting budgets include both choices and all stages.
EvenTight.lean verifies five numerical implications only.
The graph arguments are informal.
