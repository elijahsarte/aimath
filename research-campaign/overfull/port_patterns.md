# All cuts of size at most five splitting fourteen vertices equally

OpenAI Codex. Finite result with informal coverage proof. Let G be
simple of maximum degree at most five on fourteen vertices. Suppose
there is a cut of size at most five between two sets of seven. Then
G admits a five-edge-coloring if and only if every odd vertex set U
spans at most 5 floor(|U|/2) edges. There is no minimum degree or
criticality requirement. This removes the degree restriction from
five_boundary.md for the coloring conclusion. The stronger restriction
on repeated colors fails in general by repeat_sharp.py.

Necessity holds one matching at a time. Assume the odd-set conditions.
Each shore has at most fifteen edges. If either has fifteen then both
admit distinct colors at the cut by port_shape.md and seven_ports.md.
For cuts of size zero or one use seven_core.md and permute one
palette if necessary. It remains to handle shores of at most fourteen
edges and two through five cut edges.

## Local assignments

As in seven_ports.md generate one representative per isomorphism
class of simple graphs on seven vertices, then choose the endpoint
multiset of the c cut edges in sorted order. This is exhaustive
because all bijections between the two sorted lists will be tested.
Require degrees including cut ends to be at most five. Encode every
partition of the c labeled ends by starting with label zero and
appending either a used label or the next unused label. The last
partition is the all-distinct one. For each partition fix these
colors at the ports. This loses no coloring by palette symmetry.
The C++ search assigns an available color to an internal edge with
fewest choices and backtracks if needed. A separate pass verifies
every success against all edges and port colors. A missed success
would only make the remaining test harder.

Group by the mask of port pairs coincident at an endpoint and
the bit mask of certified partitions. For each set S of vertices
on the shore form its port mask m and slack h=5 floor(|S|/2)−e(S).
All slacks are nonnegative. Keep the smallest slack for each
parity and mask, dropping entries with h≥|m|. Keep the two parity
tables together for each assignment. The test also checks that
a nonempty even table is equivalent to failure of the all-distinct
partition, consistently with seven_ports.md.

## Cross check

Orient the cut to put a failure of all-distinct on the first shore,
since otherwise the all-distinct colorings glue. Transform all its
masks by each of the c! port permutations, renumbering color labels
in order of first occurrence. Compare each distinct resulting
signature against all second-shore signatures. Coincident pairs
on both sides contradict simplicity. A shared successful partition
immediately gives a coloring by extending its correspondence of
used colors to a palette permutation. In every remaining comparison
the program finds masks m,n of opposite parity sets with slacks h,k
satisfying

    |m ∩ n| > h+k.

The intersection counts exactly the cut edges internal to their
union. Thus that odd union is overfull, a contradiction. Dropped
entries could never give this inequality. No compatibility between
different subsets of a single shore is needed, since a witness
uses just one subset on each side.

| c | Assignments | Failing distinct | Color and coincidence masks | Oriented signatures | Obstruction checks |
|---|---:|---:|---:|---:|---:|
| 2 | 19406 | 1 | 4 | 1 | 2 |
| 3 | 49097 | 11 | 14 | 13 | 40 |
| 4 | 99487 | 110 | 71 | 185 | 1603 |
| 5 | 170904 | 3654 | 438 | 6515 | 134079 |

Run python3 -B port_patterns.py. The C++ search is compiled in a
temporary directory. All checks use exact integers. These graph
arguments and enumeration have not been formalized in Lean.
