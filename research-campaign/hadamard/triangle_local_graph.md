# Simultaneous neighborhood choices for the logarithmic price

OpenAI Codex. Informal strengthening of triangle_support.md
under the same list, realization and determinant hypotheses.

Fix a center v of type a. For every type b occurring m times
among its stubs choose m distinct vertices of type b other
than v that have at least one a stub. Remove one a stub
from each choice for its edge to v. The remaining lists
can be sorted within each type and equal tuples deduplicated.
A realized neighborhood is retained up to permutations inside
each type. For that choice enumerate every simple graph on
the selected neighbors. Require that at each neighbor the
multiset of types used by this graph is contained in its
remaining list. Enumerating all labeled graphs compensates
for any sorting of the neighbor tuples.

Each retained graph with t edges is a candidate for the
t triangles through v. Count the pairs of two-step paths
from v with the same endpoint as in triangle_incidence.md.
For an endpoint inside the neighborhood its multiplicity
is exactly its degree in this graph. This contributes the
sum of binomial coefficients of these degrees taken two
at a time. Remove the stubs used inside the neighborhood.
For each type b the residual stubs of type b must end
outside the closed neighborhood. If there are u such stubs
and m available vertices, reject u>m deg(v). Otherwise
add C(u,m) from triangle_incidence.md to the lower bound
on the number of four-cycles through v. This relaxes the
individual lists of the outside vertices. The zero-stub,
zero-vertex case contributes zero.

Minimize this sum separately for each feasible t over
the joint choices. The inside sum is at least the former
balanced bound and partitioning the outside endpoints
by type cannot decrease that bound. At each feasible t
the earlier upper limit on supported wedges also holds.
Thus the vertex price using these pairs (t,f_min) retains
every realization. For each admissible slope g≤−μ use
the same deduction (g+μ)f_min, and maximize only over
the retained t. If no graph exists at any one center the
record is impossible, a separate outcome in the audit.

Run python3 -B triangle_local_graph.py. The exact test
found at least one candidate neighborhood at every center
of every record. At the record determinant threshold the
conditional count requiring at least six triangles rose
from 5462 to 6055 of 16540 for profile 9. Profile 14
remained at 3866 of 3871 under this comparison. The
stronger earlier full search on profile 14 still applies.
The two runs together used 72218 distinct local tables.
Local consistency does not imply existence of a graph.
No Lean promotion.
