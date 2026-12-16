# A cubic sufficient range for the two-clique partner

For the active cross graph of TWO_CLIQUES.md write m,n for the
side sizes, e for the number of edges, and d ≥ 4 for minimum degree.
A sufficient condition for a removable six-cycle is

    e ((d−1)(d−2)+1) > 2mn.

In particular it suffices that the smaller side have size strictly
less than d ((d−1)(d−2)+1)/2. This improves the quadratic range
even for d=4. No upper bound on maximum degree is needed.

Suppose no six-cycle exists. Count oriented simple paths x,a,b,y
from the first side to the second for which x,b have at most two
common neighbors and a,y have at most two common neighbors.

Fix a middle edge ab. Put X=N(a) minus b, Y=N(b) minus a.
All edges between X and Y share a single vertex if nonempty.
Indeed disjoint edges xy and uv with x,u in X would give the
cycle x,y,b,v,u,a,x. Thus at most one vertex in this rectangle
has degree at least two. These are exactly the vertices to exclude
as path endpoints, since the shared neighbor a or b is already
accounted for. This leaves at least (d−1)(d−2) paths per edge.

Fix endpoints x,y instead. All pairs of middle vertices must share
one coordinate, as in CROSS_DENSITY.md. If a is fixed there are
at most two b since these are common neighbors of a,y. If b is
fixed use x,b instead. When xy is an edge, one common neighbor
is already occupied by an endpoint, leaving at most one path.
Thus the total is at most 2mn−e. Comparing proves the criterion.
The smaller-side statement follows from e ≥ d max(m,n).

Apply the removable-cycle result to obtain the odd partner property.
This is an informal deduction. cross_middle.py exhausts four small
rectangle shapes through 4 by 4 and checks the local deletion bound.
It does not verify an asymptotic extremal theorem in Lean.
