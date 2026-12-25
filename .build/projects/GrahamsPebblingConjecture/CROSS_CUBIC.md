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

## Weighted refinement and sharpness at degree four

Replace the +1 by +2 in both criteria. For each path let L be the
larger of the two codegrees for (x,b) and (a,y), minus 1 if x,y are
adjacent. Give it weight 1/L. This is positive. For fixed endpoints
the common middle coordinate argument bounds the number of paths
by L for each such path. Thus the total weight is at most mn.

For a middle edge let the rectangle be r by s, interchanging sides
so its k edges are in one row whenever k is positive. If k=0
the total weight is rs. Otherwise the occupied cells have weight
1/k, the other cells in that row 1/(k+1), and the remaining rows
each have k cells of weight 1/2 and s−k of weight 1. This follows
because the two codegrees equal the row and column degrees plus one.
The sum is

    1 + (s−k)/(k+1) + (r−1)(s−k/2) ≥ 1 + (d−2)(d−1)/2.

Equality requires r=s=k=d−1. Summing gives the improved criterion.

For odd d the non-strict inequality also suffices. Indeed equality
would force regularity and a full star in every middle rectangle.
Exactly one endpoint of every edge then has a twin (a different
vertex with identical neighborhood). The center of the star is a
twin of the endpoint on its side, and a twin on the other side
would produce a full column as well. No vertex has two twins since
three identical rows would supply a six-cycle. A vertex without a
twin therefore has its neighbors paired, forcing d even.

For d=4 a six-cycle need not exist at m=n=16. On one side take
two copies of every vertex of K4,4 and on the other take its edges,
using incidence. This is 4-regular. A six-cycle would project to a
triangle or use two twins and a third vertex sharing two different
edges with their original, both impossible. cross_weights.py checks
this example exhaustively and the rectangle formula through size 40.
Sharpness concerns the six-cycle guarantee only.

CrossCharge.lean passed the pinned standalone Lean gate with warnings
fatal and only standard axioms. It proves the scaled star and empty
rectangle estimates and the final size implication. The graph double
count and equality classification remain informal. The existing
verify_python.py suite also passed, including all three antipode runs.
The new cross scripts were run separately.
