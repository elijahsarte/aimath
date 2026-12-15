# Critical fans after tight-set contraction

Informal theorem. Let X be a loopless multigraph with a distinguished
vertex x, all repeated edges incident with x, maximum degree at most k,
and t other vertices. Let m(v) be the multiplicity to x. Assume no
triangle spans more than k edges. Then X is k-edge-colorable if
q = k−t ≥ 2 and k < (q+1)(q+2). More precisely, any minimal
obstruction for q ≥ 2 needs at least q+2 saturated exterior vertices
and an exterior edge between vertices with zero ports.

After contracting a tight odd set the triangle condition follows
from the odd-set bounds. Interior coloring is still required for gluing.
The bound survives deletion of isolates since q can only increase.

## Fan inequality

Suppose a counterexample exists. Pass to an edge-minimal noncolorable
subgraph and discard isolates. Use t and m for the remaining vertices
and multiplicities. Every exterior vertex has an exterior neighbor.
Indeed if it only meets x, delete it and then give its incident edges
distinct unused colors at x. A star alone is colorable.

For any exterior edge vu, color all edges except vu. Start a fan at v
with leaf u. Repeatedly append a new neighbor of v when its joining
edge has a color missing at an earlier leaf. Keep a pointer to that
earlier leaf. Stop when no new neighbor qualifies.

No leaf misses a color missing at v. Otherwise shift colors toward u
along its pointer chain and use the common missing color on the last
edge. The leaves also have disjoint missing sets. To see this fix a
color α missing at v and a color β missing at two leaves. Both leaves
are endpoints of alternating α,β paths since neither misses α. At most
one is on the path containing v, which itself misses α. Choose the
earliest β-missing leaf outside that path. Interchange α and β on its
component. No edge at v changes. No earlier leaf loses a missing color
since any such leaf would have missed β in that same component. Thus
the pointer chain still works and α is now missing at both ends of
the last edge after shifting, a contradiction.

Let h count saturated exterior vertices other than u,v. If there are
l exterior leaves including u, they miss at least
(k−deg(u)+1)+(l−1−h) colors. All these colors occur on edges at v to
fan leaves, by maximality. At most l−1+m(v) colored edges are available.
Consequently

    m(v) ≥ k−deg(u)+1−h,
    m(v)+m(u) ≥ k−t+2−h.                           (1)

## Counting zero ports

Write s for the number of saturated exterior vertices. Each costs
at least q+1 ports. The case t=2 is a triangle, so take t≥3.
There is an unsaturated vertex since t(q+1)>k. Each unsaturated
vertex u has an unsaturated exterior neighbor. Otherwise it has at
most s exterior neighbors, all saturated. Choose one v. By (1),

    m(v)+m(u) ≥ k+1−s−(s−1) = k+2−2s.

The other s−1 saturated vertices cost at least (s−1)(q+1).
This exceeds the budget when s≥2. When s=1 the edge uv
violates the triangle condition.

If s=0 then every vertex costs at least two ports by (1) since
every neighbor has degree at most k−1. An exterior edge and
the t−2 remaining vertices cost at least q+2+2(t−2)>k.
Hence s≥1. If every vertex costs at least one then t+sq≤k
forces s=1 and every unsaturated vertex costs exactly one.
Two adjacent unsaturated vertices would cost at least q+1>2.

Thus some Z≥1 vertices have no ports. Suppose they are independent.
Pick one z and an unsaturated neighbor v. Since deg(z)≤t−Z,
(1) forces m(v)≥q+Z+1−s. Charging the s saturated vertices,
v and all remaining positive vertices costs at least

    s(q+1) + q+Z+1−s + (t−Z−s−1) = k+s(q−1)>k.

So two zero vertices are adjacent. Applying (1) to their edge
gives s≥q+2 and k≥(q+2)(q+1), as claimed.

The abandoned draft overcounted missing colors by one. For instance
t=4, k=5 and K₅ with a single extra parallel edge at x has only
one saturated exterior vertex and no overfull triangle, yet 11 edges
exceed the five-color capacity 10. The corrected theorem excludes q=1.
