# One partial group and a larger cubic range

Informal exterior theorem under the hypotheses of fan.md. For q ≥ 6
the range now extends to k ≤ 4q²(q−3). The key is to let the sole
partial group in detachment.md be an overloaded tip instead of x.

Pass to an edge-minimal obstruction, removing isolates as before.
We may assume k > (q+1)(q²+3q−1) by single_miss.md. Write a for
the number of tips with at least two ports, c for the number with
one, and u for the number with at least q+1. Then u ≥ s ≥ q+2.
With E the total excess over q+1, and M its largest individual term,

    2a + u(q−1) + E + c ≤ k,    E ≤ uM.

Consider two choices of core tips A, writing h for its size and
r=t−h. For each overloaded tip choose as many distinct nonneighbors
as its excess. Complete the tips to a clique except for these chosen
pairs. This contains the input and respects all degrees. Triangles
are safe by the same port count as in cubic.md.

1. Include all a and all chosen marks. Then h ≤ a+E. If qr ≥ k,
   use this choice. Otherwise 2r ≥ k+u(q−1)+c−E−2q gives
   qE > (q−2)k since u(q−1) ≥ 2q.
2. In the latter case include all positive tips and all marks except
   those chosen solely by one fixed tip v of excess M, unless already
   included as positive. Thus h ≤ a+c+E−M, giving

       r ≥ a+u(q−1)+M−q ≥ uq+M−q.

   Now (r+q)² ≥ 4uqM ≥ 4qE > 4(q−2)k.
   But (k+q²)² ≤ 4q²(q−2)k since k ≤ 4q²(q−3) and q² ≤ k
   (expand and use q⁴ ≤ q²k). Therefore qr > k.

In both choices r ≥ q(q+1), since k > q²(q+1). The core on A and x
has a k-coloring by the earlier quadratic theorem with gap q+r,
as k ≤ qr ≤ 2(q+r)(q+r+1). It contains at least h(h−1)/2 edges:
at most E clique edges are missing and all E excess ports are
inside. Balance color classes as in cubic.md. The needed inequality
even with no additional port saving is

    (q+r)(q+r+1) ≥ k(q+3).

Indeed after replacing k by qr the difference is
r(r−q²−q+1)+q²+q ≥ 0. Thus each color class has at least
ceil((h+1−r)/2) edges and the stub load is at most r.

In choice 1 all h tip groups have size r and x has at most r stubs.
In choice 2 the remaining tips have no ports. The group at x is
empty, every tip group except v has size r and v has at most r.
Choose the required number of distinct free colors at each owner,
possible by the degree bound. In either case total stub count is
at most (h+1)r, so qr ≥ k covers all parity losses for the loops.
Apply the same integral splitting as in detachment.md. Its group
constraints depend only on size, never on whether the owner is x.
Only one group can have size strictly between zero and r, so permute
the detached vertices to place exactly its prescribed neighbors.
All other groups are full or empty. This yields the required coloring.

partial_group.py checks endpoint arithmetic only. The graph proof
remains informal. Allowing two independently specified partial groups
would require controlling their intersection during detachment.
