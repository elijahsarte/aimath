# Exact criterion for complete exteriors

For a clique of order t≥2 with a new apex x and arbitrary parallel
edges only at x, a k-edge-coloring exists iff the degree and all odd
set capacity bounds hold. This is an informal consequence of detachment.md
and the following construction. It concerns the contracted quotient.

The case k<t−1 is impossible. For k=t−1 there are no ports and t
must be even. Use a round robin factorization. For k=t and t odd,
use the same factorization on t+1 vertices. For k=t and t even, at
most t/2 ports occur by the whole graph bound. They have distinct
tips. Give these tips the first labels modulo t and use the cyclic
coloring in cyclic.py. For k≥t+2 the degree bound gives m(v)≤k−t+1
so detachment.md applies.

Let k=t+1. Write s for the number of double ports and b for the
number of single ports. Put c=2s+b and r=t−s. By degree c≤k,
and c≤t if t is even. Label the double tips 0 through s−1, giving
tip i the colors 2i and 2i+1. For s≥3 color their clique as follows.

* Between nonzero i and j use 2((i+j) mod s). The index differs
  from both ends, and the sums are distinct at each end.
* Between 0 and j use 2(1+(j mod (s−1)))+1, the odd color of the
  next nonzero label in cyclic order.

This is proper by parity and the derangement on nonzero labels.
For s=2 use color 4, available by the triangle capacity bound.
For s≤1 there is no clique edge at this stage.

Merge the other r vertices. Each double tip uses all r of its free
colors on stubs. At x choose b unused colors for stubs. For color i
let h_i count the clique edges in this color, a_i indicate a double
port in this color and b_i indicate a single port. Then

    L_i = s − 2h_i − a_i + b_i

stubs have color i. This is at most r when r≥s+1. For r=s the
even-order exterior forces b=0. For r=s−1 all colors have a_i=1
and b_i=0. Smaller r is impossible. Thus loads fit.

The number of odd values of r−L_i is c if t is even and k−c
otherwise. The sum of r−L_i exceeds r(r−1) by 2r−b=2t−c,
which covers the parity losses by the whole graph inequality for
even t and by 2t≥k otherwise. Hence enough loop slots remain.
Split as in detachment.md. Relabel the single tips at the end.

The same construction restricts to noncomplete exteriors when
completion of the exterior preserves these conditions. A quotient
with larger port multiplicities can fail that test even when the
original graph has no overfull subset.
