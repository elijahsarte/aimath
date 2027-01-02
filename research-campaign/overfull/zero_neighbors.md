# Every zero tip has a zero neighbor

Work in the contracted exterior of fan.md with k colors, t tips,
q = k−t ≥ 2, maximum degree at most k, repeated edges only at the apex,
and at most k edges per triangle. The following informal argument gives
colorability throughout k ≤ q(q+1)(q+2), uniformly in parity.

Take a minimal obstruction as there. Deleting isolates only improves
this range. Let s count saturated tips and Z the number of zero-port
tips. We know s ≥ q+2. Fix **any** zero tip z. If it has no zero
neighbor, its degree is at most t−Z. It has an unsaturated neighbor v
by the argument in fan.md. The fan centered at v gives
m(v)+s ≥ q+Z+1. All other positive tips cost at least one each.
The port total is at least

    s(q+1)+m(v)+(t−Z−s−1) ≥ k+s(q−1) > k.

Thus z has a zero neighbor w. Apply the fan centered at w, with z as
the first leaf. It gives k−deg(z)+1 ≤ s. Hence every zero tip has at
most s−q−2 missing exterior edges.

When s=q+2 every zero tip is universal among tips. In the marking
construction of detachment.md, none can be marked. If h−a vertices
are newly marked they therefore each cost one port in addition to
the excess E already counted at the marking vertices. Since E ≥ h−a,
the budget becomes 2h+s(q−1)+b ≤ k. It gives r ≥ h+1 and
(q+1)r ≥ k+b. Color the original induced core by minimality and use
the unbalanced detachment argument. The exact spare degree after
reserving loops is (q+1)r−b, enough for all k parity losses.

Otherwise s ≥ q+3. The earlier budget now gives r ≥ q(q+2)+b.
Set y=q(q+3). Then q+r ≥ y and

    (q+r)(q+r+1)+2s(q+1) ≥ y(y+1)+2(q+3)(q+1) ≥ k(q+3).

This is precisely the balanced core inequality of cubic.md, even
without the parity saving. The quadratic core bound and the loop
budget also hold. Complete, balance and detach as in that argument.

The arithmetic is isolated in ZeroNeighbors.lean. The critical fan,
coloring and detachment deductions are informal. No graph is inferred
from the endpoint parameters tested by zero_neighbors.py. To move
past the new range, analyze how zero vertices missing one saturated
neighbor can coexist in a maximal fan. The original conjecture also
requires interior coloring and gluing.
