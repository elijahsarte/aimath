# Parity-sensitive marked-core range

Use the graph, apex, degree and triangle hypotheses of fan.md, with
q = k−t ≥ 2. Put d = t mod 2 and y = q(q+2). The argument of cubic.md
works throughout the larger range

    k ≤ q(q+1)²,
    k(q+3−d) ≤ y(y+1)+2(q+2)(q+1).

This is an informal coloring claim for the contracted exterior. The
interior gluing problem and the full overfull conjecture remain open.

Deleting an isolate increases q. The new first cap increases and the
second holds even at d=0, since at q+1 the old first cap multiplied by
q+4 is at most (q+1)²(q+3)². Thus minimality is legitimate. Use the same
marked vertices and balanced coloring of the core as in cubic.md.

The budget gives r ≥ a+s(q−1)+b−q ≥ q(q+1)+b. Therefore (q+1)r ≥ k+b,
which covers the worst parity loss in the loop assignment. Also
2(q+r)(q+r+1) ≥ k, allowing the earlier quadratic core coloring.
The required minimum number of edges per color in the core is exactly
ceil((h+1−r)/2) = (t+2−2r−d)/2. Using the lower bound on core edges,
it suffices to have

    k(t+2−2r−d) ≤ h(h−1)+2s(q+1).

Substituting h=k−q−r turns this into
k(q+3−d) ≤ (q+r)(q+r+1)+2s(q+1), which follows from the second
hypothesis. Apply the same stub choices, loop allocation and detachment.

For q=5 the previous cap was 162. The new caps are 168 for even t
and 180 for odd t, always subject to k=t+q. The exact Python check
parity_range.py compares the last admissible and first excluded k
of each parity at 2 ≤ q ≤ 1000. Its boundary profiles are arithmetic
witnesses only. No graph counterexample is inferred.
