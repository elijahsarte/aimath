# Balancing without losing the crossings

Informal reduction for an edge-minimal counterexample at fixed palette
k. Let S be any odd set with interior deficit j=k(|S|−1)/2−e(S),
where 1≤j≤k−7. Write T for the complement of size t. If T contains an edge and t≤k−j−1,
then **some edge of T has endpoints incident in total to at least
k−j crossings**, and **at most 3j+2 tips touch crossings**.

Indeed a counterexample here is not k-edge-colorable, satisfies the
degree and odd-set bounds, and has order below 3k. We may insist
on minimality under deleting edges at the fixed k (if maximum degree
drops below k, Vizing suffices). First suppose T contains an edge.
Delete all edges internal to T. By minimality the rest has a proper
k-coloring, including every crossing.

Assign weight +1 to each S vertex and −1 to each T vertex. Twice the
indicator of an interior edge is the sum of its endpoint weights.
Thus on any alternating two-color path the signed difference in the
numbers of interior edges is half a signed sum of just the endpoint
weights, since all internal terms cancel. In particular its absolute
value is at most one. An alternating cycle contributes zero. Whenever
the interior counts of two colors differ by at least two, some path
component contributes exactly one toward the larger. Interchange
these two colors throughout that component. The interior sum of
squares strictly decreases and the crossings stay properly colored.

Consequently the interior can be balanced while retaining all
crossings. The exceptional crossing selection in port_exchange.md
is now automatic. That result gives the contradiction if either
of its two alternative triangle tests holds.

Independent complements and S equal to the whole graph are excluded.

simultaneous.py checks the exact signed identity for every binary
path word without consecutive exterior vertices through 17 edges.
The gluing deduction remains informal. The obstruction is now
concentrated on a pair of adjacent tips.
