# Star obstruction outside a near-tight odd set

In simultaneous.md assume k≥6j+5 and remove isolated vertices of
the full graph. Then the induced exterior consists of a single
nonempty star and possibly isolated tips. Its number r of edges
satisfies r≤j and r(r−1)≤3j. In particular deficit one allows
only one exterior edge. This is an informal necessary condition.

Use the partial coloring at failure of the triangle test in
port_exchange.md. Such failure is necessary since otherwise that
proof completes the coloring. Thus there is a tip edge uv with all
K=k−j ordinary crossings at its two endpoints. Every other tip
receives at most j crossings (one per exceptional color) and has
degree ≤t−1+j≤k−2. In particular only u,v can be saturated among
tips. There are at most k+2j crossings in total by the interior
degree sum, hence at most 3j away from u,v.

Use Vizing's adjacency lemma in the simple edge-critical graph:
on an oriented edge ab, vertex a has at least k+1−deg(b) saturated
neighbors other than b. This is the ordinary fan count, without
any contracted apex. In particular minimum degree is at least two.

A tip outside the pair with no crossings cannot touch another tip
outside the pair: it has at most two saturated neighbors whereas
three are required. Its neighbors would therefore be exactly u,v.
Both would then need k−1 saturated neighbors, hence at least k−2
neighbors each in the interior. This exceeds the crossing budget.
Consequently every other tip receives a crossing and t≤3j+2.

Now no two other tips can be adjacent. Their degrees are at most
4j+1 and each has at most j+2 saturated neighbors, below k−4j.
If a hub touches another tip besides its partner, that tip has
degree at most j+2, so the hub has at least k−j−1 saturated
neighbors, at least k−j−2 in the interior. Both hubs cannot do
this since 2(k−j−2)>k+2j. Thus all exterior edges form a star.

For r≥2 let u be its center. Its partner v has at most 3j+2
crossings and degree at most 3j+3<k. So every saturated neighbor
of u is internal. For each leaf w other than v, adjacency forces
k−deg_S(w)≤deg_S(u)≤k−r. Hence r≤deg_S(w)≤j and the r−1
such leaves together consume at least r(r−1) crossings outside
the pair. For r=1 the conclusions are immediate.

critical_tips.py checks threshold arithmetic. This result requires
an exterior edge and does not exclude the residual stars.
