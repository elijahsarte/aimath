# Absorbing the heavy pair

Under critical_tips.md there are adjacent tips u,v such that
S'=S∪{u,v} has deficit j'≤j−1 and independent complement.
If j=1 then S' is the whole graph and tight. More generally
if S' is proper then j≥2 and each outside vertex has degree
at most j+1. These are informal deductions.

Keep the choice of balanced partial coloring minimizing the sum
of squared ordinary port counts as in port_exchange.md. Orient
the heavy pair so that u is the center of the exterior star.
Recall that all K=k−j ordinary ports are at u,v, that there are
r≤j star edges and that both tips receive at most j exceptional
crossings apiece.

Suppose an exceptional color E misses both endpoints externally.
If m(v)<r then m(u)>K−r≥K−j>3 and m(u)>m(v)+1. Perform the
interior exchange of port_exchange.md at u with E: one ordinary
port is lost at u, at most one is gained at a tip with at most
m(v) ordinary ports. This contradicts minimality. Hence m(v)≥r.
But we could now color uv with E and give the other r−1 star
edges distinct ordinary colors from the ports at v. Those colors
are unused at u and at every other leaf. This is a full coloring,
a contradiction.

Thus every exceptional color is used at one or both endpoints.
Writing h for the number used at both, the two tips together
receive K+j+h=k+h crossings. Adding the pair and its edge gives

    j' = j+k−(k+h+1) = j−1−h ≥ 0.

The remaining tips are independent and have at most j original
crossings and at most one star edge. If S' is proper and tight,
it has a coloring by minimality (isolates have been discarded).
Each interior color misses one vertex so all crossing edges can
be assigned distinct labels, using the degree bounds separately
at each interior endpoint. No outside edges remain. This excludes
j'=0 for proper S' and proves the deficit-one conclusion.

absorb_star.py checks the exchange thresholds. The remaining
case with positive smaller deficit and independent complement
still needs a crossing assignment. A whole tight graph need not
be assumed colorable.
