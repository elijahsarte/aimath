# Rebalancing the ordinary ports by a two-color swap

In the setting of sat_cover.md assume j≥1, K=k−j≥7 and t≤K−1.
Suppose there is a balanced interior coloring with a feasible
selection of exceptional crossings as in triple_glue.md. A sufficient
condition for the final triangle test, independent of all selections,
is that each exterior edge has endpoints incident in total to fewer
than K crossings. Another sufficient condition is that crossings
touch at least 3j+3 distinct exterior vertices. Under either condition
the whole graph is k-edge-colorable. No cap on individual ordinary
port counts is required. This is an informal theorem.

## Interior exchange

Assign distinct ordinary labels to all remaining crossings using their
missing endpoints. Among all such partial colorings with balanced
interior minimize the sum of squared ordinary port counts m(u).
Every tip u with m(u)≥K−2 is touched by every exceptional color.
Otherwise take an exceptional color E missing u externally. The
ordinary crossings to u have distinct interior endpoints by simplicity.
Since K−2>3 choose one with endpoint v outside the three interior
holes of E. Call its ordinary color F. The alternating path of E,F
starting at v ends at some E hole w since F has no other hole.
Swapping along it exchanges the holes v and w, preserving class sizes.

Recolor vu with E. If w had an E crossing, recolor that edge with F.
This preserves propriety since E missed u and F has just been freed.
The ordinary count at u drops by one and at most one other count
increases by one, from at most two. The sum of squares decreases,
a contradiction. Thus the high tips are covered automatically.

## Exterior matching

Repeat sat_cover.md with p=K+l at each step. Every member of S
now costs at least K−t+2≥3 ordinary ports. An uncovered member
of S would have m(u)≥K−s−1 by the mate argument. This contradicts
the port budget for s≥3. For s=1 it contradicts the interior exchange.
For s=2 both members have available neighbors by that same exchange
(no neighbor would imply at least K−2 ports). If adjacent, match
them. If nonadjacent and they cannot be covered, both must have
the same sole available neighbor, so together they cost at least
2(K−3)>K, also impossible.

For t=K−1 ensure at least one tip edge is absent at the end.
If the tip graph starts complete, extend the first matching to a
maximal matching on the available vertices, of which at least
t−3≥3 remain. This removes at least one edge.

## Final quotient

After processing all exceptional colors the residual apex has degree
at most K and all tip degrees are at most K. The assumed triangle
test holds (in the support version at most 3j tips lose all ports,
leaving at least three). For t≤K−2 apply private_marks.md. For
t=K−1 use gap_one.md. Indeed an odd set without apex is simple,
and one with apex and i even tips has the triangle bound at i=2.
For 4≤i≤K−2 the bound follows from

    i(i−1)/2 + K ≤ Ki/2,

by concavity of i(K+1−i) and the endpoint values. For i=K−1
one missing tip edge gives exactly the needed saving of one.
Glue as in triple_glue.md.

The remaining issue is existence of the initial exceptional crossing
selection, and the triangle test in low-support cases. port_exchange.py
checks numerical implications only. The alternating-path and matching
steps are informal.
