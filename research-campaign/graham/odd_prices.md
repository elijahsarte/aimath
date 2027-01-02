# A sharp support surcharge for odd cycles

OpenAI Codex. Informal proof with Lean arithmetic and Python checks.
For a solvable configuration on the cycle of length 2d+1, d≥2, let
s count occupied sites and m be the minimum size of a solvable packet.
Set D=2^d and p=⌊(4D−2)/3⌋+1. Then **m+s≤p+2**, sharply for every d.

Assume the root empty (otherwise m=1 and p≥2d+1). Split at the far edge.
On the left arm let a be the far-end stock. On its interior let l
count occupied sites, u count pebbles and A sum their inward weights,
which are 2,4,... starting next to the far end. On the right use b,r,v,B.
It suffices to show m+l+r≤p.

If A+a≥D then one can deliver at cost ≤D by path pairing. The only
issue is l+r>p−D. Since p−D≥2d−3 by growth in CyclePrices.lean, this
forces all interiors occupied and requires a saving of one. If a≥D
use an interior pebble and D−2 far pebbles. Otherwise every exact
weight-D packet uses an interior pebble. The right case is symmetric.

Now x=D−A−a and y=D−B−b are positive. Pair the left interior outward
toward the far end, obtaining e additional pebbles there. Equivalently
e is the floor of the sum of stocks weighted by reciprocal inward
weights. Let f be the excess over e of the number of input pebbles
used in their ancestries. Then 2e≤u, f+e≤u, and e=0 implies f=0.
Set P=A−e and U=u−e. On the right write e',g,Q,V analogously.

A delivery via the left arm is possible exactly when 2x≤b+e', or

    2x+y+Q ≤ D.

Indeed, stop at the first root arrival and trace its ancestry. Opposing
moves may be canceled in the move counts, increasing final balances.
The nonroot graph is a path. After cancellation discard branches not
feeding the last move. All remaining moves point along this path
toward the last edge, so greedy pairing maximizes the supply. Conversely
send x across the far edge and pair inward. The right input needed for
2x at its far end costs at most 2x+g, by selecting just those outputs
and their disjoint ancestries. Thus m+P≤D+x+U+g. The rightward version
has 2y+x+P≤D and m+Q≤D+y+V+f.

At most one occupied site per arm has weight two. Thus A≥2u and
A≥2u+2l−2. The arithmetic lemma arm_charges gives

    3U+3l ≤ 2P+2,   3f+3l ≤ 2P,   3(U+f)+6l ≤ 4P+1.

If only the left direction works, subtract the failed right inequality
from twice the left one to obtain 3x≤D+P−2Q−1. Substitution gives
3(m+l+r)≤4D+1. If both work add both cost inequalities and use
3(x+y)≤2D−P−Q to obtain 6(m+l+r)≤8D+2. Both imply the claim by
integer rounding. These combinations are outward_unique and outward_both.

For sharpness when D=3z+1 take (a,b)=(2z+1,2z). When D=3z+2 take
(a,b)=(2z−1,2z+2) and one extra left pebble at weight two. All other
sites are empty. In each case only the left direction works, with
b=2x and no outward interior contribution, so every pebble is needed.
The cost plus support equals p+2. In particular the tree constant
p+1 fails even on the five-cycle.

The first attempt tested only far-end stocks before crossing. On the
seven-cycle (0,0,2,1,1,1,1) solves at cost six but fails that test.
odd_prices.py now includes outward transfers and compares against
unrestricted legal moves. It checks the equality examples through d=100.
The general graph argument and sharpness construction remain informal.
