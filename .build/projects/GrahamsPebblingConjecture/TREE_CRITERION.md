# A finite sufficient test for all tree partners

This generalizes the written argument of TREE_PRODUCT.md. The result
is conditional. TreeProfile.lean proves its half-reserve, spare-stock
and inexpensive-site inequalities. It does not formalize the entire
criterion.

Fix a base G, root r and a rooted sufficient threshold p≥8. Put
b=floor(p/2). Use E and B as in TREE_PRODUCT.md. Suppose that any
donor with E>p failing to give one delivery to r in an empty adjacent
layer satisfies all of the following.

* E=p+1 and B≥b.
* Its pairs occur in a fixed set S with |S|≤p−b.
* Any b−1 pebbles in the adjacent layer enable that delivery.

These properties are finite to check. Enumerate componentwise
minimal vectors of each ceiling sum p+1 and p+2, using pile 2u−1
for a positive ceiling coordinate u. Every higher sum contains a
vector of the latter kind. For sum p+1 also inspect every even
completion (add one at an arbitrary subset of positive positions).
All reachability questions in a finite stock terminate by decreasing
mass. For even p the activation condition follows from the prism bound,
since p+1+B+b−1≥2p.

Assume also the endpoint product bound p·2^h for path lengths h≥1.
Then the all-demand tree and block graph results hold at r with this
p. Here are the changes to the proof.

1. In the sibling argument a designated failing donor has B_i≥q_i+b,
   so the same donor in another allocation has at least b−1 spare
   pairs. This suffices for activation.
2. In the single-path exception, half_reserve gives both a mass deficit
   at most b and at least b straight outputs. Indeed the pair count is
   ≥(a−1)p+b and rounding loses at most |S|(a−1) before division by a.
   Thus two residual paths still serve one delivery.
3. The quota deficit arguments are unchanged. The saturated child
   supplies at least (2q+1)p. This has at least b pairs, and spending
   2b leaves at least 2qp. In the final unique-path argument replace
   four by b throughout. A side delivery saves at least p≥b.

## Two finite ways to close the path condition

**Inexpensive sites.** Suppose each site in S can reach r from c<p
pebbles. Check the endpoint bound only at lengths with 2^(h−1)≤|S|
and at length one. At a longer length put a=2^(h−1). If E≤ap at
the far end, compress one edge and induct. Otherwise the lemma
finite_demand_cutoff supplies a deliveries one edge inward. Route
them straight. This includes arbitrary diameter whenever the stated
uniform discount on S holds.

**One full-interval antipode.** Suppose S={x}, p=2^m and
dist(x,v)+dist(v,r)=m for every v. It suffices to check lengths
through m. Induct for h>m and write a=2^(h−1). Compress a cheap
far layer as above. Otherwise in a failure across_exception gives
E=ap+1, with every pair at x. At exact total mass 2ap, write
B=ap−D. The stock outside the far layer is D−1 and 1≤D≤p−b.
Send the B pairs to (x,h−1) with target height zero.


A remaining mark at (v,j) with h−1−j≥m−1 lies on a shortest route
from the new source to the target, at least m−1 steps from that
source. The direct cost is ap. The marked-walk saving is at least
2^(m−1)≥D, a contradiction. Hence all D−1 outside pebbles lie
strictly above height h−m.

Return to the original configuration before transferring pairs.
Use p·2^m−(D−1) pebbles of the far layer with all D−1 outside
pebbles on the segment from h down to h−m. The checked length-m
bound produces one pebble at (r,h−m). The remaining far stock has
size p·2^m(2^(h−m)−1). Use disjoint length-m blocks for that many
additional deliveries in units of p·2^m. The resulting 2^(h−m)
pebbles route to the target. This proves the induction.

Thus either alternative yields a finite criterion. Sites need only
be classified root by root. No assertion is made that all graphs
satisfy these hypotheses.
