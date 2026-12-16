# A five-pebble slope before the pure-pile regime

In CROSS_SAVINGS.md replace min(n−8,p−1) by min(n−8,3(p−1)).
For p=m+1 the sufficient order becomes 4m+1 for m≥7.

Write a=|A|, b=|B|. We give a direct informal proof of the stronger
credit bound

    F(k)=max(n−1+5k,7+8k).

Remove disjoint successful stocks of cost at most five until none
remain. It suffices to prove the bound for the residual, since F
increases by at least five per credit. At a covered target the
four-cost argument already suffices. At a distinguished target,
if residual mass reaches n then the ordinary decreasing-layer
solution has cost at least six. Hence at least four leaves are at z:
with at most two such leaves the four depth-two slots would cost
at most five leaves total, and z leaves come in pairs. Thus A is
empty (a singleton there needs only four from z), t is empty, and
each B site has at most two since three plus two from z suffice.
Each of the d double sites has its A neighborhood disjoint from
every other occupied B neighborhood: two doubles would cost four,
and a double with a singleton sharing a neighbor costs five.

Match occupied singleton sites maximally in the graph of shared
A neighbors, obtaining l edges and h unmatched sites. Write
L=d+l. Thus a≥2(d+h) and b≥d+2l+h. With Z pebbles at z the
remaining mass is Z+2L+h. Spend four from z per double or matched
pair, then six per unmatched singleton, then eight per pure delivery.

* If the first phase stops early after k<L deliveries, the mass is
  at most 4k+3+2L+h. Here n≥2L+h+4 since a≥d+2 (for d≤1
  one may instead use a≥2, and if a=2,d=1 then l=h=0 and n≥8).
* If the second stops after q<h deliveries then k=L+q, and mass
  is at most 6k+5+h−2q. This is at most 8k+7 unless h>2k+2q+2.
  In that exceptional case h≥3 and n≥3h+2, so n≥k+h+6
  (use h≥2k+3). Thus the mass is at most 5k+n−1.
* Otherwise the total cost is at most eight per delivery, with
  at most seven remaining.

Apply exactly the capped-sum argument of CROSS_SAVINGS.md with
saving min(n−8,3k) in each fiber. This proves the claimed range.
The arithmetic checks are independent of the informal routing.

CrossCredit.lean verifies the full conditional product transfer
from the per-root credit hypothesis and displayed ratio, with no
restriction on how the credit is obtained. The pinned standalone
Lean check passed with warnings fatal and only propext,
Classical.choice and Quot.sound. The routing proof remains informal.
