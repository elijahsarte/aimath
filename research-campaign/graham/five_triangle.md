# A near claim and five single-gateway donors

OpenAI Codex. Informal prism lemma pending audit. Assume n suffices,
root eccentricity at most three, and every gateway has one exit.
In the five-hole test suppose all four nonroot holes are exits.
One token sits at a gateway Y to exit d. The other five are far,
each with a unique gateway and three internally disjoint paths of
length at most four including its direct path. Then the prism solves.

## Five donors reach every active gateway

Exclude price seven. No short path from a far donor can end at d,
since it combines with the near claim. Every such path, truncated
at the first exit, must reach an empty exit. Direct offers therefore
have counts 2,2,1 at the other exits a,b,c. They use common gateways
A,B,C respectively. Each donor has one path to each, since its
other two paths must start horizontally and reach distinct other
exits. Each must use the indicated gateway since otherwise it
combines with a different donor's direct offer for seven.

A direct pair at C's donor can supplement A's two direct tokens
for price eight. Thus failure requires the opposite layer to be
exactly the odd test and the target layer T binary with seven
holes. The root and a,b,c are empty in T. Indeed each active
gateway can obtain three receipts in addition to its spare, then
send two to its exit and transfer vertically. With s direct donors
it gets at least s+ceil((5−s)/2) receipts, since even q transfers
via one far intermediate use its spare to give ceil(q/2) units.
Always dispatch original pairs first. At least one of Y,d is a
T hole since otherwise the near pair transfers and solves.

## The triangle is forced

For A consider the set of its direct sources and the intermediates
of every other donor's chosen transfer to A. If A has a T spare
then this entire set must be empty in T. Otherwise send one pair
vertically at a direct source, or via a transfer intermediate
using its opposite spare to go vertically, and then move to A
in T. The remaining opposite supply still gives three receipts:
one direct and three indirect tokens, or two direct and two
indirect with at most one lost spare. This supplies the second
arrival at a via the opposite layer. Likewise for B.

For counting, use only the direct sources, which
are disjoint by uniqueness. Each doubled column consumes a T hole,
either its own gateway or at least one direct source. No further
holes remain. Every intermediate to A is different from any B
source, so if A is occupied in T all its intermediates and both
its direct sources coincide at the one hole for A. Likewise for B.

Consequently C, its source Z and every intermediate to C are
occupied in T. If any A or B donor source is occupied in T, send
its pair vertically there and follow the two edges via the T
intermediate to C. The remaining opposite direct receipt and
three indirect tokens still supply three receipts to C. Hence
both doubled columns have their unique source holes X and W.
All transfers to A pass through X and all to B through W.
Thus X,W,Z form a triangle. Their only direct gateways are
A,B,C respectively. The opposite stocks there are 5,5,3 at
the sources and one at each gateway.

## Exclude clean paths outside the triangle

Consider a simple path from the triangle to its first exit.
Call its last marked site among X,W,Z,A,B,C the start of its
suffix. Use one pair at the corresponding source, going via
the marked gateway if that is the start. The suffix after this
start uses none of the six marked sites.

If the exit is occupied in the opposite layer, or is d, the
suffix supplies one delivery, using Y's pair as well in the
second case. The other four tokens solve at a doubled gateway
different from the start's gateway. Use its two direct tokens
and relay another via that gateway's source spare.

If the exit is a,b or c and the start is its own gateway, keep
the path. Otherwise the last predecessor is an unmarked gateway
and has a T spare, since it cannot be Y. Transfer vertically
at this predecessor and send to the exit in T. The corresponding
gateway still has its opposite spare. With four remaining tokens
including at least one direct, three receipts there suffice and
are available by the same ceiling count. The only exception is
a path from Z itself ending at c when Z's pair has been used.
In that case stay in the opposite layer, send the Z pair along
the suffix, send a W pair through Z's spare and C to c, and
send the remaining W pair through X with the two direct X
tokens to A. This delivers twice.

We have proved that every simple path to the first exit ends
at a,b or c and passes through its assigned gateway.

## The base graph forces three separate arrivals

Put one pebble everywhere except at r,a,b,c,A,B. Add two pairs
at X and one at W. The resulting n pebbles solve on the base.
Truncate at the first pair on an exit. Until then all moves
originate in the region reachable from the triangle without
passing through an exit. Every ancestral path entering the
chosen exit passes through its own gateway by the previous
paragraph. Walks can be simplified by deleting loops. Equivalently
one may delete directed cycles from the move counts and execute
an acyclic plan. The two arrivals require two separate outputs
from the gateway. There are only three initial pairs, so four
gateway units require its initial spare and three separate
receipts. This forces C, with each original pair reaching C via
its own path of spare vertices. Their transit spares are disjoint
and avoid every exit, A and B. The restored spare at d was
therefore unnecessary.

Use these paths in the opposite layer. Send the Z pair vertically
at its source, preserving its opposite spare, and use the T
spares at Z and C to put one on c. Four opposite units at C
provide the second arrival at c by vertical transfer. This proves
the lemma.

## Verification boundary

The finite triangle alone cannot establish this result. Exact
five_triangle.py exhausts 551,662 reachable prism configurations
on the ten-vertex core, finding no solution for the forced stocks
without the near arm. That core fails base sufficiency for all
four tested splits of three pairs between X and W. Thus these are
obstructions to a purely local proof. FiveTriangle.lean verifies
the numerical receipt, hole and saturation inequalities only.
