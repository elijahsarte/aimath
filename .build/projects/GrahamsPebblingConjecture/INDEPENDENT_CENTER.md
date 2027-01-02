# The cost of a universal target

Write E(D) for the sum of ceiling halves. Fix a base root r with ordinary
bound p. Assume E(D) > p+1 guarantees two pebbles at r. This follows
from TwoLong at r by long_slack applied at p+1 since p is at least the
order. No global distance assumption on the other roots is needed.

For a universal target t in H, let a bound the size of every independent
set in its open neighborhood. The rooted product bound is

    |H| p + a.

In an unsolved configuration, call a layer other than t expensive when
its E exceeds p. No layer other than t can have E above p+1, even after
gathering incoming pairs. Two adjacent expensive layers together with
t restrict to a triangle by pull_failure. In this triangle donor_bonus
would increase one expensive layer's E by one without making two at r,
a contradiction. Thus at most a layers are expensive. Sending every
pair to t loses exactly the sum of E over the other layers. At least
p pebbles arrive including the stock already there. See heavy_triangle,
independent_center and long_center.

For cliques, long_clique gives overhead one independently of order.
The stronger reduction clique_defect_one says a failure at overhead
zero requires a prism failure with donor E exactly p+1. The gathered
target then has exactly p−1 pebbles. This leaves the equality case open.
When p exceeds the order and TwoLong holds, long_chain reaches the
Graham bound for any partner admitting exterior chains at every target.

All four modules CliqueDefect, CliqueSlack, HeavyTriangle and
IndependentCenter passed individual Lean checks with warnings fatal
and axiom reports. These checks are separate from the base build.

## A second bound from the base root

For TwoLong, an expensive layer which cannot produce two at r can
produce a pair at a neighbor of r avoiding any one prescribed vertex.
Here is the count behind donor_avoid.

Minimize mass among *reachable* failures with E above p. Every pair
then has occupied neighbors. The earlier short bound gives mass at
most p+6, and long_slack at p+1 gives E=p+1. Write k for pair mass,
so k ≤ 5. Suppose every attainable final neighbor equals f. Each pair
source has two distinct final neighbors on length-three paths. A final
neighbor other than f on such a path is empty, since a resident pebble
would let the source relay a pair there. Along with the empty root
this forces mass at least p+4. Thus the vacancy lemma also applies
to f. There are at most k−2 empty vertices outside the root.

Count pair units incident to these final neighbors. There are at least
2k incidences. At any final other than f there can be at most two.
Two different intermediates could deliver one each, and three pair
units using a common occupied intermediate could send two through it.
Even allowing five incidences at f gives at most 2(k−2)+3, impossible.
Reachability transfers the conclusion to the initial configuration.

At different donor layers adjacent to t the attainable final sets must
be disjoint. Otherwise one pair from each reaches the same vertex in
the target layer, solving immediately. Thus final_packing bounds their
number by half the degree of r, even without a universal target.

For universal t, star_reduction removes all cheap layers in a minimal
counterexample. At overhead d the surviving star has strictly more
than d leaves, at most floor(deg(r)/2), each with E=p+1. In particular
degree_center gives that last quantity as an unconditional overhead
under TwoLong. For degree at most three, small_center reduces zero
overhead to the stated prism seed. The seed is still a hypothesis.
