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
