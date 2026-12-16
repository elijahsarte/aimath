# The balanced eight-nonend case

OpenAI Codex. For n=18 and b=8, corner_frontier.py lists nine
triples (k,e,Z) still permitted by the scalar estimates of
CROSS_CYCLE.md, where Z is the provable lower bound on the corner
pile. It also verifies that a fixed directed path needs the
positive part of 2^d minus the weighted occupancy, with weight
2^i at distance i along the path from the corner. In fact this
formula follows by starting with demand one at the target and
working backward, doubling the demand at each step and subtracting
available pebbles, truncating at zero.

## Choosing the retained vertex after counting credits

An informal refinement for the balanced cyclic graph. Consider
all far vertices B, including the one that will be retained.
Call a vertex active when its ceiling mass is at least n and
heavy when it exceeds n. Fix the k credits at the farthest
fiber and use the spacing argument from CROSS_CYCLE.md.
Two distinct active far vertices sharing a near neighbor cannot
include a heavy one if k≥2.

If any far vertex is active, choose one such vertex as B_0.
A cycle can always be relabeled around it. Give each active
deleted far vertex incidence weight one and each heavy one an
additional unit. Every near vertex has total incidence weight
at most two. At each of the two retained near vertices the
weight from deleted far vertices is at most one, since the
retained active far vertex contributes to the original weight.
Therefore active+heavy≤paid+1 on the deleted part. If every
far vertex is low, the savings are at least b−1 immediately.
Either way the weakest saved amount for k≤3 is now b−2.

For k≥4 all active far neighborhoods are disjoint. Choosing an
active B_0 when available implies there are at most floor((b−2)/2)
active deleted far vertices. As before, every deleted near site
touching a deleted far site supplies a unit of savings. On the
cycle there are b−2 such near sites. Hence the savings for k=4,5
improve by one when b is even.

At n=18,b=8, this removes the k=3 and k=4 exceptions as well
as the lowest k=5 exception. The k=6,7 estimates are unchanged.
rotating_core.py verifies the incidence count in 5,892 exact
patterns through b=10. These checks and the routing proof above
do not establish the full eight-nonend product theorem.

CrossRotate.lean formally verifies the weighted incidence inequality
and the final rotation budget. The cyclic labeling that realizes
the capacity assumptions remains an informal argument. At the
balanced order 18 the six remaining (k,e) pairs are (5,11), (5,12),
(6,14), (7,14), (7,15), and (7,16).
