# Two-bit supports in the central sign rectangle

OpenAI Codex. Informal refinement of slot_arc.md. For each pair
i,k of ordinary rows form the two-bit patterns available in each
ordinary column's current list. A proposed row x at i needs at
least one partner y at k such that every pair of bits is available
in that column. Add the positive intersection in the exceptional
positions to the positive intersection on the ordinary tail.
This sum must be seven or eight. The higher value requires one
of the ordinary neighbor slots at both endpoints.

At each x **separately** count the number of other rows k where
all partners require adjacency and the number where some partner
permits adjacency. Discard x if its required ordinary degree is
outside that interval. Repeat on columns using ordinary degrees
from the opposite attachment choices. The column requirements
follow from the nonsingularity and binary Gram argument in
slot_arc.md and slot_rectangle.md. Repeat these two tests and
the one-bit rule until no list changes. Every deletion preserves
any full solution by using its actual partners. The test is a
necessary condition only.

In the stable two-by-two example of slot_arc.md either possible
first row agrees with the second throughout or disagrees throughout.
The columns instead require agreement at the first position and
disagreement at the second. This gives no pair support even before
using the intersections.

Run python3 -B slot_arc_pair_audit.py for direct enumeration of
small labeled matrices including their pair counts. Among 500
instances that all pass the one-bit rule, 276 have solutions and
224 are rejected. The small comparison uses varying intersection
thresholds and is not a proof of completeness. Run python3 -B
stub_exact.py 14 --arc-pair --signed to exercise the combined search.
