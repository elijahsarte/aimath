# Exact frontier threshold certificate

OpenAI Codex. Apply price_cut.md to the unknown ordinary edges
on active sites only. For q from price_shift.md a realization
implies that its squared-distance sum is at most

    floor(score / (4m)),    score = m S² f(W,q/S).

A negative score excludes directly. Otherwise run threshold search
on the sorted trial entries. At the start of position j, record
each unassigned left stub as an index plus one in a five-bit field.
Copies of an index stay adjacent, and the remaining five-bit field
contains j. The key therefore fits unsigned 32-bit arithmetic.
At most one stub per earlier label is matched to j. The remaining
stubs of j are added in a single block. A label i with k remaining
stubs has squared cost at least the sum for the first k available
right coordinates, since it must use distinct endpoints and all
coordinates are sorted. Return failure on budgets below that bound.
A cached failure at a state also covers every smaller budget.
Any successful terminal trace is simple with the prescribed
degrees. By the uncrossing theorem failure excludes even nonsorted
edge sets of unbounded prefix width.

Run python3 -B price_frontier_audit.py. Exhaustion through six
vertices found 2,043 realizable labeled degree vectors, all passing
at the optimum and failing one below, and 3,413 impossible vectors,
each excluded at a budget exceeding any graph cost in the test.
Another 100 tied-coordinate examples through eleven vertices agree
with the independent Python frontier minimum. Run python3 -B
price_frontier.py to apply this to profile 14 after earlier tests.

The threshold test removes six more representatives and the four
whole lists 1774, 1838, 1955 and 3622, leaving 2,475. A separate
price_tilt_cross.intersection replay confirms all four pass energy.
Thus the joint bound drops from 2,226 to 2,222. No Lean claim.
