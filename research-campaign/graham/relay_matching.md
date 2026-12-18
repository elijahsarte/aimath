# The exit can be chosen separately in every test

OpenAI Codex. Informal prism theorem. Assume n suffices on the
n-vertex graph, r has eccentricity at most three, and each far
vertex having a single gateway has five internally disjoint paths
of length at most four to r. For each far x with unique shortest
route through g,e, list all gateways other than g accessible by
stepping to a far neighbor and then to the gateway. Include **all**
exits of each listed gateway. Call x flexible if e occurs or two
different listed gateways have a common exit. Assume that any
two nonflexible sources at different own exits have far-layer
distance at most two or intersecting exit lists. Then 2n suffices
in the prism above r.

This removes the global labeling in mobile_gateway.md. The same
gateway may support different choices in different tests. It does
not occur twice within one branch test.

## Paying for empty gateways just once

Take the N representatives in live_relays.md after deleting every
selected token touching a vacant far site. Distinct representatives
have different own exits and disjoint far neighborhoods. Keep the
original branch tests with multi-exit receipts frozen, and let Z
count all multi-exit gateways still empty. With D the sum of the
original doubled nonexceptional deficits, mobile_gateway.md gives

    2N ≥ T+4,     D+2Z ≤ T.

Greedily form a maximal matching between representatives and the
Z gateways on their lists. Reserve the matched representative's
token for that gateway. Every empty multi-exit gateway on an
unmatched representative's list now has a reserve. Reserves cost
three, just like horizontal transfers. In each test dispatch only
those reserves needed there. Their intermediate spares cannot
conflict with each other or with unmatched representatives.
All direct pairs at these spares remain independently usable.

An unmatched representative offering an exceptional exit solves
as in mobile_gateway.md. In particular if the chosen multi-exit
gateway was empty, its reserve and the new transfer make a pair.
At most one of these two tokens is from the exceptional branch,
so two units remain at its emitter. The same cost ten bound,
saving one when the emitter was occupied, applies. Exclude all
such offers.

## Test the remaining exits

Use the anchor construction of common_anchor.md on the unmatched
representatives. If P were matched, at least N−P−1 are assigned.
Thus twice the assigned count exceeds D. Choose a nonexceptional
exit with 2q>d for its original doubled deficit d. As before, if
any assignment lacks flexibility the anchor supplies an extra
transfer to that exit.

Include each multi-exit gateway offered in this test, including
alternatives and the anchor's chosen gateway, once. For each
included gateway with initial stock s, frozen receipts t, emission
indicator u and reserve indicator w, the doubled deficit changes by

    2(1+u−ceil(s/2)−t−w) ≤ 0.

Indeed s is zero or odd, and w=1 if s+t=0. An included emitter
switches from blocking this exit to being counted internally. All
others that previously blocked this exit still block it. The
inequality uses reserves as preassigned receipts, before the q
transfers. Thus the same threshold forces delivery, using either
the extra token or redirection at equality as in local_offers.md.

## Budget

If the ancestry uses no reserve the mobile_gateway.md price proof
applies. Otherwise it uses an initially empty multi-exit gateway.
If any of its exits is occupied, a single emission there solves for
at most seven. If one is exceptional, combine the emission with
that branch's original emitter as above. Only one representative
per own exit is used, even counting reserves. Otherwise fold this
vacancy as in mobile_gateway.md to obtain h≥6+E. Here Z≥1.

Any emission before the q transfers costs at most four, since
a reserve only fills a previously empty site. Thus with a prior
emission use price ten. Without one at an empty exit the adjusted
deficit is at least two, hence d≥2. Then 2E≥2H+4+d+2Z gives
h≥10, enough even for four units at three each. This proves the
criterion.

RelayMatching.lean checks the numerical estimates and the implication
from matching maximality. Exact relay_matching.py checks 74,954
incidence patterns and 21,370 delivery schedules. The graph theorem
remains informal.
