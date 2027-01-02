# A four-step path in the far layer suffices

OpenAI Codex. Informal extension of distant_pair.md. Use the full
lists and hypotheses in relay_matching.md but allow **four**
far-layer steps between nonflexible sources with disjoint lists.

Split H=A+B, where A counts vacant far sites adjacent to at least
one of the W selected tokens, before removing any tokens. At most
two selected tokens touch each such site by live_relays.md. Thus
the N representatives after discarding these tokens and retaining
one per surviving exit satisfy

    2N ≥ W−2A = T+4+2B.

Form the maximal matching of relay_matching.md. Keep its P matched
representatives reserved, and exclude exceptional offers among
the unmatched as there. Consider any pair x,z of unmatched
nonflexible representatives with disjoint lists. They force
h≥9+E+H by distant_pair.md. They must be four steps apart with
every shortest path having a vacant midpoint y. Indeed shorter
paths and occupied paths solve, and their immediate neighbors
have spares. In particular H≥1 and h≥12.

## A midpoint touches precisely two representatives at distance two

Write the path x,u,y,v,z. If y belongs to A there is an original
selected token with source adjacent to y. Orient the path so that
the token's own exit differs from the final representative's exit,
say z's. Send this token directly to y and x's token via u to y.
Relay through v and z to the emitter of z's exceptional test.
Both tokens are external to that test. The direct donor may be
u or v since it uses a labeled pair separate from the spare.
It cannot be x or z since neither touches a far vacancy. This
costs at most 2+3+2+6=13, within h+2.

If y belongs to B and a third unmatched representative w can
reach y in two far steps, use w instead of the direct donor.
Its intermediate has a spare and is distinct from u and v by
the disjoint neighborhoods of representatives. This costs
3+3+2+6=14, again sufficient. Neither test uses matched reserves.

Consequently each such pair can be assigned a different midpoint
from B. Remove one endpoint of each pair, deleting R≤B unmatched
representatives in all. The remaining nonflexible lists intersect
pairwise. Apply common_anchor.md with the previous matching still
in place. The number Q of assignments satisfies N≤P+R+Q+1.
Since D+2Z≤T and P≤Z, we have 2Q>D. Finish by relay_matching.md.

MiddleHoles.lean proves the accounting, orientation and price
bounds. Exact middle_holes.py checks 23,811 midpoint incidence
patterns with designated endpoints and potential donors. Graph
assembly remains informal.
