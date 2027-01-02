# Disjoint exit lists force eight extra holes

OpenAI Codex. Informal extension of relay_matching.md. In its
pair condition allow far-layer distance **three** instead of two.

Use the unmatched representatives in relay_matching.md, after
excluding any proposal to an exceptional exit. Suppose two
nonflexible ones x,z have disjoint exit lists. Their original
gateways are g,k, respectively. Among the five short paths from
x, at most one uses g. Every other path must have form

    x → y → a → f → r

with y far and a a listed gateway. Indeed the first step cannot
decrease the distance, so the other three must. All these y
have spares by live_relays.md. Thus each of four paths has an
empty a or f, else it solves for five. These four holes are
distinct by disjointness. None is an exceptional exit, and
none is a far hole. Similarly for z. A shared gateway would
give a common exit since every exit of a listed gateway is
included. Hence the two groups of four holes are disjoint.

Consequently h≥1+E+H+8≥11. On a far path of length three
between x and z both intermediate sites have spares. Relay
the selected token at x through them and through z to k. This
costs five. The original test at z's exit already gives three
units at k for at most six. It does not require the token at
x, and the far spares used for relaying are independent of all
outgoing pairs. The resulting price eleven is affordable. In
fact any occupied far path of length at most five suffices by
the same estimate. Thus disjoint lists are impossible under
the new pair condition. Finish with the common anchor proof.

DistantPair.lean checks the disjoint union count and prices.
distant_pair.py checks 65,610 stock and length cases. The
path classification and graph argument remain informal.
