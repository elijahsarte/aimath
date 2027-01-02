# One alternate exit per unique source

OpenAI Codex. Informal prism theorem. Let n suffice on a graph of
order n and r have eccentricity at most three. Keep the five short
paths hypothesis at far vertices with a single gateway. For every
far x with a unique shortest route via exit e, suppose there is a
far neighbor y adjacent to two distinct gateways having just the
same exit f≠e. Then 2n suffices at the prism root.

In particular there is no need for a common pool or weights. This
covers weighted_exits.md since one exit never carries half the
weight there. Use the small cases and selected tokens of that
argument. As before there are W=2H+4+T selected local tokens
at exceptional emitters and the sum of doubled nonexceptional
deficits d is at most T. At most two selected tokens have the
same own exit. By early termination h≥5+E≥7+H.

## Group by intermediate before choosing an exit

Assign one permitted intermediate and destination to each selected
token. Group tokens by intermediate y. If any proposed destination
there is nonexceptional, choose one such destination for the
whole group. All donors are external to its test. The two offered
gateways depend only on y and this choice. With t tokens there
and vacancy indicator v, obtain floor((t+1−v)/2) transfers.

Otherwise all proposed destinations at y are exceptional. If y
is occupied, send one donor to its proposed destination, which
is external. If y is empty and t≥3, take three donors. For at
least one of their first two destinations two of the three donors
are external. Otherwise the third donor's own exit equals both
destinations, and the first donor's own exit equals the second
destination, contradicting externality of the first proposal.
Send two such donors through y. Either case solves by the
exceptional landing argument of pair_cover.md. Indeed the price
is at most nine or ten respectively and in the latter case H≥1.
The only groups discarded have at most two tokens at a vacancy.

Thus with Q total transfers into nonexceptional branches we have
W≤2Q+2H. For some branch its transfer count q satisfies 2q>d
since 2Q≥T+4. Use only this branch's test. Direct arrivals and
outgoing pairs of all relay sites can be dispatched before using
their remaining spares.

## Tight capacity still permits a split

If the exit is occupied, q≥2 gives price nine. For q=1 we have
d≤1 and R≥m+1 by the deficit identity. Thus all gateways have
one unit after direct receipts and one transfer suffices.

For an empty exit the price estimates of weighted_exits.md need
only a forced augmented delivery. Here the earlier sufficient
inequality 2q>d+2 has been relaxed. In failure of any assignment
we would have R+q+2b≤m+2, where b indicates a frozen output.
Since 2R+d+2b=2m+2+J and 2q>d, necessarily b=0 and R+q=m+2.
Equality requires one emitter of stock three with all other
gateways at stock one. Redirect any one transfer to its second
choice. If it leaves the emitter, both endpoints now have two.
If it leaves a singleton, its destination either becomes a second
emitter or reaches four. This proves existence of a delivery.

For clarity, the prices with 2q>d still work as follows.
At d≤1 use the low deficit observation. For d≥2 we have at least
two transfers. At d≤3 use the direct emission or two nonempty
choices. At d=4,5 we have at least three transfers, enough for
the price fourteen argument if there is at most one empty gateway
after receipts, as is forced in the absence of a direct emission.
The a=0, a=1 and universal prices use the same constructions.
In the last case a=2,d=6,H≤1,h≥12 from WeightedExits.lean,
we now have q≥4. The short cross transfers in weighted_exits.md
show that each occupied intermediate has at most two selected
donors and each vacant one at most four. Thus occupied sites give
at most one transfer each and the at most one vacancy gives at
most two. Two first transfers are available as needed for price
fourteen. This completes the proof.

LocalOffers.lean checks the numerical and three-donor steps.
Exact local_offers.py checks 4,441 augmented tests and 2,000
donor triples with specified first two exits. The graph proof
and prism reduction are informal.
