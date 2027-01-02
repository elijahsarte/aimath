# Four majority exits suffice

OpenAI Codex. Informal prism criterion extending shared_offers.md.
Assume n suffices on the graph of order n, the root has eccentricity
at most three, and far sites having a single gateway have the five
short paths of pair_cover.md. A far site with a unique shortest
path votes for its own exit and for any exit f for which it has
a far neighbor adjacent to two distinct gateways having only exit f.

For every multiset of W≥4 such sites with at most two entries
per own exit, suppose four distinct exits each receive strictly
more than W/2 votes. Then 2n suffices in the prism above the root.
It suffices, for example, that each such site votes for at least
k of a fixed set of N≥4 exits where 2k>N+3. Indeed with at most
three majorities the total there is at most (N+3)W/2. Thus seven
out of ten suffice, with no common exit required.

## Keeping two deficits

In failure let H count vacant far sites as in detour_capacity.md.
At each exceptional branch select exactly 2−J local tokens at the
emitter. Their sources have unique shortest paths as in shared_offers.md.
Their total W is at least 2H+4. Take the four majority exits for
this multiset. Each has L≥H+3 votes. If one is exceptional, discard
its at most two own tokens. More than H remain, so one can transfer
via an occupied intermediate or two via the same empty intermediate.
This solves by pair_cover.md, including its short suffix argument.
The two donors may even be distinct labeled pairs at the same site.

For each majority exit separately pool all its voting tokens as
in shared_offers.md. Now they are all external. There are q transfers
with 2q≥L−H, hence q≥2. For this branch let b indicate blockage by
a frozen output and retain the notation R,m,J of detour_capacity.md.
Its doubled deficit is

    d = 2(m+1−b) − 2R + J.

Every nonexceptional deficit is nonnegative. Summing the charges
as before, **the sum of any two such deficits is at most W−2H−4**.
If 2q>d+2 then R+q+b≥m+3. Thus the augmented branch test must
deliver, since failure requires R+q≤m+2 if unblocked or ≤m if
blocked. Two majority exits cannot both miss this threshold.
Indeed their doubled transfer counts sum to more than W−2H,
whereas their deficits plus four sum to at most W−2H.
This compares alternative tests, so no spare is shared within
a delivery.

## Budget

As in shared_offers.md any occupied majority exit gives a cheap
solution because q≥2. Thus all four are empty. Order their counts
of empty single-exit gateways as a≤b'≤c≤d'. If a=0 use two
transfers at different occupied gateways there. This costs ten,
or nine when H=0 by using a first transfer. The hole count is
at least 1+H+(H+2)+4, sufficient in either case.

Otherwise h≥7+a+b'+c+d'. If h≥14 use any forced delivery at
price at most sixteen. For h≤13 the two smallest counts must both
be one and h≥11. One of these two branches forces delivery. With
q=2 trace the solution at cost at most twelve. With q≥3 use
occupied choices as in shared_offers.md for price at most thirteen.

majority_offers.py checks 272,273 pairs of vote budgets and 715
vacancy profiles. MajorityOffers.lean isolates the arithmetic. The
graph interpretation, charging and prism argument remain informal.
