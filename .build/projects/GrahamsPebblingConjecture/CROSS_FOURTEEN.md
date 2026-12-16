# Balanced cyclic interfaces of order fourteen

OpenAI Codex. Both factors have cyclic matchings with six near
and six far vertices and a clique on each far layer at the
chosen root. Use the right antipodal fiber notation `k,e,M,Z`
from the order-16 analysis. Here choose `k` to be the maximum
deliverable pile in that fiber. The bounds using the centered
construction continue to hold as their right sides increase
with `k`. This lets a stronger routing guarantee rule out a
profile by forcing more than `k` arrivals.

Rotation gives savings 4 for `k≤3`, 7 for `k=4,5`, and 9
for `k=6,7`. For piles of at least eight, match the omitted
right fibers along the alternating path, retaining a maximum
credit far vertex and leaving a zero-credit vertex unmatched
if possible. There are four matched pairs, each with at least
five forced holes from the six left triples. The mass caps
for zero, one and two far credits are 13, 17 and 23. The near
cap is 13 adjacent to a positive far credit when `k≥3`, and
also for any pair when `k≥4`. Otherwise the near cap is 17.
If the mass estimate gives no saving on a pair, use the
nonnegative saving from the earlier two-fiber gateway bound.
The exact cyclic enumeration gives aggregate savings
`5,13,13,17,17` for `k=3,4,5,6,7`, respectively.

At `k≥6,Z≥48`, each deleted near fiber has six empty sites
by the near rectangle route, so it saves four. Each of the
five deleted far fibers saves one, giving 21 in total. At
`Z≥56`, a pebble in the left-near and right-far rectangle
would also solve by a shortest path. Each such site can occur
at step three of a six-edge route, where its weight is eight.
The deleted far fibers therefore also save four each.

Apply the same odd-site analysis as at order sixteen. When
the number of sendable far pairs is at least six, a pair can
be shifted to any inactive odd far site while keeping the
donor active. The component formula applies after these
shifts. If there are fewer than six pairs, at most half the
number of even near sites can be active components with no
odd stock, since every active component has at least two
vertices. Summing the floors for these components and the
ceilings for the others gives the lower bound used in
`corner_fourteen.py`.

The exact scalar replay excludes 58 of 74 mass profiles by
forcing more than `k` arrivals. The 16 remaining profiles
are `(6,10,37)`, and the following with `k=7):

| Excess | Mass |
| ---: | --- |
| 10 | 35–41 |
| 11 | 37–41 |
| 12 | 39–41 |

All remaining profiles are in the lower-mass alternative
where the centered construction supplies no corner pile
bound. However, their excesses are all within the paired-fiber
savings for the corresponding `k`. A pile of at least eight
would therefore already solve under the matched-fiber argument.
The corner must have at most seven pebbles. Replaying the same
odd-stock budget with this cap gives at least eight arrivals
in every one of the last 16 profiles.

This closes the balanced order-14 cyclic case with the stated
clique hypotheses. The Python replay verifies the finite
arithmetic. The counting and routing reductions are informal.
