# Local relay tests for the order-ten double-clique cycle

OpenAI Codex. Specialize the cyclic rooted interface to four
vertices in each layer and take each layer to be a clique.
The left factor retains the CrossFamily hypotheses in
`CROSS_CYCLE.md`. This reduces the frontier at order ten.

`corner_ten_local.py` enumerates fibers of mass at most nine,
with empty root and ceiling mass at least five. It tries every
legal move recursively. Every step decreases mass, so this
decides rooted solvability exactly. The replay keeps the
unsolvable fibers and checks which single additional pebbles
would solve each one.

For a near fiber A and adjacent far fiber B, call a site good
if one extra pebble there solves A. If B already has a pair
at a good site, send one to A. Otherwise, let R consist of
occupied nonroot sites in B connected to an occupied good site
through occupied paths. One extra pebble at a site in R can
relay to a good site and then enter A. At any other nonroot site
two suffice if the site is good or touches R. The extras can
be sent from the corresponding sites in the antipodal fiber.
After removing up to two pairs away from its left root, at
least four of its six or seven original credits remain by
`reserve_pair_off_root`. Four credits send a separate arrival
to the left root of A.

The replay checks that for two ceiling masses summing to at
least 16, every nonroot site admits one of these donations,
and at most two need two pairs. For a sum of at least 15,
at most three sites need two. At excess at least six there
are at least three pairs away from the root, since the mass
is at least 22, the root holds at most seven, and the other
nine sites hold at most one apiece beyond their pairs.
At excess at least eight there are at least five such pairs.
This gives pair savings of five and six, respectively.

For a ceiling sum of at least 14 the two-donation test has
only two exceptions. At most four sites need two pairs in any
other case. At excess at least 14 there are at least eleven
pairs away from the root, so these cases have a donation.
In the first exception A is all singleton on the five remote
sites and B is all singleton away from the root. One pair at
each of two distinct nonroot sites supplies two extras to B,
and two independent routes bring them to distinct far sites
of A with a common near neighbor. The replay checks that the
paths can be chosen disjoint with at most one move inside B.

If the pairs are concentrated at one site, send three extras
there, giving four pebbles at that site in B. From a near site,
move twice into A. From a far site, move once directly into A
and once through another far site whose left near neighborhood
overlaps. From the antipode, choose two adjacent far sites
in the cyclic labeling and send one via each into A. These
routes deliver to the left root of A. At seven credits, three
reserved pairs leave the required four.

In the second exception A is singleton on all eight layer
vertices, while B has one at each left near vertex, three at
the left antipode, and zero at all left far sites. The ordinary
test covers every origin except the left antipode. One reserved
pair there brings the stock at that site in B to four. Send
two to a left far site, then one to a stocked left near vertex,
then across to A and onward to its left root. Thus at seven
credits and excess at least 14 every matched pair saves seven.

## Larger corner piles

`corner_ten_frontier.py` checks the corner fuel needed for
two arrivals at the left root of a far fiber. A shortest
route that crosses to the far fiber first passes through its
left antipode, a far site and a near site, with savings
weights two, four and eight. With two such routes use each
stocked site in their union only once. The replay maximizes
the weighted union over left cyclic edges and then minimizes
over all supports of the required size.

The resulting budgets forbid a far fiber if that delivery
and a direct five-edge arrival use at most the corner pile.
They forbid two adjacent far fibers if both deliveries fit
and they can feed the same near root. They also force the
left near layer of any adjacent right near fiber to be empty
when one far delivery and a 16-cost arrival using one of
those near sites fit. The replay evaluates every far ceiling
profile, fills the required near savings, and chooses the
best retained core. It incorporates the relay savings above.

The two-fiber variant in `corner_ten_pair.py` uses the same
calculation with all shortest paths to the left root of the near
fiber. It drops all stocks outside the matched fibers. Each path
alone needs at most 32 from the corner. Write its exact sufficient
fuel as 32 minus its weighted retained binary stock. The two paths
partition the stocks on their intersection between them, so the
combined sufficient fuel is 64 minus the weight of the occupied
union. The table gives an upper bound on this fuel for each pair
of ceiling lower bounds. It maximizes over 512 possible supports
per fiber and uses all 168 inclusion-maximal path unions.

With at least four antipodal credits no two cyclic adjacent far
fibers have positive credit. At width four, retain a positive far
fiber if present, and leave the other positive fiber unmatched if
there is one. Both matched pairs then have mass at most nine in
each fiber and empty left-root sites. These axis holes also enter
the earlier triplet budget. Maximizing over the choice of the
unmatched fiber and including the two-path table reduces the
frontier to 139 scalar profiles. There are 50 at three credits,
84 at five, and five at seven.

## Closing the seven-credit cases

The five cases all have excess 18, mass 47 through 51, and
39 pebbles at the product corner. A single pebble elsewhere
in the antipodal fiber reduces the direct five-edge cost
from 32 to at most 30. With eight pebbles outside the corner,
the four-edge cost to any left near vertex in a right near
fiber falls from 16 to at most 14. If the outside stock
contains a pair, it can supply a pebble on the required
left path using the clique edges. Otherwise eight of the
nine noncorner sites are occupied and every such path
destination has an occupied predecessor or is occupied
itself in the antipodal fiber. The 81 path checks in
`corner_ten_outside.py` cover these alternatives.

With these savings the only way the four rotations can all
fall short is for each original far fiber to have ceiling
mass seven and each near fiber to have ceiling mass six.
Reserve three pairs from the corner. The certified pair
deletion lemma leaves four of the original seven credits,
which suffice for one arrival at a near fiber's left root.
Move the three reserved pairs into a chosen adjacent far
fiber, adding three pebbles at its left antipode. For each
of the 3,240 possible pairs of near and far local stocks,
the exact replay finds a route to two pebbles at a nonroot
site of the augmented far fiber. Moving one across at that
site solves the near fiber at its left root without spending
any of the four credits. Combining the two arrivals finishes
the product route. The paired replay explores all legal
internal moves that stay away from the left root.

The scalar frontier now has 134 profiles, 50 at three
credits and 84 at five.

## Five-credit cases with larger piles

For four or five credits, choose both omitted matched far
fibers to have zero credit as above. Each matched fiber has
mass at most nine. When the ceiling sum is at least 15,
the exact search shows that two extra pebbles at the far
fiber's left antipode suffice to deliver an arrival to the
near fiber's left root. The search checks 1,000 pairs.
With three extra pebbles, the claim extends to ceiling sum
14. The only exception to the single-transfer test is a near
fiber with one on each remote site and a far fiber with one
on each nonroot site. Send two from the augmented left
antipode to consecutive far sites in the far fiber. Each
can send one across to the adjacent near fiber at its own
left coordinate. Both then feed the shared left near
neighbor in that fiber and give one at its left root.

These donations cost four or six at the corner. A separate
five-edge route must pay for the second arrival. The direct
route uses stock in the antipodal fiber at the left root,
near site and far site, weighted eight, four and two. For
a proposed upper bound on its saving, the replay enumerates
the root count and four near counts. The constraints on
each far count then follow from its two cyclic neighbors.
Given the required number of odd sites, round each cap down
to the required parity and maximize the total stock. The
result is an upper bound on the outside mass if no direct
route beats that saving. `corner_ten_outside.py` compares
these maxima with independent enumeration through saving
eight. The other option is to rerun the earlier pair and
parity budget after setting aside two corner pairs. If four
root credits remain, they pay for the second arrival.

Two matched pairs now save at least twelve for the
two-donation case, or fourteen for the three-donation case,
whenever their respective second arrival is affordable.
The exact replay leaves 75 profiles. Fifty have three
credits. The 25 five-credit profiles all have at most three
pebbles at the corner.

## Closing the small-pile five-credit cases

For either remaining excess, five or six, the antipodal
fiber has at least 20 pebbles and its left root has at most
five. There is a pair at a nonroot site. Reserving it leaves
four rooted credits, enough for one arrival at the near
fiber's left root. If a matched pair of zero-credit fibers
both have ceiling mass nine, they are both singleton off
their roots. Send the reserved pair into the far fiber at
its own coordinate. The existing singleton sends the added
pebble across into the near fiber, where it follows an
occupied path to the left root as a second arrival. The
first arrival may use the other cyclic far neighbor.

Thus the two zero-credit matched pairs each save at least
three units, covering excess six. The only remaining order-ten
profiles are the 50 with three credits.

The supplemental `verify_cross.py` audit subsequently passed
all 73 modules and 143 named theorem reports, with source and
compiled prerequisite integrity checks. It used the existing
pinned Lean dependencies. The order-ten local Python replays
above are separate from that Lean audit.

## Three-credit routes using neighboring far fibers

At three credits the retained core can be chosen by comparing
all four rotations. To compute its saving, enumerate the
four far credit counts and ceiling masses. Bound each near
ceiling mass using both adjacent far fibers, including the
gateway charge and the stock holes on both edges.

The corner and outside stock can fund two deliveries at the
left root of the antipodal fiber for a base cost of 16 along
a three-edge path. The outside-stock test applies to this
path with the same weights eight, four and two. If one of
the two far neighbors of a near fiber has a credit, send
the two root deliveries there. Combining with its existing
credit gives one arrival at the left root of the near fiber.
This can combine with any of the following independent
routes when their corner budgets fit.

* Give two donations to the other far neighbor. Its stock
  has mass at most 15 since two adjacent far fibers cannot
  include both a two-credit fiber and a positive-credit fiber.
  If its ceiling mass plus that of the near fiber is at
  least 16, the exact check finds a nonroot site with a pair
  that can be moved across to solve the near fiber.
* Give one, two or three donations straight to the near
  fiber. They cost four, eight or twelve at the corner.
  The receiving fiber has no root credit. The exact replay
  caps its ceiling mass at eight, five or four if the boosted
  stock still cannot deliver.

If the near fiber itself can deliver a credit, either far
neighbor can supplement the two original root deliveries by
receiving one, two or three donations. Apply the same boosted
ceiling caps in the far fiber, now with donations costing
two, four or six. Finally, any adjacent pair of far fibers
that can both receive sufficient corner stock for two root
deliveries would solve the product. This needs three, four
or five donations for a zero-credit far fiber with ceiling
mass nine, at least seven, or at least six, respectively.
A far fiber with two credits needs no donation. The bounded
stock checks for these rules are in `corner_ten_active.py`.

The final replay has no remaining profiles. The active-fiber
certificate checks masses 7 through 15 and ceiling masses 7
through 10, with root stock below two. It finds 130 distinct
lists of good sites and no unresolved relay cases. A companion
replay checks 27,544 boosted two-credit routes. The small excess case e=3
uses the equality relay from `CROSS_TWELVE.md`. At width four
the best rotated saving is at least two. Equality forces all
four far ceiling masses to be ten and all four near ceiling
masses to be nine, by the same alternating-path incidence
count. The singleton and reserved-pair arguments then apply.

In particular, form the ten-vertex graph with two five-vertex
cliques and a cyclic interface through four vertices of each
clique, leaving one end vertex in each clique. The product of
two copies has pebbling number 100. At two end targets apply
the rooted argument above. At other targets apply the
codegree-two route, swapping the factors if needed. The exact
local replay checks the codegree at every nonend vertex and
an automorphism exchanging the ends. The lower bound is the
singleton configuration with the target empty. This is an
informal graph proof with exact Python certificates for its
finite reductions and with separately verified Lean routing
lemmas.
The finite tests and graph deductions have different scopes.
The checks certify the scalar profile enumeration and the
bounded local configurations. The deduction for the whole
product is informal.

The order-ten scripts were rerun after extending active-fiber coverage to
mass 7 through 15 and ceiling mass 7 through 10. Both the active relay
replay and complete scalar frontier passed. The full exact project gate
`python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_python.py`
then exited zero with the existing Lean toolchain on `PATH`. The established
ordinary Lean build log separately records 36 modules and 174 named results
with source integrity; no Lean source changed in this local-graph advance.
