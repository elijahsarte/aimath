# Balanced cyclic interfaces of order sixteen

OpenAI Codex. This calculation uses the rotatable retained core
from `CROSS_EIGHT.md`, now with seven near and seven far vertices
in each factor. It leaves six mass profiles. The graph reduction
below is informal and `corner_sixteen.py` checks the integer cases.

For the right antipodal fiber let `k` be its credit count, `M`
its mass and `e` its ceiling excess. The centered route gives
`16+2e ≤ M ≤ max(15+4k,7+8k)`, and either `M≤15+4k` or
`Z≥2M−7−8k` for the corner pile `Z`. As before `2≤k≤7`.
Rotation and the incidence savings cover `e≤5` for `k≤3`,
`e≤9` for `k=4,5` and `e≤11` for `k=6,7`.

For the remaining cases take every other fiber's credit to be
its maximum deliverable pile at the left root. These independent
deliveries preserve the unsolvability argument, and they include
all lower bounds used in `cycle_credit_full`. The one-pebble
bound and the four-credit route give mass caps 15, 19 and 23
for zero, one and two credits, respectively. In the far layer
the number of credits at each vertex is at most `3−⌊k/2⌋`.
Adjacent far vertices along the cyclic labeling share a near
neighbor. When `k≥3`, a two-credit far vertex cannot be adjacent
to a positive-credit far vertex. When `k≥4`, two positive-credit
far vertices cannot be adjacent. These are the spacing arguments
of the previous cyclic proofs with the maximum credits.

We may choose a new retained core for this part of the argument.
Retain a far vertex with maximum credit and its two cyclic near
neighbors. The omitted incidence graph is a path with six far
vertices and five near vertices. Match five far vertices by
choosing any unmatched far vertex and assigning all other far
vertices towards it along the path. Choose a zero-credit vertex
to remain unmatched whenever one is available.

At `Z≥8` the two-triplet route from `CROSS_EIGHT.md` forces six
zero entries in every matched pair of right fibers. The seven
matching triples of the left interface are disjoint and at most
one can be full. If the right far credit is positive or `k≥4`,
the paired near credit is zero by the local path limit. Otherwise
the near credit is at most one since two credits at a near
vertex solve the target by themselves. The doubled ceiling sum
is at most the sum of those two mass caps plus 32 minus six.
The unmatched vertex saves one if it has zero credits.

The exact replay checks 349 admissible cyclic credit profiles.
This gives aggregate savings of at least 7 when `k=3`, at least
16 when `k=4,5`, and at least 21 when `k=6,7`.
At `Z≥48` and `k≥6`, the rectangle obstruction gives seven
empty left near sites in each of the five omitted right near
fibers. This saves at least four in each near fiber, plus one
in each of the six omitted far fibers.

The remaining profiles are `k=7,e=12,M∈{40,41,42,43}` and
`k=7,e=13,M∈{42,43}`. They lie in the lower-mass alternative,
where the centered route does not guarantee a corner pile. A
new constraint on the seven-credit antipodal fiber, or a routing
argument that can use its spread-out stock, is needed here.

The residual fiber has exactly `2(16+e)−M` odd entries, by
the definition of ceiling mass. Thus it has at most three even
entries. In the balanced hypothesis this applies independently
in both orientations. These two densely occupied antipodal
fibers are a starting point for a joint routing argument.

## Fibers with at most one even site deliver eight

First move every available pair at a near site directly to the
root, leaving its parity. Let `P_r,P_A,P_z,P_B` count the
initial pairs at the root, near layer, antipode and far layer.
The root now has `o_r+2P_r+P_A`, where `o_r` is its parity
bit. A pair at the antipode can add one sendable pair at each
odd far site on its first visit. After these visits, two more
antipodal pairs add one far pair at a chosen site.

If a far site has `q_i>0` sendable pairs, distribute them
between its two near neighbors. Switching one pair from one
neighbor to the other toggles the two final near parities.
The active far sites therefore define edges between near sites.
Inside each connected component these toggles realize every
even parity change, by pairing sites along paths in the
component. The best number of root arrivals from the component
is the floor of half its total stock, namely the original odd
near sites there plus all arrivals from active far sites there.
`corner_odd_fiber.py` compares this formula to exact allocations.

If all sites are odd and `P_z≥7`, activate all seven far
sites with the first seven antipodal pairs. They send at least
seven pebbles to a connected cycle already holding seven, so
they add at least seven to the root. If `P_z<7`, choose
distinct odd far recipients and put `Q=P_B+P_z`. When `Q>0`,
the active components yield at least `⌊Q/2⌋+1`. For one active
edge the two near stocks give this directly. For two or more
active edges, the number of occupied near sites less the
possible odd residuals is at least two. The all-odd profiles
have at least twelve pairs, and the local root contribution
makes the total at least eight.

With exactly one even site there are at least thirteen pairs.
If `P_z` exceeds the number of odd far sites, visit every odd
far site and pool the remaining antipodal pairs there two at a
time. At least six active edges connect all seven near sites.
If `P_z` does not exceed that number, send its pairs to distinct
odd far sites, again giving `Q=P_B+P_z`.
If the root is odd, each active component contains at least one
occupied near site and yields at least the ceiling of half its
arrivals. If the root is even, all far and near sites are odd.
When `Q≥2` and just one far site is active, send one of its
pairs within the far clique to a dormant odd far site. This
preserves the number of sendable far pairs and activates a second
edge. With two active edges, and all near sites odd, the component
formula gives at least `⌊(Q+3)/2⌋`, whether the edges are adjacent
or disjoint. Three or more active edges give the same lower bound
since the number of occupied near vertices less the possible odd
residuals is at least three. The exact scalar replay checks that
these bounds plus the local root contribution always total eight.

Eight arrivals at the left root solve the product by paying for
the entire right three-edge path. Thus only `(k,e,M)=(7,12,42)`
and `(7,12,43)` survive this argument. They have two and three
even sites, respectively. This is an informal graph proof with
an exact supporting replay.

## Activating all odd far sites closes the last two cases

For `M=42,43` and `e=12`, there are respectively 14 and 15
initial pairs and two and three even sites. Let `b_o` be the
number of odd far sites. Use the antipodal pairs as before,
sending to `min(P_z,b_o)` distinct odd far sites, then spending
two per additional far pair. In this second pass activate as
many even far sites as the available pairs allow. With
`d=⌊max(0,P_z−b_o)/2⌋`, there are
`F=P_B+min(P_z,b_o)+d` sendable far pairs.

If `F≥7`, every inactive odd far site can be activated. As long
as one is inactive, at most six sites hold the far pairs. A site
with at least two pairs sends one within the far clique to the
inactive site, which still has its odd pebble. This keeps the
donor active, creates a new active site and preserves `F`.
Now at least `min(7,b_o+d)` incidence edges are active. The
resulting near graph has at most `c=max(1,7−b_o−d)` connected
components including isolated sites. With `a_o` odd near sites,
the component formula gives at least
`⌊(F+a_o−c+1)/2⌋` arrivals. Indeed the sum of component
stocks is `F+a_o` and each component can lose at most one odd
stock before dividing by two.

For `F<7`, skip the shifts. An active component having no odd
near site uses at least two even near sites. There can be at most
one such component. Summing the floors over it and the ceilings
of the arrivals over the other active components gives at least
`⌊F/2⌋` in total, or `⌈F/2⌉` if there is at most one even
near site. In both cases the exact scalar replay adds the
already available root stock and gives at least eight. This
excludes the remaining profiles.

The balanced order-16 rooted product argument thus closes for
the cyclic interfaces with both far layers cliques. The proof
uses the informal rotations and the routing and counting
arguments above. The Python replay verifies the component
formula on 3,547 finite allocations and checks 27,182 bounded
pair budgets. `CrossOddFiberBudget.lean` verifies the bounded
arithmetic implication under pinned Lean with warnings fatal and
the standard axioms. The graph reduction and parity routing
proof remain informal.
This extends the special family and leaves the unrestricted
Graham conjecture open.

## Clique-free closure of `C_7*` (spanning 128 order-16 factors)

`c_star_higher_orders.py` (exact Python, exit `0`, not Lean-certified)
verifies the clique-free member `C_7*` (`n = 16`, `56` edges, `7`-regular,
`{FLIP, CYC}`-transitive, `min_cod = 2`, all `7` cyclic 4-vertex true
`CrossCore`s at both hubs, spanning `2^7 = 128` `FLIP`-symmetric supergraphs
inside the double-clique `CrossCycle` graph):

- `C_7* - {0}` is `6`-vertex-connected (`min_deg = 6`).
- `corner_sixteen.py` makes **0** `fiber_gain` calls and uses **0**
  within-layer edges (`349` cyclic credit profiles, `6` residuals:
  `(7,12,40..43)` and `(7,13,42..43)`, max `e = 13`, all `pairs_off >= 8`).
- Universal Rules `1+2+3` alone give `min_sv = 14 >= 13`, closing all `6`
  residuals without any clique hypothesis.
