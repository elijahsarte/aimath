# An order-twelve limit of the antipodal fiber method

The product arguments below retain the `CrossFamily` hypothesis
on the left factor from `CROSS_CYCLE.md`. They concern the
distinguished pair of roots with cyclic interfaces and rotatable
cores. An all-roots conclusion also needs coverage of the other
targets, as described in `CROSS_EIGHT.md`.

OpenAI Codex. On the five-by-five cyclic interface, put five
pebbles at the antipode, fifteen at one far vertex, one at every
other far vertex and every near vertex, and zero at the root.
This has mass 29 and ceiling mass 20. The integer distance
weights 8, 4, 2 and 1 at successive distances from the root
give total weight 63. Every legal move weakly decreases this
weight, so eight arrivals at the root are impossible.
`corner_twelve.py` replays seven legal arrivals. This certifies
the rooted reach of the fiber exactly when the far layer is
a clique. Extra clique edges within the near layer do not
invalidate the weight bound.

The vector has `k=7,e=8,Z=5`. It shows why a universal
eight-arrival claim for this fiber would fail. It also suggests
using stock shared with the other fibers. In the two-triplet
route the cost of sending one pebble from `(y,w)` to `(y,b)`
is two at `(y,w)`. If that site is already occupied, one
additional pebble suffices. For two occupied sites of this
type, the route then uses only four from the common corner,
plus the six triplet stocks. The two sites in the antipodal
fiber are disjoint because the left matching is injective.

In the explicit fiber above, every far vertex has positive
stock. Hence at most one of the five left matching triples
can be full in any matching pair of other right fibers.
The four holes force three units of saving when the right
credits are seven and both paired fiber masses are at most
eleven. The three omitted pairs therefore cover its excess
of eight. Thus the fiber obstruction does not persist under
this coupled product argument. Extending the coupled stock
argument to all remaining order-twelve profiles is open.

## Coupled occupancy and axis savings

The Python replay `corner_twelve_frontier.py` applies the
coupled rule to bounded profiles, assuming both far layers
are cliques. Each left matching triple has a corner cost
of zero, two or four according as `(y,w)` has at least two,
one, or zero pebbles. If two occupied triples have total cost
at most the corner pile they solve the product. The largest
set that can be full therefore consists of the most expensive
triples, stopping when adding one would make its two cheapest
members affordable. For a pile of at least 28 the four-site
square argument instead forces five holes. The exact replay
also bounds how concentrated the left far pairs can be using
the known maximum of `k` rooted deliveries.

Four existing left-root arrivals in the right antipodal fiber
force every `(r,a)` in the right near layer to be empty. Six
force every `(r,b)` in the right far layer to be empty. Otherwise
route one pebble to a stocked near site or three to a stocked
far site and solve. These axis holes are disjoint from the
triples and add to the paired ceiling savings. The rectangle
rule adds further holes at corner piles 48, 56 and 60, using
distances four, three and two along a shortest route.

Combining these tests with the single-fiber credit bound leaves
140 scalar `(k,e,M,Z)` profiles in the replay. There are 21 at
`k=3`, six at `k=5` and 113 at `k=7`. These are survivors of
necessary scalar conditions. The replay makes no assertion that
any surviving profile extends to an unsolvable product.

## The three-credit cases force a relay

All 21 remaining cases at `k=3` have excess four. Suppose the
deletion savings fail to cover four. Some far fiber is active
in the ceiling count since otherwise the four deleted far
fibers pay the excess. Retain an active far vertex. Along the
path of four omitted far vertices give each weight zero, one
or two according as its ceiling mass is below, equal to, or
above twelve. The weighted incidence proof gives savings at
least three. For equality the endpoints of this path each
have weight one, since they are the only omitted far vertices
that touch the two retained near vertices. Every internal
near vertex is incident to total weight zero or two. Starting
from either end forces all four weights to be one. The retained
vertex is also active and cannot be heavy since it shares a
near neighbor with an active vertex. Hence every far fiber
has ceiling mass exactly twelve.

Each adjacent far fiber can produce one at the left root.
Combining it with two of the three credits from the antipodal
fiber gives an arrival in the corresponding near fiber.
Therefore every near fiber has mass at most eleven and its
left-root site is empty. Any near ceiling mass at most ten
would pay the extra unit by choosing a core that deletes that
near fiber. Consequently all five near ceiling masses are
eleven. At mass at most eleven, with only eleven eligible
sites, this forces each near fiber to be exactly one at every
site other than the left root.

Fix a right near vertex and its two cyclic far neighbors.
If one of those far fibers contains a pair, move it into the
near fiber at the same left vertex. Follow a simple left path
to the root, picking up the occupied sites along the way.
At the same time send two antipodal credits to the other
far fiber, combine them with its local credit and send one
more to the same target. Thus no far fiber contains a pair.
Since its ceiling mass is twelve, each far fiber is all ones.

The antipodal fiber contains a pair away from the left root:
its mass is at least twenty, its root count is at most three,
and eleven singleton sites could only add eleven. Reserve
one such pair. Removing a pair away from the root reduces
the deliverable root pile by at most one. To see this, follow
an original sequence with a deficit of two at the removed
site. Skip the first move out of that site, which changes
the deficit to one at its destination. If a later move
needs the missing pebble, skip it and track the deficit at
its destination instead. If no departure was skipped, the
deficit stayed away from the root. In either case at most
one rooted arrival was lost.

`PairStockDeletion.lean` checks this principle for arbitrary
legal move sequences. The standalone pinned Lean check passed
with warnings fatal and all three theorem reports used only
the standard axioms.

The remaining antipodal stock can therefore deliver two
root credits. Send these to one of the two far neighbors
and use its root singleton to reach the near fiber's root.
Send the reserved pair at its own left vertex to the other
far neighbor. Its singleton and the near fiber's chain of
singletons give a second arrival at the same near root.
The last move solves the target. This informal relay argument
rules out the entire three-credit part of the scalar frontier.

## The five-credit cases fail at equality

In the six remaining profiles with `k=5`, the excess is
twelve and the corner has at least 37. Retain a maximum-credit
far vertex. At most one positive-credit far vertex remains
among the four deleted ones, by cyclic spacing. Match three
of the deleted far vertices to the three deleted near vertices,
leaving a zero-credit far vertex unmatched.

Each matched pair includes a near fiber of mass at most eleven.
The far cap is eleven if its credit is zero and fifteen
otherwise. At least five holes are forced in the matching
square slots by the 28-pebble route, plus the empty left-root
site in the near fiber. Each zero-credit pair saves at least
four, and a positive-credit pair saves at least two. The
unmatched far fiber saves one. This already covers the excess
if every matched far fiber has zero credits. If there is one
positive-credit pair, it must save at least three, as follows.

Suppose that pair saves exactly two. The doubled ceiling sum
is 44. Equality in the ceiling estimate requires both fibers
to attain their mass caps and have only odd positive entries,
with exactly six holes. Five lie in the matching squares and
one is the known axis hole in the near fiber. The five square
holes project to a cover of every edge of the left cyclic
interface since the 28-pebble route can use any edge there.
A vertex cover of size five in this ten-cycle must alternate.
Indeed each selected vertex covers two edges and no edge can
be covered twice. Thus the holes project either to every
left far vertex or to every left near vertex.

At a pile of 37 the two six-edge middle-stock routes along
each square additionally require the hole to be at its
far-far or near-near corner. These are the common points of
the two triples `(y,b),(y,a),(x,a)` and
`(y,b),(x,b),(x,a)`. If every hole is near-near, the far
fiber is all odd at twelve vertices, contrary to its odd
mass of fifteen. If every hole is far-far, the far fiber
has stock only at the two ends and the five left near
vertices. The root already holds at least one. Any pair
at a near vertex, or another pebble at the root, would give
two deliveries. Thus all eight pebbles beyond the seven
occupied sites would have to lie at the left antipode.
Nine there suffice for one additional delivery along a
three-edge path. This again contradicts the limit of one.

The positive-credit pair therefore saves at least three.
This reaches total savings twelve and rules out the six
five-credit profiles. The graph deduction is informal.

## Seven credits and the remaining excesses

Each near or far fiber has mass at most eleven, since
one local credit would combine with the seven antipodal
credits to solve. Their left-root sites are empty. Hence
ceiling mass eleven forces exactly a singleton at each of
the other eleven sites. If an adjacent near and far fiber
both have that ceiling mass, reserve a pair at a nonroot
site of the antipodal fiber. Its mass is at least 28 and its
root count at most seven, so such a pair exists. After
removing it, at least six rooted credits remain, of which
four can send one to the near fiber's left root. The reserved
pair can enter the stocked far fiber, cross to the stocked
near fiber at the same left site, and relay another pebble
along the near fiber to its left root. This would solve.
Every adjacent pair therefore saves at least three units.
Three paired and one unmatched far fiber save at least ten,
which covers the remaining small excesses eight and nine.

There is a stronger far saving at corner pile 40. If a far
fiber has ceiling mass at least ten, it has at least nine
odd entries since its mass is at most eleven. Its root is
empty, so at most two nonroot sites are empty. In the left
cyclic matching at least three edges have both endpoints
occupied in that far fiber. For any two such edges `y~x`,
four at the corner send one pebble through
`(y,w),(y,b),(x,b),(r,b)`, using one existing pebble at each
of `(y,b),(x,b)`. The two routes use distinct stocks, so eight
from the corner deliver two at `(r,b)` and then one at the
adjacent `(r,a)`. A separate pile of 32 at the corner pays
for a second pebble at `(r,a)` along a five-edge path.
The resulting target delivery is forbidden. Thus every far
fiber saves at least three whenever the corner holds 40.

At 40 or more the square and axis count saves at least five in
each matched pair. Three such pairs and the unmatched far
vertex save 18. At 48 the near rectangle instead gives at
least four for each of three omitted near fibers, while all
four omitted far fibers still save three, for a total of 24.
The exact replay verifies that these budgets cover the
remaining large excesses. With the earlier three- and five-credit
deductions this closes all 140 scalar cases, and hence the
balanced order-12 cyclic case with the stated clique
hypotheses. The full graph argument is informal.
`corner_twelve.py` separately replays the 40-pebble route.
`FarFiberStock.lean` proves the four-pebble delivery and the
composed 40-pebble route. The targeted Lean 4.37.0-rc1 check
passed with warnings fatal and only the standard axioms.

The standard `python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_python.py`
gate exited successfully using the existing toolchain on PATH.
The supplemental Cross audit is a separate check.

## Clique-free sparse extension: `C_5*` (`pentagram_30`, 30 edges, 5-regular)

`c5_star_twelve_certificate.py` drops the clique hypotheses on both layers
of `base_12` (40 edges) by deleting the cyclic 5-cycles `(1,2),(2,3),(3,4),
(4,5),(5,1)` and their `FLIP12` images `(6,10),(10,9),(9,8),(8,7),(7,6)`,
leaving the 30-edge, 5-regular, `{FLIP12, CYC12}`-transitive graph `C_5*`
(each layer is a pentagram `K_5 \ C_5`).

- **Exact census (`1,024` `FLIP12`-symmetric within-layer deletions of
  `base_12`)**: `182` satisfy internal nonend codegree `>= 2`; exactly
  **`32`** retain all `5` cyclic 4-vertex true `CrossCore`s (Lean
  `TwoWays` definition), and `C_5*` is a spanning subgraph of **all `32/32`**
  (including `base_12`). Thus by spanning-subgraph monotonicity, `C_5*`
  covers all `32` simultaneously (`Peb(H) = 12` by `CrossFamily.sufficient`).
- **Structure**: `CrossLayers` (no universal vertex in `B`) at both hubs,
  internal nonend codegree `>= 2`, all `5` cyclic 4-vertex true
  `CrossCore`s at both hubs, `min_deg(C_5* - {0}) = 4`, and
  `4`-vertex-connectivity of `C_5* - {0}`.
- **Pair-free lemma**: Exhaustively verified all `8,250` `root = 0, mass <=
  11, L ∈ {9, 10, 11}` stocks containing a pair (`0` unsolvable), so every
  unsolvable `L ∈ {9, 10, 11}` fiber is `0/1`-valued with exact missing-site
  count `|M_X| = 11 - L(X)`.
- **Clique-free `fiber_gain` audit**: All `5` exclusion routes in
  `CROSS_TWELVE.md` (covering the `140` classic profiles) use zero
  within-layer edges. Replacing `fiber_gain(width=5)` with exact
  clique-free `cfg5` leaves exactly **`30`** extra profiles (all at
  `pile ∈ {0, 1, 3}`):
  - `k = 5, e ∈ {7, 8}` (`15` profiles, `pairs_off >= 5, res1 >= 4`):
    closed by Rules `1 + 2 + 3` (`min_sv = 9 >= 8`).
  - `k = 7, e ∈ {11, 12}` (`15` profiles, `pairs_off >= 8, res1 >= 6,
    res2 >= 5`): closed by **`PairOnFullNear`** (for any adjacent
    zero-credit far `B` and near `A` with `L(B), L(A) ∈ {9, 10, 11}`,
    `L(B) + L(A) <= 18` via pigeonhole on `M_B ∪ M_A` and
    `4`-vertex-connectivity of `C_5* - {0}`), giving `min_sv = 15 >= 12`
    (with `cap = min(cap, max(8, 18 - L[j]))`).

This gives an informal candidate proof of `Peb(H □ H) = 144` for all `32`
`|c4| = 5` `FLIP12`-symmetric factors with no Lean certification of the
supplemental Python replay.

## Complete clique-free closure of all `182/182` `FLIP12`-symmetric order-12 factors

`order_twelve_all_182_certificate.py` (exact Python, exit `0`, ~13s, not
Lean-certified) extends the `C_5*` closure to **all `182/182`**
`FLIP12`-symmetric within-layer edge-deletion subgraphs of `base_12` with
internal nonend codegree `>= 2` (out of all `2^10 = 1,024` deletions):

- **Minimal basis**: There are exactly **`24`** inclusion-minimal patterns
  (`8` at `30` edges spanning `32` factors each, including `C_5*`, and `16`
  at `32` edges spanning `16` factors each) covering all `182/182` by
  spanning-subgraph monotonicity.
- **Universal structural properties across all `24/24` minimal patterns**:
  - `FLIP12` involution, `CrossFamily` (`RootCodegree 2` at `1..10`,
    `CrossLayers` at both hubs), and `Peb(H) = 12`.
  - `min_deg(H - {0}) >= 3`, **`3`-vertex-connectivity of `H - {0}`**,
    and `min_deg_B >= 1`.
  - Every pattern has at least one cyclic `(2,1)` 4-vertex true
    `CrossCore`, all minimal 5-vertex true `CrossCore`s have shape `(3,1)`
    (omitting all 4 other `B` vertices), and `B_1`-coverage is `5/5`.
- **Two savings tables**: Across all `24` minimal patterns, the exact
  `pair_savings_om` table collapses to just two tables — `C_5*` (`1` pattern)
  and the common table shared by all `23` other minimal patterns.
- **Exact clique-free `cfg5` frontier (0 uncovered profiles)**:
  - `k = 3, e = 4, pile = 1` (`3` profiles, `re=1, fe=0, ne ∈ {0..2},
    fp=5+ne`): `support = 1` closed on all `24/24` minimal patterns via a
    `B-B` edge transfer (`min_deg_B >= 1`); `support >= 2` delivers `>= 4 > 3`.
  - `k ∈ {4, 5}, e <= 8` (`25` profiles, `min_res1 >= 4`): closed by
    Universal Rules `1 + 2 + 3` (`min_sv = 8 >= 8`).
  - `k ∈ {6, 7}, e <= 10` (`65` profiles): `k >= 6` forces all `L(B_j) <= 11`
    and `L(A_i) <= 10`, giving `min_sv = 10 >= 10` on any `(2,1)` 4-core.
  - `k = 7, e ∈ {11, 12}, pile <= 3` (`14` profiles, `min_res2 >= 6 >= 4,
    min_pairs_off >= 11 >= 2`): closed by `PairOnFullNear` on a `(2,1)`
    4-core (`3*3 + 4*1 = 13 >= 12`), using `3`-vertex-connectivity of
    `H - {0}` and `min_deg(H - {0}) >= 3` (including the 2-empty-site
    `L = 10, mass = 11` case).
  - `k ∈ {6, 7}, 40 <= pile < 48, e <= 18`: `C(0,a)=C(0,b)=0` +
    `pair_corner_block` + `replay_far_route()` on a `(2,1)` 4-core gives
    exact min **`18 >= 18`**.
  - `k ∈ {4, 5}, pile >= 48` (max `e = 17`) and `k ∈ {6, 7}, pile >= 48,
    e <= 24`: on any `(2,1)` 4-core, `corner_block` + `replay_far_route()`
    gives `3*4 + 2*3 + 2*1 = 20 >= 17` (`k = 4, 5`) and `3*4 + 4*3 = 24 >= 24`
    (`k = 6, 7`).
