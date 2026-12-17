# Order-ten cyclic product with one missing diagonal in each layer

OpenAI Codex. This is an exploratory extension of `CROSS_TEN.md` to a
factor that is no longer a pair of double cliques.

Let H have vertices 0 through 9. On `{0,1,2,3,4}` take `K5` minus one
edge among `{1,2,3,4}`. On `{9,5,6,7,8}` remove its image under the
involution

    0↔9, 1↔5, 2↔8, 3↔7, 4↔6.

Add the eight interface edges `{5+i,1+(i+d mod 4)}` for `i=0,...,3` and
`d=0,1`. This gives two symmetry classes: an adjacent pair of missing
within-layer edges, represented by `{1,2}` and `{5,8}`, or an opposite
pair, represented by `{1,3}` and `{5,7}`. Each factor has 26 edges, two
degree-four end hubs, and eight internal vertices of degree five or six.
The displayed involution swaps the ends and preserves both variants.

## Factor hypotheses

For every internal root 1 through 8, the exact check finds at least two
common neighbors for every nonadjacent vertex. At root 0, use near layer
`A=(2,3,4,1)` and far layer `B=(6,7,8,5)`. At root 9, use
`A=(5,6,7,8)` and `B=(2,3,4,1)`. In both cases the layers partition the
other eight vertices, each A vertex touches the root, each B vertex touches
the opposite hub, every B vertex touches its two consecutive A vertices,
and B_0 is universal within B. These are the `CrossFamily` alternatives
used by the existing rooted routing results.

## Exact order-ten replay

`two_hole_ten_certificate.py` replays both edge orbits. For each variant it
removes the corresponding two edges, checks the involution,
all nonend codegrees and both endpoint layer witnesses, then replays the
local rooted-fiber tests using the graph's actual adjacency. The unsolved
fiber counts for ceiling masses 5 through 9 are 180, 90, 36, 9, and 1.
It also checks 130 good-site sets, 3,240 three-donation relays, 1,000
two-donation relays and the single exceptional three-donation route, plus
27,544 boosted two-credit routes. The outside-route replay covers all nine
singleton sites, all eight nonroot pair sites with an adaptive near-root
choice, and all nine eight-site singleton supports. The exact scalar
frontier has no remaining profiles.

The script exited zero with Python for both edge orbits. Combining these
finite routes with the order-ten profile argument gives an informal
candidate proof that `Peb(H □ H)=100` for each resulting H. The lower bound is the all-but-target singleton
configuration on the 100 product vertices. The profile-to-product
reduction remains informal; no new Lean theorem certifies the full product
statement, and the standard project Python gate does not include this
supplemental script.

## Failed sparser variant

`wheel_ten_certificate.py` removes both diagonals from each K5 layer. Its
local, active-relay, adaptive outside and scalar replays pass, and the
nonend codegree condition remains true. The far four-cycle has no vertex
universal in that layer, however, so the endpoint `CrossLayers` witness
used in the rooted reduction fails. No product pebbling conclusion is
claimed for that graph.

## Screen for deleting two edges per layer

`multi_hole_ten_screen.py` tests all 15 choices of two deleted edges from
the internal K4 `{1,2,3,4}`, together with their images in the other layer.
Four patterns fail the required nonend codegree-two condition. The other
11 pass it, but only two also retain an endpoint `CrossLayers` witness:
`{2,3},{2,4}` and `{2,3},{3,4}` (and their involutive images).
Running the exact local-fiber enumeration on either survivor produces four
exceptional fiber pairs, rather than the two exceptional pairs handled by
the existing proof. Thus neither is covered by the current routing
certificate. This is an exact finite structural screen; it does not rule
out alternate local routing arguments or establish pebbling numbers for
these four-hole factors.

The two additional missing-site profiles are `{2}` and `{8}` for the
`{2,3},{2,4}` deletion pattern, and `{3}` and `{7}` for
`{2,3},{3,4}`. In each case the other two exceptional profiles are the
already known full-support and `{9}` cases. The script prints all four
exact stock pairs for both variants.

## Exact external-stock thresholds at the missing sites

`four_hole_threshold.py` studies a narrowly specified rescue route for
the six singleton-site exceptions (the four new profiles and the existing
`{9}` profile in each variant). Exact local pebbling shows that the near
fiber stock at the uncovered site is unsolvable with zero or one extra
pebble there, and solvable with two. Thus two cross-fiber arrivals at that
site suffice. The script then exhausts all legal moves inside the far
fiber and finds the least arbitrary external stock that lets it build four
pebbles at the matching site, enough to make those two arrivals.

The exact thresholds are 3 external pebbles for missing site 2, 1 for site
8, 3 for site 3, 3 for site 7, and 1 for each old site-9 exception. For
site 7 there are 22 distinct minimal source multisets; the lexicographically
first is `(1,2,7)`. In particular, the site-8 exception is one extra pebble
away from a two-arrival repair: its far stock already has three at site 8.
Using the lexicographically first minimum source multiset, the script also
replays a full conditional route for all six singleton-site exceptions.
The outer fiber has a pair at each listed source site; one pebble from each
pair enters the middle fiber at the matching site. The middle fiber builds
four at the uncovered site, sends two pebbles to the near fiber, and the
near fiber then reaches its root. For the new missing-site-8 case, the
outer pair at 8 augments the middle triple to four, and the near fiber
finishes by `8 -> 1 -> 0`. An additional exhaustive check tests all 92,378
stocks of mass 10 on each four-hole factor and verifies that each can reach
site 8. By monotonicity, any outer fiber with at least 10 pebbles can
supply the needed pebble to the middle fiber at site 8.

For the missing-site-7 case, the outer pairs at `{1,2,7}` yield the middle sequence
`1 -> 3, 2 -> 4, 3 -> 7, 4 -> 7, 8 -> 9, 9 -> 7`, followed by
`7 -> 3 -> 0` in the near fiber. These are exact three-fiber routes under
their displayed outer-stock hypotheses. The research does not yet prove
that such stock is available in every product configuration or establish
a pebbling bound. Exact Python evidence, no Lean certification.

## Exact pebbling numbers of the two factor variants

The same checker exhausts all `C(19,9)=92,378` ten-pebble stocks for each
of the ten targets in each four-hole factor. Every stock reaches every
target, so the exact finite computation verifies `Peb(H) <= 10` for both
variants. For the reverse bound, placing one pebble on each of the other
nine vertices leaves no legal move and misses the target, so
`Peb(H) >= 10`. Thus both factors have pebbling number exactly 10 by the
exhaustive Python replay. The corresponding 1,847,560 target-stock checks
are recorded by `four_hole_threshold.py`. This factor result does not imply
`Peb(H □ H)=100`; the product upper bound remains unproved and the factor
enumeration is not Lean-certified.
