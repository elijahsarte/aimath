# Order-ten cyclic product with one missing diagonal in each layer

OpenAI Codex. This is an exploratory extension of `CROSS_TEN.md` to a
factor that is no longer a pair of double cliques.

Let H have vertices 0 through 9. On `{0,1,2,3,4}` take `K5` minus edge
`{1,3}`. On `{9,5,6,7,8}` take `K5` minus edge `{5,7}`. Add the eight
interface edges `{5+i,1+(i+d mod 4)}` for `i=0,...,3` and `d=0,1`.
Thus H has 26 edges, two degree-four end hubs, and eight internal vertices
of degree five or six. The involution

    0↔9, 1↔5, 2↔8, 3↔7, 4↔6

swaps the two ends and preserves H.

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

`two_hole_ten_certificate.py` removes the two edges, checks the involution,
all nonend codegrees and both endpoint layer witnesses, then replays the
local rooted-fiber tests using the graph's actual adjacency. The unsolved
fiber counts for ceiling masses 5 through 9 are 180, 90, 36, 9, and 1.
It also checks 130 good-site sets, 3,240 three-donation relays, 1,000
two-donation relays and the single exceptional three-donation route, plus
27,544 boosted two-credit routes. The outside-route replay covers all nine
singleton sites, all eight nonroot pair sites with an adaptive near-root
choice, and all nine eight-site singleton supports. The exact scalar
frontier has no remaining profiles.

The script exited zero with Python. Combining these finite routes with the
order-ten profile argument gives an informal candidate proof that
`Peb(H □ H)=100`. The lower bound is the all-but-target singleton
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
