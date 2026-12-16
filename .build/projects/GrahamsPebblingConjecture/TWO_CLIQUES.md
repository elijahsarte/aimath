# A sparse diameter-three partner family

Take two disjoint finite cliques with one distinguished vertex on
each side. Neither distinguished vertex has cross edges. Each other
vertex has at least two cross neighbors. Suppose there is a cross
six-cycle such that deleting its six vertices leaves every remaining
nondistinguished vertex with a remaining cross neighbor.

Then the graph is an odd partner at its order at every target. This
is an informal deduction from CrownPartner and PartnerRules.

* At a nondistinguished target, any nonneighbor other than itself lies
  across and is adjacent to both of two distinct cross neighbors of the
  target. Apply TwoWays and ExteriorChain.partner.
* At a distinguished target keep both distinguished vertices and the
  six-cycle. This induced subgraph contains a spanning four-index crown.
  Put each distinguished vertex in the same crown class as the three
  cycle vertices across from it. Pair the distinguished vertices, then
  pair opposite vertices of the cycle. All required edges are present.
  Transfer the crown partner by OddPartner.map. Each exterior vertex
  touches its own retained clique. Each exterior nonneighbor of the
  target has a remaining exterior cross neighbor in the target clique,
  exactly BranchVia. Apply OddPartner.extend_order.

The cliques can have different sizes. In particular any cross six-cycle
works when all nondistinguished cross degrees are at least four.
The distinguished pair is at distance three, so TwoWays alone cannot
handle the graph. The order lower bound and self_bound give equality
for its pebbling number, hence Graham's inequality against any base
with the odd condition at its pebbling number.

On four nondistinguished vertices per side, two_cliques.py checks all
65536 labelled cross matrices. Of the 7343 with minimum cross degree
two, 6713 have this witness, 252 have a six-cycle but no such witness,
and 378 have no six-cycle. These failures concern only this criterion.
Next test a core supporting a spanning eight-cycle of cross edges.

TwoCliques.lean passed standalone Lean 4.37.0-rc1 with warnings
fatal and only propext, Classical.choice and Quot.sound. It formally
certifies the two cross-neighbor case and the residual extension
given a partner core meeting both sides. The six-cycle identification
of the core is still informal.

CrossCore.lean now formally certifies the core identification too.
Label each physical side by a distinguished point and J covered
points with |J| ≥ 3. Require edges from each distinguished point
to its own covered points and opposite-side edges for unequal
covered indices. Swapping sides at covered indices gives a spanning
crown. For three indices the required cross edges form a six-cycle.
The standalone pinned Lean check passed with warnings fatal and
only the three standard axioms. The combinatorial census is Python.

## Two remaining models

The exact cross_minima.py reduction leaves just **two** sufficient
test graphs for all 630 failed masks. There are 90 labelled minimal
failures, 72 eight-cycles and 18 pairs of disjoint four-cycles.
For each mask the program checks containment of a minimal failure,
and canonizes these by permuting rows, sorting columns and allowing
transposition. Integers encode the four bits of a column, so
(3,5,10,12) is the eight-cycle and (3,3,12,12) the pair of squares.

Adding edges preserves the partner conclusion by OddPartner.map.
At covered vertices the cross-neighbor theorem already applies.
Each model has an automorphism interchanging the two sides (reflect
each even cycle through opposite edge midpoints and exchange the
distinguished points). Thus one distinguished target in each model
suffices. Neither remaining partner assertion has been established.

## Base bounds for all 7343 matrices

cross_bounds.py checks both remaining models at the distinguished
target. For each it tests 92378 weak compositions of 10 (one pebble
required), and 167960 weak compositions of 11, replacing every
positive entry x by 2x−1 (two required). Every configuration of
ceiling mass ≥11 dominates one of these minimal configurations.
The recursive search checks legal moves until enough pairs at root
neighbors suffice, with strict descent in total mass. Moves out of
the target are omitted since a successful restricted search suffices.

All 520676 checks passed in Python. Thus both models satisfy the
ordinary and odd bounds at order ten, using the covered-target
criterion for other roots. All 7343 graphs inherit these base bounds.
In particular any pair from the census with at least one of the 6713
partner witnesses satisfies Graham by applying the partner to the
other base. The unresolved partner status of the two models is
stronger than the two base checks. No Lean claim for the searches.
