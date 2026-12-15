# Pentagon reserve inequalities

Write the cycle as t-a-i-j-b-t. The base has order n, ordinary
threshold p at r and the odd double-delivery condition at p.
For a configuration of size at least 5p+d, consider the following
scalar relaxation. Use x,y for ceiling masses at i,j and a,b for
ceiling masses at the corresponding adjacent layers. Let u,v be
the pair counts at i,j.

* The direct transfer to the three centered layers requires x+y>2p+d
  for failure. Removing one ear at a time requires x+a>p+d and
  y+b>p+d. Gateway charges cap both arm sums at 2p.
* On the first arm require a≤p, u≤x≤u+n. If u+a≥p, withdraw p−a
  pairs from i to its gateway. With x+y>3p−a the remaining prism on
  i,j has ceiling mass above 2p. Two at (r,i) pay one at (r,a),
  and the gateway has at least p other pebbles. Thus impose
  u+a<p or x+y+a≤3p, and likewise on the other arm.

PentagonBarrier.lean proves the exact feasibility threshold for
these scalar inequalities when n≤p. They have a solution precisely
for d < max(⌊2p/3⌋, n−1). These abstract integer witnesses are
neither graph configurations nor counterexamples. The separate
pentagon_budget.py checks the projection at 13,104 inputs and
enumerates 11,968 threshold cases through p=32.

## Graph theorem

LateralReserve.lean implements the reserved withdrawal and prism
delivery using disjoint parts of the stock. PentagonCost.lean forces
the ear inequalities. PentagonReserve.lean combines them to prove
ordinary rooted sufficiency at 5p + max(⌊2p/3⌋,n−1) for a spanning
pentagon. The same argument permits n in this formula to be replaced
by the larger odd-pile count of the two far layers. The base ordinary
and odd hypotheses are required. All three files passed strict direct
Lean checks, with only the standard axioms. This is a strict improvement
on 6p for p≥1 and n≤p but leaves a gap to 5p in general.

## Projection with pair replenishment

PairTopUp.lean chooses transfers from j into i that raise the pair
count at i to exactly k if its initial count is at most k and
the size at i plus the pair count at j is at least 2k+n. Each
coordinate receives only as many pebbles as its chosen pairs need.
This gives a second delivery test via lateral_top_up.

RelayBarrier.lean verifies the scalar model in which either
x+y+a≤3p or x+y+2a+u≤4p, with the symmetric alternatives at j,
the ear tests, and x+y+a+b+u+v>4p+d. For n=p the model has
solutions precisely when d<⌊3p/4⌋. The witness uses q=⌊3p/4⌋,
x=2p−q, y=2q, a=2q−p, b=p−q, u=p−q and v=2q.
This is a statement about inequalities. The independent Python
projection in relay_budget.py checks 25,704 arm cases and the
two sides of the threshold through p=80.

## Graph refinements

PentagonRelay.lean gives an initial bound 5p+⌊4p/5⌋ by combining
the two orientations. PentagonMass.lean and PentagonCombined.lean
use the target stock and the neighboring pair counts to obtain
5p+⌊3p/4⌋. PentagonFeed.lean also moves all available pairs from
one far layer into its gateway before estimating the target stock.
Using that inequality in the mixed case improves the bound to
5p+⌊5p/7⌋ in PentagonSeven.lean. These results passed direct Lean
checks with the standard axioms. They retain both base hypotheses.
LateralSpare.lean separately verifies that an expensive layer can
supply its neighbor with one rooted pebble plus its ceiling excess
minus one in arbitrary pair transfers.
