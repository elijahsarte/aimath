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

## Uniform two-thirds overhead

PentagonThirds.lean proves rooted sufficiency at 5p+⌊2p/3⌋ with
no order term. Write A,B,I,J for the actual stocks at a,b,i,j.
For a failing placement of size at least 5p+d the ear tests give
x+a>p+d and y+b>p+d, while x+y>2p+d.

On the i arm let k=max(0,p−A). If i has fewer than k pairs,
lateral_top_up forces I+y+2A≤4p. Otherwise lateral_reserve
forces x+y+A≤3p. When y>p, lateral_spare also forces I+y+2A≤4p.
The same alternatives hold after reversing the cycle.
If 3d+2≥2p and x≤p then a>d, contradicting either alternative
on the i arm. Thus x,y>p. Adding the two stronger bounds yields
I+J+x+y+2A+2B≤8p. The target with all available pairs from a,b
must have fewer than p pebbles, so I+J+a+b>4p+d. The ear bounds
now contradict 3d+2≥2p.

Direct Lean verification passed for spare_alternative,
pentagon_thirds and pentagon_uniform with the standard three
axioms. The base sufficiency and odd double-delivery hypotheses
are unchanged. The desired bound is still 5p.

## Rows and replenishment in groups of four

RowPentagon.lean verifies a scalar route requiring at most one lateral
move before sending pairs toward the target. With k deliveries, the
four off-target cells contain at most 4k+4 pebbles. RowStock.lean
sums this across the product. For total size S and target layer
stock T, failure forces S+3T+4≤4p+4n.

QuadTransfer.lean handles a nonheavy far layer by replenishing it
from groups of four at the other far layer. PentagonEighths.lean
uses both routes to prove sufficiency at 5p+d whenever 5p≤8d+4.
In particular d=⌊(5p+3)/8⌋ works. All these results passed direct
Lean checks under the same base assumptions.

## Exact deliveries on the chordless pentagon

For an isolated row t-a-i-j-b-t, let A,X,Y,B be the off-target
stocks in that order. First compute the direct reward
⌊(2A+X)/4⌋ + ⌊(2B+Y)/4⌋. Also compute it after one legal move
i to j or j to i, if available. The largest reward plus the initial
target stock is the exact maximum at t.

RowOptimum.lean constructs these routes. RowBalance.lean counts every
directed move, including moves leaving t. Subtract the opposing
lateral counts and orient the remaining difference k. For k even
the direct route dominates. For k odd one lateral move suffices
if its source has a pair. Otherwise a reverse move from its gateway
has already cost enough to let the direct route dominate.
RowExact.lean proves the resulting equivalence for every requested
delivery count, with no bound on initial stocks. All three files
passed strict direct Lean checks. Independently, pentagon_rows.py
tested 10,000 configurations with each off-target stock from 0 to 9
against exhaustive move recursion with an absorbing target.
This row formula allows no moves between different rows.

## Order-sensitive fifths bound

PentagonFifths.lean gives the rooted product threshold
5p + ⌊(p+2n)/5⌋, hence also 5p + ⌊3p/5⌋. Here n is the
order of G. The ordinary and odd delivery hypotheses on G are
unchanged. The pentagon may have chords.

Write q=p+1−x when x≤p. The asymmetric row estimate forces
p+5d+2q+3 ≤ 2n+2B+v in the remaining nonheavy case.
PentagonArithmetic.lean separates the cases where groups of four
suffice, the j arm suffices on its own, or p=3. In the last case
the i layer is all ones. A pair in j away from r uses its matching
singleton to supplement a. The remaining j layer supplies a pebble
at (r,i), which combines with the singleton there. If there is no
such pair, the stack at (r,j) already solves via b.

The caps on the two arms imply 3d+2 ≤ p+T for a failure.
The row bound gives p+d+3T+4 ≤ 4n. Together these imply
5d+5 ≤ p+2n. Direct Lean checks of all four named theorems
passed with propext, Classical.choice and Quot.sound only.

## Sharp ordinary and ceiling-mass demand thresholds

For k≥0, a pentagon with any added chords delivers k+1 pebbles at the
specified target when the size exceeds 4k+4, or when the ceiling
mass exceeds max(4,2k+3). For the ceiling bound, each arm's ceiling
mass is at most twice its direct deliveries plus two. If both arms
are tight, the two far piles are odd and both arms leave a singleton
at the gateway. A lateral move gains one delivery unless neither far
pile has a pair. That last case has off-target ceiling mass at most four.

Both thresholds are sharp without chords. For k=0 put one at every
off-target vertex. For positive k put 4k+3 and one on the two far
vertices. RowOdd.lean, PentagonDemand.lean and PentagonSharp.lean
passed strict direct Lean verification, including the exact lower
witness for every k. In particular p=5 gives ordinary sufficiency
and the odd condition on this base.

## Pairing adjacent rows

For adjacent base vertices, let W be the sum of the four off-target
stocks in the two rows plus four times their target stock. Let N
be the total at the two gateway positions in those rows. There are
simultaneously achievable deliveries k and l to their respective
target positions satisfying 2W ≤ 8(k+l)+12+N.

Each row of positive off-target mass m has a guaranteed quota
⌊(m−1)/4⌋ in addition to its target stock. If the residues after
those quotas sum to more than six, one residue is four and the
other is at least three. A donor with a pair can give it to the
row of residue four, increasing the latter's quota. If the
residue-three donor has only singletons and N<2, both far positions
and one gateway there are occupied. A pair from either far position
of the other row then gives the extra delivery. RowFrame.lean,
RowBridge.lean and RowMatching.lean certify the details.

MatchedPentagon.lean combines this estimate over a perfect matching
of the base graph with the two arm bounds. The rooted product
threshold becomes 5p+⌊(4p+1)/7⌋, under the original base hypotheses.
The order-sensitive fifths bound remains available as well.
These are direct Lean results with the three standard axioms.

## Large rooted partner threshold

LinearPartner.lean and CeilingPartner.lean lift affine single-factor
demand bounds to Cartesian products by gathering independent deliveries
in a common layer. For the pentagon and any rooted partner of order n
with ordinary threshold p satisfying p+3 ≥ 4n, both the ordinary
threshold 5p and the odd two-pebbling condition at 5p follow. No odd
condition is needed in the partner. Both files were rechecked directly
with warnings fatal and only the three standard axioms.

## The equality case for row transfers

If every partner vertex has a neighbor, the condition for both results
improves to p+4 ≥ 4n. In fact, given an arbitrary delivery demand on the
partner with threshold P, the product meets that demand at ordinary
mass 4P+4n−4 for P≥2 or ceiling mass 2P+4n−3 for P≥3.

For ordinary mass use row quota max(0,ceil((m−4)/4)) for mass m.
If total quota is below P, it must equal P−1 and every row has
m=4q+4. A positive-quota row has a pair. Giving it to any neighbor
preserves the donor quota and increases the recipient quota.

For ceiling mass e use zero through four and floor((e−2)/2) above
four. A positive quota costs one unit of slack in e≤2q+4.
Thus failure forces exactly one active row with q=P−1 and e=2q+3.
Every other row has ceiling mass four. The donor has at least seven
pebbles. Sending a pair preserves its quota and raises a neighbor
to ordinary mass at least five. Use P=p and P=2p respectively to
obtain pentagon_partner_step. RowUpgrade.lean, PentagonBoundary.lean
and OddBoundary.lean passed direct Lean checks with warnings fatal.

## Savings from minimum degree

Let the partner have minimum degree at least d and a rooted threshold
P for any fixed demand. Suppose 4n+d+3 < 4P. Then ordinary mass
4P+4n−d−3 suffices on the product. In particular Graham's rooted
bound 5p holds when 4n ≤ p+d+3, without any odd assumption on the
partner. PentagonNeighbor.lean, PentagonImprove.lean and
PentagonDegree.lean certify the following argument.

A row of mass m has quota q=max(0,ceil((m−4)/4)). Call it full
if m=4q+4. With Q the sum of quotas and h the number of nonfull
rows, total mass plus h is at most 4Q+4n. When short by k=P−Q>0
we have Q>n and h+4k≤d+3, hence h+2k≤d+1.

Maintain the latter inequality until k vanishes. Choose a row with
quota at least two. It has mass at least nine. If two neighbors are
full, give a pair to each. After the first transfer the donor still
has mass at least seven, so there is another pair. The donor loses
one quota, both recipients gain one, and h increases by at most two.
If fewer than two full neighbors exist, the invariant forces k=1,
one full neighbor and a full donor. Sending one pair then preserves
the donor quota and finishes. All transfers are actual legal moves.

### Minimum degree and odd two-pebbling

OddStock.degree_bound proves the analogous arbitrary-demand statement.
For a partner of order n, minimum degree at least d and threshold P for
the requested demand, assume 8n+d+2 ≤ 2P. Ceiling mass at least
2P+4n−d−2 suffices. Taking P=2p gives OddStock.degree_graham, both
the ordinary and odd conclusions at 5p whenever p+d+3 ≥ 4n. This
uses only the ordinary rooted threshold p of the partner.

For a row of mass m and ceiling mass E, set s=max(E,min(5,m)).
Credit zero for s≤4 and floor((s−2)/2) otherwise. At s=5 the
ordinary pentagon theorem suffices. Above five use the odd demand
theorem. Write q for this credit and h for the sum of 2q+4−s.
Zero deficit means precisely m=4. Sending a pair from s≥6 to a
zero-deficit neighbor decreases donor stock by one and increases
recipient stock by one.

For positive shortage k=P−Q the size hypothesis gives h+2k≤d+2
and Q≥2n. Equality Q=2n forces h=0 and therefore Q=0, impossible.
A donor of credit at least three has s≥8 and deficit at least one.
Two zero-deficit neighbors permit two transfers, gaining one credit
in total and increasing h by two. If there are fewer, counting the
donor deficit forces k=1, one available neighbor and donor deficit
one. Then s=2q+3 and one transfer preserves donor credit, finishing.

### Finite neighborhood certificates

BlockedRows.certificate, Pentagon.blocked_bound and OddStock.blocked_bound
give sufficient tests using single-source delivery costs. For each i let
cap(i)+1 suffice from i alone for the specified partner demand, and let P
be an ordinary threshold for that demand. For every subset B of partner
vertices, count cap(i) if the closed neighborhood of i contains at most
one vertex outside B. Otherwise count min(a,cap(i)). Write L for the sum
of these counts. Require

    c min(P−1,L) + 4n < T + |B|.

Use (a,c)=(1,4) for product mass T and (2,2) for product ceiling mass T.
The tests apply to arbitrary demand. They require no odd partner hypothesis.

In an unsolved configuration maximize the total quota Q among reachable
states retaining T+sum(deficits) ≤ cQ+4n. This is possible since Q<P.
Here ordinary deficit is the binary miss indicator and odd deficit is
the exact stock deficit. Take B to be the positive-deficit rows. If a
row exceeds a and has two closed neighbors outside B, two distinct open
neighbors outside B allow a double upgrade. If the donor itself is one
of the two, the ordinary single upgrade works, and in the odd case such
a donor is impossible. Each upgrade raises Q by one while adding at most
c to total deficit. Thus Q≤L, contradicting the test. This argument
keeps the initial T fixed even as ordinary moves consume pebbles.

### A degree cutoff with exceptions

DegreeBudget.lean and SparseDegrees.lean give a linear-size test.
For one delivery let cap(i)+1 suffice from i, and use the ordinary
rooted threshold p. Choose d with 4n ≤ p+d+2. Sum cap(i) over vertices
of degree below d and min(1,cap(i)) elsewhere, obtaining L. If
4L+6n ≤ 5p, both product conclusions follow at 5p. Indeed every
blocked vertex has degree at most |B|. For |B|<d the ordinary count
is at most L and the odd count at most 2L+n by doubling each source
cost. Larger sets pass by the global threshold. Lean checked these
conditional theorems directly using only the three standard axioms.

The separate Python check blocked_rows.py uses a path from the root
of length D−1, h additional vertices forming a clique together with
the other endpoint, and l leaves attached to the root. A spanning
tree yields p=2^D+h−1+l. To see this directly, project pairs from
the h tips to the endpoint and pairs from the leaves to the root.
If no pebble reaches the root, the l leaves had at most l pebbles.
The resulting path has weighted sum below 2^(D−1) in units of its
last vertex (greedy collection is exact on the path). Thus original
mass is at most 2(2^(D−1)−1)+h+l. A stack of 2^D−1 at a tip and
singletons on the l leaves and h−1 remaining tips proves sharpness
on the spanning tree. No sharpness on the clique extension is needed.

For (D,h,l)=(5,5,1),(6,13,2),(6,14,2), the thresholds are 37,78,79.
All fail the minimum-degree ratio, and all pass both the degree cutoff
and the exact subset tests. Counts of explicitly checked subsets are
(232,562), (232,1562), (35443,110056) for ordinary and odd respectively.
The example instantiations are arithmetic checks with a written graph
argument. Only the general implications are formalized here.

### Parity-sensitive transfer

ParityTransfer.lean proves that increasing the ceiling mass of i by q
using at most 2q pairs from j is possible if x+2q ≤ u+v. Here x and y
are the ceiling masses at i,j, and u and v their pair counts.
Indeed at each vertex with stocks D,J the available gain is

    ceil((D+floor(J/2))/2) − ceil(D/2).

Twice the gain is at least floor(J/2)+floor(D/2)−ceil(D/2).
Select local gains w totaling q and send min(2w,floor(J/2)) pebbles
at each vertex. The receiving layer gains exactly q and the sending
layer retains the required pair and mass lower bounds.

ParityBudget.lean and ParityMatching.lean combine this with the matched
row bound and the asymmetric row estimate. The new sufficient overhead
d for the same matched partners satisfies 17p ≤ 31d+14. In the nonheavy
case let q=p+1−x, A and B be gateway masses. If the transfer condition
fails, the two row inequalities imply

    3A+4d+5 ≤ 4p+2q,     p+9d+9 ≤ 7A+6q.

Since d+q ≤ A, this contradicts the stated ratio. The previous matching
result remains available. These are direct Lean checks.

### Direct delivery when ceiling gains are scarce

RowCascade.lean, GainTransfer.lean and CascadeMatching.lean improve the
matched result to 8p ≤ 15d+7, preserving the same base hypotheses.
In fact cascade_arm_cap at that ratio no longer uses a matching.

Let F be the exact sum of the local available gains from j to i.
When the i ceiling mass x is at most p, set q=p+1−x. Sending all j
pairs through i and then a gives the row inequality

    v + 2 E(a) + T + 1 ≤ p + 2F + A + n

for any unsolved configuration. Indeed a local pair count exceeding
twice its ceiling gain does so by one and produces a pair at i. If a
is odd, that pair then produces a pebble at the target of this row.
In the nonheavy alternative, x+y+B ≤ 3p and the opposite arm cap
gives T+v ≥ p+d+A−B. Also E(a) ≥ d+q and B+d < p. Substitution forces
F ≥ q. The exact gain transfer now applies, using the asymmetric
bound for the remaining sender mass. Direct Lean checks passed for all
three modules with the standard axioms.

### Partial matchings

PartialStock.lean and PartialMatching.lean extend the cascade result to
a matching leaving u vertices uncovered. The sufficient inequalities
are 8p ≤ 15d+7 and 4p+6n+2u ≤ 19d+18. The unmatched rows use ordinary
independent delivery, costing two extra units in the doubled weight
estimate for each such row. Both proofs passed direct Lean checking.

### Removing the matching hypothesis

PentagonFifteenths.lean proves the bound 5p+d for 8p ≤ 15d+7 with
only the ordinary and odd partner hypotheses. In particular one may
take d=floor((8p+7)/15). No matching hypothesis remains.

CascadeDelete.lean gives the graph reduction. In a nonempty finite set
without isolated vertices, either a vertex can be deleted while keeping
that property or an isolated edge can be deleted. Indeed if deleting v
isolates i then i is a leaf, and deleting i works unless v has no other
neighbor. SupportedStock.lean derives the initial property from rooted
solvability for partners of order at least two by considering a stack
away from the target. The singleton case uses the earlier fifths bound.

CascadeRows.lean proves the matching estimate by induction on this
deletion process. A deleted edge uses pair_route. A deleted single row
delivers its ordinary quota and target stock. If its doubled residual
exceeds six plus the gateway stock, its residual is four and it has at
most one gateway pebble. There must be a far pair. Sending the pair to
a surviving neighbor preserves the donor quota and increases the
neighbor weight by one without increasing its gateway stock. The
induction hypothesis on the modified rows recovers exactly the two
units needed in the doubled bound. These four modules passed direct
Lean checking with warnings fatal and the standard axioms.

### Local overlap of the gateways

JointPair.lean, JointSweep.lean and JointStock.lean improve the
supported-row estimate to W+4 ≤ 4p+3n+L, where L is the sum over
rows of the minimum of the two gateway stocks in that row. Thus
the doubled estimate saves the full sum of absolute differences
between the two gateway stocks. No uniformity hypothesis is needed.
For deletion, a row of residual four with one empty gateway either
uses a gateway pair locally or sends a far pair, preserving L on
the receiving row. For edge deletion the extra case of a full donor
with a gateway pair can likewise be solved locally. Lean directly
checked all three modules with warnings fatal.

### Parity charge and gateway overlap

PentagonSeventeenths.lean gives 5p+d for 9p ≤ 17d+10 under the
same ordinary and odd partner assumptions, with no matching needed.
Equivalently d=floor((9p+6)/17) suffices.

ParityCharge.lean charges the local ceiling gain F against the asymmetric
row bound, obtaining 2v+2a+x+2T+2 ≤ 3n+u+2F+2p where a and b now
denote gateway ceiling masses, A and B their ordinary masses.
GainCeiling.lean sends every j pair to i before applying the gateway
bound, so x+a+F ≤ 2p. Also the sum of local gateway minima is at most
b+A−a. OverlapBudget.lean and OverlapArm.lean combine these estimates.
In the nonheavy case set q=p+1−x as before. Failure of the residual
sender mass condition would imply

    6d+4 ≤ 3p+q,
    3B+11d+7 ≤ 6p+5q,
    11d+5q+6 ≤ 6p+2B.

These force 85d+52 ≤ 45p, impossible at the stated threshold.
The five new modules passed direct Lean checking. The graph-level
conclusion uses only the three standard axioms.

### Two directions and the 12/23 bound

PentagonFraction.lean proves a sufficient rooted product size

    5p + max(floor(p/2), floor((4p+8n)/23)).

In particular 5p+floor(12p/23) suffices. The base hypotheses are
ordinary solvability at p and two-pebble delivery above ceiling mass p.
The five-vertex factor may have extra edges. The general conjecture
still asks for zero overhead and no odd hypothesis.

Let F and R denote the available ceiling gains from j to i and from
i to j. The gateway bounds give x+a+F ≤ 2p and y+b+R ≤ 2p.
BilateralCharge.lean shows that a failed configuration satisfies

    2u+3v+2a+2B+4T+4 ≤ 3n+b+2F+R+4p.

If the obvious independent arm deliveries do not give the local
estimate, both arms have odd remainders and moving a pair from j to i
gives the needed improvement. BilateralBudget.lean and BilateralArm.lean
use both gateway bounds to obtain the arm caps for p ≤ 2d+1.

CombinedCharge.lean proves a different local estimate for using those
caps together. With L the sum of local minima of the gateway stocks,

    2(u+v+L)+3T+3 ≤ 2n+3p+F+R.

The only local obstruction to the straight delivery has empty gateways,
both far pair counts odd and at least one far stock odd. A lateral
transfer toward that odd stock increases the delivery. Combining this
estimate with the joint sweep, both ear tests and both arm caps gives
23d+23 ≤ 4p+8n on failure. CombinedBudget.lean and
PentagonCombinedBound.lean certify that implication. All seven new
modules passed direct Lean verification with warnings fatal.

The accompanying standalone bilateral_check.py checks both local
estimates on 14,400 rows against recursive exact move search. It also
supplies integer primal and dual certificates for the two normalized
row relaxations at ratios 1/2 and 12/23. The witnesses use respectively
20 and 69 rows. They saturate the relaxed aggregate inequalities after
dropping additive constants. They are neither graph configurations on
specified partners nor lower bounds on the product pebbling number.
Progress beyond these ratios needs information missing from the
corresponding relaxations.

### Residuals in matched rows

PentagonMatchedBound.lean reduces the sufficient overhead conditions
for partners with a perfect matching to p ≤ 2d+1 and 4p+9n ≤ 25d+24,
so d=floor(13p/25) suffices. MatchTax.lean and TaxStock.lean charge
one unit only when both gateway stocks are one and the ordinary
off-target residual is at least three. If either row has residual
at most two, the two ordinary quotas suffice for the paired estimate.
If a gateway has a pair in a high-residual row it gives an extra
delivery. Otherwise the joint estimate applies.

With L now the sum of these binary charges, MatchedCharge.lean proves

    2(u+v)+3L+T+1 ≤ x+y+A+B+F+R+p.

MatchedBudget.lean combines this with the bilateral arm bounds.
All five files passed direct Lean checks.

### The 13/25 bound without matching

PentagonScaled.lean gives 5p+max(floor(p/2),floor((4p+9n)/25)),
and in particular 5p+floor(13p/25), without a matching hypothesis.
The proof uses the same partner hypotheses as PentagonFraction.lean.
ScaledFee.lean and ScaledCharge.lean use thirds of a unit. Rows with
one pebble at each gateway get two thirds plus a third when residual
is high. Other rows get at most a third. The price can rise by at most
one third under additional far stock. A full row with positive price
can therefore afford to send one pair to a surviving neighbor, unless
it already meets the estimate or solves an extra unit locally.

A zero-price full row has empty gateways and even far stocks. If the
two far stocks are divisible by four, direct delivery improves the
quota. Otherwise both are two modulo four, so one pair from each far
position can be sent without reducing the quota. EvenDonation.lean,
ScaledSweep.lean and ScaledStock.lean formalize the legal moves and
induction. ScaledBudget.lean and PentagonScaledBound.lean give the
product estimate. All eight files passed direct Lean checking.

### Quarter prices and the 18/35 bound

PentagonQuarter.lean proves the sufficient size

    5p + max(floor(p/2), floor((6p+12n)/35)).

Thus 5p+floor(18p/35) suffices uniformly, and the overhead is at most
floor(p/2) for 24n ≤ 23p. The assumptions on the partner are unchanged.

When both gateway piles equal one, give the row two quarter-units
if both far stocks are zero modulo four, four if both are one modulo
four, and three otherwise. Keep the earlier integer price on all other
rows, now in quarters. A single far arrival raises the price by at
most one quarter. Two arrivals raise it by at most two quarters.

QuarterCases.lean and QuarterRoute.lean address isolated edges. When
a singleton-only donor of residual three has both gateways occupied,
its price is three. If the paired estimate is still deficient, the
other row must be full with price zero. Its even far stocks either
give an extra local delivery or provide a pair at the position of
the donor's far singleton. The latter gives the extra delivery there.
QuarterFee.lean, EvenQuarter.lean, QuarterSweep.lean and QuarterStock.lean
give the resulting induction. QuarterCharge.lean and QuarterBudget.lean
combine this with the arm bounds, forcing 35d+35 ≤ 6p+12n on failure.
The ten modules through PentagonQuarterBound.lean and PentagonQuarter.lean
passed direct Lean checks with warnings fatal.

Standalone price_check.py verifies 4,096 rows per denominator and
integer primal and dual witnesses for both normalized price models.
The thirds witness has 625 rows with overhead 325. The quarters witness
has 455 rows with overhead 234. As with bilateral_check.py these are
sharpness statements for relaxed inequalities only.

### Configuration-dependent half overhead

GatewayProfit.lean, ProfitStock.lean and PentagonProfit.lean certify
another sufficient condition for the same ordinary and odd base. Let
Z count rows with both gateway stocks one and neither far stock above
one. In each row take the larger gateway pair count, raised to at least
one if a far pair faces its own singleton gateway. Let P sum these
credits. The sufficient size is 5p+d when

    p ≤ 2d+1,     2p+3n+Z ≤ 10d+9+P.

In particular d=floor(p/2) works whenever Z ≤ P, including when the
gateway supports are disjoint. Directly sending all pairs from the
larger gateway leaves at most one there. Each pair increases W by two.
If both gateways have at most one and a far pair faces a singleton
gateway, sending it through that gateway raises W by one and clears
the local overlap. Apply the joint sweep to the resulting rows and
use 3d+2 ≤ p+T from the two arm caps. Direct Lean checks passed.

### Iterating the ordinary and odd thresholds

PentagonOddFork and PentagonClosed give a common rooted threshold
P=5p+max(floor(p/2),floor((6p+12n)/35)) from ordinary sufficiency
and odd two-pebbling at p ≥ 2 on n vertices. The next order is at
most 5n. Since n ≤ p and p ≤ 3 floor(p/2), we get 16(5n) ≤ 15P.
Under this invariant the second term in the maximum is at most the
first, and each further pentagon step takes P to floor(11P/2) while
preserving the invariant and both delivery properties. PentagonIterate
passed the standalone Lean check with the three standard axioms.
The updated frontier inventory accounts for 167 staged modules and
396 audit targets including the generated graph results.

### Affine tower bound

For order n and any rooted ordinary threshold b, add j ≥ 1 pentagon
frames on the left. PentagonTower.start and .step give order 5^j n and
ordinary plus odd delivery with common threshold

    P_j = 4·5^j n + 1 − 4^j (4n + 1 − b).

This is an integer identity, also when b exceeds 4n+1. The one-step
rule P ↦ 4P+4N−3 uses ordinary delivery at order N only. For b≤4n
the ratio P_j/(5^j n) stays below four, whereas repeated multiplication
by 11/2 has an exponentially growing ratio. For smaller j use the
earlier bounds when applicable. PentagonAffine separately saves another
d when minimum degree is at least d and 8N+d+2≤4P. Standalone strict
Lean checks passed with standard axioms. These additions are outside
the running 167-module frontier audit. Exact Graham still requires
eliminating the excess over 5P for small P/N.

### Degree savings persist

Start at order n with threshold p and minimum degree at least d such
that 8n+d+2≤4p. Each left pentagon multiplies order by five, increases
the guaranteed minimum degree by two, and sends (p,n,d) to threshold
4p+4n−d−3, preserving the entry inequality. After j steps the saving
over the affine tower is ((3d+2)(4^j−1)−6j)/9. PentagonGrowth,
PentagonSlope and PentagonSaving passed direct strict Lean checks,
including the degree injection, propagation and savings identity.
These are separate from the 167-module audit.

### Simulating the first use of a virtual pebble

VirtualGraham strengthens the ordinary sufficient condition to
4n ≤ p+d+4 where d is minimum degree. No odd assumption. More
generally if 4n+d+4<4p then mass 4p+4n−d−4 suffices. The previous
fill lemma settles every case except Q=p−1 and exactly d holes.
Then every row has mass at least 4q+3 for its quota q. Choose a
row i of quota at least two and provisionally increase that quota
by one. The base solves. A marked pair at i can either be left
alone (one suffices) or used first, since moves from other origins
commute past the reserved pair. Thus the original quotas solve or
we can replace one quota at i by one at a neighbor j. Send two
pairs across to j. Their four-pebble cost lowers the donor quota
by one and the receiver gains one, precisely simulating the move.
VirtualMove, VirtualStock, VirtualDegree and VirtualGraham passed
standalone Lean checks. The previous 167-module audit passed with
396 named results and 64 replay examples before these additions.

## Four occupied vertices

OddFour proves the sharp threshold 4k−1 for k ≥ 2 when the row
contains four distinct singles as a subconfiguration. The ordinary
upper bound needs only the spanning cycle. With no pebble at the
target both near vertices are occupied. The sum of the two arm
weights is at least 4k+1. If direct routing fails, their residues
modulo four must be 2 and 3 or both 3. The crossing options in
stocked_many resolve these cases. On the chordless cycle the row
(0,1,4k−5,1,1) in target-first cyclic order fails by Row.exact_deliveries.
The reserve_many, reserve and sharp_four proofs passed standalone
Lean with warning errors and the three standard axioms. Independently
four_support.py checked 177852 rows for demands 2 through 9 and the
eight lower witnesses. These additions follow the successful staged
audit through VirtualGraham (177 modules, 412 results, 64 detours).

SupportCredit gives the product consequence for arbitrary demand.
If H needs p for that demand and has n vertices, select s rows
of mass at least five containing four distinct singles. Then
4p+4n−2s−3 suffices. In each selected row of mass m we can
deliver floor((m+1)/4), using ordinary sufficiency when the
quota is one. Each other row uses floor(max(m−1,0)/4).
Thus at mass 5p a failure requires 2s+p+3 < 4n.
This conditional reduction passed standalone Lean.

## A third transfer

ThirdGraham proves ordinary sufficiency of 5p when 4n ≤ p+d+5,
where d is a lower bound for minimum degree and p is an ordinary
rooted sufficient bound. ThirdDegree proves sufficiency of
4p+4n−d−5 when 4n+d+5 < 4p. If fill cannot settle the instance,
the score is p−1 and at most one unit of slack remains after
counting holes. Each row therefore has residue at least two
above four times its quota, and at most one has residue two.
For the simulated move, a receiver of residue two needs three
incoming pebbles. Its donor necessarily has residue at least
three and quota at least two, so it can spend six pebbles while
losing only one quota. Otherwise two transfers still suffice.
The small-order case uses TwoWays directly. VirtualThird,
ThirdDegree and ThirdGraham passed standalone Lean with strict
warnings and standard axiom reports.

## Iterated ordinary products

ThirdTower propagates 4n+d+6 ≤ 4b, starting with ordinary
sufficiency b, by replacing (n,b,d) with
(5n,4b+4n−d−5,d+2). ThirdClosed.start and ThirdClosed.step
give after j extensions the sufficient threshold

    b·4^j + 4n(5^j−4^j) − slopeSaving (d+5) j.

The earlier slope_closed identity evaluates the saving exactly.
ThirdClosed.product proves the 5^j b bound whenever
(4n−b)(5^j−4^j) ≤ slopeSaving (d+5) j over the integers.
In particular ThirdClosed.uniform applies throughout the tower
for b ≥ 4n under the initial condition. These statements concern
ordinary delivery. The earlier stronger starting hypothesis and
larger recurrence still give the additional odd guarantee.
All three new modules passed standalone strict Lean checks.

## Local degrees

LocalGraham removes the degree condition at the target and all
its neighbors from ThirdGraham. For the remaining vertices take
any common degree lower bound d. The same inequality 4n ≤ p+d+5
suffices. More generally LocalDegree allows any positive integer
allowances u_i with 4 sum(u_i)+d+5 < 4p. A vertex of degree below
d must solve from a pile of u_i+1. During the filling induction,
a row above its allowance either solves the instance directly or
has enough neighbors. The final virtual move requires no degree
condition. For example a low-degree vertex two steps away may use
allowance three. LocalFill, LocalDegree and LocalGraham passed
strict standalone Lean checks.

## Joint bounds on low-degree rows

SparseDegree replaces individual allowances by a joint bound m
on unsolved base configurations in which every pile of at least
two occurs at a vertex of degree below d. It suffices that the
product size N satisfies both N+d+5 ≥ 4p+4n and N > 4m+4n.
Indeed at every step the projected score exceeds m, forcing a
donor at a vertex of degree at least d unless already solved.

SparseCover supplies m=n+|S|−1 if every low-degree vertex outside
the closed target neighborhood has a common neighbor with the
target in S. A pile of at least two has at most three pebbles,
its chosen common neighbor is empty, and no two such piles can
choose the same neighbor. Count at most one per vertex, subtract
the target and chosen empty vertices, and add two per large pile.
SparseGraham takes d=max(0,4n−p−5), obtaining 5p if
8n+4|S| ≤ 5p+3. These are sufficient criteria. In particular this
last inequality does not handle the general case p=n. SparseFill,
SparseDegree, SparsePairs, SparseCover and SparseGraham passed
standalone strict Lean checks.
