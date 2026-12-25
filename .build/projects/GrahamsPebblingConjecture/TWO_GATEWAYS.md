# Preservation of the odd condition through two common gateways

Suppose p is sufficient at r in G and E>p suffices for two there,
where E counts ceiling halves. Let t be a target of H of order n.
Suppose there are two distinct neighbors u,v of t adjacent to every
nonneighbor of t other than t. The bound np for one delivery follows
from gateway_product. The odd condition also holds at np.

Write e_i for the ceiling mass in layer i. Call layers with e_i>p
heavy and put δ_i=p−e_i for the others. Assume Σ e_i>np.
A heavy layer at t solves twice. Otherwise if e_t=p and there is
another heavy layer adjacent to t, it sends one while t pays one.
A heavy neighbor always sends one by the base odd hypothesis, so
two heavy neighbors suffice as well.

Only heavy layers affect the following case distinction. Call a
nonneighbor other than t a far layer.

* With no heavy far layer, one heavy neighbor w must have
  e_w+e_t>2p. The edge product solves twice by odd_clique.
* With one heavy far layer z, if all heavy neighbors are among
  u,v, the four-cycle t,u,z,v has ceiling mass exceeding 4p.
  Apply odd_clique twice. Otherwise a unique heavy neighbor w lies
  outside the cycle. If e_w+e_t>2p use that edge. Else their
  combined contribution is at most 2p, so e_z−p>δ_u+δ_v.
  Withdraw δ_u pairs of z into u. What remains in z has E>p
  and sends one to (r,u). The original u stock plus the withdrawn
  pairs has mass at least p and gives a second at (r,u). Move the
  pair to t and use the independent w payment.
* With at least two heavy far layers, if there is a heavy neighbor
  use it for one and send two far payments through whichever of u,v
  differs from it. If e_t=p, use t itself and one such pair of
  payments. Otherwise δ_t≥1 and there are no heavy neighbors.
  Let L be the heavy far layers. Then

      Σ_{i∈L}(e_i−p) ≥ δ_u+δ_v+2.

  Designate distinct i,j in L. Each has capacity e−p−1 pairs
  for arbitrary withdrawal, keeping E>p. All other layers in L
  have capacity e−p, since E is at most the pair count plus the
  order of G, which is at most p. Thus one can withdraw δ_u
  pairs for u and δ_v for v. Send one from the retained stock
  of i to (r,u) and one from j to (r,v). Each of these two
  gateways now has a reserved pebble and at least p other
  pebbles, giving a second there. Both can send one to t.

The property holds at every target of any complete multipartite
graph with at least two vertices outside each part. It also holds
when arbitrary edges are added to such a partner. Consequently
one may iterate these factors, alternating with the tree and block
graph factors of ODD_TREE.md. Starting with a base of exact order
satisfying the odd condition, all products with only these multipartite
factors have exact order by the all-singletons lower bound. This
includes the verified prisms, subject to their computational premises.

The ordinary result is kernel checked in GatewayProduct.lean.
The odd argument here uses the kernel-checked clique closure and
the legal withdrawal and completion lemmas in GatewayOdd.lean.
The case distinction is a written proof.

## Shared exterior gateways

ExteriorTransfer allows an arbitrary retained induced core S
containing the target. Require every exterior vertex to have a
neighbor in S and every exterior nonneighbor of the target to
have a common neighbor with it outside S. Then a product bound
q on S gives q+p|Sᶜ| for the enlarged graph under ordinary and
odd base hypotheses at p. In a failure every exterior layer of
cost above p is far. Assign it an exterior gateway. The assigned
gateways are distinct since two heavy layers sharing one solve.
Each assigned pair costs at most 2p and every unmatched layer at
most p. The core receives all exterior pairs via the edges to S.

For a TwoWays core the total is exactly the order times p.
ExteriorNecessary proves exterior_iff, a test for existence of
such a decomposition. Every far vertex needs a common neighbor
with the target. Mark each gateway which is the sole choice of
some far vertex. Each far vertex must either have an unmarked
choice or be adjacent to a far vertex with two unmarked choices.
Necessity follows because no marked gateway can remain in S.
For sufficiency take the target, all unmarked target neighbors,
and all far vertices with at least two unmarked choices. A far
vertex outside this core has a marked gateway, since otherwise
its unique gateway would itself be marked. This equivalence is
for one decomposition with a TwoWays core. ExteriorTransfer can
also be used recursively. ExteriorCost, ExteriorTransfer,
ExteriorCore, ForcedExterior and ExteriorNecessary passed strict
standalone Lean checks, including the product and iff theorems.

## Radius and exact products

ExteriorBase projects the one-vertex product along its second
coordinate to show that passing the forced test gives ordinary
sufficiency at the order. By RadiusOdd the same target has the
odd property. ExteriorExact proves the following consequences.

* Passing at all targets implies pebbling number equal to order.
* Two such graphs have product pebbling number equal to product
  order.
* A graph with diameter at most two and a graph passing at all
  targets satisfy Graham's inequality, with no additional odd
  hypothesis.

These are standalone Lean theorems. They do not settle arbitrary
diameter-two pairs. In particular the pentagon fails the forced
test because the two far vertices each have one sole gateway.

ExteriorSeven supplies a kernel-checked example beyond TwoWays.
Number vertices from zero and use binary neighborhood masks
120, 112, 104, 21, 11, 7, 7. At target 1 vertex 3 can use only
gateway 4. Nevertheless every target passes ExteriorTest, the
graph has pebbling number 7, and its Cartesian square has
pebbling number 49. Direct Lean checked the finite test with
decide and all four named results with standard axioms.

## Recursive transfer

ExteriorChain k permits k successive reductions ending in a
TwoWays core. Depth zero is TwoWays, depth one is equivalent
to ExteriorTest, and taking the whole graph as the next core
allows padding. The induced graph type changes at each step.
ExteriorChain.product proves ordinary sufficiency at order times
the base bound for every finite depth by induction. ExteriorChain.radius
and ExteriorChain.base give the hypotheses for the left factor.
ChainExact allows a different depth for each target. The exact
product theorem and the Graham bound with a diameter-two partner
therefore extend to this family. Both modules passed standalone
Lean with standard axioms.

## Rank certificates

ExteriorRank and ExteriorHeight prove chain_iff_rank. Assign
ranks from 0 through k with the target at zero. Each far vertex
of rank zero needs two distinct rank-zero gateways. Each far
vertex of positive rank needs a gateway of the same rank and
a neighbor of strictly lower rank. Removing the top rank gives
exactly the transfer step, and conversely the exterior of each
step can take the top rank. ExteriorEight uses this equivalence
on the graph with masks 30,97,65,129,129,66,166,88 at target zero.
Ranks 0,2,1,0,0,2,1,0 work. Depth one fails by the forced test.
Thus eight pebbles suffice at zero. This example makes no claim
about other targets. All three files passed strict direct Lean.

### Exact finite searches

exterior_census.py enumerates labeled graphs with target zero by
fixing the target degree and the near and far sets. Edges within
the near set never change the conditions. Weight by the choices
of near set and these unused edges. A missing route of length at
most two excludes any chain. Otherwise search all nonempty pairs
of deleted near and far subsets. Steps deleting only near vertices
can be postponed indefinitely by keeping those vertices throughout.
A nonempty far deletion requires a near deletion. Check the results
at depths zero and one against the forced test.

exterior_order.py instead orders the target neighbors. At each new
gateway add all its incident far vertices having a previously added
neighbor. This constructs a chain starting with the target alone.
Conversely add the rank-zero gateways in any order, then other
gateways by increasing rank. Each rank-zero far vertex is present
by the second of its two gateways. Each later vertex is present by
its designated same-rank gateway since the lower neighbor is already
present. Permuting far vertices gives the multiplicities used here.

Both counts at fixed target give 104687360 labeled graphs at order
eight. Of those, 72727040 pass TwoWays, 30670080 more pass at depth
one and 1290240 first pass at depth two. The independent exhaustive
C++ bit-mask census exterior_all.cpp checked all targets through
order seven. At seven, 136728 graphs pass TwoWays everywhere and
207288 pass the one-stage test everywhere. Counts are exact finite
computations. Lean proves the transfer theorems and selected examples.

## Unbounded depth

For k ≥ 0 take a target, k+2 gateways a₀,…,aₖ₊₁ and a far path
x₀,…,xₖ. Connect each xᵢ to aᵢ, and to aᵢ₋₁ when i>0. Also connect
xₖ to aₖ₊₁. Every gateway is adjacent to the target. There are
no other edges. Assign rank max(k−i,0) to xᵢ and aᵢ, and zero
to the target. This certifies depth k. Conversely for i<k,
the previous gateway and previous far vertex, if present, have
strictly larger rank by induction. Consequently xᵢ cannot have
two rank-zero gateways. It must share rank with aᵢ and use xᵢ₊₁
as lower neighbor. This gives k strict drops. LadderGraph,
LadderStep and LadderExact formally establish the exact minimum
depth and sufficiency of 2k+4 at this target. This lower bound
on reduction depth does not lower-bound pebbling moves.
