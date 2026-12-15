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
