# Ceiling capacity with multiple first neighbors

OpenAI Codex. Informal argument. Fix root r of eccentricity three on
n vertices. Assign each depth-three vertex to one depth-two neighbor,
called its gateway. Keep every possible edge from gateways to depth-one
vertices. Route toward r, testing every choice of first neighbor at which
to receive a gateway's output. Call a gateway active if it was assigned
at least one child. Let k count distinct depth-one vertices which are
the sole first neighbor of some active gateway.

**The largest W=Σ ceil(C(v)/2) failing these routes is n−1+k.**

In failure the root is empty. A gateway with stock b receives t from its
children and can emit at most one, or it could send two to the same
neighbor and solve. All emitting gateways have disjoint first-neighbor
sets, each consisting of empty sites. Let Y count emitters, and S,M
count those with t positive and respectively one or multiple first
neighbors. They block at least Y+M first neighbors, and S≤k.

Children contribute at most their number plus the sum of all t.
At each gateway ceil(b/2)+t is at most one plus the output and,
if t>0, one further copy of that output. Hence W≤n−1+Y+S+M−(Y+M)
as required. For equality start all nonroot vertices at one. For each
of the k first neighbors, empty it and select one witnessing gateway.
Increase one of its children from one to five. That gateway emits one
and has only the empty first neighbor available. No other gateway emits.
Each modification gains one. This construction concerns the prescribed
routes only.

To minimize k, discard any depth-three vertex having a gateway with
multiple first neighbors by assigning it there. On each remaining
vertex list all first neighbors reachable via a gateway. The minimum
k is the transversal number of these lists. Given p sufficient on G,
the argument of forest_capacity.md now yields the prism conclusion
at r whenever p≥n+max(3,k−1). Unlike the fixed-tree criterion, this
counts no charge for gateways with multiple choices. For example, with
five gateways each having two private first neighbors and one child,
the tree criterion needs gap four and this one needs only three.

The arithmetic implications in GatewayCapacity.lean take the local
routing facts as hypotheses. gateway_capacity.py enumerates gateway
patterns with up to four first neighbors and three gateways. An active
gateway needs only one child for this maximization since for any t
one child can realize the entire excess t above the singleton budget.
