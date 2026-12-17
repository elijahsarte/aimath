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

## Dual result with the deepest choices retained

OpenAI Codex. Instead fix one first neighbor for every gateway, grouping
gateways into branches. Keep every edge between depth three and the
gateways. Call a branch private if some depth-three vertex reaches only
this branch. Let k be the number of private branches.

**The exact failing capacity for inward moves is again n−1+k**, with
this different k. For each first neighbor separately, direct all pairs
from every deepest vertex which can reach this branch into it. Choose
one adjacent gateway there per vertex. We may do this in separate tests
since failure means every such strategy fails.

Write t for arrivals at a gateway with stock b, e=⌊(b+t)/2⌋. Then

    2 ceil(b/2)+t ≤ 2+2e,       ceil(b/2)+t ≤ 1+2e.

For the second inequality use ceil(b/2)≤b and b+t≤2e+1.
If c is the first neighbor stock, c+Σe≤1 in failure, hence c is
also its ceiling weight. For g gateways, write B=c+Σceil(b/2)
and T=Σt. The branch inequalities are B+T/2≤g+1 and B+T≤g+2.
Use full charge on private branches and half charge elsewhere.
Every deepest vertex contributes its pair count with total coefficient
at least one. Adding a singleton allowance per deepest vertex proves
the bound. For equality start all nonroot sites at one. Empty the first
neighbor of each private branch and increase one private deepest
witness from one to five. Its two pairs can produce at most one output
among that branch's gateways even if split, since each begins at one.
Thus every inward strategy fails. The construction may allow other
moves outside the restricted model.

For five disjoint pairs of branches, each pair sharing one depth-three
site and each branch having its own gateway, the earlier transversal
needs five choices, whereas this new k is zero. The sufficient prism
gap drops from four to three. Both results are available for each
graph and one can use the smaller k. Graph arguments remain informal.
