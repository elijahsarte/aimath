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

**The failing capacity for inward moves is at most n−1+k**, with
this different k. Equality holds for one gateway per branch. For each first neighbor separately, direct all pairs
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

## Exact capacity with every shortest path available

OpenAI Codex. Informal theorem. Let r have eccentricity three. Let K
count the distinct first neighbors of r lying on a **unique shortest
path** from some depth-three vertex to r, meaning uniqueness for that
vertex. Then the maximum failing W for all distance-decreasing routes
is exactly n−1+K. Pairs from one site may take different routes.

For the lower bound start with one pebble per nonroot vertex. For each
counted neighbor remove its pebble and raise one witnessing depth-three
site to five. Its two outputs are forced along the unique path. They
combine with one at the gateway, yielding just one at the empty neighbor.
There are no other pairs that could help. Net gain is one per neighbor.

For the upper bound first send all available pairs from deepest sites
having a multi-neighbor gateway to one such gateway each. Freeze these
choices. Each multi-neighbor gateway can emit at most one. If it can,
it blocks all its first neighbors, which must be empty. Those sets are
disjoint. Relative to one per gateway, their total surplus including
incoming tokens is at most twice the number of emitters by local_budget.
Charge this against the blocked first neighbors, at least two apiece.

The remaining gateways each belong to just one branch. Every remaining
deepest site either reaches multiple branches (shared), or reaches
just one (local). For each branch separately test a routing sending all
its available local and shared tokens there, choosing any eligible
gateway per token. Let B be the sum of gateway ceiling weights and the
first neighbor stock, g the number of these gateways, T the total tokens,
and J the shared tokens among them. A blocked branch satisfies B+T≤g
because no gateway can emit in addition to the fixed multi-neighbor
output and the first neighbor is empty. Every other branch satisfies
B+T≤g+2 as before. Allow that bound at the K counted branches.

At an uncounted branch we claim B+T−J/2≤g+1. For J≥2 this follows
immediately. Otherwise if B+T=g+2, the unique emitter has to contribute
three, all other gateways one, and the first neighbor zero. The emitter
therefore contains exactly three pebbles after receiving, at least two
of them incoming. At most one is shared. A local token can be redirected
to another gateway in this same branch by absence of a unique shortest
path. That other gateway has one pebble already. After redirection both
gateways emit, solving at r, a contradiction. This also explains the
correction to the preceding fixed-branch equality claim. One deepest
site with two choices in the same branch can split a pair of tokens.

Sum the inequalities. Each shared token is charged at least twice at
half weight, and each local token once in full. Blocked branches pay
for the multi-neighbor surplus. Adding the singleton allowance per
deepest vertex proves the bound. As a consequence the same prism
criterion holds with gap max(3,K−1). This theorem concerns inward
routes. A general graph might also admit useful outward moves.
