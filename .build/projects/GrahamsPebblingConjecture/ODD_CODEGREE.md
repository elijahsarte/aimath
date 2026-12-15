# Two common neighbors suffice for the odd bound

Let G have the rooted odd condition at p and ordinary sufficiency at
p, both at r. Let t be a vertex of H of order n. Assume each vertex
z outside the closed neighborhood of t has **at least two** common
neighbors with t. Then E(C)>np suffices for two pebbles at (r,t).
No overlap between different pairs of common neighbors is required.

This is a written proof. It concerns the ceiling threshold for two.
For the ordinary threshold np the earlier gateway_product proof
assumes pairwise overlap. CodegreePartner.lean removes it.

Use the base, clique, and transfer facts in TWO_GATEWAYS.md.
Call a layer heavy if its ceiling mass exceeds p. Denote its excess
by d_i. All other layers have deficits δ_i≥0 relative to p.
The sum of excesses strictly exceeds the sum of deficits.
A heavy target layer finishes immediately. Two heavy neighbors also
finish. Let L consist of the heavy layers outside the closed target
neighborhood. For i in L let N_i be the set of its common neighbors
with t. Call these neighbors gateways.

A heavy donor i can reserve one payment to (r,u) for any u∈N_i
and additionally distribute d_i−1 arbitrary pairs among its
gateways. Each pair gives one free pebble there. Indeed it has
at least d_i pairs, and its remaining ceiling mass after those
withdrawals is p+1. A donor making no reserved payment can instead
distribute d_i pairs. At a nonheavy gateway u one reserved payment
and δ_u free pebbles suffice to send one to t. Two reserved payments
to u from different donors also suffice. These rules always use
disjoint initial stocks when the donors and gateways are disjoint.

If one neighbor w is heavy, assume its edge with t does not give two.
By odd_clique, d_w≤δ_t. Any pair of donors sharing a gateway other
than w gives the second delivery. So does any i with d_i>δ_v at
some v∈N_i other than w. Otherwise choose such a v for every i.
They are all distinct, so the deficits pay all excesses, impossible.

Hence all gateways are nonheavy. If an edge i,u of this incidence
system has d_i>δ_u, use the following argument. One payment through
u is available. Unless we have already won, δ_t≥1 and all other
donors have disjoint gateway sets outside u. Also d_j≤δ_w whenever
j≠i and w∈N_j differs from u. Choose v∈N_i different from u.

If every other donor has a gateway outside {u,v}, charge each d_j
to such a gateway. The charges are disjoint, forcing
d_i>δ_u+δ_v+δ_t. This solves twice on the four-cycle t,u,i,v
by two applications of odd_clique. Otherwise exactly one other
donor j has N_j={u,v}. Charge all remaining donors as before.
Now d_i+d_j≥δ_u+δ_v+2. Use one reserved payment at each of u,v
and distribute the remaining capacity to fill both deficits.
This argument uses the initial stocks afresh in each alternative.

It remains to handle d_i≤δ_u for every incidence. If a gateway u
meets at least four donors, no other gateway can meet two donors,
since the two there and two different ones at u would solve.
Selecting one gateway other than u per donor charges the excesses
injectively. If every gateway meets at most two donors, sum the
incidence inequalities. Each excess occurs at least twice and
each deficit at most twice, again impossible.

Thus some gateway u meets exactly three donors, say X. If a gateway
v≠u meets a donor outside X and any other donor, that pair and two
unused donors of X solve. All outside donors can therefore be
charged to distinct gateways disjoint from the neighborhood of X.
The three remaining donors cannot have three distinct gateway
representatives. Such representatives would pay all remaining
excesses. Since each has at least two choices, the only obstruction
is that their union has size two. Indeed assign distinct choices
to the first two. If both choices exhaust the third set and some
other choice exists, reassign its owner there and give its old
choice to the third donor.

Consequently all three have the same two gateways u,v. If δ_t=0,
the target pays one and any two donors pay another. Otherwise the
three excesses sum to at least δ_u+δ_v+2. Reserve one payment
each from two donors and use the third without reservation. The
remaining capacity fills both deficits as required.

This proves the assertion. In particular at a target satisfying the
pairwise-overlap hypothesis for ordinary sufficiency, both properties
are preserved, and these partners may be iterated. It does not follow
solely from the odd conclusion that np is ordinarily sufficient.

## Ordinary threshold without the overlap assumption

The theorem two_ways_product in CodegreePartner.lean establishes
ordinary sufficiency np under exactly the same local hypothesis.
Take a minimum-order failing partner. A nonheavy far vertex could
be deleted by sending its pairs to any gateway. This loses at most
p and preserves the condition on all remaining vertices. Thus all
far vertices are heavy. Their gateway sets are disjoint, since two
heavy layers sharing a gateway would send it a pair at r.

Choose distinct gateways a_i,b_i for each far vertex i. On the edge
i,b_i one has e_i+e_{b_i}≤2p. Otherwise odd_clique would give two
at (r,b_i), which solves. Delete all far layers and all b_i layers
simultaneously, sending the former into a_i and the latter into t.
The destinations are retained by disjointness. The sum of the
deletion costs is at most 2p per pair of deleted layers. The
remaining target is universal and the existing centered-product
theorem finishes. This part is kernel checked.

Therefore both bounds hold under the two-common-neighbor hypothesis.
The proof of the odd conclusion above is still a written argument.

## A rooted two-step base

RadiusOdd proves an independent base theorem. If every vertex
is within two steps of r and p is ordinarily sufficient there,
ceiling mass above p suffices for two deliveries. This applies
to the base itself. The product may have larger radius, so the
written odd product closure above remains separate.

For any set of z empty vertices, twice ceiling mass is at most
total mass plus order minus z. Thus at least p+2+z pebbles are
available. Any first delivery costing at most 2+z leaves the
ordinary guarantee intact. In failure the target is therefore
empty and its neighbors have no pair. For each vertex with a
pair choose an intermediate neighbor of the target. It must be
empty since a three-pebble route would work. There are now two
empty vertices, permitting a four-pebble route. Thus no vertex
has four pebbles and no two vertices with pairs can share the
chosen intermediate vertex. The ceiling contribution above
one at each pile can be charged to a distinct empty vertex,
contradicting the premise. RadiusBudget, RadiusSmall, RadiusFour
and RadiusOdd passed standalone strict Lean and axiom checks.

## An extension to three steps

ForkedOdd proves ordinary sufficiency at p implies odd delivery at
p under a local condition. Each vertex i beyond distance two must
have length-three routes to r ending through three distinct
neighbors a,b,c of r. For a there must be two choices of the
first vertex after i. No further disjointness is needed.

Choose a counterexample of least total mass. All neighbors of
a pair must be occupied, since sending onto an empty vertex
preserves ceiling mass and lowers total mass. RadiusSmall now
puts every pair beyond distance two. If the total is below
p+4, the target is the only empty vertex by empty_budget.
There are at least two pairs counting multiplicity. Route the
second through a gateway different from the first donor's a.
Use the first donor's choice of intermediates to avoid the
second intermediate. All intermediates and gateways are
occupied, and their distance classes ensure disjoint supplies.

Otherwise any accessible gateway must be empty or the four
pebbles along a route pay once with p left over. So there are
at least four empty vertices including the target. Now p+6
pebbles are available. Each donor has at most three pebbles
and its chosen a cannot be reached by another donor. Otherwise
two pairs via different occupied intermediates pay through a
at cost six. Charging the excess ceiling mass to these distinct
empty vertices contradicts ceiling mass above p.

OddMinimal, DeepRoutes, DeepDouble, DeepStock, DeepSize,
DeepEmpty and ForkedOdd passed strict standalone Lean checks.

## Two final neighbors with slack

LongSlack proves the odd bound at p ≥ n+2 under ordinary
sufficiency at p if each deep vertex can reach the target in
three steps through at least two distinct final neighbors.
There is no requirement on how the first steps overlap.

In a minimal failure let N be the total. For z empty vertices,
N+n ≥ 2p+2+z, so N ≥ p+4. Every pair lies at a deep vertex
and all reachable final neighbors are empty. Thus z ≥ 3 and
N ≥ p+7. But LongFailure.short rules out N ≥ p+7 even without
the order slack. For each final neighbor, count pairs at all
donors able to use it. If two distinct donors can use distinct
intermediates, six pebbles pay once. Otherwise all donors for
this final neighbor can reach a common occupied intermediate.
Three pairs there would suffice, by spending six on arrivals
and using the one already present. Thus each final neighbor
counts at most two pairs, and every pair is counted at least
twice. The pair count is at most z, contradicting the ceiling
bound. DeepTriple, LongCap, LongCount and LongSlack passed
standalone strict Lean checks.

LongSpread extends this to p=n+1 with at least three final
neighbors per deep vertex and p=n with at least four, assuming
in the latter case that every deep vertex has two length-three
routes disjoint away from the endpoints. This last condition
excludes the case of a single empty target and only p+3 total
pebbles. In that case any second donor's route can be combined
with one of the first donor's disjoint routes, switching to the
corresponding suffix if their intermediates coincide.

LongGraham packages these conditions and Forked as Routed.
It proves Graham's inequality for a Routed base at its pebbling
number and an arbitrary partner admitting an exterior chain at
each target. Under just TwoLong at every target, the product
threshold is at most max(p,n+2) times the partner order.
Both files passed standalone strict Lean checks.

## Five-pair criterion

LongProfile and FivePairs establish a finite equivalence for
every target satisfying TwoLong and ordinary sufficiency at p.
It suffices to test configurations with all positive piles odd,
ceiling mass p+1, and two to five pairs counted with multiplicity.
The number z of empty vertices is determined by the pair count P
through P+n=p+1+z. Every pair must be deep with occupied neighbors.
When P≥3 all accessible final neighbors must be empty, and SplitLong
also excludes P=2. This is a test for existence of a failure.
It need not list every failing configuration.

The separate exact script five_pairs.py recounts ordinary
sufficiency at the order on the three eight-vertex Lemke graphs
and the 19 spanning representatives for the 306 nine-vertex
catalogue entries. It checks the spanning maps, and tests the
reduced profiles on every catalogue graph itself. At p=n the
eight-vertex graphs give four profiles, all failing, and the
nine-vertex graphs give 1832 profiles and 380 failing targets.
All failures have three empty vertices and four pairs. At p=n+1
none of the 4 and 1314 tested profiles respectively fail. The
script pins the graph, target, profile and outcome digest. These
catalogue counts are Python checks. The reduction is standalone
Lean verified with strict warnings and standard axioms.

## Split routes at one unit of slack

WaveOdd proves ordinary sufficiency at n+1 implies odd delivery
there if every deep vertex admits two internally disjoint routes
of length three. Here is the additional argument beyond LongSlack.

A minimal normalized failure has exactly n+7 pebbles, five pairs
and just three empty vertices r,a,b. Both final neighbors a,b
are available to every donor. Suppose one donor i has routes
through distinct intermediates x,y to a,b. Every donor can send
to x and to y, since using a different intermediate for the same
gateway with two distinct donors would pay once at cost six.

Reserve four pairs, leaving one pair at i. Call the remaining
configuration P and remove the singletons at x,y to form Q.
If P solves, send all four reserves to x for the second delivery.
If Q can reach a, send reserves one to x and three to y. With
the saved singletons this pays through both gateways. Likewise
for b. Thus these routes must all fail.

WaveCut uses a parity potential. Weights are 8 at r, 4 at a,b,
2 at x,y, and elsewhere 1 if Q makes a pair there, otherwise 2
if P makes a pair there, otherwise 4. Odd coefficients equal
weights on the five special vertices and zero elsewhere.
An attainable pair propagates to every occupied neighbor,
which verifies the edge inequalities. But putting seven at i,
zero on the five special vertices and one elsewhere gives n+1
pebbles of potential six, below the required eight. This
contradicts ordinary sufficiency.

WaveEdge, WaveCut, WaveLimit, WaveSend, WaveForce, WaveProfile
and WaveOdd passed standalone strict Lean with standard axioms.
The separate cumulative audit through LadderExact passed with
213 staged modules, 475 results and 64 replay examples. The
ordinary full build passed with 36 modules, 174 named results,
31 support-six plans, 309 antipodal plans and input integrity.

### General flow tools

BalanceExact proves that a nonnegative integral table of legal
move counts satisfying all vertex balance inequalities realizes
the requested output. Execute an affordable prescribed move and
decrease the table. If there is no affordable origin, each vertex
has at least as many incoming as outgoing moves. Since the sums
agree, all counts balance and the initial stock already covers
the output. ResidualReach and IntegralTransport prove integral
flow existence from cut lower bounds, using the project residual
cut identity. All three files passed strict standalone Lean.

## Two final neighbors at every positive slack

TwoLongOne proves long_slack. If each vertex beyond distance
two has three-step routes through two distinct final neighbors,
ordinary sufficiency at any p greater than the order implies
odd sufficiency there. The only remaining slack after LongSlack
was p=n+1. In the shared-intermediate case of the WaveOdd proof,
the empty vertices are r,a,b and all five pairs can send to the
same x adjacent to both a and b.

Form a network with source capacities equal to the pair counts.
A vertex may relay one arrival using its singleton, except that
r,a,b,x have no relay capacity. Directed edges of the graph carry
up to two arrivals each. Either gateway a,b may receive both
units of the required flow. A cut below two would leave at most
one pair outside the source-side outgoing vertices R. No vertex
of R is adjacent to a or b. Apart from r and x at most one
additional vertex outside R can neighbor R. This follows by
summing the crossing unit capacities.

Choose a donor in R. The singletons with one extra there cannot
solve r, since the other four pairs pay once via x. For the cut
argument take the same five special vertices as before, replacing
the second intermediate by the additional boundary vertex if
present. The boundary vertices that can receive pairs form the
separator; an unreachable boundary vertex is unnecessary.
WaveBarrier verifies that removing the separator singletons
prevents reaching either gateway, using another parity potential.
WaveLimit contradicts ordinary sufficiency.

The integral two-unit flow therefore exists. The input to each
relay, together with its singleton, pays for forwarding. BalanceExact
turns these inequalities into actual moves. The remaining three
pairs send to x and give four there. If the two arrivals went
to the same gateway they already pay once. Otherwise x sends
one to each. Both cases finish twice. RelayNetwork, RelayTally,
RelayCut, WaveBarrier, BypassCut, BypassPay and TwoLongOne passed
strict standalone Lean and standard axiom checks.
