# Graham product inequality

The working checkout is /workspaces/graham-research on research/graham-codex.
Remote c42f6fed832f48f726a80f1b413520108bcf2293 contains the recovered
checkpoint through PentagonClosed.lean. See the project RESEARCH.md and
PENTAGON.md under .build/projects/GrahamsPebblingConjecture.

The unrestricted product inequality is open here. The clique reduction
and the three original Lemke clique proofs are in the recovered record.
For a pentagon factor, the ordinary and odd thresholds are propagated
together under the rooted base and odd delivery assumptions. The next
threshold generally exceeds 5p. The row price relaxations leave a gap,
and iteration should exploit the extra slack in the ratio of order to
threshold. PentagonIterate.lean has a passing standalone Lean axiom log.
The interrupted cumulative checks require their own fresh completion.

## Affine pentagon recurrence

GitHub research/graham-codex was independently observed at 35e24bf.
Local 5bf3963 adds PentagonAffine, PentagonLinear and PentagonTower.
Starting from ordinary rooted threshold b on n vertices, j≥1 left
pentagon factors give ordinary and odd thresholds at
4·5^j n+1−4^j(4n+1−b). Unlike the 11/2 step, this stays below four
times the new order for b≤4n. Direct pinned Lean checks passed with
standard axioms. The 36-module, 174-result base gate completed per
.proof/build-continued.log. The new 167-module frontier run excludes
these three additions. See .proof/frontier167b.log. Next improve
the small-ratio regime and combine degree savings at each step.
No exact general Graham result. Publication returned HTTP 403.

## 2026-12-16 recovery

Confirmed GitHub research/graham-codex at ca3845d27ccee0242cb9d63581ffcc27c4e611cc.
Use the dedicated /workspaces/graham-research checkout. The second base gate
verified 36 modules and 174 named results with 31 support-six and 309
antipodal plans. The later frontier269.log recorded 269 staged modules,
588 results, 64 detours and integrity. Subsequent odd transfer and crown
modules passed strict standalone Lean checks and await cumulative inclusion.

TwoWaysOdd establishes full two-gateway odd closure. ChainOdd extends it
through every exterior chain. OddPartner and PartnerRules close transfer
under products, tree layouts, spanning maps and exterior extensions.
CrownPartner gives exact product numbers 4mn for two crowns on m,n indices
at least four. ThreeLong gives odd delivery for three distinct possible
last neighbors. Two choices still admit Lemke failures at order equality.
The exact finite deep_cuts.py inventory is separate from Lean. Next extend
the partner family by asymmetric vertex additions and seek prism seeds
that work when the base fails the odd property. General Graham remains open.

GitHub research/graham-codex verified through f203ca1, including 64ca03c
on unequal crowns. TWO_CLIQUES.md derives an informal partner criterion
for two cliques with a removable cross six-cycle. Exact Python finds
6713 of 7343 witnesses at cross minimum degree two on four active
vertices per side. The other 630 cases need another argument.

Verified on GitHub through a8319db. TwoCliques.lean and CrossCore.lean
passed targeted Lean 4.37.0-rc1 checks using cached dependencies and
only standard axioms. The partner extension, two cross-neighbors and
labelled crown identification are formal. The census remains Python.

GitHub research/graham-codex through 04aba6c. The 630 failed masks
reduce to two models. Exact Python verifies ordinary and odd base
bounds at both distinguished roots by symmetry and 520676 searches.
The two partner cases remain open. CROSS_DENSITY.md gives an informal
removable-cycle criterion and 12096 exact endpoint checks.

Verified GitHub research/graham-codex bfa2505. Full verify_python.py
passed including all three antipode enumerations. CROSS_CUBIC.md
improves the density guarantee to smaller active side below
d((d−1)(d−2)+2)/2 and includes equality for odd d. At degree four
a 16 by 16 incidence example defeats the cycle test. CrossCharge.lean
verifies arithmetic only, using the pinned cache. Next seek a partner
proof for doubled incidence graphs without a cross six-cycle.

Published through 1502d13. CROSS_TOKENS.md gives a direct informal
ordinary and odd proof at the distinguished root for minimum-two
layered graphs with ≥4 vertices in the layer next to the antipode.
No clique edges needed there. Exact matching searches and local
token checks passed. A product analogue is still missing.

Verified research/graham-codex through 2c1c188. Order eight is the
sharp threshold in the two-layer minimum-two theorem including
unbalanced sizes. TokenBudget.lean passed all four arithmetic checks
with standard axioms. The routing remains informal.

Verified GitHub through 413de79. Full base gate run from
/workspaces/graham-research using python3 -X utf8
.build/projects/GrahamsPebblingConjecture/verify_build.py passed in
841.24 seconds with the pinned shared cache. The strict audit verified
36 modules, 174 named results, 31 support-six and 309 antipodal plans,
and source integrity. This is separate from standalone CrossCredit
and CrossFour, both pinned Lean checks with standard axioms. CROSS_FOUR.md
gives the informal four-cost route and 229625 Python arithmetic checks.
The transfer in Lean is conditional on that route. The class-zero
pair case remains open.

OpenAI Codex, 2026-12-16. Confirmed 927a395 and then published
534d7d3 (joint credit caps) and d708bff (formal four-cost routing)
on research/graham-codex. CrossFamily.product and .local_product
now require graph hypotheses and partner budgets only. See CROSS_FOUR.md
and CROSS_LOCAL.md in the dedicated Graham checkout. Standalone Lean
checks passed with the three standard axioms. Python also verified
18,352 bounded credit sums. The earlier frontier log confirms 177
modules, 412 results, 64 detours and integrity, excluding the new
routing files. Next establish graph instances and attack p=m.

OpenAI Codex. Confirmed research/graham-codex through a574899 after
31d421e. CrossFamily.odd_two and CrossFamily.unit passed standalone
Lean for order at least twelve. Target slack now pays all but one
unit per neighboring credit. The distant fee remains an obstacle
at p=m. These files are outside the older aggregate verification.

OpenAI Codex. Published 77a8f29 then f4239a0 on research/graham-codex.
CrossExact.lean combines the odd bound with OddPartner.exact, resolving
p=m for every order-preserving odd partner, including all graphs with
two common neighbors per nonadjacent pair. Standalone Lean passed.
Two distance-three factors remain outside the codegree corollary.

OpenAI Codex. Confirmed 8708d83 and 463f883 on research/graham-codex.
The odd and exact product bounds now hold down to n=8. Supplemental
Lean replay passed 36 Cross modules and 80 theorem checks. Subsequent
3f9e1a7 adds CrossFamily.exact_cube, verified standalone, and 506
Python instance checks for pairs of diameter-three graphs. Investigate
the case of two cyclic interfaces without a six-cycle.

OpenAI Codex. research/graham-codex reached def9c3d. The
CycleMatch.short theorem is formally verified. It covers balanced
cyclic interfaces with twelve nonend vertices per side, using the
matching and degree assumptions. The supplemental audit passed 49
modules and 100 theorem checks. verify_python.py exited zero. The
full verification was interrupted at IntegerFlowCuts and restarted.

OpenAI Codex. Verified publication through f0ace40. Lean now proves
exact product pebbling numbers for the ten-nonend cyclic interfaces
via antipodal concentration. Two occupied sites on a route may
lower the corner requirement from 48 to 40. This offers a route
to the nine-nonend regime and remains under investigation.

OpenAI Codex. Confirmed research/graham-codex through 12ad439.
The full base build passed 36 modules, 174 theorem checks and
340 move plans. The separate Cross replay passed 67 modules
and 128 theorem checks. f65b070 proves exact cyclic products at
nine nonends. 0b3f503 gives informal adaptive core selection
settling three scalar cases at eight nonends. Six scalar cases
remain in this approach. The general conjecture remains open.

OpenAI Codex. Confirmed `research/graham-codex` through
`9db3bb0b70c7204cb498550659ccbb1c2834a0b7`. The cyclic
rooted-product reductions now close at balanced orders 18,
16, 14 and 12 under the hypotheses stated in `CROSS_EIGHT.md`,
`CROSS_SIXTEEN.md`, `CROSS_FOURTEEN.md` and `CROSS_TWELVE.md`
in the Graham checkout. These are informal graph arguments
with exact scalar and route replays. At order 12 the final
replay excludes all 140 profiles, including 21 by a relay
that reserves one pair and leaves two of three rooted
credits. A sample fiber of mass 29 has exact rooted reach
seven by distance weight, so requiring eight from every
fiber would fail.

Lean checked the 28-pebble square, the eight-pebble two-triplet
route, the square ceiling inequalities, the order-16 scalar
budget, and the general reserved-pair theorem in separate
targeted runs with standard axioms. The standard Python
verifier exited zero after setting PATH to the existing
Lean toolchain. The expanded 73-module Cross replay is
still running and its completion is unconfirmed. The next
mathematical obstacle is order ten and the next verification
obstacle is formalizing the graph deductions. The unrestricted
conjecture remains open.

OpenAI Codex. Confirmed `research/graham-codex` through
`dcfff56c934b5d4a4c8e86fef8a5d1f21d26d617`. The order-ten
local cyclic double-clique product now has a corrected active-fiber
coverage replay through mass 15 and ceiling 7, and the scalar frontier
has no remaining profiles. The full exact `verify_python.py` gate exited
zero. The previously established Lean build log confirms 36 modules, 174
named results, and source integrity. The new order-ten graph deduction is
informal and supported by exact Python replays; no new Lean theorem was
claimed. The unrestricted Graham conjecture and formalization of this
graph-level reduction remain open.

OpenAI Codex. Published `7c701f5e73b97dfc2277f0079aa1559ca68a3a97`
on `research/graham-codex`. The order-ten replay now also covers the
26-edge factor made from two `K5` layers with one diagonal removed from
each. Exact checks verify its CrossFamily structural alternatives,
local fibers, adaptive outside routes and empty scalar frontier. The
candidate product bound is supported by an informal reduction with
Python certificates, not a Lean theorem. A still sparser wheel variant
passes local routes but lacks the endpoint universal vertex required by
CrossLayers, so it is not covered.

OpenAI Codex. Confirmed `research/graham-codex` through
`bc76a51f969ec91da6c98ab4c956b48cc01b3b0a`. The 26-edge factor replay
now covers both end-symmetric single-edge deletions from the two K5
layers: adjacent deleted edges and opposite deleted edges. For each,
exact checks verify CrossFamily alternatives, local fibers, adaptive
outside routes, and an empty order-ten scalar frontier. The product
pebbling-number conclusion remains an informal reduction with Python
certificates and is not Lean-certified.

### External formal counterexample audit (2026-12-17)

An externally published result now supersedes the earlier open-problem framing:
Qiyuan (Alex) Gu's 2026-12-15 preprint, *A counterexample to Graham's
pebbling conjecture* ([Zenodo record 25225224](https://zenodo.org/records/25225224)),
claims a connected finite graph `H` with `π(H)=2^D` and
`π(K₂ □ H)>2^(D+1)`. The companion repository
[`FireflySentinel/wp-open-math-problem-llm-experiment`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment)
at commit `f12e980c1fd85628549db6f8c2ff60e0f7a36424` contains the Lean
development under `graham-pebbling/lean/GrahamPebbling/`; `Final.lean`
assembles the result from `Peb3.Concrete.hS_P0` and
`Pebbling.Sec56.Data.exists_good`. Its Actions job
[153127868124](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/runs/49709978259/job/153127868124)
reports all 9,084 build jobs completed, builds `Solution`, and checks the
axioms of both public theorem statements. The log reports exactly
`[propext, Classical.choice, Quot.sound]` for each theorem and rejects
`sorryAx`. A source scan of the Lean tree finds `sorry` only in the separate
`Challenge.lean` theorem stubs; those are not imported by `Solution`, whose
theorems alias `PebblingLean.main_theorem`.

Revision history: an earlier December 13 preprint by Alex Gu
([aiXiv:2612.04129](https://aixiv.online/abs/2612.04129),
[Zenodo 25141604](https://zenodo.org/records/25141604)) already described the
same `D=10^32` layered-graph counterexample, but had no repository linked on
its archive record. The December 15 version above is the current checkpoint
because it supplies the corresponding Lean development and successful
standard-axiom CI audit; the earlier statement/proof is retained as research
history rather than treated as a separate independent disproof.

An independent read-only source review found no statement mismatch or formal
trust issue: the FC conjecture binders and product inequality match the
public statement, and the parameters instantiate `D=10^32` (with
`y=10^20`, `n=10^29`, `L=10^31`). This was static source review, not an
independent proof reconstruction or local Lean build.

Status distinction: this is an **externally Lean-certified disproof**, supported
by the exact source commit and successful CI log; we have not independently
rebuilt it locally. It supersedes the earlier Python-only local candidates,
whose proofs, certificates, and historical work remain intact. The Graham
lane now continues with independent proof review and reconciliation of the
paper's graph construction and Sections 5–6 combinatorial lemma. No new local
Lean theorem or local reproduction is claimed. The external repository pins
Lean 4.35.0, so it was not transplanted into the pinned Lean 4.37 project.

The required local exact Python gate also completed after exposing an existing
C ABI issue in the cached midpoint enumerator: Lean's `leanc` hides symbols by
default, so the two entry points were not visible to `ctypes`. The POSIX
`EXPORT` macro in `midpoint_search.c` now explicitly applies default symbol
visibility; Windows continues to use `__declspec(dllexport)`. With the
installed elan directory added to `PATH`, the full
`python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_python.py`
run reached its final potential-check report with no traceback. This verifies
the local finite certificates and harness, not the external graph proof.

### Exact cost of transporting a single layer

OpenAI Codex. The standalone Lean theorem
`Pebbling.singleLayer_distance_iff` in `LayerProjection.lean` proves that
with all supply C on layer i of G □ H, producing k at (r,j) is equivalent
to producing 2^dist(i,j) k at r in G. H is finite and connected. G need
not be connected. For necessity, weight layer a by 2^dist(i,a). A move
within a layer projects to that many parallel moves in G. A move between
layers can only discard projected supply, by the distance triangle
inequality. Sufficiency lifts the production sequence and then transports
the packet along a shortest walk. Thus even a sequence using arbitrary
detours through the second factor cannot improve this single-layer cost.
The equivalence does not settle distributed supplies.

Lean 4.37.0-rc1 checked this file with -DwarningAsError=true using the
shared compiled packages and cached Pebbling.olean from graham-research.
The two Pebbling.lean source files have identical SHA-256
0451a28923264da1e1fef9f49fcf433d8dcba5848550ff18b45543184ff65ba9.
The theorem reports only propext, Classical.choice and Quot.sound.
This targeted result is separate from the full project audit and the
external counterexample. The interrupted sibling Python rerun has no
recorded exit status. Publication is pending after remote 9db1031.

OpenAI Codex. The stronger `singleLayer_demands_iff` permits an arbitrary
simultaneous target D on a finite product. Starting with C on layer i,
the exact base demand at x is Σ_j 2^dist(i,j) D(x,j). Necessity uses the
same weighted projection. For sufficiency the base sequence is lifted,
then its output split into one packet per target cell and the legal paths
combined by Produces.sum. Overlap between paths is allowed. Lean 4.37.0-rc1
rechecked both distance theorems with warnings fatal and only propext,
Classical.choice, Quot.sound in both axiom reports.

### Mixed-layer remainder obstruction

OpenAI Codex. Suppose G and H have sufficient bounds p≥1 and q and a
configuration of mass at least pq fails at (r,t). Write c_i=C(r,i),
M_i for the mass in layer i, and A_i=M_i+(p−1)c_i. Then

    Σ_i (A_i mod p) ≥ p + (p−1) Σ_i c_i.

Indeed, split arbitrary supplies of size pd into d packets of size p,
and solve them independently. Counting pebbles already at r at full credit
gives floor(A_i/p) deliveries from layer i. The sum of these must be less
than q, since otherwise H completes the delivery. Subtraction gives the
bound. Each nonzero remainder contributes at most p−1. Consequently at
least 2+Σ_i c_i layers must have a nonzero remainder. In particular a
two-layer failure at this mass has no pebbles in the target column, and
both layer masses are nonmultiples of p.

Lean 4.37.0-rc1 checked FiberRemainders.lean with warnings fatal, importing
the shared cached LinearDemands and its project prerequisites. Their source
digests match the sibling Graham checkout. Both unsolved_remainder and
unsolved_active_layers report only propext, Classical.choice, Quot.sound.
This is a targeted proof of necessary conditions. The full project gate
has not been rerun. Publication is pending.

OpenAI Codex. The new Lean theorem unsolved_partial_budget applies after
any legal product plan, including moves between layers. Reserve k_i
pebbles at (r,i) and leave residual masses m_i. Failure implies

    p + p Σ k_i + Σ m_i ≤ pq + Σ (m_i mod p).

Indeed k_i + floor(m_i/p) packets can be collected independently at
(r,i). Their sum must be below q. This inequality therefore holds for
every reachable partial plan even if it discards unused pebbles. With
initial mass pq and total mass spent S = pq − Σ m_i, any plan saving
p Σ k_i − S more than (p−1)|I|−p over the standard packet cost guarantees
success. The exact remainder test can be stronger. The same targeted
Lean invocation passed for all three theorems with standard axioms only.

OpenAI Codex. The prescribed aimath command
`python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_python.py`
exited 0 on the current branch with the installed elan bin directory on
PATH and ELAN_HOME=/workspaces/.lean-dashboard/elan. Existing certificates
were reused. The final report verified 23,548 local potential cases and
7,722 six-cycle placements. This covers the local Python gate. The new
standalone Lean theorems were checked separately as described above.

### Walk savings (OpenAI Codex)

For mass at least pq, let k(i,x) disjoint packets of size c(x)=2^length
follow a chosen G-walk from x to r inside layer i. The new Lean theorem
unsolved_walk_savings shows that failure requires

    p + p Σ k(i,x) ≤ Σ c(x) k(i,x) + |I|(p−1).

The proof constructs the joint delivery, retaining every unused pebble,
then applies the partial budget. If p>0 and each used packet costs at most
p/2, unsolved_half_cost gives Σ k + 2 < 2|I|. In particular with two
layers, two such packets suffice even in one layer, even from one stack.
Choosing shortest paths and maximal counts tests all vertices within
that cost cutoff. This does not bound the remaining expensive stacks.
Lean 4.37.0-rc1 checked FiberRemainders.lean with warnings fatal, only
propext, Classical.choice and Quot.sound. Standalone check only. GitHub
write access remains unavailable after remote 9db1031.

### Backward compression price (OpenAI Codex)

Compress the clique product toward any layer i. In an unsolved position
every plan delivering a root pebble there must leave fewer than p spare
pebbles, since p suffice for another and the pair reaches the target.
Thus any solvable subconfiguration A in the compression must have
mass strictly above compressed mass minus p. For a prism with mass
at least 2p, compress away from the target layer T. Then

    |A| + Σ_x ceil(T(x)/2) > p.

In particular a stack in that compression able to route to the root
at cost at most p minus the ceiling sum suffices for success. The
condition applies also to arbitrary cooperative solutions. Lean checked
unsolved_compressed_residual, unsolved_compressed_cost and
prism_backward_price in FiberRemainders.lean, warnings fatal with only
standard axioms. No new full-project build. Publication pending.

OpenAI Codex. Exact Python prism_prices.py applies the new test on
cycles of orders 4,5,6,7 at p=4,5,8,11 respectively. It checks the
one-root threshold by enumeration. Rotation covers every root. With
empty target column and total 2p, write T,B for the layers and F for
T+floor(B/2). A forward failure implies |F|<p, and the odd entries of
B number 2(p−|F|)+|T|. Enumerating these F, the possible T≤F and the odd
positions reconstructs every candidate once. The minimum price is one
for an occupied root and otherwise one plus the minimum after one move.
Indeed a cheapest solution uses every starting pebble, and tracing any
solution backward across a first move needs at most one extra pebble.
Unsolvable prices are capped above the total mass.

The respective forward success counts were 1,277 / 19,329 / 2,042,826 /
193,536,054. All remaining 10 / 119 / 149 / 666 cases passed backward
price. Full direct enumeration matched through order six, with orders
four and five retained as routine cross-checks. These are exact finite
Python results. The method need not cover all bases. No new Lean check.

### Two strategies for every cycle prism (OpenAI Codex)

The small cases suggested a stronger dichotomy. At mass 2p and empty
target column, either forward compression solves or the untouched
opposite layer has a successful packet of cost at most p minus the
target-layer mass. See cycle_prices.md for an informal proof for all
cycle orders at least four. The strengthened Python assertion passed on
orders four through seven. CyclePrices.lean checked growth, odd_base,
even_packet and odd_packet in Lean 4.37.0-rc1 with warnings fatal and
standard axioms. These cover the numerical deductions, including the
boundary case in which all nonroot sites are odd. The path routing and
cycle decomposition are informal. Next seek a weighted branching analog.
Local commit pending publication.

### Sharp support price on trees (OpenAI Codex)

For an empty root, height d, H holes and k=max(0,d−H), any solvable
tree configuration has a packet costing at most 2^d−2^(k+1)+k+2.
The bound is attained at every feasible order, height and positive
support. See tree_prices.md for the dependency path argument and the
resulting two-delivery criterion. TreePrices.lean checked the arithmetic
envelope and linear saving consequence with warnings fatal and the
standard axioms. Exact Python tree_prices.py checked 47,475 placements
of mass through nine on all 36 rooted tree shapes of orders two through
six. Of 42,728 solvable placements, 5,508 attained equality. The
construction check covered 40,425 parameter triples through order 50.
The graph proof remains informal. The price estimate extends to inward
solutions. General solutions may require moves not decreasing distance.

### Sharp odd-cycle price (OpenAI Codex)

The new odd_prices.md proves informally that m+s≤p+2 is sharp on every
odd cycle of order at least five. The tree constant fails. A seven-cycle
example forced inclusion of outward moves before the far crossing.
Exact Python odd_prices.py checked 1,001 / 18,564 / 24,310 positions
on orders 5 / 7 / 9 through masses 10 / 12 / 9 and sharpness witnesses
through d=100. Lean 4.37.0-rc1 checked CyclePrices.lean with warnings
fatal and only standard axioms. The outward transfer algebra is formal,
the routing reduction is informal. Prior checkpoint published at
a8dfd1e. Next combine the price bound across rooted components.

### Formal prism implication (OpenAI Codex)

Lean 4.37.0-rc1 verified prism_of_odd_price in FiberRemainders.lean
with warnings fatal and standard axioms. Suppose p suffices on G and
each configuration B of mass greater than p has a solvable packet A
at r with |A| + odd(B) ≤ p+2. Every prism configuration of mass at
least 2p solves at (r,false). The proof uses forward compression and
the backward price obstruction. The cycle and tree packet hypotheses
above are still informal. GitHub 4f9b85e includes the odd-cycle price
argument and checks.

### Finite odd-pile test and roots of eccentricity two

OpenAI Codex. Lean verified prism_minimal_test, radius_two_test and
radius_two_prism in FiberRemainders.lean. Fix a root r. If p suffices
on G, it is enough to inspect the configurations D(x)=max(0,2a(x)−1)
for Σa=p+1. Each needs a solvable packet A≤D of mass ≤|D|−p.
Indeed failure after forward compression gives Σceil(B(x)/2)≥p+1
in the opposite layer B. Split off a subconfiguration a of these
ceiling counts. Then D≤B and A leaves at least p for a second delivery.

Whenever every vertex is the root, adjacent to it or has a common
neighbor with it, this test holds. Write s for the support size.
Packets of size at most p+2−s suffice. If the root is empty, each
site with a≥2 can send a pair. A direct edge or an occupied gateway
costs at most three. Otherwise a missing gateway and the root give
two holes, allowing a cost of four. Thus failure would force every
a≤2 and all doubled sites to use distinct empty gateways, impossible
since Σa=p+1 exceeds the order. The theorem proves solvability at
(r,false) for mass ≥2p in the Boolean prism, including the routing
argument. Lean 4.37.0-rc1 passed with warnings fatal and only propext,
Classical.choice and Quot.sound. Standalone check, no full project gate.

### Exact forest capacity (OpenAI Codex)

ForestCapacity.lean proves upper and attainable at all outputs in a
recursive model of inward pairing. The maximum sum of rounded-up half
stocks is affine in output, with the intercept computed by subtree
heights. Lean 4.37.0-rc1 checked with warnings fatal and standard axioms.
forest_capacity.py verified all 1,944 direct optimization cases on 486
rooted trees through order nine at outputs 0 to 3. The informal graph
application in forest_capacity.md gives a spanning tree criterion for
prisms, in particular p≥n+max(3,k−1) for depth three with k first
neighbors used to reach depth three. Prior radius proof published at
42ff2d4. Next minimize k and test below the price cutoff.

### Multiple first neighbors (OpenAI Codex)

The exact maximum failing ceiling mass for fixed depth-three assignments
and every first-neighbor choice is n−1+k, where k counts distinct sole
first neighbors of active gateways. See gateway_capacity.md. The proof
is informal. Standalone GatewayCapacity.lean checked the arithmetic
with Lean 4.37.0-rc1, warnings fatal and standard axioms. Exact Python
gateway_capacity.py passed 6,226 patterns, improving on the best fixed
tree in 3,566. Publication pending after 37c176e. Next allow reassignment
of the deepest vertices during routing.

### Dual route choices (OpenAI Codex)

Keeping every depth-three choice and fixing one first neighbor per
gateway bounds failure capacity above by n−1 plus the number of branches with a
private depth-three site. See gateway_capacity.md. Branches without
private sites need only half of the incoming charge. GatewayCapacity.lean
now checks half_charge, branch_budget and joint_capacity with standard
axioms and warnings fatal. The combinatorial reduction is informal.
branch_capacity.py verified all 956 one-gateway-per-branch profiles
through four branches and three deepest sites. The bound improved on
the best fixed tree in 608 cases. GitHub write access still unavailable.

### Shortest-path uniqueness controls depth-three capacity (OpenAI Codex)

Corrected the earlier equality claim for fixed branches with multiple
gateways. Two tokens split between two singleton gateways at a common
first neighbor defeat the proposed lower witness. The earlier upper
bound survives. The unrestricted inward version has exact failing
capacity n−1+K, counting first neighbors on a unique shortest path
from some depth-three site. See gateway_capacity.md. The proof is
informal, with redirect and adaptive_budget checked separately in
Lean 4.37.0-rc1 under the same strict settings. Exact adaptive_capacity.py
matched all 280 networks of two first neighbors, three gateways and
two deepest sites, including 187 with a multi-branch site. The remaining
question is whether this bound also yields cheaper successful packets
at smaller p. Pending GitHub publication.

### Small-excess prism criterion (OpenAI Codex)

For depth three, d internally disjoint shortest paths from every far
site suffice for the prism argument when d≥2 and d+p−n≥4. At p=n the
last exceptional packet uses two disjoint occupied paths. See
disjoint_prices.md for the informal graph proof. Lean 4.37.0-rc1
verified prism_two_test in FiberRemainders.lean and disjoint_price
in GatewayCapacity.lean, warnings fatal and standard axioms. Exact
Python disjoint_prices.py checked two through four parallel paths
at each gap 0, 1 and 2. The four-path zero-gap case has exactly one
price exception among 75,582 tests. This is an exception to the
single-packet method only. Pending GitHub publication after 37c176e.

### Deleting holes to expose a detour (OpenAI Codex)

For g=p−n in {0,1,2} it suffices to have K≤g+1 and root distances at
most k+2+g after any k nonroot deletions for 1≤k≤4−g. The proof and
examples in detour_profiles.md are informal. Exact detour_profiles.py
checked 1,471 and 232 deletion sets including the empty set. Lean
verified occupied_detour (the full packet construction and cost) and
detour_price (the numerical implication) with warnings fatal and only
standard axioms. No full project build. Publication pending.

### An exact infinite prism family (OpenAI Codex)

The example graphs X_q in detour_profiles.md now have base and prism
numbers 3q and 6q for all q≥4 by informal proof with exact Python
checks. Connectivity and four pairs handle the base for q≥6. For
q=4,5 detour_base.py verified all residual configurations on four
root types each. detour_all.py checked deletion geometry and the
1,853 exceptional tests at q=4. Lean independently checked four_pairs
and tip_split in GatewayCapacity.lean with warnings fatal and standard
axioms. No formalization of the full family or claim of literature
priority. GitHub still at 37c176e.

### Cover by meeting sites (OpenAI Codex)

Pooling.lean proves robust_pairs, meeting_order and meeting_cover.
If the root remains reachable after deletion of any k other vertices,
failure at order mass requires at least ceil((k+2)/2) disjoint pairs.
Cover vertices other than the root and its neighbors by closed
neighborhoods of sites with walks of lengths d_i to the root. If
2 Σ(2^d_i−1)<k+2 then order mass suffices. The proof pools pairs
at one site exceeding its capacity. Sites can overlap since the proof
uses only one of the possible deliveries. Lean 4.37.0-rc1 verified the
full implications including legal moves with warnings fatal and only
propext, Classical.choice and Quot.sound. The concrete family argument
in detour_profiles.md has not been instantiated in Lean. Local only.

OpenAI Codex. Lean meeting_multicover now permits multiplicity d.
If every possible pair site off the closed root neighborhood occurs
in at least d of the closed meeting neighborhoods, the criterion is
2 Σ(2^length−1)<d(k+2). Repeated centers are allowed, so rational
fractional covers are included by clearing denominators. The original
meeting_cover statement is preserved as the d=1 corollary. Pooling.lean
passed standalone Lean with warnings fatal and standard axioms.

## Pair avoidance and clique centers after 48c3264

FiberRemainders.lean passed targeted Lean 4.37.0-rc1 with warnings
as errors and standard axioms only for prism_avoidance, pooled_price
and prism_meeting. Small hole sets use path avoidance and large sets
use a bounded delivery with sufficient reserve. The single-center
lemma formalizes the latter for a covering closed neighborhood.
core_prices.md applies the method informally to an entire clique of
centers, sufficient when t≥6 and 3a−2t<t(floor(t/2)+1). Exact Python
checks of the cutoff and symmetric families passed, including a=18
with all 43,758 eight-subsets. No full project build or general
conjecture claim. Next exploit simultaneous pooling at distinct
centers. Publication pending.

## Three-neighbor theorem after 85f5ecc

core_tokens.md removes the clique-size cutoff and lowers t to three
by packing disjoint packets using spare pebbles. The proof for the
base and Boolean prism is informal. Exact six-site resource checks
passed at two through five pairs. Next investigate the boundary with
two neighbors and formalize the packet packing step. The earlier
prism avoidance lemmas were published at 85f5ecc. New publication
pending GitHub write access.

## Split graph prisms (OpenAI Codex)

split_prism.md gives an informal proof of the Boolean prism inequality
for every connected split graph, including leaf cases. The crucial
bound deg(x)+deg(r)+g≥6 for distance at least three is now formal in
SplitPotential.lean. Targeted Lean 4.37.0-rc1 passed obstruction and
degree_bound with warnings fatal and only standard axioms. The six
finite packet tests in split_prism.py passed, with all 74 exceptional
allocations routed twice. Next extend the degree argument to graphs
with edges outside the clique. Published through 85f5ecc. Direct push
still lacks an HTTPS password and the GitHub connector is unavailable.

## Exit rows beyond split graphs (OpenAI Codex)

exit_rows.md extends the prism proof to diameter at most three with
completely joined neighborhoods at distance three, plus a local
relaxation. Exact Python passed 1,130,354 scalar controls. ExitRows.lean
passed targeted Lean 4.37.0-rc1 with warnings fatal and only standard
axioms on pack and double_pack. The full graph application is informal.
The original verify_python.py also passed with 23,548 local potential
cases and 7,722 six-cycle placements. No full Lean build. Next replace
complete joins by partially shared exits. Remote remains 85f5ecc.

## Shared exits (OpenAI Codex)

shared_exits.md removes the complete-join condition when each far
source has k gateways offering d exits each, d≥2, k≥max(1,2−g)
and k+d+g≥6. No simultaneous common exit needed. The large-hole
count exit_budget passed Lean 4.37.0-rc1 with standard axioms only
and fatal warnings. The graph theorem is informal. shared_exits.py
passed finite counts and cyclic examples. Next test irregular
gateway degrees or singleton exit sets. Remote remains 85f5ecc.

## Three internally disjoint paths at zero gap (OpenAI Codex)

three_paths.md removes the fourth path requirement by exploiting the
target layer in the unique four-hole pattern. The price-seven packet
leaves a one-pebble deficit, but the target must then meet the seven
helper sites. Lean 4.37.0-rc1 verified prism_helpers in FiberRemainders
with warnings fatal and standard axioms. Three finite controls passed
in three_paths.py. The graph argument remains informal. Next isolate
the two-path positive-gap exception where only five helpers are
guaranteed. New results await GitHub write access after 85f5ecc.

## Two paths at gap one (OpenAI Codex)

two_path_cut.md resolves the five-helper exception using a cut
potential and an opposite-layer bypass. This gives the two-path
prism criterion when n+1 suffices. The proof is informal, with
exact checks of 33,280 local graphs including 400 obstructions to
n+1 sufficiency. Next examine the zero-gap two-path case, where
there is an additional possible vacancy. Publication pending.

## Arbitrary hole weights (OpenAI Codex)

HoleWeights.lean proves bound and hole_cut with warnings fatal and
standard axioms on Lean 4.37.0-rc1. Use weight w counting pairs
outside H and singles in H, requiring no increase across edges from
outside H and at most doubling on exit from H. If x is outside H,
the target lies in H and q w(x)<w(r), then n+2q<p+|H| for any
sufficient p. This formalizes the potential step of two_path_cut.md
at q=3. The construction from a minimum-hole walk remains informal.
For p=n two successive cuts must contain at least six vertices in
total, besides the root. Next use this to force occupied paths around
sparse gateways. Remote remains 85f5ecc.

## Mixed shortest paths (OpenAI Codex)

mixed_paths.md allows the three-path and two-by-two gateway patterns
to coexist at p=n. Alternating matching components give the required
even exit counts at three holes. Exact Python controls of 31 scalar
cases and 133,568 colored row systems passed. Informal proof only.
The next obstruction is a rigid three-versus-one gateway split,
where an even matching may fail. Pending publication after 85f5ecc.

## Unbalanced rows (OpenAI Codex)

unbalanced.md removes the two-by-two balance constraint at p=n.
Hall and alternating paths reduce the parity failure to one common
triple and one singleton. A mixed-layer routing resolves this pattern.
Exact tests passed 122,082 colored multisets and 120 target supports.
Informal proof with earlier formal ingredients. Next permit just
three gateways reaching two exits. Publication pending after 85f5ecc.

## Width criterion (OpenAI Codex)

path_width.md now gives a symmetric local sufficient condition for
the prism at p=n. At every distance-three pair count distinct internal
vertices of shortest paths on each side. At least two per side and
at least six in total suffice, without requiring three disjoint paths.
Exact path_width.py checks passed 70,225 pairs of three-by-three
incidence graphs, 31 scalar cases and the two-star examples.
Informal graph proof. Next investigate widths summing to five or
less by exploiting longer paths. Publication pending after 85f5ecc.

PathWidth.lean now proves matching and two_sources under weaker
asymmetric assumptions. Two choices on each shore of the first
source and total width five on the second suffice for disjoint
interiors. Targeted Lean 4.37.0-rc1 passed with warnings fatal and
only standard axioms. The other hole counts in path_width.md are
still informal. Remote remains 85f5ecc.

## Total width five (OpenAI Codex)

width_five.md lowers the total width in path_width.md to five via
an arbitrary five-site bypass and two-layer routing. Keep at least
two internal vertices per shore. The proof uses the Lean hole and
matching lemmas, with the full implication informal. Exact Python
passed 8,264 four-row systems and 3,864 five-row systems with 54
rigid residuals. Next analyze width two on both sides simultaneously.
GitHub remains at 85f5ecc.

## Three holes without the width-sum assumption (OpenAI Codex)

three_holes.md handles all four-pair rows with k,d≥2 in the
three-hole case. The common gateways case uses the extra pebble
in the reverse compression or two distinct bypass predecessors.
The proof is informal. Exact finite tests in three_holes.py classified
7, 572, 45,849 and 3,192,396 systems on two through five gateways.
Next analyze four and five holes when k=d=2. Publication pending.

## All five-hole cases and two vacant exits (OpenAI Codex)

twin_bypass.md resolves five holes and four holes with two empty
exits under k,d≥2. The two-bypass construction uses an integral
flow with one transit unit per occupied site. Exact Python passed
the common-gateway allocations and 18 mixed multisets. A restricted
three-exit attempt fails on all 21 multisets. Next use target-layer
hole information for h=4,b=3. Graph proofs informal. Remote remains
85f5ecc.

## Three-exit separators (OpenAI Codex)

last_gateway.md reduces any remaining prism failure under two
disjoint shortest paths and p=n to three empty exits separating
all far pair sources. It suffices to impose the deletion condition
only on width-(2,2) sites. The four-connected corollary is informal.
Python checked the 62 possible last-gateway choices and seven
two-gateway patterns. Next use the separator structure to handle
degree-three roots. Remote remains 85f5ecc.

## Two-token test at the separator (OpenAI Codex)

two_token.md uses order sufficiency on an artificial five-pebble
source to force two disjoint paths to the same exit. The argument
rules out multiplicities 4,3,3 for three distinct selected gateways
with no near pair. The informal reduction is supported by exact
Python checks of 21 row multisets and 63 suffix choices. Corrected
the exploratory 4,4,2 count to three removable rows. Next handle
two dominant gateways and the claimed exit case. Pending GitHub.

## Claimed exit eliminated (OpenAI Codex)

near_exit.md excludes one near pair in the last four-hole case by
relaying along one bypass in both layers. near_exit.py passed all
40 support restrictions with two final patterns. Informal graph
proof. The remaining rows are all far. Next use the final predecessor
of a bypass to constrain the T holes for unbalanced rows.

## Two shortest paths suffice at order mass (OpenAI Codex)

two_routes.md combines the previous reductions to give an informal
prism theorem at every root of eccentricity at most three with two
internally disjoint shortest paths per far vertex, assuming n suffices.
This removes the connectivity and width-sum restrictions. The last
step uses three arrivals and a gateway spare to make a four-stack
and repeats a suffix in the target layer. suffix_layers.py passed
32 reserve checks and 60 remaining vacancy assignments including
the common-gateway case. The theorem is not fully Lean certified.
Next formalize the allocation and examine sources with matching
number one. Publication pending after 85f5ecc.

## Suffix allocation formally checked (OpenAI Codex)

SuffixAllocation.lean passed targeted Lean 4.37.0-rc1 with warnings
fatal and only propext, Classical.choice and Quot.sound. The five
audited results are reserve, allocate, duplicate, constant_rows and
choose_source. This verifies the integer allocation including a
source choice before the exit is known. The translation to graph
paths and the full prism argument remain informal. No full build.

## One-sided choices (OpenAI Codex)

thin_rows.md removes width requirements for one hole and for two
holes when the second vacancy is a gateway. For a vacant exit and
at least two gateways per row only repeated doubletons can obstruct
the method. Python checked all 2,051 choices up to five gateways.
Informal flow argument. Next use two-layer routing on the doubleton.

## Two gateways suffice at two holes (OpenAI Codex)

doubleton.md resolves the repeated row by reverse compression
and two-layer detours. This completes the two-hole test with
at least two gateways at every far source. Exact Python checks
of finite allocations and reassignment passed through five sites.
Graph argument informal. Next address singleton rows with a common
exit. Publication pending after 85f5ecc.

## Common gateway with no width requirement (OpenAI Codex)

common_gateway.md handles the two-hole case if all three tokens
can use a common gateway, even with just one route each. Use a
detour to eliminate extras in reverse compression, then combine
two-layer relays with the small-set bypass. Exact Python passed
3,825 path checks. Graph proof informal. The remaining case has
a singleton row and no common gateway. GitHub pending after 85f5ecc.

## Two holes settled without shortest-path width (OpenAI Codex)

two_holes.md resolves the final mixed assignment a,a,b by proving
that deleting both gateways separates the two repeated sources from
the root and empty exit. The resulting relay works in both directions.
This completes h≤2 for eccentricity at most three and n sufficient
without a multiplicity hypothesis. The graph proof remains informal.
two_holes.py passed 55,296 move simulations. TwoHoles.lean passed
targeted Lean 4.37.0-rc1 with warnings fatal and standard axioms only
for extra, vacancies and reverse. No full rebuild. Next investigate
three holes with one empty exit and thin rows. Publication pending.

## Three holes and one vacant exit (OpenAI Codex)

one_exit.md handles all rows having two occupied gateways even
when a single exit suffices for every shortest path. Four tokens
force at most three offered gateways via vertical transfers. In
the two-gateway case two disjoint prefixes handle a shared vacancy.
one_exit.py checked 24,788 multisets across ground sets of size
two through five. Informal argument. Next allow a common vacant
gateway in some rows. Publication pending after 85f5ecc.

## Live matching with a vacant gateway (OpenAI Codex)

live_matching.md relaxes the preceding step to two gateways, of
which one can be empty. Only the common pair a,w remains for one
empty exit. live_matching.py checked all 15 reduced systems and
49 mixed assignments. No Lean claim. Next resolve this last case
where the available single delivery costs seven. Publication pending.

## Common vacant gateway resolved (OpenAI Codex)

vacant_pair.md closes the last case of live_matching.md. Thus
at h=3 with one vacant exit it suffices that each far token
has two gateways. The key last bypass trades a transfer at a
gateway for a prefix at the doubled source. Six reverse allocations
and ten source multiplicity cases passed exact Python, with one
negative control. Informal graph argument. Next address h=3 with
two empty exits but only one exit offered by some rows. GitHub
pending after 85f5ecc.

## A claimed exit at three holes (OpenAI Codex)

claimed_double.md resolves one near token and two vacant exits
under the two-gateway condition. Reserving the two other gateways
allows a transfer at the last predecessor even with three vacant
far sources counted with repetition. Python checked 117 local
hole/predecessor cases. Informal proof. Next handle four far
tokens with some rows restricted to a single exit. GitHub pending.

## Three holes with no exit multiplicity bound (OpenAI Codex)

two_exit_width.md closes the h=3 test for eccentricity at most
three with two gateways per far source. The Python classification
of 1,139 ordered equality patterns checks 835 direct successes,
98 vertical exclusions and a four-family reduction for 206 cases.
The final routing argument is informal. With these assumptions
h≤3 is settled in the prism test. The upper-hole bound still needs
control of the single-exit term K. Next extend the h=4 cases and
investigate adaptive assignment there. Publication pending.

## Large exit sets (OpenAI Codex)

Correction to the preceding outlook. Two gateways imply K=0
in gateway_capacity.md because no far shortest path is unique.
Thus h≥6 is covered. many_exits.md handles h=4,5 with at least
three vacant exits under this same width condition. ManyExits.lean
checked four counting lemmas with warnings fatal and only standard
axioms. The graph proof is informal. Remaining tests at this width
have h=4,5 and at most two empty exits. The original verify_python.py
completed with status zero at dbd8c81 including 23,548 local potential
checks and 7,722 cycle placements. No full formal rebuild. GitHub
pending after 85f5ecc.

## Bypass audit and limitation (OpenAI Codex)

suffix_audit.md corrects an avoidance inference in twin_bypass.md.
The five-hole use and all mixed four-hole uses are repaired,
including a separate 18-multiset Python allocation check. The
two_routes.md graph theorem is provisional for five AB tokens
when the vacant nonexit is adjacent to none and only that vacancy
is accessible on the marked bypass. Investigate the resulting
single transit separator. No prior certificate or Lean proof is
changed. GitHub pending after 85f5ecc.

## Repair at the transit cut (OpenAI Codex)

transit_cut.md supplies the missing case in suffix_audit.md.
A six-hole base configuration of mass n forces either a shortcut
or a three-token relay with two continuations from the separator.
If the remaining target vacancy separates Z from the root, meet
there using one prefix per layer. This restores the informal
two_routes.md conclusion subject to the full chain of arguments.
transit_cut.py passed 408,969 finite simulations. TransitCut.lean
passed targeted Lean 4.37.0-rc1 checking six accounting lemmas
with warnings fatal and standard axioms only. The path extraction
and full theorem remain informal. Next relax exit width for five
holes. GitHub pending after 85f5ecc.

## Six tokens sharing one terminal (OpenAI Codex)

single_terminal.md handles the common two vacant gateways case
even when both lead only to e. A unit cut after reserving two
tokens allows a six-hole base test forcing two arrivals at f.
The last two target vacancies then support a two-layer repair.
Python checked 192 local choices. Graph proof informal. Next
allow one or two exceptional tokens targeting f. GitHub pending.

## Five holes and two exits complete (OpenAI Codex)

exceptional_f.md extends single_terminal.md to all remaining
assignments. With one exceptional token and no access to either
empty gateway, two disjoint suffixes rule out a gateway detour.
The two exit predecessors then force enough T vacancies for the
last relay. Exact Python passed 147 local checks. Informal argument.
Next settle five holes with one empty exit. Publication pending.

## Five holes complete under the two-gateway condition (OpenAI Codex)

one_five.md treats a single vacant exit via paired paths and
a six-hole base test removing the first remaining vacancy on a
detour. This completes h=5 under the two-gateway assumption in
the informal argument. one_five.py checked 552 choices. FiveHoles.lean
passed targeted Lean 4.37.0-rc1 on five arithmetic lemmas with
fatal warnings and standard axioms only. No graph certification.
Remaining h=4 cases have one or two empty exits. Publication pending.

## Four holes and one empty exit (OpenAI Codex)

four_one.md uses a three-unit flow when both gateways are vacant,
and a spare at the live gateway for the common mixed case.
four_one.py checked 18 mixed multisets including four rare-site
cases. Graph proof informal. At two gateways only h=4 with two
vacant exits remains. Publication pending after 85f5ecc.

## Two-gateway prism theorem (OpenAI Codex)

last_four.md closes the h=4 case with two vacant exits. Exact
Python last_four.py checked 18 mixed assignments. The graph-level
synthesis in two_gateway_prism.md is informal. At n sufficient and
root eccentricity at most three it requires just two distance-two
neighbors of every distance-three vertex. The earlier assumption
of two internally disjoint shortest paths is thus relaxed in this
argument. No Lean promotion of the graph theorem. Independent
audit and further work on single-gateway rows remain necessary.
Publication pending after 85f5ecc.

## Extending to one-step detours (OpenAI Codex)

detour_capacity.md permits single-gateway sources with five short
internally disjoint paths and a same-exit rerouting hypothesis for
unique shortest paths. A missing helper is charged to a vacant far
site. Two surviving exceptional branches cannot both require nine
pebbles at six holes. Python checked 11,117 stock patterns and 2,808
prices. DetourCapacity.lean passed four scalar lemmas with fatal
warnings and standard axioms. Informal graph proof. Next formalize
the short-path step. Publication pending after 85f5ecc.

## Formal short-path reserve (OpenAI Codex)

ShortDetours.lean proves short_detour_reserve and five_paths_odd_test.
These are graph-level results in the existing pebbling model. A
packing of k simple paths excluding r until the final edge supplies
a delivery with a full reserve when at most k sites including r
are empty and each path fits the price. In particular the three-
to five-hole step for a singleton gateway in detour_capacity.md
is now formal given the five paths. Recompiled FiberRemainders.lean
to a temporary olean with the existing pinned dependencies, then
checked ShortDetours.lean. Lean 4.37.0-rc1 with warnings fatal and
standard axioms only. Neither the complete prism argument nor
the full project verification gate is certified by this check.
Publication pending after 85f5ecc.

detour_budget.md allows transfers between different exceptional
branches and paths of up to 2H−1 horizontal edges when H far sites
are vacant. The short packing can depend on the hole count. Exact
Python checked 15,200 prices and paired alternatives. DetourBudget.lean
passed with warnings fatal and standard axioms only on the pinned
cache. Graph routing remains informal. Next remove the restriction
on landing at a marked emitter in the small H cases. Remote 85f5ecc.

folded_detours.md resolves the short marked transfers for the
five-short-path variant. One transfer suffices even at H=0.
FoldedDetours.lean proves the packing step with an extra hole
given a support implication. Checked with pinned Lean and temporary
FiberRemainders, warnings fatal and standard axioms only. The new
prism criterion remains informal. Next exploit simultaneous relays
to branches outside the exceptional set. Publication pending.

auxiliary_exits.md proves informally that two suitable auxiliary
exits suffice without transfers between the selected branches.
The argument reuses the global charge for a new destination and
folds multiple vacancies. Python checked 6,496 branch cases.
AuxiliaryExits.lean passed on pinned Lean with warnings fatal and
standard axioms. Next reduce the number of required auxiliary
gateways or weaken the distinct-neighbor condition. GitHub still
at 85f5ecc.

four_auxiliary.md uses one designated gateway per auxiliary exit
at four exits. Short paths follow automatically for the unique
sources. FourAuxiliary.lean passed with warnings fatal on pinned
dependencies, standard axioms only. Informal graph theorem. Next
address shared far intermediates or three exits. Publication pending.

flexible_exits.md permits exits depending on the exceptional
witness set, inside or outside K, and different gateway lists for
each source. Exact Python checked 7,638 allocations and 3,584 prices.
Informal theorem, using the earlier formal scalar bounds. Next
replace the distinct intermediate condition by a capacity count
on pairs moving together. Remote still 85f5ecc.

pair_cover.md replaces surviving transfers by an oriented condition
on each pair. Marking one donor per far vacancy makes shared empty
intermediates usable. At h=6,7 a short suffix handles the surcharge.
PairCover.lean passed pinned Lean with warnings fatal and standard
axioms only. Python checked 86,367 local mask pairs. The prism
criterion remains informal. Next allow some missing pairs by marking
fewer donors or forcing more exceptional branches. GitHub 85f5ecc.

shared_offers.md gives a four-exit criterion allowing arbitrary
reuse of intermediates. Retain half charges and pool every local
token at each exceptional emitter. SharedOffers.lean passed pinned
Lean with warnings fatal and standard axioms. Python checked 18,563
schedules. Graph theorem informal. Next replace universal offers
to a fixed branch by a weighted cover of several branches. GitHub
still pending after 85f5ecc.

OpenAI Codex. The unmodified full Graham verify_build.py gate
completed in 436.69 seconds on the pinned cache. It checked 31
modules, 153 named results, 31 concrete move plans and source
integrity, including 23,548 potential checks and 7,722 placements.
This gate covers the original project, separately from the campaign.

majority_offers.md replaces universal offers by four strict
majorities via a simultaneous deficit estimate. Exact Python
checked 272,273 vote pairs and 715 vacancy profiles. All four
MajorityOffers.lean arithmetic lemmas passed pinned Lean with
warnings fatal and standard axioms only. Graph theorem informal.
GitHub b9a7b71 verified identical to 60dcc3e. Next fold paths at
other exceptional exits to reduce four majorities to three.

three_majorities.md stops a short path at a different exceptional
exit and pays for the other arrival with two direct receipts. This
reduces four strict majorities to three. ThreeMajorities.lean passed
on the pinned cache, warnings fatal and standard axioms. Python
checked 156,232 price profiles. Graph result informal. Next test
two majorities and exploit leftover gateway spares. Remote b9a7b71.

two_majorities.md reduces the requirement to two strict majorities.
Count gateways still empty after direct arrivals in the forced
branch. An expensive branch consumes at least four doubled deficit
units. Python passed 13,459 local cases and 318,000 budgets.
TwoMajorities.lean passed pinned Lean with warnings fatal, standard
axioms only. Informal prism theorem. Next exploit pairwise common
exits or the exact equality cases of the simultaneous deficit.
Remote b9a7b71, later publication pending.

half_votes.md allows equality for the second exit, so a strict
majority of a fixed pool per source suffices. The zero deficit
argument needs only one destination. Exact Python passed 588
one-transfer cases. HalfVotes.lean passed with standard axioms
and warnings fatal. Informal graph proof. Next analyze two exact
ties or eliminate fixed-pool assumptions. GitHub b9a7b71.

even_pool.md handles all ties for a fixed pool of N≥4 even exits.
Half the pool per source suffices, including two among four. The
last case redirects two donors through the same vacant intermediate
to a third exceptional branch. Exact Python checked 59,663 vote
profiles and 2,520 low deficit landings. EvenPool.lean passed with
standard axioms and warnings fatal. Informal graph theorem. Next
seek a nonuniform pool or fewer votes with redundant transfers.
GitHub still b9a7b71 after connector loss.

weighted_exits.md replaces the fixed pool by nonuniform weights
below one half. The key cap L≤H+2+d uses two inexpensive transfers
in the last deficit-six case. Python checked 3,917 allocations and
66,808 budgets. WeightedExits.lean passed with pinned Lean,
warnings fatal and standard axioms only. Informal graph theorem.
Next replace weights by a dual obstruction or relax the two-gateway
offer. GitHub still b9a7b71.

local_offers.md eliminates exit weights. Each unique source needs
only one alternate destination with two gateway choices via one
far neighbor. Pool donors at the intermediate before assigning
destinations and redirect a transfer at equality. LocalOffers.lean
passed warnings fatal, standard axioms only. Exact Python passed
4,441 branch and 2,000 donor checks. Graph theorem informal.
Next permit one gateway with flexible choices elsewhere. Remote
b9a7b71, later updates still local.

return_relay.md allows returns to the same exit via a different
gateway and an entire unserved exit. The charge argument tolerates
three unused tokens. Exact Python checked 960 local choices.
ReturnRelay.lean passed pinned Lean, warnings fatal and standard
axioms. Informal graph argument. Next exploit equality when two
unserved exits use all four allowed excess tokens. GitHub b9a7b71.

relay_pairs.md allows arbitrarily many unserved exits if unserved
sources at different exits are within two far-layer steps. A
greedy pairing consumes distinct vacancies unusable by the served
sources. RelayPairs.lean checked the cancellation, donor choice
and price on pinned Lean with standard axioms and warnings fatal.
The graph argument remains informal. Next exploit routes of
length three with two obstructing vacancies. Remote b9a7b71.

live_relays.md first removes every selected donor adjacent to
an empty far site. Surviving sources of different exits have
disjoint far neighborhoods. Alternative gateways can now use
different intermediates. A single common destination for all
inflexible sources also suffices. Exact Python checked 147,456
assignments. LiveRelays.lean passed pinned Lean with warnings
fatal and standard axioms only. Graph theorem informal. Next
sum the pressures at all available destinations instead of
choosing just one. GitHub b9a7b71.

common_anchor.md allows different common exits for each distant
pair of nonflexible sources. One source participates in alternative
tests and only one test needs to deliver. Exact Python enumerated
20,810 families lacking global intersection. CommonAnchor.lean
passed on the pinned cache with warnings fatal and standard axioms
only. Graph proof informal. Next incorporate multi-exit gateways.
GitHub b9a7b71, later publication pending.

mobile_gateway.md permits any one exit label per multi-exit
gateway in the detour criterion, while the initial test still
keeps every exit. Savings on empty frozen gateways pay for assigned
vacancies. Python passed 41,942 price checks. MobileGateway.lean
passed pinned Lean with warnings fatal and standard axioms. The
graph assembly remains informal. Next remove the need for one
consistent choice of label when comparing a pair. Remote b9a7b71.

relay_matching.md allows all gateway exits in each branch test.
A maximal matching reserves one source per matched empty gateway.
Python replay passed 74,954 incidence patterns and 21,370 delivery
schedules. RelayMatching.lean passed on the pinned cache with
warnings fatal and standard axioms only. Graph argument informal.
Next allow distinct common anchors for different components.
Remote b9a7b71, later publication pending.

distant_pair.md counts four disjoint extra obstructions per
unmatched source when two exit lists do not intersect. This
extends the distance threshold to three, or five on an occupied
path. Exact Python passed 65,610 prices. DistantPair.lean passed
on the pinned cache with warnings fatal and standard axioms.
Graph proof informal. Next charge vacant middle sites separately
from vacancies adjacent to donors. Remote b9a7b71.

middle_holes.md allows four far steps between nonflexible sources
with disjoint lists. A blocked pair uses a distinct vacant midpoint
untouched by any original donor. Exact Python 23,811 cases.
MiddleHoles.lean passed pinned Lean, warnings fatal and standard
axioms only. Graph argument informal. Next investigate the case
of two adjacent vacant middle sites. Remote b9a7b71.

double_middle.md extends the nonflexible pair distance to five
by matching donors jointly to unpaid vacancies and empty gateways.
An occupied middle-site collision gives a shorter delivery. Exact
Python 2,379 assignment patterns and nine price choices. Pinned
DoubleMiddle.lean passed warnings fatal with standard axioms only.
Graph proof informal. Next bound the price of a sixth step via
additional exit obstructions or a second reserve layer. Remote
b9a7b71.

exit_threshold.md gives a root degree nine corollary under n
sufficiency, eccentricity three or less and the short packing at
single-gateway far sites. At degree ten only two complementary
four-sets with H=0 remain, and a six-step far path resolves them.
Python found 70 ordered boundary pairs. ExitThreshold.lean passed
pinned Lean with warnings fatal and standard axioms only. Graph
theorem informal. Next propagate a transfer along saturated
branches at degree ten. GitHub b9a7b71.

ten_branches.md eliminates the degree-ten boundary. One transfer
to each zero-deficit exit forces an original unique donor whose
short paths give the decisive second transfer. Exact Python 162
states and 1,050 second arrivals. TenBranches.lean passed with
pinned Lean, warnings fatal and standard axioms only. Graph theorem
informal. Next count positive deficits and blocked paths. Remote
b9a7b71.

thirteen_exits.md extends the root degree bound to thirteen by
charging frozen emitters with stock two and counting the possible
failed paths of a new donor. Python checked 660 budgets through
degree fourteen. ThirteenExits.lean passed pinned Lean with
warnings fatal and standard axioms. Graph theorem informal. Next
analyze equality at fourteen. GitHub b9a7b71.

branch_growth.md gives an informal five-short-path theorem with
no degree restriction. Generate new local donors at zero deficit,
separate them in birth order and count two points per new branch
even when parent and reserve overlap. Exact growth.py checked
2,082 failed assignments, 2,096 redirections, 50 new-donor cases
and 15,664 allocations. BranchGrowth.lean and GrowthWeights.lean
passed pinned Lean, warnings fatal, standard axioms. This is not
a formal graph theorem. Next audit the parent and reserve case,
then formalize double counting. GitHub b9a7b71, later work local.

growth_sum.md gives a separate price-twelve result for h≥10
with just two horizontal alternatives into different gateways.
GrowthSum.lean verifies the incidence sum with per-exit bounds
as hypotheses on the pinned cache, warnings fatal, standard axioms.
parent_overlap.py checked 186 configurations including 16 tight
two-point cases. The graph argument is informal. Next reduce
the needed price via a short-path charge at h=9. Remote b9a7b71.

nine_holes.md extends the two-alternative test to h=9. The
price-twelve exception forces five exceptional emitters, two
empty gateways and ten transfers yielding a double delivery.
Exact Python checked nine budgets and 16,807 local pattern products.
NineHoles.lean passed pinned Lean with warnings fatal and standard
axioms only. The graph proof is informal. Next test h=8, where
one active output can cost eleven. Remote b9a7b71.

eight_holes.md proves informally that three internally disjoint
alternatives with different exits suffice at h=8. Exact Python
26,363 receipt assignments. EightHoles.lean proved the resulting
three budget inequalities inconsistent with standard axioms and
warnings fatal. Next handle price ten failures at h=7. Remote
b9a7b71.

seven_holes.md proves the three-alternative test for h=7.
Python checked 4,158 assignments including 49 price exceptions.
The one-gateway example refutes charging two extra vacancies per
shared exit. One suffices. SevenHoles.lean passed pinned Lean with
warnings fatal and standard axioms. Graph theorem informal. Next
handle h=6 with empty exceptional emitters. Remote b9a7b71.

six_holes.md proves price eight at h=6 with three alternatives
by forcing a new unique donor with only two remaining exits.
Exact Python 135 tests and nine tight cases. SixHoles.lean
passed standard axioms and warnings fatal on pinned Lean.
Graph proof informal. Next treat h=5 to weaken the five-path
prism criterion. Publication pending after b9a7b71.

four_packing.md combines a new five-hole split with the six-,
seven-, eight- and nine-hole tests. Four internally disjoint paths
of length at most four per single-gateway far site now suffice
informally under n sufficiency and eccentricity at most three.
The long cases include a clarification on returning to the
original exit. Python checked all 60 nonempty incidence patterns.
FourPacking.lean checks the relay assignment and arithmetic,
warnings fatal and standard axioms. Next formalize the incidence
lemma independently and explore three paths. Remote b9a7b71.

IncidenceSplit.lean now proves the six-row split symbolically
by the degree sum identity, including the dummy-column encoding
for five recorded tokens. Pinned Lean with warnings fatal passed
and printed only standard axioms. No promotion of the full graph
assembly. Remote b9a7b71.

OpenAI Codex. two_at_eight.md reduces h=8 to two alternatives with
distinct intermediates, gateways and exits. Exact two_at_eight.py
passed four tuples and 28 prices. TwoAtEight.lean checked with pinned
Lean and warnings fatal (standard axioms). The graph proof is informal.
Next reduce h=7,6 and the small-hole packings. Remote still b9a7b71.

OpenAI Codex. two_at_seven.md gives an informal h=7 reduction under
the two-alternative hypothesis, using simultaneous deliveries at
saturation. Needs independent graph audit. Exact two_at_seven.py
passed 4158 price cases, 355 incidence arrays and 12 routing patterns.
TwoAtSeven.lean verified the scalar lemmas with warnings fatal and
standard axioms. Next address h=6 and the small cases. Remote b9a7b71.

OpenAI Codex. six_shared.md eliminates E=3 at h=6 informally for
two alternatives. Exact six_shared.py passed 43,833 partitions and
252 last-row extensions. SixShared.lean verifies only numerical
reductions under pinned Lean with standard axioms. E=2 still open.
Remote b9a7b71. No change to the full formal project gate.

OpenAI Codex. At h=6,E=2, six_dense.md treats L≤1 informally.
Exact Python six_dense.py passed both saturated routing enumerations
including coincident intermediates. No new Lean claim. Next L=2.
GitHub still b9a7b71.

OpenAI Codex. six_bypass.md treats E=L=2,k=0 by rerouting along
a one-hole bypass. Exact six_bypass.py passed 52 position and
27,000 label tests. SixBypass.lean checked two scalar implications
with standard axioms. Graph reasoning informal. Remaining h=6 case
E=L=2,k=1 has three empty exits and two empty emitters. Remote b9a7b71.

OpenAI Codex. six_target.md forces three of six source and gateway
holes for every choice of representatives in the last h=6 case.
Exact six_target.py retains 882 of 129,410 marked patterns.
SixTarget.lean checked the receipt arithmetic under pinned Lean.
Graph proof informal. Next exploit all seven rows or bypasses in T.
Remote b9a7b71.

OpenAI Codex. six_cut.md rules out occupied access to either
exceptional exit via a separator and a shifted base configuration,
informally pending audit. six_cut.py checked 552 last-site cases
and two budgets. SixCut.lean checked only those implications.
Next analyze access to the ordinary empty exit B. Remote b9a7b71.

OpenAI Codex. six_ordinary.md completes a proposed informal h=6
proof under the two-alternative hypothesis via a second gateway
cut and three base paths. SixOrdinary.lean passed pinned Lean
with warnings fatal and standard axioms only. Exact six_ordinary.py
passed both cut tests and 2,660 ordering checks. Independent audit
needed, especially the earlier shifted base trace. Next h=5 and
h=4 for three packed paths. Remote b9a7b71.

OpenAI Codex. five_network.md covers h=5 with four distinct gateways,
2,2,1,1 unique direct donors and two other routes per donor by
quotient flow. Exact five_network.py passed 324 patterns, 4,854
partition states. Graph application informal. Next treat mixed
direct choices and missing columns. Original verify_python.py
passed 23,548 local potentials and 7,722 placements. The campaign
checks are separate. Remote b9a7b71.

OpenAI Codex. five_mixed.md handles 601/603 mixed four-column
patterns under the specified route hypotheses. Exact Python
five_mixed.py visited 3,304 states and five_network.py passed again.
Two residuals both have A,A,B,B,C,CD. Failure forces binary T.
Graph reduction informal. Remote b9a7b71.

OpenAI Codex. The two five_mixed.md residuals close by returning
through C and using the singleton source spare. five_return.py
passed both, and five_network.py and five_mixed.py replayed all
927 route patterns unchanged. Graph proof informal. Next cases
include fewer active exits and near claims. Remote b9a7b71.

OpenAI Codex. five_missing.md treats the absent direct column
at h=5 with four empty exits and single-exit gateways. Exact
five_missing.py passed 216 patterns and 1,275 quotient states.
No new Lean claim. Next isolate a near or double-gateway token.
Remote b9a7b71.

OpenAI Codex. five_triangle.md treats a near claim plus five
single-gateway donors at h=5 under the stated path conditions.
The isolated triangle fails after all 551,662 reachable states
in five_triangle.py. A six-hole base test forces the missing
routes in the graph proof (informal). FiveTriangle.lean verified
the arithmetic. The original verify_build.py passed 31 modules,
153 named results, 31 concrete support-six plans and source
integrity with pinned 4.37.0-rc1. This excludes campaign modules.
Next treat a mixed donor instead of the fifth singleton. Remote
b9a7b71.

OpenAI Codex. five_isolated.md combines the h=5 four-empty-exit
cases for unique-exit gateways and three paths including a shortest
one. Exact five_isolated.py found six incidence patterns and one
target mask. FiveIsolated.lean passed warnings fatal and standard
axioms. Graph argument informal. Next allow a vacant nonexit.
Remote b9a7b71.

OpenAI Codex. five_hub.md and five_separator.md treat h=5 with
three empty exits and a far vacancy, under five_isolated.md's
gateway and path hypotheses. The second note removes the incoming
assumption by a terminal cut. Exact Python passed 24 spoke patterns,
both cut options and both sets of 44 allocations. FiveHub.lean
and FiveSeparator.lean checked the scalar and spoke lemmas with
pinned Lean, warnings fatal and standard axioms only. The graph
proof remains informal. Next treat an empty gateway instead of a
far vacancy. Last confirmed GitHub b9a7b71.

OpenAI Codex. five_spare.md settles the h=5 vacant gateway with
occupied exit, informally. Exact five_spare.py and five_spare_one.py
cover 223 patterns and 1,136 states. FiveSpare.lean checked slots
and prices with warnings fatal. Next Z with empty exit. Remote
b9a7b71.

OpenAI Codex. five_split.md treats six far live donors when
vacant Z leads to empty c, plus the Z,Z,A,A,B,B singleton split.
Exact five_split.py passed 28 relay patterns. Graph proof informal.
Next classify one missing live offer and near claims. Remote 650331e.

OpenAI Codex. five_return.md resolves live A,A,B,B,C with one
Z-only donor by returning through C. five_z_return.py passed two
quotient states and five_split.py passed 28 patterns. Informal
graph proof. Next move the deficient column to a. Remote d4f1009.
The same note now covers A,B,B,C,C in 99 quotient states using
only the forced alternatives to a and b. Next handle mixed donors.
Mixed AB and AC also pass in 20 and 2 states. Near claims remain.

OpenAI Codex. five_claim.md closes the single-isolation branch
with one Z-only donor by the prior relay split and price exclusion.
Informal. Next study at least three Z-only donors. Remote eab42b3.

OpenAI Codex. five_three.md gives a two-gateway cut criterion.
Exact five_three.py checks 87 three-donor and 1657 four-donor
partitions. Next control collapsed relays using base sufficiency.
No Lean changes. Last confirmed remote eab42b3.

OpenAI Codex. relay_interval.md gives the exact feasible quota
interval for arbitrary two-output one-relay networks. Exact
relay_interval.py checked all partitions through six donors.
For six, 895585 permit 3+3, 610792 fail Hall and 9526 require
an unequal split. RelayInterval.lean passed targeted 4.37.0-rc1
with warnings fatal and standard axioms only. The graph and
flow reductions remain informal. Next use spare transits to
repair quota failures. Last confirmed remote b888d10.

OpenAI Codex. six_vacant.md gives an informal proof for all six
Z-only donors, bypassing failed relay matchings via a six-hole
base experiment and a vertical copy. Exact six_vacant.py checked
7 surviving stock patterns, 805 path replacements and 100 suffix
orders. SixVacant.lean passed targeted Lean 4.37.0-rc1, warnings
fatal and standard axioms only for four scalar lemmas. Audit
the graph argument independently. Next extend to five Z-only
donors and one live donor. Last confirmed remote 5a7bfc2.

OpenAI Codex. five_concentrate.md extends the informal base
experiment to five Z-only donors via an indirect receipt from
the sixth. FiveConcentrate.lean passed four scalar lemmas on
4.37.0-rc1 with warnings fatal and only standard axioms. Exact
five_concentrate.py checked six stock cases, 144 relative relay
position tests and 3125 receipt assignments. Next four Z-only
donors with separated live offers. Last verified remote cd5ec19.

OpenAI Codex. four_spread.md treats four Z-only donors with L,M
assigned to A,B when the Z-only sources are spread or either
live donor sees Z. Exact four_spread.py passed 20 cases.
FourSpread.lean passed pinned Lean with warnings fatal and only
standard axioms for the choice and arithmetic lemmas. The graph
argument remains informal. Next four concentrated without the
extra direct edge. Last verified remote 780f286.

OpenAI Codex. four_common.md, four_barrier.md and four_lift.md
complete the informal concentrated case with two distinct live
columns. An earlier four-pair idea failed because direct edges
can repeat. Leaving J occupied and using three pairs avoids
requiring distinct paths on a repeated edge. four_barrier.py
passed three loss patterns. FourBarrier.lean passed four scalar
checks with warnings fatal on pinned Lean. The graph argument
needs independent review. Next both live donors restricted to A.
Last confirmed remote eb397d2.

OpenAI Codex. four_same.md treats four Z-only donors at two or
more sites with both live offers to A, at least one not seeing Z.
Exact four_same.py checked 27472 reverse-route assignments and
3125 five-offer relay placements. Informal graph argument. Next
both live donors also seeing Z. The complete repository Python
gate passed at f5d83e6 after adding the installed elan to PATH,
including 23548 potential cases and 7722 six-cycle placements.
This gate does not cover the campaign notes. Last remote f5d83e6.

OpenAI Codex correction. Two vertical transfers above one spare
give only one onward move. occupied_source.md replaces the
incorrect token count in the six-, five- and four-token notes.
The revised argument distinguishes sites and lifts the
three-pair test for concentration. Replayed occupied_source.py
and the five affected scalar and routing scripts. Earlier stock
tables apply after the new case split only. Graph reasoning
informal, no Lean claims about multiplicity. Remote d8fb119.

OpenAI Codex. four_dual.md treats both live donors seeing A and Z,
including coincident donor sites. four_fixed.md treats four at X
with a singleton live donor when Z is empty in T. The replacement
argument injects an extra receipt at the first intersection with
an acyclic ancestry. Exact four_dual.py passed 10 local tests and
replace_path.py checked 372 path substitutions through five sites.
The graph claims are informal. Next the remaining concentrated
case with Z occupied in T. Remote e1a44a2.

Full verify_build.py passed all 31 modules, 153 named results,
31 kernel move-plan replays and integrity checks in 791.33s.
Campaign reductions remain separate. Remote 572515d.

four_last.md proposes the remaining four-Z concentrated case
with a T spare at Z. Exact four_last.py passed seven local
patterns including detection of the double relay conflict.
Use the disjoint base prefixes for B. Informal graph proof
pending review. Next audit and reduce three Z-only donors.
Last confirmed remote 88cf06d.

three_vacant.md confines the three-Z-only failure to a two-site
separator or a single separator to B for five sources. Informal
integral-flow proof. Exact three_vacant.py tests all 87 local
partitions, 79 routable. Next lift the separator cases in T.
Confirmed remote 5a24d56.

three_spread.md and three_mixed.md propose a solution with
three spread Z-only tokens and three far live donors. Exact
three_spread.py checks 20 live profiles and local routing.
ThreeSpread.lean passed pinned Lean with standard axioms for
the relay, blocker count and reverse-choice implications only.
Graph argument informal. Next concentrated three-Z case.
Last remote cfa5df3.

three_barrier.md treats three concentrated Z-only donors,
a singleton in the doubled live column and exactly one spare
between X and Z. Informal argument. three_barrier.py checked
26 relay patterns and 8 stock balances. ThreeBarrier.lean
passed pinned Lean with warnings fatal and standard axioms
for three scalar implications. Next both X and Z occupied,
then the profiles without a doubled-column singleton.
Last confirmed remote 079668e.

three_both.md completes concentrated three-Z donors with a
singleton in the doubled column in the informal model. Exact
three_both.py checks 18 reverse choices, the remaining stock
pattern and 6 lift budgets. Next mixed profiles AZ,AZ,B and
AZ,BZ,AB including extra Z adjacency. Prior barrier revision
79723a7.

three_extra.md closes the remaining mixed concentrated
three-Z profiles in the informal prism model. The base
experiment sends N vertically for b and uses its reverse
route to supplement a,c instead. Exact three_extra.py checked
20 profile classifications, 10 local residual stocks and 3
receipt budgets. Next audit spread and concentration and
reduce the case of two Z-only donors. Prior publication
4b77650.

Audit recovered the existing two-Z split at three empty exits.
five_two_empty.md now reduces h=5 with two empty exits to
vacant gateways leading to an empty and an occupied exit and
at least five Z-only tokens. five_two_live.md resolves five
by a three-blocker lift. Exact five_two_empty.py checked
four count cases, 3125 receipt assignments and eight paired
lift budgets. Graph claims informal. Next six Z-only tokens.
Last Graham publication a09eba1.

five_two_six.md resolves the last six Z-only case at two
empty exits by separating access to Y through W or Z and
choosing the base occupied blocker accordingly. Exact
five_two_six.py passed 14 local budgets. Informal graph
lifting. Next fewer exits at h=5. Remote da87044.

five_low.md excludes zero or one empty exits for h=5
under the three-packed-path and unique-exit hypotheses.
The graph argument remains informal. Exact five_low.py
passed 210 capacity, 72 packing, 3 terminal and 20 split
checks. Pinned Init Lean with warnings fatal passed three
scalar implications in FiveLow.lean with standard axioms.
Next h=4 with three disjoint short routes. Remote 18a3c87.

Recovered four_low.md. At h=4 under the three packed paths
hypotheses, zero or one empty exit is excluded informally.
Exact four_low.py checked 16 capacity cases and 466 local
target stocks including five relay cases. Next two empty exits.
Last confirmed remote e7229bc.

OpenAI Codex. four_two.md gives an informal solution at h=4
with two vacant exits, under the three short packed paths
including the direct one and unique-exit assumptions. A bypass
in the target layer uses a shared gateway in reverse to supply
the prefix even when the selected source has just one token.
Six-hole base experiments handle the two extreme counts of
singletons. Exact four_two.py passed 11 direct profiles, 60
relay cases, 24 exit, 6 endpoint, 5 vertical and 10 base
checks. No Lean claim on the graph argument. Next three
vacant exits, then audit. Last Graham remote 5c686b8.

OpenAI Codex. four_universal.md treats h=4 with three vacant
exits and all five far tokens seeing a common gateway, with
at least one singleton. A six-hole base experiment now aligns
its holes with the binary target layer, preserving both
extra opposite-layer spares for the reverse route. Informal
graph proof. Exact four_universal.py passed 82 local stock
and transfer cases and 3 clean path counts. Next extend to
four common offers. Previous Graham publication a8a3da4.

OpenAI Codex. four_almost.md extends the informal h=4
three-vacant-exit argument to four common offers, including
a singleton only at the fifth donor. Two packed prefixes can
share a relay and fail to supply a second arrival. Reserving
two common-gateway donors instead allows a reverse path to
the outside donor. Exact four_almost.py passed 590 incidence
cases and eight local arithmetic cases. No Lean promotion.
Next three common offers. Prior Graham publication f1e65fb.

OpenAI Codex. four_triangle.md handles h=4 direct profile
A,A,A,B,C of singletons with arbitrary packed gateways.
A bypass forces every A source empty in T. Outside donor
transfers force A itself empty, concentrating all three at
one hole. Informal graph argument. Exact four_triangle.py
checked 2669 removal, 701 depleted relay and four blocker
cases. Next missing third column or mixed donors. Previous
Graham publication faac858.

OpenAI Codex. four_two_columns.md settles A,A,A,B,B of
singletons with arbitrary horizontal gateways. Moving an
extra base hole from a common starting site to A ensures a
clean path begins via a far neighbor. Exact Python checked
3156 exit patterns, 31 vertical cases, 12 blocker allocations
and nine depleted relay cases. Graph proof informal. Next
the singleton profile A,A,B,B,C. Last Graham remote 3d902ca.

OpenAI Codex. four_last_singletons.md treats the final
singleton-only profile (2,2,1) at h=4. An extra unit in
reverse compression would yield a sixth token in the short
column and two D deliveries. In the binary case the two
doubled donors force a triangle of sites, and a base pair
must occur at the remaining exit. Informal proof. Exact
four_last_singletons.py passed 144 relay, 116 removal and
nine depleted-relay checks. Next mixed donors at h=4.
Prior Graham publication c8c570d.

OpenAI Codex. four_balanced.md handles mixed h=4 profiles
with no triple and the cases of two gateways to the same
exit at one donor. A return through the mixed donor restores
a depleted relay in the balanced profile. Informal argument.
Exact four_balanced.py passed three balanced profiles, 18
removals, two relay checks, six doubled-column cases and
144 relay swaps. Next exactly three common offers with
mixed donors. Previous Graham publication ddd5a97.

OpenAI Codex. four_mixed.md closes the 22 remaining mixed
profiles at h=4. Reverse receipts through singleton sources
give a symbolic test with 1452 label pairs. Six profiles need
further arguments, five by forced adjacency at BC holes and
one by a base experiment. Exact four_mixed.py also checked
66 final relay assignments. This completes the informal
four-hole analysis under the packed-path hypotheses, subject
to audit. No Lean graph claim. Next audit and consolidate
the four-hole case. Last Graham publication 98bf659.

OpenAI Codex. four_audit.md consolidates the four-hole proof
and weakens gateway uniqueness to a coherent choice of exits,
retaining arbitrary edges in the base tests. The correction at
a marked predecessor is explicit. Exact Python replay passed
the nine previous local scripts and four_audit.py on 16807
labeled masks and 120978 base target tests of a strict example.
FourMixed.lean passed the pinned warning-fatal check with
standard axioms for four statements about receipt arithmetic
and tight blockers only. No Lean graph claim. Next inspect
the five-hole assembly and its exit dependencies. Last Graham
publication 1de9e9f.

OpenAI Codex. five_audit.md adapts the five-hole assembly
to the selected exits of four_audit.md. Corrected the relay
identification in the two-blocker argument, including a direct
two-layer solution with both live tokens at one relay. Added
the analogous relabeling at a single live token and addressed
unselected final edges at the triangle. Exact five_audit.py
passed 65 four-exit masks, 69 three-exit masks, one claim
and 74 blocker tests. Informal graph argument only. Next
audit the three-hole and higher-hole dependencies of the
packing hypothesis. Last confirmed campaign remote 3724495.

OpenAI Codex. prism_selected.md assembles the conditional prism
result for n-sufficient graphs at roots of eccentricity at most
three, with one assigned exit per gateway and a three-path packing
including the direct path at each single-gateway far source.
Truncating at the first exit pair clarifies both three-pair tests
in six_cut.md and six_ordinary.md. Informal graph proof dependent
on the earlier reductions. Exact prism_selected.py passed 15
receipt budgets, four saturation orders and ten small obstruction
counts plus both earlier cut checks. No new Lean graph claim.
Next investigate whether the coherent assignment can be dropped.
Last confirmed Graham publication 520a687.

OpenAI Codex. prism_local.md reduces the simultaneous exit
selection assumption to any six single-gateway far sites.
Use the actual multi-exit proofs at h≥6. An n-sufficient
44-vertex example admits every proper subset of the constraints
but fails global coherence. Exact prism_local.py verifies
420 path triples, 14 links and five pair budgets. Informal
proof with dependencies from prism_selected.md. Next seek
selection only on conflicting offers. Last Graham checkpoint
2a5bf29.

OpenAI Codex. prism_broad.md drops joint exit selection at
single-gateway sites whose gateway has at least five exits.
A direct receipt at that vacant gateway rules out competing
horizontal offers. The remaining three empty exits force
coherence by their direct gateway choices. A 30-vertex
n-sufficient example fails even two-site joint selection.
Informal proof under earlier reductions. Exact prism_broad.py
passed seven incidence patterns, eight choices, twelve links
and five pair budgets. No Lean claim. Next handle gateways
with four exits in the all-exits-vacant branch. Last Graham
publication b6ff2f6.

OpenAI Codex. prism_three_exits.md now requires simultaneous
choices only among single-gateway sites whose gateway has at
most two exits. At h=4 a clean base path works since all exits
can receive the other direct delivery. At h=5 a vacant gateway
to three exits permits two horizontal offers with a relay
swap and four direct offers. Exact prism_three_exits.py passed
729 plain and 243 mixed lists. Informal proof. Next analyze
two-exit gateways and noncoherent relay choices. The parent
published prism_broad.md on research/five-codex.

OpenAI Codex. prism_double_live.md drops simultaneous choices
at h=4,5 in the presence of a singleton seeing an occupied
gateway with two exits. Key case uses two vertical transfers
from a repeated source and a packed route avoiding the common
gateway. Exact prism_double_live.py passed 18 five-hole slot
counts, 14 retained-offer counts, and two repeated-source
budgets among the checks. Informal proof. Next vacant
two-exit gateways. The preceding three-exit result is on
research/five-codex.

OpenAI Codex. prism_double_vacant.md removes simultaneous
selection at four and five holes with a singleton seeing a
vacant two-exit gateway. A direct Z pair can match either
exit. In the exceptional spread case horizontal offers are
needed only at the third exit. Exact Python checked 240
plain and 120 mixed alternatives. Informal graph proof.
Next treat incompatible choices at multi-exit relays when
all singleton donors have unique shortest routes. Previous
Graham checkpoint 9c116f1.

OpenAI Codex. prism_mixed_relays.md removes simultaneous
choices from the entire h=4 test under individual packings.
A crossing test avoids collisions in two levels of transit.
The expanded hole screen treats undedicated gateways as
eligible to block any alternative, retaining within-donor
disjointness. Exact Python passed 20736 crossing lists and
1716 label comparisons. Informal argument relying on earlier
case splits. Next shared gateways at h=5. Last confirmed
Graham checkpoint before the vacant branch 9c116f1.

OpenAI Codex. prism_double_hub.md combines the four-hole
audit with the remaining five-hole cases to give the prism
bound for a root of eccentricity at most three using individual
three-path packings only at single-gateway far sites. The
new two-exit matching check passed 432 profiles in 2118
quotient states. Informal graph proof relying on the earlier
reductions, no Lean graph claim. Next weaken packing to sites
with just one shortest path. Last known Graham publication
before this assembly was f0c8044.

OpenAI Codex. prism_four_free.md removes the packing assumption
at single-gateway sites whose gateway sees at least four exits.
The one-empty-exit proof uses the width-five bypass with a
transit cut on two remaining tokens. A 26-vertex example shows
strictness. Exact Python checked all 65780 five-site deletions,
680 selection profiles and eight prescribed-input allocations.
PrismFree.lean passed Lean 4.37.0-rc1 with warnings as errors
and standard axioms for three scalar lemmas and the conditional
two-token cut. The graph proof remains informal. Next study
three-exit gateways with all their exits vacant. Last confirmed
Graham publication 499d9e6 on research/five-codex.

OpenAI Codex. prism_three_free.md removes short-path packings
also at single-gateway far sites with three exits. In the
vacant six-donor branch a five-mark bypass allows one repeated
prefix in opposite layers. With five ordinary donors a Z
alternative suffices in 1423 quotient states, and otherwise
the triangle argument applies. Exact prism_three_free.py
passed 242 plain and 80 mixed flow profiles, two residual lists,
six last marks and 4984 source and hole positions. Informal
graph theorem with earlier dependencies. Next handle two-exit
gateways. Last confirmed Graham publication 7c885ea on
research/five-codex.

OpenAI Codex. prism_double_three.md drops the packing premise
at two-exit gateways in the h=3 test. A bypass includes the
gateway even with six T holes because the gateway or its
source must be vacant in T. Exact prism_double_three.py
checked 277 incidence lists, including 250 direct cases, 20
hole exclusions and seven residual lists. Informal graph
lemma. The h=4,5 tests still need those packings. Next study
four holes with a two-exit gateway. Last confirmed campaign
publication 790998f.

OpenAI Codex. prism_double_all.md handles five far tokens
sharing a vacant gateway with both empty exits at h=4.
The one-extra-pebble branch uses a transit cut and replaces
one prefix by a path carrying the extra unit. Exact Python
checked 24 two-path allocations, five suffix cases and four
vertical or bypass budgets. Informal proof. Next handle
mixed donors at a vacant gateway. Last Graham checkpoint
f9f8751.

OpenAI Codex. Verification record for 2026-12-20.
The standalone command
python3 -X utf8 .build/projects/GrahamsPebblingConjecture/verify_python.py
completed with exit 0 through 23548 local potential cases
and 7722 placements. The last full base audit at f5d83e6
covers the unchanged verification sources, with 31 modules,
153 named results and 31 kernel-replayed plans. Two recent
reruns were interrupted by workspace restarts. These base
checks exclude the campaign prism lemmas.

OpenAI Codex. prism_double_mix.md completes the h=4 vacant
two-exit test when at least three tokens see Z and one sees
only Z. The exceptional common gateway forces two outside
donors at one T hole. Exact Python checked 175 two-row and
five one-row profiles, 52 restarts, one exception and four
marking budgets. Informal proof. Next reduce to two or one
direct Z offers. Previous Graham publication ec0d16d.

OpenAI Codex. prism_double_few.md covers the last one- and
two-offer cases for a vacant two-exit gateway with both exits
empty at h=4. The second bypass can reuse a clean suffix
from the first by cutting at the first intersection. Exact
Python checked 288 rejected prefixes, four surviving lists
and six marking budgets. Informal graph proof. Next handle
a vacant gateway with one occupied exit and the occupied
gateway case at h=4. Last Graham publication 23d4a33.

OpenAI Codex. prism_outside_start.md treats a vacant gateway
with an occupied exit at h=4 and two empty exits. A bypass
from an outside donor handles the common flexible gateway.
Exact Python verified 7772 contracted move sequences.
Informal proof. Next handle a flexible occupied gateway
among three empty exits. Last Graham publication 5a015dc.

OpenAI Codex. prism_shared_five.md covers h=4 and three empty
exits with all donors seeing one occupied two-exit gateway.
The base experiment chooses reserves according to the last
T hole and handles c occupied separately. Exact Python
checked 7119 reserve routes on all 52 source partitions and
three gateway counts. Informal proof. Next handle one donor
outside the common gateway, and then mixed direct types.
Last confirmed Graham publication 89b3e08.

OpenAI Codex. prism_shared_four.md removes alternative path
assumptions with four direct offers at one occupied two-exit
gateway among three empty exits at h=4. It also repairs a
spent spare in prism_double_live.md. The proof uses a bypass
or three direct pairs in a six-hole base experiment. Exact
Python checked 26072 contracted paths and replay stocks on
113 hole profiles. Informal graph proof. Next treat at most
three direct offers at G. Last Graham publication dcb4367.

OpenAI Codex. prism_shared_mix.md handles h=4 with three
empty exits and any direct offer at an occupied two-exit
gateway. Only outside sources with a unique shortest path
use packing. The earlier spent-spare paragraph is flagged
in prism_double_live.md. Exact Python tested 53760 common
blocker transfers, 1728 retained lists and 14 other routes.
The theorem is informal. Next treat h=4 with two empty
exits and a nonexit hole when the flexible gateway is
occupied. Last confirmed Graham publication 5171236.

OpenAI Codex. prism_shared_two.md covers h=4 with two
empty exits and five inputs at a common occupied gateway
without packed alternatives. A transit cut chooses a base
hole, or an ancestry path through Y permits a T replay.
Together with the outside cases this treats a singleton at
an occupied two-exit gateway in this configuration. Exact
Python checked 10752 small directed networks, 2826 reserve
routes, 36 hole choices, four assignments and three merger
trees. Informal graph proof. Next audit h=5 with two-exit
gateways under packing only for a unique shortest path.
Last Graham publication 346b8da.

OpenAI Codex. prism_five_live.md removes packing at occupied
two-exit gateways for h=5. With four empty exits, split the
two ordinary donors instead of the flexible donors. Exact
Python checked 14 slot profiles, 108 direct relay splits and
36 swaps. Informal graph proof. Next treat vacant two-exit
gateways at five holes, especially all six donors at one
vacancy. Last Graham publication 09a79de.

OpenAI Codex. prism_five_common.md proves the h=5 case of
six inputs at a common vacant two-exit gateway with just
two empty exits. Two transit cuts and the order of two
forced holes replace packed paths. Exact Python tested
16384 directed graphs, 16 reserve paths, six duplicate
prefixes and four assignments. Informal graph proof.
Next mixed vacant inputs at two empty exits and the
three-empty-exit cases. Last Graham publication 642fcd9.

OpenAI Codex. prism_five_pair.md handles the other h=5
two-empty-exit profiles for a singleton at a vacant gateway
to both exits. The five-plus-one split uses a third clean
route once the minority gateway is inaccessible. Exact
Python checked 35 assignments, 17 budgets and 10752 directed
networks, including 6432 with three disjoint transit routes.
Informal graph proof. Next h=5 with three empty exits and
a vacant gateway to two of them. Last publication a0bffd3.

OpenAI Codex. prism_five_one.md covers h=5 with three
vacant exits and one token seeing only a vacant two-exit
gateway Z. The last triangle uses the reserved donor to
restore Z before replaying the deficient exit. Python
checked 176 lists in 906 quotient states plus four lists
without Z alternatives, nine last-source choices and the
base stocks. Informal proof. Next treat four to six Z-only
tokens without packings. Previous Graham publication af9662c.

## 2027-01-02 restoration

Restored the complete pre-deletion tree from commits 3be17352 and
6966102a. The top-level GrahamsPebblingConjecture folder again contains
exactly the 36 audited root modules, and the supplemental audit workspace
is restored under .build/projects/GrahamsPebblingConjecture/. Current
auxiliary pooled-budget work (DepthTwo, LayerCapacity, Menu*, StarQuota,
checks, and the Gu diameter 2,683,405,810 computation) is ported into
that supplemental workspace so the old 36-module gate stays intact.
